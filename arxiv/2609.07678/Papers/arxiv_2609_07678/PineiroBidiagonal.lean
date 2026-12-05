module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.PineiroStepLine

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixed Piñeiro Christoffel Shifts and Bidiagonal/Darboux Factorizations

Formalization under standard Lean axioms of the second half of Subsection 5.1 (lines 1875–1992)
of Amílcar Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, and Manuel Mañas, *Piñeiro mixed
orthogonal polynomials and bidiagonal factorization* (`arXiv:2609.07678`):

1. **Affine cyclic Christoffel shifts**: left and right parameter shifts `PineiroParams.leftShift`
   and `PineiroParams.rightShift`, action of `christoffelMatrix` on weight vectors and `Measure ℝ`
   matrices, shifted step-line Type-I representations and leading coefficients.
2. **Unconditional mixed Piñeiro Gauss–Borel, bidiagonal, and Darboux factorizations**: canonical
   Gauss–Borel factors, unconditional mixed Piñeiro bidiagonal factorization
   `T = L_1 ⋯ L_p U_q ⋯ U_1`, leading-coefficient ratio formulas for `(L_{k+1})_{n+1,n}` and
   `(U_{k+1})_{n,n}`, and left/right Darboux transformations.

## Main declarations

* `PineiroParams.ext`, `PineiroParams.leftShift`, `PineiroParams.rightShift`,
  `PineiroParams.leftChristoffelSignedMeasure_eq_leftShift_toSignedMeasure`,
  `PineiroParams.rightChristoffelSignedMeasure_eq_rightShift_toSignedMeasure`,
  `PineiroParams.leftChristoffelMomentMatrix_eq_leftShift_momentMatrix`,
  `PineiroParams.rightChristoffelMomentMatrix_eq_rightShift_momentMatrix`,
  `PineiroParams.eval_leftShift_stepTypeIPoly_eq_generalized`,
  `PineiroParams.leadingCoeff_leftShift_stepTypeIPoly`,
  `PineiroParams.integral_normalization_rightShift_stepTypeIPoly`,
  `PineiroParams.eval_rightShift_stepTypeIPoly_eq_generalized`,
  `PineiroParams.leadingCoeff_rightShift_stepTypeIPoly`.
* `PineiroParams.leftGBLower`, `PineiroParams.leftGBUpper`, `PineiroParams.rightGBLower`,
  `PineiroParams.rightGBUpper`, `PineiroParams.pineiroLeftBidiag`,
  `PineiroParams.pineiroRightBidiag`, `PineiroParams.stepLineRecurrenceMatrix_bidiagonal`,
  `PineiroParams.pineiroLeftBidiag_subdiag_eq_leadingCoeff_div`,
  `PineiroParams.pineiroRightBidiag_diag_eq_leadingCoeff_div`,
  `PineiroParams.leftShift_stepLineRecurrenceMatrix_darboux`,
  `PineiroParams.rightShift_stepLineRecurrenceMatrix_darboux`.

## Source correspondence

* Affine cyclic Christoffel shifts (`\label{eq:ext_nova}`), Corollary 5.16, Corollary 5.17,
  Corollary 5.18 (`\label{eq:normalization-right-transformed}`), Corollary 5.19, and mixed Piñeiro
  bidiagonal/Darboux factorizations (lines 1875–1992): all declarations in this module.

-/

public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Matrix Nat Real

/-! ### 1. Affine Cyclic Christoffel Shifts and Shifted Step-Line Polynomials -/

section ChristoffelShifts

private lemma cyclicParamExt_sub_not_int {r : ℕ} (hr : 0 < r) {γ : Fin r → ℝ}
    (hγ : ∀ a b : Fin r, a ≠ b → ∀ z : ℤ, γ a - γ b ≠ (z : ℝ))
    (k : ℕ) (a b : Fin r) (hne : a ≠ b) (z : ℤ) :
    cyclicParamExt hr γ (a.1 + k) - cyclicParamExt hr γ (b.1 + k) ≠ (z : ℝ) := by
  intro hz
  let a' : Fin r := ⟨(a.1 + k) % r, Nat.mod_lt _ hr⟩
  let b' : Fin r := ⟨(b.1 + k) % r, Nat.mod_lt _ hr⟩
  have hne' : a' ≠ b' := fun heq ↦ hne <| Fin.ext <| by
    have hmod : Nat.ModEq r (a.1 + k) (b.1 + k) := congrArg Fin.val heq
    have hmod_ab : a.1 % r = b.1 % r := Nat.ModEq.add_right_cancel' k hmod
    rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod_ab
  rw [cyclicParamExt_def, cyclicParamExt_def] at hz
  refine hγ a' b' hne' (z - (((a.1 + k) / r : ℕ) : ℤ) + (((b.1 + k) / r : ℕ) : ℤ)) ?_
  rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linarith

private lemma rpow_mul_christoffelMatrix_pow_sum {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (k : ℕ)
    (b : Fin r) {x : ℝ} (hx : 0 < x) :
    (∑ c : Fin r, x ^ γ c * ((christoffelMatrix r x) ^ k) b c) =
      x ^ cyclicParamExt hr γ (b.1 + k) := by
  have hk_rem : k % r < r := Nat.mod_lt k hr
  have hb_lt : b.1 < r := b.2
  have hk_div_mod : (k / r) * r + k % r = k := by
    rw [mul_comm]; exact Nat.div_add_mod k r
  rcases lt_or_ge (b.1 + k % r) r with hlt | hge
  · let c₀ : Fin r := ⟨b.1 + k % r, hlt⟩
    have hbk : b.1 + k = (k / r) * r + c₀.1 := by dsimp [c₀]; omega
    rw [Finset.sum_eq_single c₀]
    · rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
        christoffelMatrix_pow_apply hr x (k % r) hk_rem.le b c₀]
      have heq1 : b.1 + k % r = c₀.1 := rfl
      rw [ite_eq_left_iff.mpr fun h ↦ (h heq1).elim, mul_one, ← Real.rpow_natCast x (k / r),
        ← Real.rpow_add hx, hbk, cyclicParamExt_mul_add hr γ (k / r) c₀]
    · intro c _ hc
      rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
        christoffelMatrix_pow_apply hr x (k % r) hk_rem.le b c]
      have hne1 : b.1 + k % r ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
      have hne2 : b.1 + k % r ≠ c.1 + r := by omega
      simp [hne1, hne2]
    · simp
  · have hsub_lt : b.1 + k % r - r < r := by omega
    let c₀ : Fin r := ⟨b.1 + k % r - r, hsub_lt⟩
    have hbk : b.1 + k = (k / r + 1) * r + c₀.1 := by
      dsimp [c₀]
      calc
        b.1 + k = (k / r) * r + (b.1 + k % r) := by omega
        _ = (k / r) * r + (r + (b.1 + k % r - r)) := by omega
        _ = (k / r + 1) * r + (b.1 + k % r - r) := by ring
    rw [Finset.sum_eq_single c₀]
    · rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
        christoffelMatrix_pow_apply hr x (k % r) hk_rem.le b c₀]
      have hne1 : b.1 + k % r ≠ c₀.1 := by dsimp [c₀]; omega
      have heq2 : b.1 + k % r = c₀.1 + r := by dsimp [c₀]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h heq2).elim, ← pow_succ,
        ← Real.rpow_natCast x (k / r + 1), ← Real.rpow_add hx, hbk,
        cyclicParamExt_mul_add hr γ (k / r + 1) c₀]
    · intro c _ hc
      rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
        christoffelMatrix_pow_apply hr x (k % r) hk_rem.le b c]
      have hne1 : b.1 + k % r ≠ c.1 := by have := c.2; omega
      have hne2 : b.1 + k % r ≠ c.1 + r := fun h ↦ hc (Fin.ext (by dsimp [c₀]; omega))
      simp [hne1, hne2]
    · simp

private lemma withDensity_finsetSum {ι : Type*} (ν : Measure ℝ) (s : Finset ι)
    (g : ι → ℝ → ℝ≥0∞) (hg : ∀ i ∈ s, Measurable (g i)) :
    (∑ i ∈ s, ν.withDensity (g i)) = ν.withDensity (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ← withDensity_add_left (hg a (Finset.mem_insert_self a s)) (fun x ↦ ∑ i ∈ s, g i x)]
    congr 1
    ext x
    simp only [Pi.add_apply, Finset.sum_insert has]

private lemma continuous_christoffelMatrix_pow {r : ℕ} (k : ℕ) (i j : Fin r) :
    Continuous (fun x : ℝ ↦ ((christoffelMatrix r x) ^ k) i j) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  have heq : (fun x : ℝ ↦ ((christoffelMatrix r x) ^ k) i j) =
      if i.1 + k % r = j.1 then fun x ↦ x ^ (k / r)
      else if i.1 + k % r = j.1 + r then fun x ↦ x ^ (k / r + 1) else fun _ ↦ 0 := by
    ext x
    rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
      christoffelMatrix_pow_apply hr x (k % r) (Nat.mod_lt k hr).le i j]
    split_ifs <;> simp [pow_succ]
  rw [heq]; split_ifs <;> first | exact continuous_pow _ | exact continuous_const

private lemma christoffelMatrix_pow_entry_nonneg {r : ℕ} (k : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (i j : Fin r) : 0 ≤ ((christoffelMatrix r x) ^ k) i j := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
    christoffelMatrix_pow_apply hr x (k % r) (Nat.mod_lt k hr).le i j]
  apply mul_nonneg (pow_nonneg hx _)
  split_ifs <;> linarith

namespace PineiroParams

/-- Extensionality for `PineiroParams`: two parameter tuples with equal `α` and `β` coincide. -/
theorem ext {p q : ℕ} {P₁ P₂ : PineiroParams p q} (hα : P₁.α = P₂.α) (hβ : P₁.β = P₂.β) :
    P₁ = P₂ := by
  rcases P₁ with ⟨α₁, β₁, _, _, _, _, _⟩
  rcases P₂ with ⟨α₂, β₂, _, _, _, _, _⟩
  dsimp only at hα hβ
  subst hα; subst hβ; rfl

/-- Left `k`-th affine cyclic Christoffel parameter shift `(α^{(k)}, β)` on `PineiroParams p q`. -/
def leftShift {p q : ℕ} (P : PineiroParams p q) (hp : 0 < p) (k : ℕ) : PineiroParams p q where
  α i := cyclicParamExt hp P.α (i.1 + k)
  β := P.β
  neg_one_lt_α i := by
    rw [cyclicParamExt_def]
    linarith [P.neg_one_lt_α ⟨(i.1 + k) % p, Nat.mod_lt _ hp⟩,
      Nat.cast_nonneg (α := ℝ) ((i.1 + k) / p)]
  neg_one_lt_β := P.neg_one_lt_β
  neg_one_lt_add i j := by
    rw [cyclicParamExt_def]
    linarith [P.neg_one_lt_add ⟨(i.1 + k) % p, Nat.mod_lt _ hp⟩ j,
      Nat.cast_nonneg (α := ℝ) ((i.1 + k) / p)]
  α_sub_not_int := cyclicParamExt_sub_not_int hp P.α_sub_not_int k
  β_sub_not_int := P.β_sub_not_int

/-- Right `k`-th affine cyclic Christoffel parameter shift `(α, β^{(k)})` on `PineiroParams p q`. -/
def rightShift {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (k : ℕ) : PineiroParams p q where
  α := P.α
  β j := cyclicParamExt hq P.β (j.1 + k)
  neg_one_lt_α := P.neg_one_lt_α
  neg_one_lt_β j := by
    rw [cyclicParamExt_def]
    linarith [P.neg_one_lt_β ⟨(j.1 + k) % q, Nat.mod_lt _ hq⟩,
      Nat.cast_nonneg (α := ℝ) ((j.1 + k) / q)]
  neg_one_lt_add i j := by
    rw [cyclicParamExt_def]
    linarith [P.neg_one_lt_add i ⟨(j.1 + k) % q, Nat.mod_lt _ hq⟩,
      Nat.cast_nonneg (α := ℝ) ((j.1 + k) / q)]
  α_sub_not_int := P.α_sub_not_int
  β_sub_not_int := cyclicParamExt_sub_not_int hq P.β_sub_not_int k

@[simp, grind =] theorem leftShift_α {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (k : ℕ) (i : Fin p) :
    (P.leftShift hp k).α i = cyclicParamExt hp P.α (i.1 + k) := by rfl

@[simp, grind =] theorem leftShift_β {p q : ℕ} (P : PineiroParams p q) (hp : 0 < p) (k : ℕ) :
    (P.leftShift hp k).β = P.β := by rfl

@[simp, grind =] theorem rightShift_α {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (k : ℕ) :
    (P.rightShift hq k).α = P.α := by rfl

@[simp, grind =] theorem rightShift_β {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (k : ℕ) (j : Fin q) :
    (P.rightShift hq k).β j = cyclicParamExt hq P.β (j.1 + k) := by rfl

/-- Compatibility `(P.leftShift hp k).α = (affineCyclicShift hp)^[k] P.α`. -/
theorem leftShift_α_eq_iterate {p q : ℕ} (P : PineiroParams p q) (hp : 0 < p) (k : ℕ) :
    (P.leftShift hp k).α = (affineCyclicShift hp)^[k] P.α :=
  funext fun i ↦ (affineCyclicShift_iterate_apply hp P.α k i).symm

/-- Compatibility `(P.rightShift hq k).β = (affineCyclicShift hq)^[k] P.β`. -/
theorem rightShift_β_eq_iterate {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (k : ℕ) :
    (P.rightShift hq k).β = (affineCyclicShift hq)^[k] P.β :=
  funext fun j ↦ (affineCyclicShift_iterate_apply hq P.β k j).symm

/-- Identity property `P.leftShift hp 0 = P`. -/
@[simp] theorem leftShift_zero {p q : ℕ} (P : PineiroParams p q) (hp : 0 < p) :
    P.leftShift hp 0 = P :=
  PineiroParams.ext (funext fun i ↦ by simp [cyclicParamExt_coe]) rfl

/-- Identity property `P.rightShift hq 0 = P`. -/
@[simp] theorem rightShift_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) :
    P.rightShift hq 0 = P :=
  PineiroParams.ext rfl (funext fun j ↦ by simp [cyclicParamExt_coe])

/-- Semigroup law `(P.leftShift hp k₁).leftShift hp k₂ = P.leftShift hp (k₁ + k₂)`. -/
theorem leftShift_add {p q : ℕ} (P : PineiroParams p q) (hp : 0 < p) (k₁ k₂ : ℕ) :
    (P.leftShift hp k₁).leftShift hp k₂ = P.leftShift hp (k₁ + k₂) := by
  refine PineiroParams.ext ?_ rfl
  rw [leftShift_α_eq_iterate, leftShift_α_eq_iterate, leftShift_α_eq_iterate,
    ← Function.iterate_add_apply, Nat.add_comm]

/-- Semigroup law `(P.rightShift hq k₁).rightShift hq k₂ = P.rightShift hq (k₁ + k₂)`. -/
theorem rightShift_add {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (k₁ k₂ : ℕ) :
    (P.rightShift hq k₁).rightShift hq k₂ = P.rightShift hq (k₁ + k₂) := by
  refine PineiroParams.ext rfl ?_
  rw [rightShift_β_eq_iterate, rightShift_β_eq_iterate, rightShift_β_eq_iterate,
    ← Function.iterate_add_apply, Nat.add_comm]

/-- Single-step Christoffel matrix action `u(x) (𝔛_{[p]}(x))ᵀ = u_{α^{(1)}}(x)` for `x > 0`. -/
theorem vecMul_weightSystem_u_christoffelMatrix_transpose {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    Matrix.vecMul (fun i ↦ P.weightSystem.u i x) (christoffelMatrix p x)ᵀ =
      fun i ↦ (P.leftShift hp 1).weightSystem.u i x := by
  ext i
  simpa [Matrix.vecMul, dotProduct, Matrix.transpose_apply, weightSystem_u] using
    rpow_mul_christoffelMatrix_pow_sum hp P.α 1 i hx

/-- Single-step Christoffel matrix action `𝔛_{[q]}(x) v(x) = v_{β^{(1)}}(x)` for `x > 0`. -/
theorem mulVec_christoffelMatrix_weightSystem_v {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    Matrix.mulVec (christoffelMatrix q x) (fun j ↦ P.weightSystem.v j x) =
      fun j ↦ (P.rightShift hq 1).weightSystem.v j x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, weightSystem_v, rightShift_β]
  simpa [mul_comm] using rpow_mul_christoffelMatrix_pow_sum hq P.β 1 j hx

/-- Iterated `k`-step Christoffel matrix action `u(x) ((𝔛_{[p]}(x))^k)ᵀ = u_{α^{(k)}}(x)` on
`(0, 1)` (and all `x > 0`). -/
theorem vecMul_weightSystem_u_christoffelMatrix_pow_transpose {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Matrix.vecMul (fun i ↦ P.weightSystem.u i x) ((christoffelMatrix p x) ^ k)ᵀ =
      fun i ↦ (P.leftShift hp k).weightSystem.u i x := by
  ext i
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, weightSystem_u, leftShift_α]
  exact rpow_mul_christoffelMatrix_pow_sum hp P.α k i hx

/-- Iterated `k`-step Christoffel matrix action `(𝔛_{[q]}(x))^k v(x) = v_{β^{(k)}}(x)` on
`(0, 1)` (and all `x > 0`). -/
theorem mulVec_christoffelMatrix_pow_weightSystem_v {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Matrix.mulVec ((christoffelMatrix q x) ^ k) (fun j ↦ P.weightSystem.v j x) =
      fun j ↦ (P.rightShift hq k).weightSystem.v j x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, weightSystem_v, rightShift_β]
  simpa [mul_comm] using rpow_mul_christoffelMatrix_pow_sum hq P.β k j hx

private lemma integrableOn_pow_pineiroMeasureMatrix {p q : ℕ} (P : PineiroParams p q)
    (a : Fin q) (b : Fin p) (r : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ r) (Set.Icc 0 1) (P.weightSystem.measureMatrix a b) := by
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P.weightSystem.v a x * P.weightSystem.u b x)
  have hρ_meas : AEMeasurable ρ (volume.restrict (Set.Icc 0 1)) :=
    ((P.weightSystem.aemeasurable_v a).mul (P.weightSystem.aemeasurable_u b)).ennreal_ofReal
  have hρ_top : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc 0 1)), ρ x < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ r * (P.weightSystem.v a x * P.weightSystem.u b x))
      (Set.Icc 0 1) volume :=
    (P.weightSystem.integrableOn_pow_mul_weights r b a).congr_fun_ae (ae_of_all _ fun _ ↦ by ring)
  rw [RankOneWeightSystem.measureMatrix_apply, weightSystem_Δ, weightSystem_w, IntegrableOn,
    restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_self, integrable_withDensity_iff_integrable_smul₀' hρ_meas hρ_top]
  refine hpow.congr_fun_ae ?_
  filter_upwards [P.weightSystem.u_nonneg_ae b, P.weightSystem.v_nonneg_ae a] with x hu hv
  change x ^ r * (P.weightSystem.v a x * P.weightSystem.u b x) =
    (ENNReal.ofReal (P.weightSystem.v a x * P.weightSystem.u b x)).toReal • x ^ r
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hv hu), mul_comm]

/-- Every Piñeiro entry measure `P.weightSystem.measureMatrix a b` is a finite Borel measure on
`ℝ`. -/
instance instIsFiniteMeasurePineiroMeasureMatrix {p q : ℕ} (P : PineiroParams p q)
    (a : Fin q) (b : Fin p) : IsFiniteMeasure (P.weightSystem.measureMatrix a b) := by
  rw [RankOneWeightSystem.measureMatrix_apply, weightSystem_Δ, weightSystem_w]
  exact isFiniteMeasure_withDensity_ofReal
    (P.weightSystem.integrableOn_pow_mul_weights 0 b a |>.congr_fun_ae (ae_of_all _ fun x ↦ by
      simp [pow_zero, mul_comm])).hasFiniteIntegral

private lemma vectorMeasure_finsetSum_apply {ι : Type*} (t : Finset ι)
    (σ : ι → SignedMeasure ℝ) (s : Set ℝ) :
    (∑ c ∈ t, σ c) s = ∑ c ∈ t, σ c s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert c t hc ih => rw [Finset.sum_insert hc, IsAddApply.add_apply, ih, Finset.sum_insert hc]

private lemma setIntegral_pineiroMeasureMatrix_eq {p q : ℕ} (P : PineiroParams p q)
    (a : Fin q) (b : Fin p) {f : ℝ → ℝ}
    (_hf : IntegrableOn (fun x ↦ f x * (P.weightSystem.v a x * P.weightSystem.u b x))
      (Set.Icc 0 1) volume) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, f x ∂((P.weightSystem.measureMatrix a b).restrict (Set.Icc 0 1))) =
      ∫ x in s, f x * (P.weightSystem.v a x * P.weightSystem.u b x)
        ∂(volume.restrict (Set.Icc 0 1)) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P.weightSystem.v a x * P.weightSystem.u b x)
  have hρ_meas : Measurable ρ :=
    ((measurable_id.pow_const (P.β a)).mul (measurable_id.pow_const (P.α b))).ennreal_ofReal
  have hρ_top : ∀ᵐ x ∂(ν.restrict s), ρ x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [RankOneWeightSystem.measureMatrix_apply, weightSystem_Δ, weightSystem_w,
    restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_self, restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_top]
  have hae : ∀ᵐ x ∂(ν.restrict s), 0 ≤ P.weightSystem.v a x * P.weightSystem.u b x :=
    ae_restrict_of_ae <| by
      filter_upwards [P.weightSystem.u_nonneg_ae b, P.weightSystem.v_nonneg_ae a] with x hu hv
      exact mul_nonneg hv hu
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hnn
  change (ρ x).toReal * f x = f x * (P.weightSystem.v a x * P.weightSystem.u b x)
  rw [ENNReal.toReal_ofReal hnn, mul_comm]

private lemma integrableOn_christoffel_pineiro {p q : ℕ} (P : PineiroParams p q)
    (a : Fin q) (b : Fin p) {r : ℕ} (s k : ℕ) (u c : Fin r) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * ((christoffelMatrix r x) ^ k) u c) (Set.Icc 0 1)
      (P.weightSystem.measureMatrix a b) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 u
  have heq : (fun x : ℝ ↦ x ^ s * ((christoffelMatrix r x) ^ k) u c) =
      if u.1 + k % r = c.1 then fun x ↦ x ^ (s + k / r)
      else if u.1 + k % r = c.1 + r then fun x ↦ x ^ (s + (k / r + 1)) else fun _ ↦ 0 := by
    ext x
    rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
      christoffelMatrix_pow_apply hr x (k % r) (le_of_lt (Nat.mod_lt k hr)) u c]
    split_ifs
    · simp [pow_add]
    · dsimp only; rw [pow_add, pow_succ]
    · simp
  rw [heq]; split_ifs <;>
    first | exact P.integrableOn_pow_pineiroMeasureMatrix a b _ | exact integrableOn_zero

/-- Exact `SignedMeasure ℝ` matrix identity `(dμ_{α, β})_L^{(k)} = dμ_{α^{(k)}, β}` on `[0, 1]`. -/
theorem leftChristoffelSignedMeasure_eq_leftShift_toSignedMeasure {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (k : ℕ) :
    leftChristoffelSignedMeasure (Set.Icc 0 1) (fun a b ↦ P.weightSystem.measureMatrix a b) k =
      fun a b ↦ ((P.leftShift hp k).weightSystem.measureMatrix a b).toSignedMeasure := by
  ext a b s hs
  rw [leftChristoffelSignedMeasure_apply, vectorMeasure_finsetSum_apply,
    Measure.toSignedMeasure_apply_measurable hs]
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hterm : ∀ c : Fin p,
      (((P.weightSystem.measureMatrix a c).restrict (Set.Icc 0 1)).withDensityᵥ
          (fun x ↦ ((christoffelMatrix p x) ^ k) b c)) s =
        ∫ x in s, ((christoffelMatrix p x) ^ k) b c * (P.weightSystem.v a x * P.weightSystem.u c x)
          ∂ν := fun c ↦ by
    have hint : Integrable (fun x : ℝ ↦ ((christoffelMatrix p x) ^ k) b c)
        ((P.weightSystem.measureMatrix a c).restrict (Set.Icc 0 1)) := by
      simpa only [pow_zero, one_mul] using
        (P.integrableOn_christoffel_pineiro a c 0 k b c).integrable
    have hvol : IntegrableOn (fun x : ℝ ↦ ((christoffelMatrix p x) ^ k) b c *
        (P.weightSystem.v a x * P.weightSystem.u c x)) (Set.Icc 0 1) volume := by
      have heq : (fun x : ℝ ↦ ((christoffelMatrix p x) ^ k) b c *
            (P.weightSystem.v a x * P.weightSystem.u c x)) =
          if b.1 + k % p = c.1 then
            fun x ↦ x ^ (k / p) * P.weightSystem.u c x * P.weightSystem.v a x
          else if b.1 + k % p = c.1 + p then
            fun x ↦ x ^ (k / p + 1) * P.weightSystem.u c x * P.weightSystem.v a x
          else fun _ ↦ 0 := by
        ext x
        rw [christoffelMatrix_pow_eq_smul_mod hp x k, Matrix.smul_apply, smul_eq_mul,
          christoffelMatrix_pow_apply hp x (k % p) (le_of_lt (Nat.mod_lt k hp)) b c]
        split_ifs <;> ring
      rw [heq]; split_ifs <;>
        first | exact P.weightSystem.integrableOn_pow_mul_weights _ c a | exact integrableOn_zero
    rw [withDensityᵥ_apply hint hs, P.setIntegral_pineiroMeasureMatrix_eq a c hvol hs]
  simp_rw [hterm]
  have hint_c : ∀ c : Fin p,
      IntegrableOn (fun x : ℝ ↦ ((christoffelMatrix p x) ^ k) b c *
        (P.weightSystem.v a x * P.weightSystem.u c x)) s ν := fun c ↦ by
    have heq : (fun x : ℝ ↦ ((christoffelMatrix p x) ^ k) b c *
          (P.weightSystem.v a x * P.weightSystem.u c x)) =
        if b.1 + k % p = c.1 then fun x ↦ x ^ (k / p) * P.weightSystem.u c x * P.weightSystem.v a x
        else if b.1 + k % p = c.1 + p then
          fun x ↦ x ^ (k / p + 1) * P.weightSystem.u c x * P.weightSystem.v a x
        else fun _ ↦ 0 := by
      ext x
      rw [christoffelMatrix_pow_eq_smul_mod hp x k, Matrix.smul_apply, smul_eq_mul,
        christoffelMatrix_pow_apply hp x (k % p) (le_of_lt (Nat.mod_lt k hp)) b c]
      split_ifs <;> ring
    rw [heq]; split_ifs <;> first
      | exact (P.weightSystem.integrableOn_pow_mul_weights _ c a).integrable.integrableOn
      | exact integrableOn_zero
  rw [← integral_finsetSum Finset.univ fun c _ ↦ hint_c c]
  have hrhs : ((P.leftShift hp k).weightSystem.measureMatrix a b).real s =
      ∫ x in s, (P.leftShift hp k).weightSystem.v a x * (P.leftShift hp k).weightSystem.u b x
        ∂ν := by
    have h1 := (P.leftShift hp k).setIntegral_pineiroMeasureMatrix_eq a b
      (f := fun _ ↦ 1) (by
        simpa [one_mul, mul_comm] using
          (P.leftShift hp k).weightSystem.integrableOn_pow_mul_weights 0 b a) hs
    have hrest : ((P.leftShift hp k).weightSystem.measureMatrix a b).restrict (Set.Icc 0 1) =
        (P.leftShift hp k).weightSystem.measureMatrix a b := by
      rw [RankOneWeightSystem.measureMatrix_apply, weightSystem_Δ, weightSystem_w,
        restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_self]
    rw [hrest, setIntegral_const, smul_eq_mul, mul_one] at h1
    simpa [one_mul] using h1
  rw [hrhs]
  have hae : ∀ᵐ x ∂(ν.restrict s), x ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_of_ae <| by
      change ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1
      rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  simp only [weightSystem_v, weightSystem_u, leftShift_β, leftShift_α]
  calc
    ∑ c : Fin p, ((christoffelMatrix p x) ^ k) b c * (x ^ P.β a * x ^ P.α c)
      = x ^ P.β a * ∑ c : Fin p, x ^ P.α c * ((christoffelMatrix p x) ^ k) b c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = x ^ P.β a * x ^ cyclicParamExt hp P.α (b.1 + k) := by
        rw [rpow_mul_christoffelMatrix_pow_sum hp P.α k b hx.1]

/-- Exact `SignedMeasure ℝ` matrix identity `(dμ_{α, β})_R^{(k)} = dμ_{α, β^{(k)}}` on `[0, 1]`. -/
theorem rightChristoffelSignedMeasure_eq_rightShift_toSignedMeasure {p q : ℕ}
    (P : PineiroParams p q) (hq : 0 < q) (k : ℕ) :
    rightChristoffelSignedMeasure (Set.Icc 0 1) (fun a b ↦ P.weightSystem.measureMatrix a b) k =
      fun a b ↦ ((P.rightShift hq k).weightSystem.measureMatrix a b).toSignedMeasure := by
  ext a b s hs
  rw [rightChristoffelSignedMeasure_apply, vectorMeasure_finsetSum_apply,
    Measure.toSignedMeasure_apply_measurable hs]
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hterm : ∀ c : Fin q,
      (((P.weightSystem.measureMatrix c b).restrict (Set.Icc 0 1)).withDensityᵥ
          (fun x ↦ ((christoffelMatrix q x) ^ k) a c)) s =
        ∫ x in s, ((christoffelMatrix q x) ^ k) a c * (P.weightSystem.v c x * P.weightSystem.u b x)
          ∂ν := fun c ↦ by
    have hint : Integrable (fun x : ℝ ↦ ((christoffelMatrix q x) ^ k) a c)
        ((P.weightSystem.measureMatrix c b).restrict (Set.Icc 0 1)) := by
      simpa only [pow_zero, one_mul] using
        (P.integrableOn_christoffel_pineiro c b 0 k a c).integrable
    have hvol : IntegrableOn (fun x : ℝ ↦ ((christoffelMatrix q x) ^ k) a c *
        (P.weightSystem.v c x * P.weightSystem.u b x)) (Set.Icc 0 1) volume := by
      have heq : (fun x : ℝ ↦ ((christoffelMatrix q x) ^ k) a c *
            (P.weightSystem.v c x * P.weightSystem.u b x)) =
          if a.1 + k % q = c.1 then
            fun x ↦ x ^ (k / q) * P.weightSystem.u b x * P.weightSystem.v c x
          else if a.1 + k % q = c.1 + q then
            fun x ↦ x ^ (k / q + 1) * P.weightSystem.u b x * P.weightSystem.v c x
          else fun _ ↦ 0 := by
        ext x
        rw [christoffelMatrix_pow_eq_smul_mod hq x k, Matrix.smul_apply, smul_eq_mul,
          christoffelMatrix_pow_apply hq x (k % q) (le_of_lt (Nat.mod_lt k hq)) a c]
        split_ifs <;> ring
      rw [heq]; split_ifs <;>
        first | exact P.weightSystem.integrableOn_pow_mul_weights _ b c | exact integrableOn_zero
    rw [withDensityᵥ_apply hint hs, P.setIntegral_pineiroMeasureMatrix_eq c b hvol hs]
  simp_rw [hterm]
  have hint_c : ∀ c : Fin q,
      IntegrableOn (fun x : ℝ ↦ ((christoffelMatrix q x) ^ k) a c *
        (P.weightSystem.v c x * P.weightSystem.u b x)) s ν := fun c ↦ by
    have heq : (fun x : ℝ ↦ ((christoffelMatrix q x) ^ k) a c *
          (P.weightSystem.v c x * P.weightSystem.u b x)) =
        if a.1 + k % q = c.1 then fun x ↦ x ^ (k / q) * P.weightSystem.u b x * P.weightSystem.v c x
        else if a.1 + k % q = c.1 + q then
          fun x ↦ x ^ (k / q + 1) * P.weightSystem.u b x * P.weightSystem.v c x
        else fun _ ↦ 0 := by
      ext x
      rw [christoffelMatrix_pow_eq_smul_mod hq x k, Matrix.smul_apply, smul_eq_mul,
        christoffelMatrix_pow_apply hq x (k % q) (le_of_lt (Nat.mod_lt k hq)) a c]
      split_ifs <;> ring
    rw [heq]; split_ifs <;> first
      | exact (P.weightSystem.integrableOn_pow_mul_weights _ b c).integrable.integrableOn
      | exact integrableOn_zero
  rw [← integral_finsetSum Finset.univ fun c _ ↦ hint_c c]
  have hrhs : ((P.rightShift hq k).weightSystem.measureMatrix a b).real s =
      ∫ x in s, (P.rightShift hq k).weightSystem.v a x * (P.rightShift hq k).weightSystem.u b x
        ∂ν := by
    have h1 := (P.rightShift hq k).setIntegral_pineiroMeasureMatrix_eq a b
      (f := fun _ ↦ 1) (by
        simpa [one_mul, mul_comm] using
          (P.rightShift hq k).weightSystem.integrableOn_pow_mul_weights 0 b a) hs
    have hrest : ((P.rightShift hq k).weightSystem.measureMatrix a b).restrict (Set.Icc 0 1) =
        (P.rightShift hq k).weightSystem.measureMatrix a b := by
      rw [RankOneWeightSystem.measureMatrix_apply, weightSystem_Δ, weightSystem_w,
        restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_self]
    rw [hrest, setIntegral_const, smul_eq_mul, mul_one] at h1
    simpa [one_mul] using h1
  rw [hrhs]
  have hae : ∀ᵐ x ∂(ν.restrict s), x ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_of_ae <| by
      change ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1
      rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  simp only [weightSystem_v, weightSystem_u, rightShift_β, rightShift_α]
  calc
    ∑ c : Fin q, ((christoffelMatrix q x) ^ k) a c * (x ^ P.β c * x ^ P.α b)
      = (∑ c : Fin q, x ^ P.β c * ((christoffelMatrix q x) ^ k) a c) * x ^ P.α b := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = x ^ cyclicParamExt hq P.β (a.1 + k) * x ^ P.α b := by
        rw [rpow_mul_christoffelMatrix_pow_sum hq P.β k a hx.1]

/-- Left Christoffel moment-matrix identity `𝓜_L^{(k)}(α, β) = 𝓜(α^{(k)}, β)` on `[0, 1]`. -/
theorem leftChristoffelMomentMatrix_eq_leftShift_momentMatrix {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    leftChristoffelMomentMatrix hq hp (Set.Icc 0 1) (fun a b ↦ P.weightSystem.measureMatrix a b) k =
      momentMatrix (Set.Icc 0 1)
        (fun a b ↦ (P.leftShift hp k).weightSystem.measureMatrix a b) hq hp := by
  ext i j
  rw [← signedMomentMatrix_leftChristoffelSignedMeasure hq hp measurableSet_Icc
      (fun a b ↦ P.weightSystem.measureMatrix a b) P.integrableOn_pow_pineiroMeasureMatrix k,
    P.leftChristoffelSignedMeasure_eq_leftShift_toSignedMeasure hp k,
    signedMomentMatrix_apply, momentMatrix_apply]
  change ∫ᵛ x, x ^ (i / q + j / p) ∂[ContinuousLinearMap.mul ℝ ℝ;
      (((P.leftShift hp k).weightSystem.measureMatrix
        ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩).toSignedMeasure).restrict
        (Set.Icc 0 1)] = _
  rw [VectorMeasure.restrict_toSignedMeasure measurableSet_Icc,
    VectorMeasure.integral_mul_toSignedMeasure]

/-- Right Christoffel moment-matrix identity `𝓜_R^{(k)}(α, β) = 𝓜(α, β^{(k)})` on `[0, 1]`. -/
theorem rightChristoffelMomentMatrix_eq_rightShift_momentMatrix {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    rightChristoffelMomentMatrix hq hp (Set.Icc 0 1)
        (fun a b ↦ P.weightSystem.measureMatrix a b) k =
      momentMatrix (Set.Icc 0 1)
        (fun a b ↦ (P.rightShift hq k).weightSystem.measureMatrix a b) hq hp := by
  ext i j
  rw [← signedMomentMatrix_rightChristoffelSignedMeasure hq hp measurableSet_Icc
      (fun a b ↦ P.weightSystem.measureMatrix a b) P.integrableOn_pow_pineiroMeasureMatrix k,
    P.rightChristoffelSignedMeasure_eq_rightShift_toSignedMeasure hq k,
    signedMomentMatrix_apply, momentMatrix_apply]
  change ∫ᵛ x, x ^ (i / q + j / p) ∂[ContinuousLinearMap.mul ℝ ℝ;
      (((P.rightShift hq k).weightSystem.measureMatrix
        ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩).toSignedMeasure).restrict
        (Set.Icc 0 1)] = _
  rw [VectorMeasure.restrict_toSignedMeasure measurableSet_Icc,
    VectorMeasure.integral_mul_toSignedMeasure]

/-- Explicit `${}_{p+q}F_{p+q-1}$` hypergeometric formula for the left-shifted step-line Type-I
component `((P.leftShift hp k).stepTypeIPoly hq n i).eval x` in terms of `cyclicParamExt hp P.α`.
-/
theorem eval_leftShift_stepTypeIPoly_eq_generalized {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) (x : ℝ) :
    ((P.leftShift hp k).stepTypeIPoly hq n i).eval x =
      ((∏ j : Fin p,
          (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
            (cyclicParamExt hp P.α (j.1 + k) + P.β ⟨n % q, Nat.mod_lt n hq⟩ +
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + 1)) /
        (∏ j : Fin q,
          (ascPochhammer ℝ (stepLineVec q n j)).eval
            (P.β j - P.β ⟨n % q, Nat.mod_lt n hq⟩ -
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ)))) *
        (((∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (cyclicParamExt hp P.α (i.1 + k) + P.β j + 1)) /
          (((stepLineVec p (n + 1) i - 1).factorial : ℝ) *
            ∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                (cyclicParamExt hp P.α (j.1 + k) - cyclicParamExt hp P.α (i.1 + k)))) *
          Hypergeometric.generalized
            ((P.leftShift hp k).typeIUpperParams (stepLineVec p (n + 1)) (stepLineVec q n) i)
            ((P.leftShift hp k).typeILowerParams i) x) := by
  rw [(P.leftShift hp k).eval_stepTypeIPoly_eq_generalized hq n hi x, stepTypeINormConst_def]
  simp only [leftShift_α, leftShift_β]

/-- Vanishing `(P.leftShift hp k).stepTypeIPoly hq n i = 0` when `stepLineVec p (n + 1) i = 0`. -/
theorem leftShift_stepTypeIPoly_eq_zero {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) {i : Fin p} (hi : stepLineVec p (n + 1) i = 0) :
    (P.leftShift hp k).stepTypeIPoly hq n i = 0 :=
  (P.leftShift hp k).stepTypeIPoly_eq_zero_of_stepLineVec_eq_zero hq n hi

/-- Explicit leading coefficient of `(P.leftShift hp k).stepTypeIPoly hq n i` in terms of
`cyclicParamExt hp P.α` whenever `0 < stepLineVec p (n + 1) i`. -/
theorem leadingCoeff_leftShift_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) :
    ((P.leftShift hp k).stepTypeIPoly hq n i).leadingCoeff =
      ((∏ j : Fin p,
          (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
            (cyclicParamExt hp P.α (j.1 + k) + P.β ⟨n % q, Nat.mod_lt n hq⟩ +
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + 1)) /
        (∏ j : Fin q,
          (ascPochhammer ℝ (stepLineVec q n j)).eval
            (P.β j - P.β ⟨n % q, Nat.mod_lt n hq⟩ -
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ)))) *
        ((-1 : ℝ) ^ (stepLineVec p (n + 1) i - 1) *
          (∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (cyclicParamExt hp P.α (i.1 + k) + (stepLineVec p (n + 1) i : ℝ) + P.β j)) /
          ((∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                (cyclicParamExt hp P.α (j.1 + k) - cyclicParamExt hp P.α (i.1 + k) -
                  (stepLineVec p (n + 1) i : ℝ) + 1)) *
            ((stepLineVec p (n + 1) i - 1).factorial : ℝ))) := by
  rw [(P.leftShift hp k).leadingCoeff_stepTypeIPoly hq n hi, stepTypeINormConst_def]
  simp only [leftShift_α, leftShift_β]
  ring

/-- Right-transformed pivot moment normalization
`∫_0^1 x^{m_{ρ, n}} x^{β_{ρ + k}} (A_{α, β^{(k)}})_n(x) dx = 1` (`ρ = n mod q`, `0 < p`). -/
theorem integral_normalization_rightShift_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) :
    (∫ x in Set.Icc 0 1,
        x ^ (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩) *
          x ^ (cyclicParamExt hq P.β (n % q + k)) *
          typeILinearForm P.weightSystem.u ((P.rightShift hq k).stepTypeIPoly hq n) x) = 1 :=
  (P.rightShift hq k).integral_normalization_stepTypeIPoly hp hq n

/-- Explicit `${}_{p+q}F_{p+q-1}$` hypergeometric formula for the right-shifted step-line Type-I
component `((P.rightShift hq k).stepTypeIPoly hq n i).eval x` in terms of `cyclicParamExt hq P.β`.
-/
theorem eval_rightShift_stepTypeIPoly_eq_generalized {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (k n : ℕ) {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) (x : ℝ) :
    ((P.rightShift hq k).stepTypeIPoly hq n i).eval x =
      ((∏ j : Fin p,
          (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
            (P.α j + cyclicParamExt hq P.β (n % q + k) +
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + 1)) /
        (∏ j : Fin q,
          (ascPochhammer ℝ (stepLineVec q n j)).eval
            (cyclicParamExt hq P.β (j.1 + k) - cyclicParamExt hq P.β (n % q + k) -
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ)))) *
        (((∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (P.α i + cyclicParamExt hq P.β (j.1 + k) + 1)) /
          (((stepLineVec p (n + 1) i - 1).factorial : ℝ) *
            ∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval (P.α j - P.α i))) *
          Hypergeometric.generalized
            ((P.rightShift hq k).typeIUpperParams (stepLineVec p (n + 1)) (stepLineVec q n) i)
            ((P.rightShift hq k).typeILowerParams i) x) := by
  rw [(P.rightShift hq k).eval_stepTypeIPoly_eq_generalized hq n hi x, stepTypeINormConst_def]
  simp only [rightShift_α, rightShift_β]

/-- Vanishing `(P.rightShift hq k).stepTypeIPoly hq n i = 0` when `stepLineVec p (n + 1) i = 0`. -/
theorem rightShift_stepTypeIPoly_eq_zero {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (k n : ℕ) {i : Fin p} (hi : stepLineVec p (n + 1) i = 0) :
    (P.rightShift hq k).stepTypeIPoly hq n i = 0 :=
  (P.rightShift hq k).stepTypeIPoly_eq_zero_of_stepLineVec_eq_zero hq n hi

/-- Explicit leading coefficient of `(P.rightShift hq k).stepTypeIPoly hq n i` in terms of
`cyclicParamExt hq P.β` whenever `0 < stepLineVec p (n + 1) i`. -/
theorem leadingCoeff_rightShift_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (k n : ℕ) {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) :
    ((P.rightShift hq k).stepTypeIPoly hq n i).leadingCoeff =
      ((∏ j : Fin p,
          (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
            (P.α j + cyclicParamExt hq P.β (n % q + k) +
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + 1)) /
        (∏ j : Fin q,
          (ascPochhammer ℝ (stepLineVec q n j)).eval
            (cyclicParamExt hq P.β (j.1 + k) - cyclicParamExt hq P.β (n % q + k) -
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ)))) *
        ((-1 : ℝ) ^ (stepLineVec p (n + 1) i - 1) *
          (∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (P.α i + (stepLineVec p (n + 1) i : ℝ) + cyclicParamExt hq P.β (j.1 + k))) /
          ((∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                (P.α j - P.α i - (stepLineVec p (n + 1) i : ℝ) + 1)) *
            ((stepLineVec p (n + 1) i - 1).factorial : ℝ))) := by
  rw [(P.rightShift hq k).leadingCoeff_stepTypeIPoly hq n hi, stepTypeINormConst_def]
  simp only [rightShift_α, rightShift_β]
  ring

end PineiroParams

end ChristoffelShifts

/-! ### 2. Unconditional Mixed Piñeiro Gauss–Borel, Bidiagonal, and Darboux Factorizations -/

section PineiroBidiagonalAndDarboux

namespace PineiroParams

private theorem existsUnique_gaussBorel {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ L U : Matrix ℕ ℕ ℝ,
      IsSemiLowerUnitriangular L ∧ IsSemiNonsingUpper U ∧
        momentMatrix (Set.Icc 0 1) (fun j i ↦ P.weightSystem.measureMatrix j i) hq hp =
          semiMul (semiLowerInv L) (semiUpperInv U) ∧
        ∀ L' U' : Matrix ℕ ℕ ℝ,
          IsSemiLowerUnitriangular L' → IsSemiNonsingUpper U' →
          momentMatrix (Set.Icc 0 1) (fun j i ↦ P.weightSystem.measureMatrix j i) hq hp =
            semiMul (semiLowerInv L') (semiUpperInv U') → L' = L ∧ U' = U :=
  (gaussBorel_exists_unique_iff_leadingSubmatrix_isUnit_det
    (momentMatrix (Set.Icc 0 1) (fun j i ↦ P.weightSystem.measureMatrix j i) hq hp)).mp
    (admissibleATMeasure_leadingSubmatrix_momentMatrix_isUnit_det P.admissibleATMeasure hp hq)

private noncomputable def gbLower {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) : Matrix ℕ ℕ ℝ :=
  Classical.choose (P.existsUnique_gaussBorel hp hq)

private noncomputable def gbUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) : Matrix ℕ ℕ ℝ :=
  Classical.choose (Classical.choose_spec (P.existsUnique_gaussBorel hp hq))

private theorem gbLower_isSemiLowerUnitriangular {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) : IsSemiLowerUnitriangular (P.gbLower hp hq) :=
  (Classical.choose_spec (Classical.choose_spec (P.existsUnique_gaussBorel hp hq))).1

private theorem gbUpper_isSemiNonsingUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) : IsSemiNonsingUpper (P.gbUpper hp hq) :=
  (Classical.choose_spec (Classical.choose_spec (P.existsUnique_gaussBorel hp hq))).2.1

private theorem momentMatrix_eq_gb {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    momentMatrix (Set.Icc 0 1) (fun j i ↦ P.weightSystem.measureMatrix j i) hq hp =
      semiMul (semiLowerInv (P.gbLower hp hq)) (semiUpperInv (P.gbUpper hp hq)) :=
  (Classical.choose_spec (Classical.choose_spec (P.existsUnique_gaussBorel hp hq))).2.2.1

private theorem stepPolyA_gbUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (a : Fin p) (n : ℕ) :
    stepPolyA (P.gbUpper hp hq) p a.1 n = P.stepTypeIPoly hq n a := by
  have h1 := congrFun (stepPolyA_eq_stepLineTypeIPoly P.admissibleATMeasure hp hq
    (P.gbLower_isSemiLowerUnitriangular hp hq) (P.gbUpper_isSemiNonsingUpper hp hq)
    (P.momentMatrix_eq_gb hp hq) n) a
  exact h1.trans (congrFun (P.stepTypeIPoly_eq_stepLineTypeIPoly hp hq n).symm a)

private theorem stepPolyB_gbLower {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (b : Fin q) :
    stepPolyB (P.gbLower hp hq) q n b.1 = P.stepTypeIIPoly hq n b := by
  have h1 := congrFun (stepPolyB_eq_stepLineTypeIIPoly P.admissibleATMeasure hp hq
    (P.gbLower_isSemiLowerUnitriangular hp hq) (P.momentMatrix_eq_gb hp hq) n) b
  exact h1.trans (congrFun (P.stepTypeIIPoly_eq_stepLineTypeIIPoly hp hq n).symm b)

private theorem recurrenceMatrix_gbLower {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    recurrenceMatrix (P.gbLower hp hq) q = stepLineRecurrenceMatrix P.admissibleATMeasure hp hq :=
  recurrenceMatrix_eq_stepLineRecurrenceMatrix P.admissibleATMeasure hp hq
    (P.gbLower_isSemiLowerUnitriangular hp hq) (P.gbUpper_isSemiNonsingUpper hp hq)
    (P.momentMatrix_eq_gb hp hq)

/-- Canonical lower-unitriangular Gauss–Borel factor `mathscrL_L^{(k)}` of the `k`-th left
Christoffel-shifted Piñeiro moment matrix. -/
noncomputable def leftGBLower {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  (P.leftShift hp k).gbLower hp hq

/-- Canonical nonsingular upper-triangular Gauss–Borel factor `mathscrU_L^{(k)}` of the `k`-th left
Christoffel-shifted Piñeiro moment matrix. -/
noncomputable def leftGBUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  (P.leftShift hp k).gbUpper hp hq

/-- Canonical lower-unitriangular Gauss–Borel factor `mathscrL_R^{(k)}` of the `k`-th right
Christoffel-shifted Piñeiro moment matrix. -/
noncomputable def rightGBLower {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  (P.rightShift hq k).gbLower hp hq

/-- Canonical nonsingular upper-triangular Gauss–Borel factor `mathscrU_R^{(k)}` of the `k`-th
right Christoffel-shifted Piñeiro moment matrix. -/
noncomputable def rightGBUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  (P.rightShift hq k).gbUpper hp hq

private theorem leftGBLower_def' {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    P.leftGBLower hp hq k = (P.leftShift hp k).gbLower hp hq := rfl

private theorem leftGBUpper_def' {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    P.leftGBUpper hp hq k = (P.leftShift hp k).gbUpper hp hq := rfl

private theorem rightGBLower_def' {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    P.rightGBLower hp hq k = (P.rightShift hq k).gbLower hp hq := rfl

private theorem rightGBUpper_def' {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    P.rightGBUpper hp hq k = (P.rightShift hq k).gbUpper hp hq := rfl

/-- `P.leftGBLower hp hq k` is semi-infinite lower unitriangular for every `k : ℕ`. -/
theorem leftGBLower_isSemiLowerUnitriangular {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : IsSemiLowerUnitriangular (P.leftGBLower hp hq k) :=
  (P.leftShift hp k).gbLower_isSemiLowerUnitriangular hp hq

/-- `P.leftGBUpper hp hq k` is semi-infinite nonsingular upper triangular for every `k : ℕ`. -/
theorem leftGBUpper_isSemiNonsingUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : IsSemiNonsingUpper (P.leftGBUpper hp hq k) :=
  (P.leftShift hp k).gbUpper_isSemiNonsingUpper hp hq

/-- `P.rightGBLower hp hq k` is semi-infinite lower unitriangular for every `k : ℕ`. -/
theorem rightGBLower_isSemiLowerUnitriangular {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : IsSemiLowerUnitriangular (P.rightGBLower hp hq k) :=
  (P.rightShift hq k).gbLower_isSemiLowerUnitriangular hp hq

/-- `P.rightGBUpper hp hq k` is semi-infinite nonsingular upper triangular for every `k : ℕ`. -/
theorem rightGBUpper_isSemiNonsingUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : IsSemiNonsingUpper (P.rightGBUpper hp hq k) :=
  (P.rightShift hq k).gbUpper_isSemiNonsingUpper hp hq

/-- Unconditional Gauss–Borel factorization of `leftChristoffelMomentMatrix` for mixed Piñeiro
measures at every shift order `k : ℕ`. -/
theorem leftChristoffelMomentMatrix_gaussBorel {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    leftChristoffelMomentMatrix hq hp (Set.Icc 0 1) (fun j i ↦ P.weightSystem.measureMatrix j i) k =
      semiMul (semiLowerInv (P.leftGBLower hp hq k)) (semiUpperInv (P.leftGBUpper hp hq k)) := by
  rw [P.leftChristoffelMomentMatrix_eq_leftShift_momentMatrix hp hq k]
  exact (P.leftShift hp k).momentMatrix_eq_gb hp hq

/-- Unconditional Gauss–Borel factorization of `rightChristoffelMomentMatrix` for mixed Piñeiro
measures at every shift order `k : ℕ`. -/
theorem rightChristoffelMomentMatrix_gaussBorel {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    rightChristoffelMomentMatrix hq hp (Set.Icc 0 1)
        (fun j i ↦ P.weightSystem.measureMatrix j i) k =
      semiMul (semiLowerInv (P.rightGBLower hp hq k)) (semiUpperInv (P.rightGBUpper hp hq k)) := by
  rw [P.rightChristoffelMomentMatrix_eq_rightShift_momentMatrix hp hq k]
  exact (P.rightShift hq k).momentMatrix_eq_gb hp hq

/-- Identification `stepPolyA (P.leftGBUpper hp hq k) p a.1 n = (P.leftShift hp k).stepTypeIPoly`.
-/
theorem stepPolyA_leftGBUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) (a : Fin p) (n : ℕ) :
    stepPolyA (P.leftGBUpper hp hq k) p a.1 n = (P.leftShift hp k).stepTypeIPoly hq n a :=
  (P.leftShift hp k).stepPolyA_gbUpper hp hq a n

/-- Identification
`stepPolyA (P.rightGBUpper hp hq k) p a.1 n = (P.rightShift hq k).stepTypeIPoly`. -/
theorem stepPolyA_rightGBUpper {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) (a : Fin p) (n : ℕ) :
    stepPolyA (P.rightGBUpper hp hq k) p a.1 n = (P.rightShift hq k).stepTypeIPoly hq n a :=
  (P.rightShift hq k).stepPolyA_gbUpper hp hq a n

/-- Identification `stepPolyB (P.leftGBLower hp hq k) q n b.1 = (P.leftShift hp k).stepTypeIIPoly`.
-/
theorem stepPolyB_leftGBLower {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) (b : Fin q) :
    stepPolyB (P.leftGBLower hp hq k) q n b.1 = (P.leftShift hp k).stepTypeIIPoly hq n b :=
  (P.leftShift hp k).stepPolyB_gbLower hp hq n b

/-- Identification `stepPolyB (P.leftGBLower hp hq 0) q n b.1 = P.stepTypeIIPoly hq n b`. -/
theorem stepPolyB_leftGBLower_zero {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (b : Fin q) :
    stepPolyB (P.leftGBLower hp hq 0) q n b.1 = P.stepTypeIIPoly hq n b := by
  have h0 : P.leftGBLower hp hq 0 = P.gbLower hp hq := by
    rw [P.leftGBLower_def' hp hq 0]
    exact congrArg (fun Q : PineiroParams p q ↦ Q.gbLower hp hq) (P.leftShift_zero hp)
  rw [h0]
  exact P.stepPolyB_gbLower hp hq n b

/-- Elementary 0-indexed `(k + 1)`-th left bidiagonal factor `L_{k+1}` of mixed Piñeiro polynomials.
-/
noncomputable def pineiroLeftBidiag {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  leftBidiagFactor (P.leftGBLower hp hq) k

/-- Unfolding definition of `pineiroLeftBidiag`. -/
theorem pineiroLeftBidiag_def {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    P.pineiroLeftBidiag hp hq k = leftBidiagFactor (P.leftGBLower hp hq) k := by rfl

/-- Elementary 0-indexed `(k + 1)`-th right bidiagonal factor `U_{k+1}` of mixed Piñeiro
polynomials. -/
noncomputable def pineiroRightBidiag {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  rightBidiagFactor (P.rightGBUpper hp hq) k

/-- Unfolding definition of `pineiroRightBidiag`. -/
theorem pineiroRightBidiag_def {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    P.pineiroRightBidiag hp hq k = rightBidiagFactor (P.rightGBUpper hp hq) k := by rfl

private theorem pineiroLeftBidiag_eq {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    P.pineiroLeftBidiag hp hq = leftBidiagFactor (P.leftGBLower hp hq) :=
  funext (P.pineiroLeftBidiag_def hp hq)

private theorem pineiroRightBidiag_eq {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    P.pineiroRightBidiag hp hq = rightBidiagFactor (P.rightGBUpper hp hq) :=
  funext (P.pineiroRightBidiag_def hp hq)

private lemma christoffel_gaussBorel_bundle {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    (∀ j ≤ p, IsSemiLowerUnitriangular (P.leftGBLower hp hq j)) ∧
    (∀ j ≤ p, IsSemiNonsingUpper (P.leftGBUpper hp hq j)) ∧
    (∀ j ≤ p, leftChristoffelMomentMatrix hq hp (Set.Icc 0 1)
        (fun j i ↦ P.weightSystem.measureMatrix j i) j =
      semiMul (semiLowerInv (P.leftGBLower hp hq j))
        (semiUpperInv (P.leftGBUpper hp hq j))) ∧
    (∀ j ≤ q, IsSemiLowerUnitriangular (P.rightGBLower hp hq j)) ∧
    (∀ j ≤ q, IsSemiNonsingUpper (P.rightGBUpper hp hq j)) ∧
    (∀ j ≤ q, rightChristoffelMomentMatrix hq hp (Set.Icc 0 1)
        (fun j i ↦ P.weightSystem.measureMatrix j i) j =
      semiMul (semiLowerInv (P.rightGBLower hp hq j))
        (semiUpperInv (P.rightGBUpper hp hq j))) :=
  ⟨fun j _ ↦ P.leftGBLower_isSemiLowerUnitriangular hp hq j,
   fun j _ ↦ P.leftGBUpper_isSemiNonsingUpper hp hq j,
   fun j _ ↦ P.leftChristoffelMomentMatrix_gaussBorel hp hq j,
   fun j _ ↦ P.rightGBLower_isSemiLowerUnitriangular hp hq j,
   fun j _ ↦ P.rightGBUpper_isSemiNonsingUpper hp hq j,
   fun j _ ↦ P.rightChristoffelMomentMatrix_gaussBorel hp hq j⟩

/-- Every mixed Piñeiro left factor `P.pineiroLeftBidiag hp hq k` is unit lower bidiagonal. -/
theorem pineiroLeftBidiag_isUnitLowerBidiagonal {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    IsUnitLowerBidiagonal (P.pineiroLeftBidiag hp hq k) := by
  rw [pineiroLeftBidiag_def]
  exact leftBidiagFactor_isUnitLowerBidiagonal hq hp (Set.Icc 0 1)
    (fun j i ↦ P.weightSystem.measureMatrix j i)
    (P.leftGBLower_isSemiLowerUnitriangular hp hq k)
    (P.leftGBUpper_isSemiNonsingUpper hp hq (k + 1))
    (P.leftChristoffelMomentMatrix_gaussBorel hp hq k)
    (P.leftChristoffelMomentMatrix_gaussBorel hp hq (k + 1))

/-- Every mixed Piñeiro right factor `P.pineiroRightBidiag hp hq k` is upper bidiagonal with unit
first superdiagonal. -/
theorem pineiroRightBidiag_isUnitSuperUpperBidiagonal {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    IsUnitSuperUpperBidiagonal (P.pineiroRightBidiag hp hq k) := by
  rw [pineiroRightBidiag_def]
  exact rightBidiagFactor_isUnitSuperUpperBidiagonal hq hp (Set.Icc 0 1)
    (fun j i ↦ P.weightSystem.measureMatrix j i)
    (P.rightGBLower_isSemiLowerUnitriangular hp hq (k + 1))
    (P.rightGBUpper_isSemiNonsingUpper hp hq k)
    (P.rightGBUpper_isSemiNonsingUpper hp hq (k + 1))
    (P.rightChristoffelMomentMatrix_gaussBorel hp hq k)
    (P.rightChristoffelMomentMatrix_gaussBorel hp hq (k + 1))

/-- Unconditional bidiagonal factorization `T = L_1 ⋯ L_p U_q ⋯ U_1` of the mixed Piñeiro
step-line recurrence matrix. -/
theorem stepLineRecurrenceMatrix_bidiagonal {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) :
    stepLineRecurrenceMatrix P.admissibleATMeasure hp hq =
      semiMul (semiAscProd (P.pineiroLeftBidiag hp hq) 0 p)
        (semiDescProd (P.pineiroRightBidiag hp hq) 0 q) := by
  have h0 : P.leftGBLower hp hq 0 = P.gbLower hp hq := by
    rw [P.leftGBLower_def' hp hq 0]
    exact congrArg (fun Q : PineiroParams p q ↦ Q.gbLower hp hq) (P.leftShift_zero hp)
  obtain ⟨hLL, hUL, hGBL, hLR, hUR, hGBR⟩ := P.christoffel_gaussBorel_bundle hp hq
  rw [← P.recurrenceMatrix_gbLower hp hq, ← h0,
    P.pineiroLeftBidiag_eq hp hq, P.pineiroRightBidiag_eq hp hq]
  exact recurrenceMatrix_bidiagonal_factorization hq hp (Set.Icc 0 1)
    (fun j i ↦ P.weightSystem.measureMatrix j i) hLL hUL hGBL hLR hUR hGBR

/-- Explicit leading-coefficient ratio formula for the subdiagonal entries of
`P.pineiroLeftBidiag hp hq k` (`0`-indexed `k` representing `L_{k+1}`). -/
theorem pineiroLeftBidiag_subdiag_eq_leadingCoeff_div {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) :
    (P.pineiroLeftBidiag hp hq k) (n + 1) n =
      ((P.leftShift hp (k + 1)).stepTypeIPoly hq n ⟨n % p, Nat.mod_lt n hp⟩).leadingCoeff /
        ((P.leftShift hp k).stepTypeIPoly hq (n + 1)
          ⟨(n + 1) % p, Nat.mod_lt (n + 1) hp⟩).leadingCoeff := by
  rw [pineiroLeftBidiag_def, leftBidiagFactor_subdiag_eq_leadingCoeff_div hq hp (Set.Icc 0 1)
      (fun j i ↦ P.weightSystem.measureMatrix j i)
      (P.leftGBLower_isSemiLowerUnitriangular hp hq k)
      (P.leftGBUpper_isSemiNonsingUpper hp hq k)
      (P.leftGBUpper_isSemiNonsingUpper hp hq (k + 1))
      (P.leftChristoffelMomentMatrix_gaussBorel hp hq k)
      (P.leftChristoffelMomentMatrix_gaussBorel hp hq (k + 1)) n]
  have h1 := P.stepPolyA_leftGBUpper hp hq (k + 1) ⟨n % p, Nat.mod_lt n hp⟩ n
  have h2 := P.stepPolyA_leftGBUpper hp hq k ⟨(n + 1) % p, Nat.mod_lt (n + 1) hp⟩ (n + 1)
  dsimp only at h1 h2
  rw [h1, h2]

/-- Nonvanishing of every subdiagonal entry `(P.pineiroLeftBidiag hp hq k) (n + 1) n`. -/
theorem pineiroLeftBidiag_subdiag_ne_zero {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) :
    (P.pineiroLeftBidiag hp hq k) (n + 1) n ≠ 0 := by
  rw [P.pineiroLeftBidiag_subdiag_eq_leadingCoeff_div hp hq k n]
  exact div_ne_zero
    ((P.leftShift hp (k + 1)).leadingCoeff_stepTypeIPoly_diag_ne_zero hp hq n)
    ((P.leftShift hp k).leadingCoeff_stepTypeIPoly_diag_ne_zero hp hq (n + 1))

/-- Explicit leading-coefficient ratio formula for the diagonal entries of
`P.pineiroRightBidiag hp hq k` (`0`-indexed `k` representing `U_{k+1}`). -/
theorem pineiroRightBidiag_diag_eq_leadingCoeff_div {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) :
    (P.pineiroRightBidiag hp hq k) n n =
      ((P.rightShift hq k).stepTypeIPoly hq n ⟨n % p, Nat.mod_lt n hp⟩).leadingCoeff /
        ((P.rightShift hq (k + 1)).stepTypeIPoly hq n ⟨n % p, Nat.mod_lt n hp⟩).leadingCoeff := by
  rw [pineiroRightBidiag_def, rightBidiagFactor_diag_eq_leadingCoeff_div hp
      (P.rightGBUpper_isSemiNonsingUpper hp hq k)
      (P.rightGBUpper_isSemiNonsingUpper hp hq (k + 1)) n]
  have h1 := P.stepPolyA_rightGBUpper hp hq k ⟨n % p, Nat.mod_lt n hp⟩ n
  have h2 := P.stepPolyA_rightGBUpper hp hq (k + 1) ⟨n % p, Nat.mod_lt n hp⟩ n
  dsimp only at h1 h2
  rw [h1, h2]

/-- Nonvanishing of every diagonal entry `(P.pineiroRightBidiag hp hq k) n n`. -/
theorem pineiroRightBidiag_diag_ne_zero {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (k n : ℕ) :
    (P.pineiroRightBidiag hp hq k) n n ≠ 0 := by
  rw [P.pineiroRightBidiag_diag_eq_leadingCoeff_div hp hq k n]
  exact div_ne_zero
    ((P.rightShift hq k).leadingCoeff_stepTypeIPoly_diag_ne_zero hp hq n)
    ((P.rightShift hq (k + 1)).leadingCoeff_stepTypeIPoly_diag_ne_zero hp hq n)

/-- Unconditional left Darboux transformation `T(α^{(k)}, β) = L_{k+1} ⋯ L_p U_q ⋯ U_1 L_1 ⋯ L_k`
for `k ≤ p`. -/
theorem leftShift_stepLineRecurrenceMatrix_darboux {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) {k : ℕ} (hk : k ≤ p) :
    stepLineRecurrenceMatrix (P.leftShift hp k).admissibleATMeasure hp hq =
      semiMul (semiMul (semiAscProd (P.pineiroLeftBidiag hp hq) k (p - k))
        (semiDescProd (P.pineiroRightBidiag hp hq) 0 q))
        (semiAscProd (P.pineiroLeftBidiag hp hq) 0 k) := by
  obtain ⟨hLL, hUL, hGBL, hLR, hUR, hGBR⟩ := P.christoffel_gaussBorel_bundle hp hq
  rw [← (P.leftShift hp k).recurrenceMatrix_gbLower hp hq, ← P.leftGBLower_def' hp hq k,
    P.pineiroLeftBidiag_eq hp hq, P.pineiroRightBidiag_eq hp hq]
  exact leftPerturbedRecurrence_darboux hq hp (Set.Icc 0 1)
    (fun j i ↦ P.weightSystem.measureMatrix j i) hk hLL hUL hGBL hLR hUR hGBR

/-- Unconditional right Darboux transformation
`T(α, β^{(k)}) = U_k ⋯ U_1 L_1 ⋯ L_p U_q ⋯ U_{k+1}` for `k ≤ q`. -/
theorem rightShift_stepLineRecurrenceMatrix_darboux {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) {k : ℕ} (hk : k ≤ q) :
    stepLineRecurrenceMatrix (P.rightShift hq k).admissibleATMeasure hp hq =
      semiMul (semiMul (semiDescProd (P.pineiroRightBidiag hp hq) 0 k)
        (semiAscProd (P.pineiroLeftBidiag hp hq) 0 p))
        (semiDescProd (P.pineiroRightBidiag hp hq) k (q - k)) := by
  obtain ⟨hLL, hUL, hGBL, hLR, hUR, hGBR⟩ := P.christoffel_gaussBorel_bundle hp hq
  rw [← (P.rightShift hq k).recurrenceMatrix_gbLower hp hq, ← P.rightGBLower_def' hp hq k,
    P.pineiroLeftBidiag_eq hp hq, P.pineiroRightBidiag_eq hp hq]
  exact rightPerturbedRecurrence_darboux hq hp (Set.Icc 0 1)
    (fun j i ↦ P.weightSystem.measureMatrix j i) hk hLL hUL hGBL hLR hUR hGBR

end PineiroParams

end PineiroBidiagonalAndDarboux

end Papers.arxiv_2609_07678
