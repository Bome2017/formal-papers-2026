module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, "Failure of
   Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II", arXiv:2610.06728v1,
   https://arxiv.org/abs/2610.06728v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2610_06728.Defs

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Moments, Hankel Block Decomposition, and Schatten Norms for Section 2 Test Functions

Hilbert-space and Schatten-class identities for $L$, $F$, $F_t$, $\phi_t$, and $\{e_S\}$
($S \subseteq \{1,\dots,m\}$) from Section 2 of Konstantinos Bampouras, *Failure of Nehari's
Theorem for Multiplicative Hankel Forms in Schatten Classes II* (`arXiv:2610.06728`), proved
under standard Lean axioms.

## Source correspondence

- `TorusSchatten.tex` (`arXiv:2610.06728`, Section 2,
  lines 161–189 and line 236).
-/

public section

noncomputable section

open Filter MeasureTheory Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_06728

/-! ### 1. Continuity and Block-Product Haar Fubini -/

/-- Continuity of the single-block normalized linear form $L$ on $\mathbb{T}^N$. -/
theorem continuous_bampourasL (N : ℕ) : Continuous (bampourasL N) := by
  rw [funext (bampourasL_def N)]; fun_prop

/-- Subset block product $e_S(z) = \prod_{j \in S} L(z^{(j)})$ on $\mathbb{T}^{mN}$. -/
def bampourasE (m N : ℕ) (S : Finset (Fin m)) (z : Fin m × Fin N → Circle) : ℂ :=
  ∏ j ∈ S, bampourasL N (fun r ↦ z (j, r))

theorem bampourasE_def (m N : ℕ) (S : Finset (Fin m)) (z : Fin m × Fin N → Circle) :
    bampourasE m N S z = ∏ j ∈ S, bampourasL N (fun r ↦ z (j, r)) := by rw [bampourasE]

@[simp] theorem bampourasE_empty (m N : ℕ) (z : Fin m × Fin N → Circle) :
    bampourasE m N ∅ z = 1 := by rw [bampourasE_def, Finset.prod_empty]

@[simp] theorem bampourasE_univ (m N : ℕ) (z : Fin m × Fin N → Circle) :
    bampourasE m N Finset.univ z = bampourasF m N z := by rw [bampourasE_def, bampourasF_def]

/-- Continuity of `bampourasE m N S` on $\mathbb{T}^{mN}$. -/
theorem continuous_bampourasE (m N : ℕ) (S : Finset (Fin m)) : Continuous (bampourasE m N S) := by
  have := continuous_bampourasL N; rw [funext (bampourasE_def m N S)]; fun_prop

/-- Continuity of `bampourasF m N` on $\mathbb{T}^{mN}$. -/
theorem continuous_bampourasF (m N : ℕ) : Continuous (bampourasF m N) := by
  have := continuous_bampourasL N; rw [funext (bampourasF_def m N)]; fun_prop

/-- Continuity of `bampourasFt m N t η` on $\mathbb{T}^{mN}$. -/
theorem continuous_bampourasFt (m N : ℕ) (t η : ℝ) : Continuous (bampourasFt m N t η) := by
  have := continuous_bampourasF m N; rw [funext (bampourasFt_def m N t η)]; fun_prop

/-- Continuity of `bampourasPhit m N t` on $\mathbb{T}^{mN}$. -/
theorem continuous_bampourasPhit (m N : ℕ) (t : ℝ) : Continuous (bampourasPhit m N t) := by
  have := continuous_bampourasF m N; rw [funext (bampourasPhit_def m N t)]; fun_prop

private def blockCurryEquiv (m N : ℕ) :
    (Fin m × Fin N → Circle) ≃ₜ* (Fin m → (Fin N → Circle)) where
  toFun z j r := z (j, r); invFun y p := y p.1 p.2
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_pi fun r ↦ continuous_apply (j, r)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

private lemma measurePreserving_blockCurryEquiv (m N : ℕ) :
    MeasurePreserving (blockCurryEquiv m N).toHomeomorph.toMeasurableEquiv
      (torusHaar (Fin m × Fin N)) (Measure.pi fun _ : Fin m ↦ torusHaar (Fin N)) := by
  let e₀ := blockCurryEquiv m N; let e := e₀.toHomeomorph.toMeasurableEquiv
  let ν : Measure (Fin m → (Fin N → Circle)) := Measure.pi fun _ ↦ torusHaar (Fin N)
  have hme : Measurable (⇑e) := e₀.continuous.measurable
  have hms : Measurable (⇑e₀.symm) := e₀.symm.continuous.measurable
  have hleft : (ν.map (⇑e₀.symm)).IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (by fun_prop) hms, show (fun x ↦ g * x) ∘ ⇑e₀.symm =
        ⇑e₀.symm ∘ (fun y ↦ e₀ g * y) from rfl, ← Measure.map_map hms (by fun_prop),
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have hmap : ν.map (⇑e₀.symm) = torusHaar (Fin m × Fin N) :=
    Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ (by
      rw [Measure.map_apply hms MeasurableSet.univ, Set.preimage_univ, measure_univ]; simp)
  refine ⟨hme, ?_⟩
  rw [← hmap, Measure.map_map hme hms, show ⇑e ∘ ⇑e₀.symm = id from rfl, Measure.map_id]

/-- Block-product Haar Fubini theorem: an integral of a product of `m` block functions over
`torusHaar (Fin m × Fin N)` factors into the product of `m` integrals over `torusHaar (Fin N)`. -/
theorem integral_fin_prod_torusHaar {𝕜 : Type*} [RCLike 𝕜] (m N : ℕ)
    (f : Fin m → (Fin N → Circle) → 𝕜) :
    ∫ z : Fin m × Fin N → Circle, (∏ j : Fin m, f j (fun r ↦ z (j, r)))
        ∂torusHaar (Fin m × Fin N) =
      ∏ j : Fin m, ∫ w : Fin N → Circle, f j w ∂torusHaar (Fin N) :=
  ((measurePreserving_blockCurryEquiv m N).integral_comp'
    (fun y : Fin m → (Fin N → Circle) ↦ ∏ j : Fin m, f j (y j))).trans
    (integral_fintype_prod_eq_prod f)

/-! ### 2. Moments of $L$ and $F$ -/

private lemma integral_sum_torus {κ ι : Type*} [Countable κ] (s : Finset ι)
    (f : ι → (κ → Circle) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ z : κ → Circle, (∑ i ∈ s, f i z) ∂torusHaar κ =
      ∑ i ∈ s, ∫ z : κ → Circle, f i z ∂torusHaar κ :=
  MeasureTheory.integral_finsetSum s fun i hi ↦
    (hf i hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_sum_sum_torus {κ ι₁ ι₂ : Type*} [Countable κ] [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ → ι₂ → (κ → Circle) → ℂ) (hf : ∀ i j, Continuous (f i j)) :
    ∫ z : κ → Circle, (∑ i, ∑ j, f i j z) ∂torusHaar κ =
      ∑ i, ∑ j, ∫ z : κ → Circle, f i j z ∂torusHaar κ := by
  simp_rw [← Fintype.sum_prod_type' (fun i : ι₁ ↦ fun j : ι₂ ↦ f i j _)]
  exact (integral_sum_torus (Finset.univ : Finset (ι₁ × ι₂))
      (fun p z ↦ f p.1 p.2 z) fun p _ ↦ hf p.1 p.2).trans
    (Fintype.sum_prod_type' fun i j ↦ ∫ z : κ → Circle, f i j z ∂torusHaar κ)

private lemma ofReal_norm_sq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma integral_norm_pow_eq_ofReal {κ : Type*} [Countable κ] (f : (κ → Circle) → ℂ)
    (k : ℕ) (r : ℝ) (h : ∫ z : κ → Circle, ((‖f z‖ ^ k : ℝ) : ℂ) ∂torusHaar κ = (r : ℂ)) :
    ∫ z : κ → Circle, ‖f z‖ ^ k ∂torusHaar κ = r :=
  Complex.ofReal_injective
    ((integral_ofReal : ∫ z, ((‖f z‖ ^ k : ℝ) : ℂ) ∂torusHaar κ = _).symm.trans h)

private noncomputable def coordChar {ι : Type*} (r : ι) : PontryaginDual (ι → Circle) :=
  torusChar (Finsupp.single r (1 : ℤ))

private lemma coordChar_toContinuousMap {ι : Type*} (r : ι) (z : ι → Circle) :
    (coordChar r).toContinuousMap z = (z r : ℂ) := by
  rw [PontryaginDual.toContinuousMap_apply, coordChar, torusChar_def,
    PontryaginDual.piCircleMonomial_single_apply, zpow_one]

private lemma star_torusChar_eq {ι : Type*} (α : ι →₀ ℤ) (z : ι → Circle) :
    star ((torusChar α).toContinuousMap z) = (torusChar (-α)).toContinuousMap z := by
  have hinv : torusChar (-α) z = (torusChar α z)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← PontryaginDual.mul_apply, ← torusChar_add, neg_add_cancel,
      torusChar_zero, PontryaginDual.one_apply]
  rw [PontryaginDual.toContinuousMap_apply, PontryaginDual.toContinuousMap_apply, hinv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma integral_torusChar_eq_ite {ι : Type*} [Countable ι] (α : ι →₀ ℤ)
    [Decidable (α = 0)] :
    ∫ z : ι → Circle, (torusChar α).toContinuousMap z ∂torusHaar ι = if α = 0 then 1 else 0 := by
  classical
  have h1 : torusChar α = 1 ↔ α = 0 := by
    rw [torusChar_def, ← PontryaginDual.piCircleMonomial_zero,
      PontryaginDual.piCircleMonomial_injective.eq_iff]
  simpa [PontryaginDual.toContinuousMap_apply, h1] using
    PontryaginDual.integral_eq_ite (torusChar α)

/-- Each coordinate function $z \mapsto z_r$ integrates to $0$ against `torusHaar (Fin N)`. -/
theorem integral_coord_torusHaar (N : ℕ) (r : Fin N) :
    ∫ z : Fin N → Circle, (z r : ℂ) ∂torusHaar (Fin N) = 0 := by
  classical
  rw [show (fun z : Fin N → Circle ↦ (z r : ℂ)) = fun z ↦ (coordChar r).toContinuousMap z from
    funext fun z ↦ (coordChar_toContinuousMap r z).symm, coordChar, integral_torusChar_eq_ite]
  exact ite_eq_right_iff.mpr fun h0 ↦ by simpa using congrArg (fun f : Fin N →₀ ℤ ↦ f r) h0

/-- Coordinate functions on $\mathbb{T}^N$ are orthonormal in $L^2(\mathbb{T}^N)$. -/
theorem integral_conj_coord_mul_coord (N : ℕ) (r s : Fin N) :
    ∫ z : Fin N → Circle, star (z r : ℂ) * (z s : ℂ) ∂torusHaar (Fin N) =
      if r = s then 1 else 0 := by
  classical
  rw [show (fun z : Fin N → Circle ↦ star (z r : ℂ) * (z s : ℂ)) = fun z ↦
    star ((coordChar r) z : ℂ) * ((coordChar s) z : ℂ) from funext fun z ↦ by
      simp only [← PontryaginDual.toContinuousMap_apply, coordChar_toContinuousMap],
    PontryaginDual.integral_conj_mul_eq_ite]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : coordChar r ≠ coordChar s := fun h0 ↦ hrs <|
      Finsupp.single_left_injective one_ne_zero (PontryaginDual.piCircleMonomial_injective
        (by simpa [coordChar, torusChar_def] using h0))
    simp [hrs, hne]

private lemma bampourasL_eq_sum (N : ℕ) (z : Fin N → Circle) : bampourasL N z =
    (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ∑ r : Fin N, (coordChar r).toContinuousMap z := by
  rw [bampourasL_def, div_eq_inv_mul]
  exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ (coordChar_toContinuousMap r z).symm)

private lemma bampourasL_sq_eq (N : ℕ) (z : Fin N → Circle) : bampourasL N z ^ 2 =
    (N : ℂ)⁻¹ * ∑ p : Fin N × Fin N, (coordChar p.1 * coordChar p.2).toContinuousMap z := by
  have hsq : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) ^ 2 = (N : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  rw [bampourasL_eq_sum, mul_pow, hsq, pow_two, Finset.sum_mul_sum, ← Fintype.sum_prod_type'
    (fun i j ↦ (coordChar i).toContinuousMap z * (coordChar j).toContinuousMap z)]
  exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ by
    rw [PontryaginDual.toContinuousMap_mul, ContinuousMap.mul_apply])

private lemma integral_conj_torusChar_mul_bampourasL_sq {N : ℕ} (α : Fin N →₀ ℤ)
    (hα : (∃ u, α u < 0) ∨ ∑ i : Fin N, α i ≠ 2) :
    ∫ w : Fin N → Circle, star ((torusChar α).toContinuousMap w) * bampourasL N w ^ 2
        ∂torusHaar (Fin N) = 0 := by
  classical
  by_cases hN : N = 0
  · subst hN; simp [bampourasL_def]
  · have hterm (p : Fin N × Fin N) : ∫ w : Fin N → Circle, star ((torusChar α).toContinuousMap w)
        * (coordChar p.1 * coordChar p.2).toContinuousMap w ∂torusHaar (Fin N) = 0 := by
      simp_rw [PontryaginDual.toContinuousMap_apply, PontryaginDual.integral_conj_mul_eq_ite]
      refine ite_eq_right_iff.mpr fun h1 ↦ ?_
      have heq : α = Finsupp.single p.1 (1 : ℤ) + Finsupp.single p.2 (1 : ℤ) :=
        PontryaginDual.piCircleMonomial_injective (by
          simpa [coordChar, torusChar_def, ← PontryaginDual.piCircleMonomial_add] using h1)
      rcases hα with ⟨u, hu⟩ | hsum
      · have := congrArg (fun f : Fin N →₀ ℤ ↦ f u) heq
        rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at this
        split_ifs at this <;> omega
      · exact False.elim (hsum ((congrArg (fun f : Fin N →₀ ℤ ↦ ∑ i, f i) heq).trans
          (by simp [Finset.sum_add_distrib])))
    rw [show (fun w : Fin N → Circle ↦ star ((torusChar α).toContinuousMap w) *
        bampourasL N w ^ 2) = fun w ↦ (N : ℂ)⁻¹ * ∑ p : Fin N × Fin N,
        star ((torusChar α).toContinuousMap w) * (coordChar p.1 * coordChar p.2).toContinuousMap w
      from funext fun w ↦ by rw [bampourasL_sq_eq, mul_left_comm, Finset.mul_sum],
      integral_const_mul, integral_sum_torus]
    · simp only [hterm, Finset.sum_const_zero, mul_zero]
    · intro _ _; fun_prop

/-- The first moment of $L$ vanishes: $\int_{\mathbb{T}^N} L\,dm_N = 0$. -/
theorem integral_bampourasL (N : ℕ) :
    ∫ z : Fin N → Circle, bampourasL N z ∂torusHaar (Fin N) = 0 := by
  rw [show bampourasL N = fun z ↦ (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
      ∑ r : Fin N, (coordChar r).toContinuousMap z from funext (bampourasL_eq_sum N),
    integral_const_mul, integral_sum_torus]
  · simp only [coordChar_toContinuousMap, integral_coord_torusHaar, Finset.sum_const_zero,
      mul_zero]
  · intro _ _; fun_prop

/-- The $L^2$-norm of $L$ is $1$ for every $N \ge 1$. -/
theorem integral_norm_sq_bampourasL (N : ℕ) (hN : 1 ≤ N) :
    ∫ z : Fin N → Circle, ‖bampourasL N z‖ ^ 2 ∂torusHaar (Fin N) = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsq : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  refine integral_norm_pow_eq_ofReal (bampourasL N) 2 1 ?_
  rw [show (fun z : Fin N → Circle ↦ ((‖bampourasL N z‖ ^ 2 : ℝ) : ℂ)) = fun z ↦ (N : ℂ)⁻¹ *
      ∑ r : Fin N, ∑ s : Fin N, star ((coordChar r).toContinuousMap z) *
        (coordChar s).toContinuousMap z from funext fun z ↦ by
      rw [ofReal_norm_sq, bampourasL_eq_sum, star_mul, Complex.star_def, map_inv₀,
        Complex.conj_ofReal, ← Complex.star_def, star_sum, mul_assoc (∑ r, _),
        ← mul_assoc (Real.sqrt (N : ℝ) : ℂ)⁻¹, hsq, mul_left_comm, Finset.sum_mul_sum],
    integral_const_mul, integral_sum_sum_torus]
  · simp only [coordChar_toContinuousMap, integral_conj_coord_mul_coord]; simp [hNne]
  · intro _ _; fun_prop

/-- The integral of $L^2$ on $\mathbb{T}^N$ vanishes. -/
theorem integral_bampourasL_sq (N : ℕ) :
    ∫ z : Fin N → Circle, bampourasL N z ^ 2 ∂torusHaar (Fin N) = 0 := by
  simpa [torusChar_zero] using
    integral_conj_torusChar_mul_bampourasL_sq (0 : Fin N →₀ ℤ) (Or.inr (by simp))

/-- The third-order mixed moment $\int_{\mathbb{T}^N} L |L|^2\,dm_N$ vanishes. -/
theorem integral_bampourasL_mul_norm_sq (N : ℕ) :
    ∫ z : Fin N → Circle, bampourasL N z * ((‖bampourasL N z‖ ^ 2 : ℝ) : ℂ)
        ∂torusHaar (Fin N) = 0 := by
  rw [show (fun z : Fin N → Circle ↦ bampourasL N z * ((‖bampourasL N z‖ ^ 2 : ℝ) : ℂ)) =
      fun z ↦ (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ∑ u : Fin N,
        star ((torusChar (Finsupp.single u (1 : ℤ))).toContinuousMap z) * bampourasL N z ^ 2 from
      funext fun z ↦ by
        rw [ofReal_norm_sq, show bampourasL N z * (star (bampourasL N z) * bampourasL N z) =
          star (bampourasL N z) * bampourasL N z ^ 2 by ring]
        nth_rw 1 [bampourasL_eq_sum]; rw [star_mul, Complex.star_def, map_inv₀,
          Complex.conj_ofReal, ← Complex.star_def, star_sum, mul_comm _ (Real.sqrt _ : ℂ)⁻¹,
          mul_assoc, Finset.sum_mul]; rfl,
    integral_const_mul, integral_sum_torus]
  · have hzero (u : Fin N) :=
      integral_conj_torusChar_mul_bampourasL_sq (Finsupp.single u 1) (Or.inr (by simp))
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  · intro _ _; exact (torusChar _).toContinuousMap.continuous.star.mul
      ((continuous_bampourasL N).pow 2)

private lemma single_add_single_eq_iff {N : ℕ} (r₁ s₁ r₂ s₂ : Fin N) :
    Finsupp.single r₁ (1 : ℤ) + Finsupp.single s₁ (1 : ℤ) =
      Finsupp.single r₂ (1 : ℤ) + Finsupp.single s₂ (1 : ℤ) ↔
        (r₁ = r₂ ∧ s₁ = s₂) ∨ (r₁ = s₂ ∧ s₁ = r₂) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]⟩
  have hr1 := congrArg (fun f : Fin N →₀ ℤ ↦ f r₁) h
  by_cases h12 : r₁ = r₂
  · exact Or.inl ⟨h12, Finsupp.single_left_injective one_ne_zero (add_left_cancel (h12 ▸ h))⟩
  · have hrs : r₁ = s₂ := by
      by_contra h1s2; simp [Finsupp.single_apply, Ne.symm h12, Ne.symm h1s2] at hr1
      split_ifs at hr1 <;> omega
    exact Or.inr ⟨hrs, Finsupp.single_left_injective one_ne_zero
      (add_left_cancel (hrs ▸ add_comm (Finsupp.single r₂ (1 : ℤ)) _ ▸ h))⟩

/-- The fourth moment of $L$ on $\mathbb{T}^N$: $\int_{\mathbb{T}^N} |L|^4\,dm_N = 2 - 1/N$. -/
theorem integral_bampourasL_pow_four (N : ℕ) (hN : 1 ≤ N) :
    ∫ z : Fin N → Circle, ‖bampourasL N z‖ ^ 4 ∂torusHaar (Fin N) = 2 - 1 / (N : ℝ) := by
  classical
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let χ : Fin N × Fin N → PontryaginDual (Fin N → Circle) := fun p ↦ coordChar p.1 * coordChar p.2
  refine integral_norm_pow_eq_ofReal (bampourasL N) 4 (2 - 1 / (N : ℝ)) ?_
  rw [show (fun z : Fin N → Circle ↦ ((‖bampourasL N z‖ ^ 4 : ℝ) : ℂ)) = fun z ↦ (N : ℂ)⁻¹ ^ 2 *
      ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N, star ((χ p).toContinuousMap z) *
        (χ q).toContinuousMap z from funext fun z ↦ by
      rw [show ((‖bampourasL N z‖ ^ 4 : ℝ) : ℂ) = star (bampourasL N z ^ 2) * bampourasL N z ^ 2
        from by rw [← ofReal_norm_sq, norm_pow]; push_cast; ring, bampourasL_sq_eq, star_mul,
        Complex.star_def, map_inv₀, Complex.conj_natCast, ← Complex.star_def, star_sum,
        ← Finset.sum_mul_sum]; ring,
    integral_const_mul, integral_sum_sum_torus]
  · have hpair (p : Fin N × Fin N) : (∑ q : Fin N × Fin N, ∫ z : Fin N → Circle,
        star ((χ p).toContinuousMap z) * (χ q).toContinuousMap z ∂torusHaar (Fin N)) =
        (2 : ℂ) - if p.1 = p.2 then 1 else 0 := by
      have hterm (q : Fin N × Fin N) : ∫ z : Fin N → Circle, star ((χ p).toContinuousMap z) *
          (χ q).toContinuousMap z ∂torusHaar (Fin N) =
          if q ∈ ({(p.1, p.2), (p.2, p.1)} : Finset (Fin N × Fin N)) then 1 else 0 := by
        simp_rw [PontryaginDual.toContinuousMap_apply, PontryaginDual.integral_conj_mul_eq_ite]
        have hiff : χ p = χ q ↔ q ∈ ({(p.1, p.2), (p.2, p.1)} : Finset (Fin N × Fin N)) := by
          simp only [χ, coordChar, torusChar_def, ← PontryaginDual.piCircleMonomial_add,
            PontryaginDual.piCircleMonomial_injective.eq_iff, single_add_single_eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; tauto
        simp [hiff]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      by_cases hdiag : p.1 = p.2
      · simp [hdiag]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ (hdiag h).elim,
          Finset.card_pair fun h ↦ hdiag (congrArg Prod.fst h)]; norm_num
    simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
    rw [show (∑ r : Fin N, ∑ s : Fin N, (if r = s then (1 : ℂ) else 0)) = N by simp]
    push_cast; field_simp [hNne]
  · intro _ _; fun_prop

/-- The first moment of $F$ vanishes for every $m \ge 1$. -/
theorem integral_bampourasF (m N : ℕ) (hm : 1 ≤ m) :
    ∫ z : Fin m × Fin N → Circle, bampourasF m N z ∂torusHaar (Fin m × Fin N) = 0 := by
  simp_rw [bampourasF_def]; rw [integral_fin_prod_torusHaar (𝕜 := ℂ) m N (fun _ ↦ bampourasL N)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (integral_bampourasL N)

/-- The $L^2$-norm of $F$ is $1$ for every $N \ge 1$. -/
theorem integral_norm_sq_bampourasF (m N : ℕ) (hN : 1 ≤ N) :
    ∫ z : Fin m × Fin N → Circle, ‖bampourasF m N z‖ ^ 2 ∂torusHaar (Fin m × Fin N) = 1 := by
  simp_rw [bampourasF_def, norm_prod, ← Finset.prod_pow]
  rw [integral_fin_prod_torusHaar (𝕜 := ℝ) m N (fun _ w ↦ ‖bampourasL N w‖ ^ 2)]
  exact Finset.prod_eq_one fun _ _ ↦ integral_norm_sq_bampourasL N hN

/-- The integral of $F^2$ vanishes for every $m \ge 1$. -/
theorem integral_bampourasF_sq (m N : ℕ) (hm : 1 ≤ m) :
    ∫ z : Fin m × Fin N → Circle, bampourasF m N z ^ 2 ∂torusHaar (Fin m × Fin N) = 0 := by
  simp_rw [bampourasF_def, ← Finset.prod_pow]
  rw [integral_fin_prod_torusHaar (𝕜 := ℂ) m N (fun _ w ↦ bampourasL N w ^ 2)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (integral_bampourasL_sq N)

/-- The mixed third moment $\int_{\mathbb{T}^{mN}} F |F|^2\,dm_{mN}$ vanishes for $m \ge 1$. -/
theorem integral_bampourasF_mul_norm_sq (m N : ℕ) (hm : 1 ≤ m) :
    ∫ z : Fin m × Fin N → Circle,
      bampourasF m N z * ((‖bampourasF m N z‖ ^ 2 : ℝ) : ℂ) ∂torusHaar (Fin m × Fin N) = 0 := by
  simp_rw [bampourasF_def, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  rw [integral_fin_prod_torusHaar (𝕜 := ℂ) m N
    (fun _ w ↦ bampourasL N w * ((‖bampourasL N w‖ ^ 2 : ℝ) : ℂ))]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    (integral_bampourasL_mul_norm_sq N)

/-! ### 3. Hardy-Space Embeddings and Orthonormal System $\{e_S\}$ -/

private noncomputable def blockSlice {M : Type*} [AddZeroClass M] {m N : ℕ}
    (α : Fin m × Fin N →₀ M) (j : Fin m) : Fin N →₀ M :=
  Finsupp.equivFunOnFinite.symm fun r ↦ α (j, r)

private lemma blockSlice_apply {M : Type*} [AddZeroClass M] {m N : ℕ}
    (α : Fin m × Fin N →₀ M) (j : Fin m) (r : Fin N) : blockSlice α j r = α (j, r) := rfl

private lemma blockSlice_add {M : Type*} [AddMonoid M] {m N : ℕ}
    (α β : Fin m × Fin N →₀ M) (j : Fin m) :
    blockSlice (α + β) j = blockSlice α j + blockSlice β j := by ext r; simp [blockSlice_apply]

private lemma natFinsuppToInt_blockSlice {m N : ℕ} (α : Fin m × Fin N →₀ ℕ) (j : Fin m) :
    natFinsuppToInt (Fin N) (blockSlice α j) =
      blockSlice (natFinsuppToInt (Fin m × Fin N) α) j := by ext r; simp [blockSlice_apply]

private lemma circle_coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, Circle.coe_mul, ih, Finset.prod_insert h]

private lemma torusChar_prod_blockSlice {m N : ℕ} (α : Fin m × Fin N →₀ ℤ)
    (z : Fin m × Fin N → Circle) : (torusChar α).toContinuousMap z =
      ∏ j : Fin m, (torusChar (blockSlice α j)).toContinuousMap (fun r ↦ z (j, r)) := by
  simp only [PontryaginDual.toContinuousMap_apply]
  rw [show torusChar α z = ∏ j : Fin m, torusChar (blockSlice α j) (fun r ↦ z (j, r)) from by
    rw [torusChar_apply, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ ↦ zpow_zero _), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [torusChar_apply, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ ↦ zpow_zero _)]; rfl, circle_coe_finset_prod]

private lemma torusFourierCoeff_bampourasL (N : ℕ) (α : Fin N →₀ ℤ) :
    torusFourierCoeff (bampourasL N) α =
      if ∃ r : Fin N, α = Finsupp.single r (1 : ℤ) then (Real.sqrt (N : ℝ) : ℂ)⁻¹ else 0 := by
  classical
  rw [torusFourierCoeff_def, show (fun z : Fin N → Circle ↦ star (torusChar α z : ℂ) *
      bampourasL N z) = fun z ↦ (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ∑ r : Fin N,
        star ((torusChar α).toContinuousMap z) * (coordChar r).toContinuousMap z from
      funext fun z ↦ by rw [bampourasL_eq_sum, ← PontryaginDual.toContinuousMap_apply,
        mul_left_comm, Finset.mul_sum], integral_const_mul, integral_sum_torus]
  · have hterm (r : Fin N) : ∫ z : Fin N → Circle, star ((torusChar α).toContinuousMap z) *
        (coordChar r).toContinuousMap z ∂torusHaar (Fin N) =
        if α = Finsupp.single r (1 : ℤ) then 1 else 0 := by
      simp_rw [PontryaginDual.toContinuousMap_apply, PontryaginDual.integral_conj_mul_eq_ite]
      rw [coordChar, torusChar_def, torusChar_def,
        PontryaginDual.piCircleMonomial_injective.eq_iff]; congr 1
    simp_rw [hterm]; split_ifs with hex
    · obtain ⟨r₀, rfl⟩ := hex
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦
          (hr (Finsupp.single_left_injective one_ne_zero h.symm)).elim)
        (fun h ↦ (h (Finset.mem_univ r₀)).elim)]; simp
    · have hzero (r : Fin N) : (if α = Finsupp.single r (1 : ℤ) then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hex ⟨r, h⟩).elim
      simp only [hzero, Finset.sum_const_zero, mul_zero]
  · exact fun _ _ ↦ (torusChar _).toContinuousMap.continuous.star.mul (ContinuousMap.continuous _)

private lemma torusFourierCoeff_bampourasE (m N : ℕ) (S : Finset (Fin m))
    (α : Fin m × Fin N →₀ ℤ) : torusFourierCoeff (bampourasE m N S) α = ∏ j : Fin m,
      if j ∈ S then torusFourierCoeff (bampourasL N) (blockSlice α j)
      else if blockSlice α j = 0 then 1 else 0 := by
  classical
  rw [torusFourierCoeff_def]
  let g : Fin m → (Fin N → Circle) → ℂ := fun j w ↦
    star ((torusChar (blockSlice α j)).toContinuousMap w) * (if j ∈ S then bampourasL N w else 1)
  rw [show (fun z : Fin m × Fin N → Circle ↦ star (torusChar α z : ℂ) * bampourasE m N S z) =
      fun z ↦ ∏ j : Fin m, g j (fun r ↦ z (j, r)) from funext fun z ↦ by
        rw [← PontryaginDual.toContinuousMap_apply, torusChar_prod_blockSlice, star_prod,
          bampourasE_def, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter],
    integral_fin_prod_torusHaar (𝕜 := ℂ) m N g]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simp [g, hj, torusFourierCoeff_def, PontryaginDual.toContinuousMap_apply]
  · simp only [g, hj, ↓reduceIte, mul_one, star_torusChar_eq, integral_torusChar_eq_ite]; simp

private lemma lpFourierCoeff_continuousMap_toLp {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : C(ι → Circle, ℂ)) (α : ι →₀ ℤ) :
    lpFourierCoeff (ContinuousMap.toLp p (torusHaar ι) ℂ f : Lp ℂ p (torusHaar ι)) α =
      torusFourierCoeff f α := by
  rw [lpFourierCoeff_def]; exact torusFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _) _

private lemma bampourasE_mem_hardyLp (m N : ℕ) (S : Finset (Fin m)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousMap.toLp p (torusHaar (Fin m × Fin N)) ℂ
        ⟨bampourasE m N S, continuous_bampourasE m N S⟩ ∈
      hardyLpSubmodule (Fin m × Fin N) p := by
  rw [mem_hardyLpSubmodule_iff]; intro α hα
  rw [lpFourierCoeff_continuousMap_toLp, ContinuousMap.coe_mk, torusFourierCoeff_bampourasE,
    mem_range_natFinsuppToInt_iff] at *; push Not at hα; obtain ⟨⟨j, r⟩, hjr⟩ := hα
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  by_cases hj : j ∈ S <;> simp only [hj, ↓reduceIte, torusFourierCoeff_bampourasL]
  · exact ite_eq_right_iff.mpr fun ⟨s, hs⟩ ↦ by
      have := congrArg (fun f : Fin N →₀ ℤ ↦ f r) hs
      rw [blockSlice_apply, Finsupp.single_apply] at this; split_ifs at this <;> omega
  · exact ite_eq_right_iff.mpr fun h0 ↦ by
      have := congrArg (fun f : Fin N →₀ ℤ ↦ f r) h0
      rw [blockSlice_apply, Finsupp.coe_zero, Pi.zero_apply] at this; omega

/-- The Hardy-space vector $e_S = \prod_{j \in S} L(z^{(j)}) \in H^2(\mathbb{T}^{mN})$ for
$S \subseteq \{1, \dots, m\}$. -/
def bampourasEHardy (m N : ℕ) (S : Finset (Fin m)) : HardySpace (Fin m × Fin N) :=
  ⟨ContinuousMap.toLp 2 (torusHaar (Fin m × Fin N)) ℂ
    ⟨bampourasE m N S, continuous_bampourasE m N S⟩, bampourasE_mem_hardyLp m N S 2⟩

theorem bampourasEHardy_def (m N : ℕ) (S : Finset (Fin m)) :
    (bampourasEHardy m N S : Lp ℂ 2 (torusHaar (Fin m × Fin N))) = ContinuousMap.toLp 2
      (torusHaar (Fin m × Fin N)) ℂ ⟨bampourasE m N S, continuous_bampourasE m N S⟩ := by
  rw [bampourasEHardy]

theorem coeFn_bampourasEHardy (m N : ℕ) (S : Finset (Fin m)) :
    ((bampourasEHardy m N S : Lp ℂ 2 (torusHaar (Fin m × Fin N))) :
        (Fin m × Fin N → Circle) → ℂ) =ᵐ[torusHaar (Fin m × Fin N)] bampourasE m N S :=
  bampourasEHardy_def m N S ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ _

/-- The Hardy-space vector $F \in H^2(\mathbb{T}^{mN})$. -/
def bampourasFHardy (m N : ℕ) : HardySpace (Fin m × Fin N) := bampourasEHardy m N Finset.univ

theorem bampourasFHardy_def (m N : ℕ) :
    bampourasFHardy m N = bampourasEHardy m N Finset.univ := by rw [bampourasFHardy]

theorem coeFn_bampourasFHardy (m N : ℕ) :
    ((bampourasFHardy m N : Lp ℂ 2 (torusHaar (Fin m × Fin N))) :
        (Fin m × Fin N → Circle) → ℂ) =ᵐ[torusHaar (Fin m × Fin N)] bampourasF m N := by
  rw [bampourasFHardy_def]; filter_upwards [coeFn_bampourasEHardy m N Finset.univ] with z hz
  exact hz.trans (bampourasE_univ m N z)

private lemma bampourasFSq_mem_hardyLp (m N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousMap.toLp p (torusHaar (Fin m × Fin N)) ℂ
        (⟨bampourasF m N, continuous_bampourasF m N⟩ ^ 2) ∈
      hardyLpSubmodule (Fin m × Fin N) p := by
  rw [mem_hardyLpSubmodule_iff]; intro α hα
  rw [lpFourierCoeff_continuousMap_toLp, ContinuousMap.coe_pow, ContinuousMap.coe_mk,
    torusFourierCoeff_def]
  let g : Fin m → (Fin N → Circle) → ℂ := fun j w ↦
    star ((torusChar (blockSlice α j)).toContinuousMap w) * bampourasL N w ^ 2
  rw [show (fun z : Fin m × Fin N → Circle ↦ star (torusChar α z : ℂ) * (bampourasF m N ^ 2) z) =
      fun z ↦ ∏ j : Fin m, g j (fun r ↦ z (j, r)) from funext fun z ↦ by
        rw [Pi.pow_apply, ← PontryaginDual.toContinuousMap_apply, torusChar_prod_blockSlice,
          star_prod, bampourasF_def, ← Finset.prod_pow, Finset.prod_mul_distrib],
    integral_fin_prod_torusHaar (𝕜 := ℂ) m N g]
  rw [mem_range_natFinsuppToInt_iff] at hα; push Not at hα; obtain ⟨⟨j, r⟩, hjr⟩ := hα
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (integral_conj_torusChar_mul_bampourasL_sq (blockSlice α j) (Or.inl ⟨r, hjr⟩))

private lemma continuousMap_bampourasFt_eq (m N : ℕ) (t η : ℝ) :
    (⟨bampourasFt m N t η, continuous_bampourasFt m N t η⟩ : C(Fin m × Fin N → Circle, ℂ)) =
      ⟨bampourasE m N ∅, continuous_bampourasE m N ∅⟩ +
        (2 * (t : ℂ)) • ⟨bampourasE m N Finset.univ, continuous_bampourasE m N Finset.univ⟩ +
        (((1 - η) * t ^ 2 : ℝ) : ℂ) • (⟨bampourasF m N, continuous_bampourasF m N⟩ ^ 2) := by
  ext z; simp [bampourasFt_def]; ring

/-- The test function $F_t$ belongs to $H^p(\mathbb{T}^{mN})$ for every $p \ge 1$. -/
theorem bampourasFt_mem_hardyLp (m N : ℕ) (t η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousMap.toLp p (torusHaar (Fin m × Fin N)) ℂ
        ⟨bampourasFt m N t η, continuous_bampourasFt m N t η⟩ ∈
      hardyLpSubmodule (Fin m × Fin N) p := by
  rw [continuousMap_bampourasFt_eq, map_add, map_add, map_smul, map_smul]
  exact add_mem (add_mem (bampourasE_mem_hardyLp m N ∅ p)
    (smul_mem _ _ (bampourasE_mem_hardyLp m N Finset.univ p)))
    (smul_mem _ _ (bampourasFSq_mem_hardyLp m N p))

/-- The Hardy-space test function $F_t = (1 + t F)^2 - \eta t^2 F^2 \in H^2(\mathbb{T}^{mN})$. -/
def bampourasFtHardy (m N : ℕ) (t η : ℝ) : HardySpace (Fin m × Fin N) :=
  ⟨ContinuousMap.toLp 2 (torusHaar (Fin m × Fin N)) ℂ
    ⟨bampourasFt m N t η, continuous_bampourasFt m N t η⟩, bampourasFt_mem_hardyLp m N t η 2⟩

theorem bampourasFtHardy_def (m N : ℕ) (t η : ℝ) :
    (bampourasFtHardy m N t η : Lp ℂ 2 (torusHaar (Fin m × Fin N))) = ContinuousMap.toLp 2
      (torusHaar (Fin m × Fin N)) ℂ ⟨bampourasFt m N t η, continuous_bampourasFt m N t η⟩ := by
  rw [bampourasFtHardy]

theorem coeFn_bampourasFtHardy (m N : ℕ) (t η : ℝ) :
    ((bampourasFtHardy m N t η : Lp ℂ 2 (torusHaar (Fin m × Fin N))) :
        (Fin m × Fin N → Circle) → ℂ) =ᵐ[torusHaar (Fin m × Fin N)] bampourasFt m N t η :=
  bampourasFtHardy_def m N t η ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ _

private lemma continuousMap_bampourasPhit_eq (m N : ℕ) (t : ℝ) :
    (⟨bampourasPhit m N t, continuous_bampourasPhit m N t⟩ : C(Fin m × Fin N → Circle, ℂ)) =
      ((1 - t ^ 2 : ℝ) : ℂ) • ⟨bampourasE m N ∅, continuous_bampourasE m N ∅⟩ +
        (t : ℂ) • ⟨bampourasE m N Finset.univ, continuous_bampourasE m N Finset.univ⟩ := by
  ext z; simp [bampourasPhit_def]

/-- The Hardy-space test symbol $\phi_t = 1 - t^2 + t F \in H^2(\mathbb{T}^{mN})$. -/
def bampourasPhitHardy (m N : ℕ) (t : ℝ) : HardySpace (Fin m × Fin N) :=
  ⟨ContinuousMap.toLp 2 (torusHaar (Fin m × Fin N)) ℂ
      ⟨bampourasPhit m N t, continuous_bampourasPhit m N t⟩, by
    rw [continuousMap_bampourasPhit_eq, map_add, map_smul, map_smul]
    exact add_mem (smul_mem _ _ (bampourasE_mem_hardyLp m N ∅ 2))
      (smul_mem _ _ (bampourasE_mem_hardyLp m N Finset.univ 2))⟩

theorem bampourasPhitHardy_def (m N : ℕ) (t : ℝ) :
    (bampourasPhitHardy m N t : Lp ℂ 2 (torusHaar (Fin m × Fin N))) = ContinuousMap.toLp 2
      (torusHaar (Fin m × Fin N)) ℂ ⟨bampourasPhit m N t, continuous_bampourasPhit m N t⟩ := by
  rw [bampourasPhitHardy]

theorem coeFn_bampourasPhitHardy (m N : ℕ) (t : ℝ) :
    ((bampourasPhitHardy m N t : Lp ℂ 2 (torusHaar (Fin m × Fin N))) :
        (Fin m × Fin N → Circle) → ℂ) =ᵐ[torusHaar (Fin m × Fin N)] bampourasPhit m N t :=
  bampourasPhitHardy_def m N t ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ _

/-- The bounded $L^\infty$ symbol $\phi_t = 1 - t^2 + t F \in L^\infty(\mathbb{T}^{mN})$. -/
def bampourasPhitLInf (m N : ℕ) (t : ℝ) : Lp ℂ ∞ (torusHaar (Fin m × Fin N)) :=
  ContinuousMap.toLp ∞ (torusHaar (Fin m × Fin N)) ℂ
    ⟨bampourasPhit m N t, continuous_bampourasPhit m N t⟩

theorem bampourasPhitLInf_def (m N : ℕ) (t : ℝ) :
    bampourasPhitLInf m N t = ContinuousMap.toLp ∞ (torusHaar (Fin m × Fin N)) ℂ
      ⟨bampourasPhit m N t, continuous_bampourasPhit m N t⟩ := by rw [bampourasPhitLInf]

/-- The Hankel operator with symbol $\phi_t$ is a Hankel operator for `bampourasPhitHardy`. -/
theorem isHankelOperator_hankelOfLInf_bampourasPhit (m N : ℕ) (t : ℝ) :
    IsHankelOperator (hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t))
      (bampourasPhitHardy m N t : Lp ℂ 2 (torusHaar (Fin m × Fin N))) := by
  rw [isHankelOperator_iff]; intro α β
  rw [inner_hankelOfLInf_hardyBasis, lpFourierCoeff_def, lpFourierCoeff_def,
    bampourasPhitLInf_def]
  exact (torusFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ _) _).trans
    (torusFourierCoeff_congr_ae (coeFn_bampourasPhitHardy m N t) _).symm

private lemma inner_bampourasEHardy_toLp {m N : ℕ} (S : Finset (Fin m))
    (f : C(Fin m × Fin N → Circle, ℂ)) :
    ⟪(bampourasEHardy m N S : Lp ℂ 2 (torusHaar (Fin m × Fin N))),
      ContinuousMap.toLp 2 (torusHaar (Fin m × Fin N)) ℂ f⟫_ℂ = ∫ z,
        star (bampourasE m N S z) * f z ∂torusHaar (Fin m × Fin N) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_bampourasEHardy m N S,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusHaar (Fin m × Fin N)) f] with z hz1 hz2
  rw [hz1, hz2, RCLike.inner_apply, mul_comm, ← Complex.star_def]

/-- The family $\{e_S : S \subseteq \{1,\dots,m\}\}$ is orthonormal in $H^2(\mathbb{T}^{mN})$. -/
theorem orthonormal_bampourasEHardy (m N : ℕ) (hN : 1 ≤ N) :
    Orthonormal ℂ (bampourasEHardy m N) := by
  classical
  rw [orthonormal_iff_ite]; intro S₁ S₂
  change ⟪(bampourasEHardy m N S₁ : Lp ℂ 2 (torusHaar (Fin m × Fin N))),
    (bampourasEHardy m N S₂ : Lp ℂ 2 (torusHaar (Fin m × Fin N)))⟫_ℂ = if S₁ = S₂ then 1 else 0
  rw [bampourasEHardy_def m N S₂, inner_bampourasEHardy_toLp]; simp_rw [ContinuousMap.coe_mk]
  let g : Fin m → (Fin N → Circle) → ℂ := fun j w ↦
    (if j ∈ S₁ then star (bampourasL N w) else 1) * (if j ∈ S₂ then bampourasL N w else 1)
  have hfactor (j : Fin m) :
      ∫ w : Fin N → Circle, g j w ∂torusHaar (Fin N) = if j ∈ S₁ ↔ j ∈ S₂ then 1 else 0 := by
    dsimp only [g]; by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
    · simp only [h1, h2, ↓reduceIte, iff_self]
      rw [show (fun w : Fin N → Circle ↦ star (bampourasL N w) * bampourasL N w) = fun w ↦
          ((‖bampourasL N w‖ ^ 2 : ℝ) : ℂ) from funext fun w ↦ (ofReal_norm_sq _).symm]
      exact integral_ofReal.trans
        ((congrArg Complex.ofReal (integral_norm_sq_bampourasL N hN)).trans Complex.ofReal_one)
    all_goals simp [h1, h2, integral_conj, integral_bampourasL]
  rw [show (fun z : Fin m × Fin N → Circle ↦ star (bampourasE m N S₁ z) * bampourasE m N S₂ z) =
      fun z ↦ ∏ j : Fin m, g j (fun r ↦ z (j, r)) from funext fun z ↦ by
        dsimp only [g]; rw [bampourasE_def, bampourasE_def, star_prod, Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_mem, Finset.univ_inter],
    integral_fin_prod_torusHaar (𝕜 := ℂ) m N g]; simp_rw [hfactor]
  by_cases hS : S₁ = S₂
  · subst hS; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hS h).elim]
    obtain ⟨j, hj⟩ := not_forall.mp (mt Finset.ext hS)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ (hj h).elim)

/-- Exact duality pairing $\langle F_t, \phi_t \rangle = 1 + t^2$ (as `⟪ϕ_t, F_t⟫_ℂ` in Lean's
conjugate-first inner-product convention). -/
theorem inner_bampourasPhitHardy_bampourasFtHardy (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (t η : ℝ) :
    ⟪bampourasPhitHardy m N t, bampourasFtHardy m N t η⟫_ℂ = ((1 + t ^ 2 : ℝ) : ℂ) := by
  let e₀ := bampourasEHardy m N ∅; let e₁ := bampourasEHardy m N Finset.univ
  let fC : C(Fin m × Fin N → Circle, ℂ) := ⟨bampourasF m N, continuous_bampourasF m N⟩ ^ 2
  let fsq : HardySpace (Fin m × Fin N) :=
    ⟨ContinuousMap.toLp 2 (torusHaar (Fin m × Fin N)) ℂ fC, bampourasFSq_mem_hardyLp m N 2⟩
  have hphi : bampourasPhitHardy m N t = ((1 - t ^ 2 : ℝ) : ℂ) • e₀ + (t : ℂ) • e₁ := by
    apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_smul, e₀, e₁]
    rw [bampourasPhitHardy_def, continuousMap_bampourasPhit_eq, map_add, map_smul, map_smul,
      bampourasEHardy_def, bampourasEHardy_def]
  have hFt : bampourasFtHardy m N t η =
      e₀ + (2 * (t : ℂ)) • e₁ + (((1 - η) * t ^ 2 : ℝ) : ℂ) • fsq := by
    apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_smul, e₀, e₁]
    rw [bampourasFtHardy_def, continuousMap_bampourasFt_eq, map_add, map_add, map_smul, map_smul,
      bampourasEHardy_def, bampourasEHardy_def]
  have hne : (∅ : Finset (Fin m)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty (⟨0, hm⟩ : Fin m) (h ▸ Finset.mem_univ _)
  have he := orthonormal_iff_ite.mp (orthonormal_bampourasEHardy m N hN)
  have h02 : ⟪e₀, fsq⟫_ℂ = 0 :=
    (inner_bampourasEHardy_toLp ∅ fC).trans (by simpa [fC] using integral_bampourasF_sq m N hm)
  have h12 : ⟪e₁, fsq⟫_ℂ = 0 := (inner_bampourasEHardy_toLp Finset.univ fC).trans <| by
    rw [show (fun z ↦ star (bampourasE m N Finset.univ z) * fC z) = fun z ↦ bampourasF m N z *
        ((‖bampourasF m N z‖ ^ 2 : ℝ) : ℂ) from funext fun z ↦ by
      simp only [fC, bampourasE_univ, ContinuousMap.pow_apply, ContinuousMap.coe_mk,
        ofReal_norm_sq]; ring, integral_bampourasF_mul_norm_sq m N hm]
  rw [hphi, hFt]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h02, h12, show ⟪e₀, e₀⟫_ℂ = 1 from by simpa using he ∅ ∅,
    show ⟪e₁, e₁⟫_ℂ = 1 from by simpa using he Finset.univ Finset.univ,
    show ⟪e₀, e₁⟫_ℂ = 0 from by simpa [hne] using he ∅ Finset.univ,
    show ⟪e₁, e₀⟫_ℂ = 0 from by simpa [hne.symm] using he Finset.univ ∅,
    mul_zero, mul_one, add_zero, zero_add]; push_cast; ring

/-! ### 4. Exact Hankel Block Decomposition -/

private noncomputable def blockUnitCoeff (N : ℕ) (γ : Fin N →₀ ℕ) : ℂ :=
  if ∃ r : Fin N, γ = Finsupp.single r 1 then (Real.sqrt (N : ℝ) : ℂ)⁻¹ else 0

private noncomputable def blockZeroCoeff {N : ℕ} (γ : Fin N →₀ ℕ) : ℂ := if γ = 0 then 1 else 0

private lemma torusFourierCoeff_bampourasL_nat (N : ℕ) (γ : Fin N →₀ ℕ) :
    torusFourierCoeff (bampourasL N) (natFinsuppToInt (Fin N) γ) = blockUnitCoeff N γ := by
  rw [torusFourierCoeff_bampourasL]
  have hiff : (∃ r : Fin N, natFinsuppToInt (Fin N) γ = Finsupp.single r (1 : ℤ)) ↔
      ∃ r : Fin N, γ = Finsupp.single r 1 := exists_congr fun r ↦ by
    rw [show Finsupp.single r (1 : ℤ) = natFinsuppToInt (Fin N) (Finsupp.single r 1) from
        Finsupp.ext fun s ↦ by
          simp only [natFinsuppToInt_apply, Finsupp.single_apply]; split_ifs <;> simp,
      (natFinsuppToInt (Fin N)).injective.eq_iff]
  dsimp [blockUnitCoeff]; simp only [hiff]

private lemma blockSlice_int_eq_zero_iff {m N : ℕ} (α : Fin m × Fin N →₀ ℕ) (j : Fin m) :
    blockSlice (natFinsuppToInt (Fin m × Fin N) α) j = 0 ↔ blockSlice α j = 0 := by
  rw [← natFinsuppToInt_blockSlice, ← natFinsuppToInt_zero (Fin N),
    (natFinsuppToInt (Fin N)).injective.eq_iff]

private lemma inner_hardyBasis_bampourasEHardy (m N : ℕ) (S : Finset (Fin m))
    (α : Fin m × Fin N →₀ ℕ) :
    ⟪hardyBasis (Fin m × Fin N) α, bampourasEHardy m N S⟫_ℂ = ∏ j : Fin m,
      if j ∈ S then blockUnitCoeff N (blockSlice α j) else blockZeroCoeff (blockSlice α j) := by
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, lpFourierCoeff_def,
    torusFourierCoeff_congr_ae (coeFn_bampourasEHardy m N S), torusFourierCoeff_bampourasE]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simp [hj, ← natFinsuppToInt_blockSlice, torusFourierCoeff_bampourasL_nat]
  · simp [hj, blockSlice_int_eq_zero_iff, blockZeroCoeff]

private lemma inner_bampourasEHardy_hardyBasis (m N : ℕ) (S : Finset (Fin m))
    (β : Fin m × Fin N →₀ ℕ) :
    ⟪bampourasEHardy m N S, hardyBasis (Fin m × Fin N) β⟫_ℂ = ∏ j : Fin m,
      if j ∈ S then blockUnitCoeff N (blockSlice β j) else blockZeroCoeff (blockSlice β j) := by
  rw [← inner_conj_symm, inner_hardyBasis_bampourasEHardy, ← Complex.star_def, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [hj, blockUnitCoeff, blockZeroCoeff]; split_ifs <;> simp

private lemma single_ne_zero_nat {N : ℕ} (r : Fin N) : Finsupp.single r (1 : ℕ) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun f : Fin N →₀ ℕ ↦ f r) h0; simp at this

private lemma blockUnitCoeff_add {N : ℕ} (u v : Fin N →₀ ℕ) :
    blockUnitCoeff N (u + v) =
      blockZeroCoeff u * blockUnitCoeff N v + blockUnitCoeff N u * blockZeroCoeff v := by
  classical
  dsimp [blockUnitCoeff, blockZeroCoeff]; by_cases huv : ∃ r : Fin N, u + v = Finsupp.single r 1
  · obtain ⟨r, hr⟩ := huv
    have hother (s : Fin N) (hs : s ≠ r) : u s = 0 ∧ v s = 0 := by
      have := congrArg (fun f : Fin N →₀ ℕ ↦ f s) hr
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hs] at this; omega
    have hsum := congrArg (fun f : Fin N →₀ ℕ ↦ f r) hr
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hsum
    have h0 : ¬∃ s : Fin N, (0 : Fin N →₀ ℕ) = Finsupp.single s 1 :=
      fun ⟨s, hs⟩ ↦ single_ne_zero_nat s hs.symm
    have h1 : ∃ s : Fin N, Finsupp.single r (1 : ℕ) = Finsupp.single s 1 := ⟨r, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨r, hr⟩).elim]
    rcases Nat.add_eq_one_iff.mp hsum with ⟨hu0, _⟩ | ⟨_, hv0⟩
    · have hu : u = 0 := Finsupp.ext fun s ↦ if hs : s = r then hs ▸ hu0 else (hother s hs).1
      have hv : v = Finsupp.single r 1 := by rw [← zero_add v, ← hu, hr]
      simp [hu, hv, h0, h1, single_ne_zero_nat r]
    · have hv : v = 0 := Finsupp.ext fun s ↦ if hs : s = r then hs ▸ hv0 else (hother s hs).2
      have hu : u = Finsupp.single r 1 := by rw [← add_zero u, ← hv, hr]
      simp [hu, hv, h0, h1, single_ne_zero_nat r]
  · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim]; split_ifs <;> simp_all

private lemma hankelOfLInf_one_eq_rankOne (m N : ℕ) :
    hankelOfLInf (Fin m × Fin N) (ContinuousMap.toLp ∞ (torusHaar (Fin m × Fin N)) ℂ 1) =
      InnerProductSpace.rankOne ℂ (bampourasEHardy m N ∅) (bampourasEHardy m N ∅) := by
  classical
  refine HilbertBasis.ext_inner_apply (hardyBasis (Fin m × Fin N))
    (hardyBasis (Fin m × Fin N)) fun α β ↦ ?_
  rw [inner_hankelOfLInf_hardyBasis, lpFourierCoeff_def, torusFourierCoeff_congr_ae
      (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ 1), torusFourierCoeff_def]
  simp_rw [ContinuousMap.one_apply, mul_one, ← PontryaginDual.toContinuousMap_apply,
    star_torusChar_eq]
  rw [integral_torusChar_eq_ite, InnerProductSpace.inner_right_rankOne_apply,
    inner_hardyBasis_bampourasEHardy m N ∅ α, inner_bampourasEHardy_hardyBasis m N ∅ β]
  have hprod0 (γ : Fin m × Fin N →₀ ℕ) : (∏ j : Fin m, if j ∈ (∅ : Finset (Fin m)) then
      blockUnitCoeff N (blockSlice γ j) else blockZeroCoeff (blockSlice γ j)) =
      if γ = 0 then 1 else 0 := by
    simp only [Finset.notMem_empty, ↓reduceIte, blockZeroCoeff]; by_cases hγ : γ = 0
    · subst hγ; simp [show ∀ j, blockSlice (0 : Fin m × Fin N →₀ ℕ) j = 0 from fun _ ↦
        by ext; rfl]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hγ h).elim]
      obtain ⟨j, hj⟩ : ∃ j : Fin m, blockSlice γ j ≠ 0 := not_forall.mp fun h ↦ hγ <|
        Finsupp.ext fun ⟨j, r⟩ ↦ congrArg (fun f : Fin N →₀ ℕ ↦ f r) (h j)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ (hj h).elim)
  rw [hprod0 α, hprod0 β]
  by_cases hαβ : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := hαβ; simp
  · have hne : -natFinsuppToInt (Fin m × Fin N) (α + β) ≠ 0 := fun h ↦ hαβ <| by
      rwa [neg_eq_zero, ← natFinsuppToInt_zero (Fin m × Fin N),
        (natFinsuppToInt (Fin m × Fin N)).injective.eq_iff, add_eq_zero] at h
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    rcases not_and_or.mp hαβ with h | h <;> simp [h]

private lemma hankelOfLInf_bampourasF_eq_sum_rankOne (m N : ℕ) :
    hankelOfLInf (Fin m × Fin N) (ContinuousMap.toLp ∞ (torusHaar (Fin m × Fin N)) ℂ
        ⟨bampourasF m N, continuous_bampourasF m N⟩) =
      ∑ S : Finset (Fin m),
        InnerProductSpace.rankOne ℂ (bampourasEHardy m N Sᶜ) (bampourasEHardy m N S) := by
  classical
  refine HilbertBasis.ext_inner_apply (hardyBasis (Fin m × Fin N))
    (hardyBasis (Fin m × Fin N)) fun α β ↦ ?_
  rw [inner_hankelOfLInf_hardyBasis, lpFourierCoeff_def,
    torusFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ _),
    show ⇑(⟨bampourasF m N, continuous_bampourasF m N⟩ : C(Fin m × Fin N → Circle, ℂ)) =
      bampourasE m N Finset.univ from funext fun z ↦ (bampourasE_univ m N z).symm,
    torusFourierCoeff_bampourasE, show (∏ j : Fin m, if j ∈ (Finset.univ : Finset (Fin m)) then
      torusFourierCoeff (bampourasL N) (blockSlice (natFinsuppToInt (Fin m × Fin N) (α + β)) j)
      else _) = ∏ j : Fin m, (blockZeroCoeff (blockSlice α j) * blockUnitCoeff N (blockSlice β j)
        + blockUnitCoeff N (blockSlice α j) * blockZeroCoeff (blockSlice β j)) from
      Finset.prod_congr rfl fun j _ ↦ by rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ
        j)).elim, ← natFinsuppToInt_blockSlice, torusFourierCoeff_bampourasL_nat, blockSlice_add,
        blockUnitCoeff_add]]
  simp_rw [sum_apply, inner_sum, InnerProductSpace.inner_right_rankOne_apply,
    inner_hardyBasis_bampourasEHardy m N _ α, inner_bampourasEHardy_hardyBasis m N _ β]
  rw [show (∑ S : Finset (Fin m), (∏ j : Fin m, if j ∈ Sᶜ then blockUnitCoeff N (blockSlice α j)
      else blockZeroCoeff (blockSlice α j)) * (∏ j : Fin m, if j ∈ S then blockUnitCoeff N
      (blockSlice β j) else blockZeroCoeff (blockSlice β j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ j ∈ S, blockZeroCoeff (blockSlice α j) * blockUnitCoeff N (blockSlice β j)) *
        (∏ j ∈ Finset.univ \ S,
          blockUnitCoeff N (blockSlice α j) * blockZeroCoeff (blockSlice β j)) from by
      rw [Finset.powerset_univ]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ S),
        mul_comm (∏ j ∈ Finset.univ \ S, _), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1 <;> rw [← Finset.prod_mul_distrib] <;>
        exact Finset.prod_congr rfl fun j hj ↦ by simp_all, ← Finset.prod_add]

/-- Exact finite-rank decomposition of the Hankel operator $\Ha_{\phi_t}$ on
$H^2(\mathbb{T}^{mN})$:
$$\Ha_{\phi_t} = (1 - t^2)\, |e_\emptyset\rangle\langle e_\emptyset| +
t \sum_{S \subseteq \{1,\dots,m\}} |e_{S^c}\rangle\langle e_S|.$$ -/
theorem hankelOfLInf_bampourasPhit_eq_sum_rankOne (m N : ℕ) (t : ℝ) :
    hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t) =
      ((1 - t ^ 2 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (bampourasEHardy m N ∅) (bampourasEHardy m N ∅) +
        (t : ℂ) • ∑ S : Finset (Fin m),
          InnerProductSpace.rankOne ℂ (bampourasEHardy m N Sᶜ) (bampourasEHardy m N S) := by
  have hsym : bampourasPhitLInf m N t = ((1 - t ^ 2 : ℝ) : ℂ) • ContinuousMap.toLp ∞
      (torusHaar (Fin m × Fin N)) ℂ 1 + (t : ℂ) • ContinuousMap.toLp ∞
      (torusHaar (Fin m × Fin N)) ℂ ⟨bampourasF m N, continuous_bampourasF m N⟩ := by
    rw [bampourasPhitLInf_def, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext z; simp [bampourasPhit_def]
  rw [hsym, map_add, map_smul, map_smul, hankelOfLInf_one_eq_rankOne m N,
    hankelOfLInf_bampourasF_eq_sum_rankOne m N]

/-! ### 5. Schmidt Diagonalization and Exact Schatten $p$-Norm -/

private lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m :=
  (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hm)

private lemma schatten_rhs_nonneg {m : ℕ} (hm : 1 ≤ m) {t p : ℝ} (ht : 0 < t) :
    0 ≤ 1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p := by
  have : (2 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast two_le_two_pow hm
  positivity

private lemma block2x2_schmidt_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e₀ e₁ : E) (t : ℝ) (c : ℂ) (hc_star : (starRingEnd ℂ) c = c)
    (hc2 : c * c = (1 + (t : ℂ) ^ 2)⁻¹) :
    ((1 - t ^ 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀ +
        (t : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₀ +
        (t : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₁ =
      (1 : ℂ) • InnerProductSpace.rankOne ℂ (c • (e₀ + (t : ℂ) • e₁))
          (c • (e₀ + (t : ℂ) • e₁)) +
        ((-(t ^ 2) : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (c • ((t : ℂ) • e₀ - e₁))
          (c • ((t : ℂ) • e₀ - e₁)) := by
  have hne : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have hcc : c * c * (1 + (t : ℂ) ^ 2) = 1 := by rw [hc2, inv_mul_cancel₀ hne]
  ext x; simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_add_left, inner_sub_left, hc_star, Complex.conj_ofReal, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [show (1 : ℂ) • (c * (⟪e₀, x⟫_ℂ + (t : ℂ) * ⟪e₁, x⟫_ℂ)) • (c • (e₀ + (t : ℂ) • e₁)) +
      (-(t : ℂ) ^ 2) • (c * ((t : ℂ) * ⟪e₀, x⟫_ℂ - ⟪e₁, x⟫_ℂ)) • (c • ((t : ℂ) • e₀ - e₁)) =
      (c * c * (1 + (t : ℂ) ^ 2) * ((1 - (t : ℂ) ^ 2) * ⟪e₀, x⟫_ℂ + (t : ℂ) * ⟪e₁, x⟫_ℂ)) • e₀ +
      (c * c * (1 + (t : ℂ) ^ 2) * ((t : ℂ) * ⟪e₀, x⟫_ℂ)) • e₁ by module, hcc]; module

private lemma orthonormal_fin2_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : Type*} (u₁ u₂ : H) (g : α → H) (f : Fin 2 ⊕ α → H)
    (hf0 : f (Sum.inl 0) = u₁) (hf1 : f (Sum.inl 1) = u₂) (hfr : ∀ s, f (Sum.inr s) = g s)
    (hu11 : ⟪u₁, u₁⟫_ℂ = 1) (hu22 : ⟪u₂, u₂⟫_ℂ = 1) (hu12 : ⟪u₁, u₂⟫_ℂ = 0)
    (hg : Orthonormal ℂ g) (h1g : ∀ s, ⟪u₁, g s⟫_ℂ = 0) (h2g : ∀ s, ⟪u₂, g s⟫_ℂ = 0) :
    Orthonormal ℂ f := by
  classical
  rw [orthonormal_iff_ite]
  have hu21 : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hu12, map_zero]
  rintro (k₁ | s₁) (k₂ | s₂)
  · fin_cases k₁ <;> fin_cases k₂ <;> [simpa [hf0] using hu11; simp [hf0, hf1, hu12];
      simp [hf0, hf1, hu21]; simpa [hf1] using hu22]
  · fin_cases k₁ <;> simp [hf0, hf1, hfr, h1g, h2g]
  · fin_cases k₂ <;> [simpa [hf0, hfr] using congrArg star (h1g s₁);
      simpa [hf1, hfr] using congrArg star (h2g s₁)]
  · simpa [hfr] using orthonormal_iff_ite.mp hg s₁ s₂

private lemma gauge_schatten_hankelBlock {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ} (e : Finset (Fin m) → H)
    (he : Orthonormal ℂ e) (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
        (((1 - t ^ 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (e ∅) (e ∅) +
          (t : ℂ) • ∑ S : Finset (Fin m), InnerProductSpace.rankOne ℂ (e Sᶜ) (e S)) =
      ENNReal.ofReal ((1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (1 / p)) := by
  classical
  let e₀ := e ∅; let e₁ := e Finset.univ
  have ho := orthonormal_iff_ite.mp he
  have hne01 : (∅ : Finset (Fin m)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty (⟨0, hm⟩ : Fin m) (h ▸ Finset.mem_univ _)
  let c : ℂ := ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ); let tC : ℂ := (t : ℂ)
  let u₁ : H := c • (e₀ + tC • e₁); let u₂ : H := c • (tC • e₀ - e₁)
  have hc2 : c * c = (1 + tC ^ 2)⁻¹ := by
    dsimp [c, tC]; rw [← Complex.ofReal_mul, one_div_mul_one_div,
      Real.mul_self_sqrt (by positivity), one_div, Complex.ofReal_inv]; push_cast; rfl
  have hne_c : (1 + tC ^ 2) ≠ 0 := by
    dsimp [tC]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have hc_star : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have htC_star : (starRingEnd ℂ) tC = tC := Complex.conj_ofReal _
  have hu11 : ⟪u₁, u₁⟫_ℂ = 1 := by
    simp only [u₁, e₀, e₁, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hc_star, htC_star, ho, hne01, hne01.symm, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    exact (by ring : _ = (c * c) * (1 + tC ^ 2)).trans (by rw [hc2, inv_mul_cancel₀ hne_c])
  have hu22 : ⟪u₂, u₂⟫_ℂ = 1 := by
    simp only [u₂, e₀, e₁, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hc_star, htC_star, ho, hne01, hne01.symm, ↓reduceIte, mul_zero, sub_zero, zero_sub, mul_one]
    exact (by ring : _ = (c * c) * (1 + tC ^ 2)).trans (by rw [hc2, inv_mul_cancel₀ hne_c])
  have hu12 : ⟪u₁, u₂⟫_ℂ = 0 := by
    simp only [u₁, u₂, e₀, e₁, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hc_star, htC_star, ho, hne01, hne01.symm, ↓reduceIte]; ring
  let midSet : Finset (Finset (Fin m)) := Finset.univ.filter fun S ↦ S ≠ ∅ ∧ S ≠ Finset.univ
  have hcard_mid : midSet.card = 2 ^ m - 2 := by
    rw [show midSet = Finset.univ \ {∅, Finset.univ} from by ext S; simp [midSet],
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, Finset.card_pair hne01]
  let ιSch := Fin 2 ⊕ ↥midSet
  let eSch : ιSch → H := fun | Sum.inl 0 => u₁ | Sum.inl 1 => u₂ | Sum.inr S => e S.1
  let fSch : ιSch → H := fun | Sum.inl 0 => u₁ | Sum.inl 1 => u₂ | Sum.inr S => e S.1ᶜ
  let coeffSch : ιSch → ℂ := fun
    | Sum.inl 0 => 1 | Sum.inl 1 => ((-(t ^ 2) : ℝ) : ℂ) | Sum.inr _ => (t : ℂ)
  have hu_orth (S : Finset (Fin m)) (hS : S ≠ ∅ ∧ S ≠ Finset.univ) :
      ⟪u₁, e S⟫_ℂ = 0 ∧ ⟪u₂, e S⟫_ℂ = 0 :=
    ⟨by simp [u₁, e₀, e₁, inner_smul_left, inner_add_left, ho, hS.1.symm, hS.2.symm],
     by simp [u₂, e₀, e₁, inner_smul_left, inner_sub_left, ho, hS.1.symm, hS.2.symm]⟩
  have hmS (S : ↥midSet) := (Finset.mem_filter.mp S.2).2
  have hcS (S : ↥midSet) : S.1ᶜ ≠ ∅ ∧ S.1ᶜ ≠ Finset.univ :=
    ⟨fun h ↦ (hmS S).2 (by simpa using congrArg compl h),
     fun h ↦ (hmS S).1 (by simpa using congrArg compl h)⟩
  have heSch : Orthonormal ℂ eSch := orthonormal_fin2_sum u₁ u₂ (fun S : ↥midSet ↦ e S.1) eSch
    rfl rfl (fun _ ↦ rfl) hu11 hu22 hu12 (he.comp Subtype.val Subtype.coe_injective)
    (fun S ↦ (hu_orth S.1 (hmS S)).1) (fun S ↦ (hu_orth S.1 (hmS S)).2)
  have hfSch : Orthonormal ℂ fSch := orthonormal_fin2_sum u₁ u₂ (fun S : ↥midSet ↦ e S.1ᶜ) fSch
    rfl rfl (fun _ ↦ rfl) hu11 hu22 hu12
    (he.comp (fun S : ↥midSet ↦ S.1ᶜ) (compl_injective.comp Subtype.coe_injective))
    (fun S ↦ (hu_orth S.1ᶜ (hcS S)).1) (fun S ↦ (hu_orth S.1ᶜ (hcS S)).2)
  have hT : ((1 - t ^ 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (e ∅) (e ∅) +
        (t : ℂ) • ∑ S : Finset (Fin m), InnerProductSpace.rankOne ℂ (e Sᶜ) (e S) =
      ∑ i : ιSch, coeffSch i • InnerProductSpace.rankOne ℂ (fSch i) (eSch i) := by
    have hsplit : (∑ S : Finset (Fin m), InnerProductSpace.rankOne ℂ (e Sᶜ) (e S)) =
        InnerProductSpace.rankOne ℂ e₁ e₀ + InnerProductSpace.rankOne ℂ e₀ e₁ +
          ∑ S : ↥midSet, InnerProductSpace.rankOne ℂ (e S.1ᶜ) (e S.1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩)]
      dsimp [e₀, e₁]; rw [Finset.compl_empty, Finset.compl_univ, show ((Finset.univ :
        Finset (Finset (Fin m))).erase ∅).erase Finset.univ = midSet from by ext S; simp [midSet,
        and_comm], ← Finset.sum_attach midSet _, add_assoc]
    rw [hsplit, smul_add, smul_add, ← add_assoc, ← add_assoc, block2x2_schmidt_identity e₀ e₁ t c
      hc_star hc2, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.smul_sum]
  rw [hT, TauCeti.gauge_schatten_sum_rankOne p hp heSch hfSch coeffSch]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : ‖coeffSch (Sum.inl 1)‖ₑ ^ p = ENNReal.ofReal (t ^ (2 * p)) := by
    rw [← ofReal_norm, show coeffSch (Sum.inl 1) = ((-(t ^ 2) : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr (sq_nonneg t)), neg_neg,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg t) hp0.le, ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le]; simp [mul_comm]
  have h2 : (∑ S : ↥midSet, ‖coeffSch (Sum.inr S)‖ₑ ^ p) =
      ENNReal.ofReal (((2 : ℝ) ^ m - 2) * t ^ p) := by
    dsimp [coeffSch]; rw [Finset.sum_const, Finset.card_attach, hcard_mid, nsmul_eq_mul,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht.le, ENNReal.ofReal_rpow_of_nonneg
      ht.le hp0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_sub (two_le_two_pow hm)]; simp
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, show ‖coeffSch (Sum.inl 0)‖ₑ ^ p = 1 from by
      simp [coeffSch], h1, h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast two_le_two_pow hm)) (Real.rpow_nonneg ht.le _)),
    ENNReal.ofReal_rpow_of_nonneg (schatten_rhs_nonneg hm ht) (one_div_nonneg.mpr hp0.le)]

/-- Exact Schatten $p$-gauge of $\Ha_{\phi_t}$ on $H^2(\mathbb{T}^{mN})$ for $m \ge 1$, $N \ge 1$,
$t > 0$, and $p \ge 1$. -/
theorem gauge_schatten_hankelOfLInf_bampourasPhit (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
        (hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t)) =
      ENNReal.ofReal ((1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (1 / p)) := by
  rw [hankelOfLInf_bampourasPhit_eq_sum_rankOne m N t]
  exact gauge_schatten_hankelBlock _ (orthonormal_bampourasEHardy m N hN) hm ht hp

/-- Exact Schatten $p$-norm power identity
$\|\Ha_{\phi_t}\|_{S^p}^p = 1 + t^{2p} + (2^m - 2)t^p$ for $m \ge 1$, $N \ge 1$, $t > 0$,
and $p \ge 1$. -/
theorem gauge_schatten_hankelOfLInf_bampourasPhit_toReal_rpow (m N : ℕ) (hm : 1 ≤ m)
    (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 ≤ p) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
        (hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t))).toReal ^ p =
      1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p := by
  have hnonneg := schatten_rhs_nonneg hm ht (p := p)
  rw [gauge_schatten_hankelOfLInf_bampourasPhit m N hm hN ht hp, ENNReal.toReal_ofReal
      (Real.rpow_nonneg hnonneg _), ← Real.rpow_mul hnonneg,
    one_div_mul_cancel (zero_lt_one.trans_le hp).ne', Real.rpow_one]

/-- Exact Schatten $p$-norm of $\Ha_{\phi_t}$ on $H^2(\mathbb{T}^{mN})$:
$\|\Ha_{\phi_t}\|_{S^p} = (1 + t^{2p} + (2^m - 2)t^p)^{1/p}$. -/
theorem gauge_schatten_hankelOfLInf_bampourasPhit_toReal (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 ≤ p) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
        (hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t))).toReal =
      (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (1 / p) := by
  rw [gauge_schatten_hankelOfLInf_bampourasPhit m N hm hN ht hp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (schatten_rhs_nonneg hm ht) _)]

/-- For every $m \ge 1$, $N \ge 1$, $t > 0$, and $p \ge 1$, the Hankel operator $\Ha_{\phi_t}$
belongs to the Schatten $p$-class $S^p(H^2(\mathbb{T}^{mN}))$. -/
theorem isSchatten_hankelOfLInf_bampourasPhit (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.IsSchatten p hp (hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t)) := by
  refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply,
    gauge_schatten_hankelOfLInf_bampourasPhit m N hm hN ht hp]; exact ENNReal.ofReal_lt_top

end Papers.arxiv_2610_06728
