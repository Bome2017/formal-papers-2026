module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification (Theorem 2)

Formalizes Theorem 2 (`\label{thm:amplitude-amplification}`, Brassard–Høyer–Mosca–Tapp 2002 /
Grover 1996) of `arXiv:2603.16297` on finite-dimensional complex Hilbert spaces
`EuclideanSpace ℂ ι` using `Cslib.Quantum.ket` and `Cslib.Quantum.measureProb` from
`CslibFrontier.Foundations.Quantum.Measurement`.

## Main definitions

* `phaseFlip`: diagonal unitary negating amplitudes on a target set `S : Finset ι`.
* `reflectKet`: unitary reflection `2 |init⟩⟨init| - I` about a basis state `|init⟩`.
* `aaIterate`, `aaIterPow`: the Brassard–Høyer–Mosca–Tapp amplitude-amplification operator
  `Q = A (2 |init⟩⟨init| - I) A⁻¹ S_χ` and its `k`-fold iterate.

## Main results

* `aaIterate_pow_measureProb`: after `k` applications of `Q`, the target measurement probability is
  exactly `sin²((2k + 1) arcsin √a)`.
* `amplitude_amplification`: Theorem 2, achieving target
  measurement probability at least `max (1 - a) a` using `k = ⌊π / (4 arcsin √a)⌋ ≤ π / (4 √a)`
  applications of `Q` (hence `k + 1` applications of `A` and `k` of `A⁻¹`).
* `amplitude_amplification_of_decomp`: formulation directly matching the explicit orthogonal
  decomposition `A |0⟩ = √(1 - a) |ψ₀⟩ + √a |ψ₁⟩` stated in Section 2.2.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset Real Cslib.Quantum

section AmplitudeAmplification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal phase-flip unitary `S_χ` negating basis states in `target` and fixing `targetᶜ`. -/
@[expose] noncomputable def phaseFlip (target : Finset ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun x => (if x ∈ target then (-1 : ℂ) else 1) * ψ.ofLp x
  invFun ψ := WithLp.toLp 2 fun x => (if x ∈ target then (-1 : ℂ) else 1) * ψ.ofLp x
  map_add' ψ₁ ψ₂ := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv ψ := by
    ext x
    by_cases hx : x ∈ target <;> simp [hx]
  right_inv ψ := by
    ext x
    by_cases hx : x ∈ target <;> simp [hx]
  norm_map' ψ := by
    have hsq :
        ‖(WithLp.toLp 2 fun x => (if x ∈ target then (-1 : ℂ) else 1) * ψ.ofLp x :
            EuclideanSpace ℂ ι)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ target <;> simp [hx]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem phaseFlip_apply (target : Finset ι) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (phaseFlip target ψ).ofLp x = (if x ∈ target then (-1 : ℂ) else 1) * ψ.ofLp x := rfl

/-- Unitary reflection `2 |init⟩⟨init| - I` fixing `|init⟩` and negating its orthogonal
complement. -/
@[expose] noncomputable def reflectKet (init : ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun x => (if x = init then (1 : ℂ) else -1) * ψ.ofLp x
  invFun ψ := WithLp.toLp 2 fun x => (if x = init then (1 : ℂ) else -1) * ψ.ofLp x
  map_add' ψ₁ ψ₂ := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv ψ := by
    ext x
    by_cases hx : x = init <;> simp [hx]
  right_inv ψ := by
    ext x
    by_cases hx : x = init <;> simp [hx]
  norm_map' ψ := by
    have hsq :
        ‖(WithLp.toLp 2 fun x => (if x = init then (1 : ℂ) else -1) * ψ.ofLp x :
            EuclideanSpace ℂ ι)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = init <;> simp [hx]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem reflectKet_apply (init : ι) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (reflectKet init ψ).ofLp x = (if x = init then (1 : ℂ) else -1) * ψ.ofLp x := rfl

/-- The reflection `reflectKet init` equals `2 ⟨|init⟩, ψ⟩ |init⟩ - ψ`. -/
theorem reflectKet_eq_two_inner_smul_sub (init : ι) (ψ : EuclideanSpace ℂ ι) :
    reflectKet init ψ = ((2 : ℂ) * inner ℂ (ket init) ψ) • ket init - ψ := by
  have hinner : inner ℂ (ket init) ψ = ψ.ofLp init := by
    rw [PiLp.inner_apply]
    simp [ket_apply]
  rw [hinner]
  ext x
  simp only [reflectKet_apply, WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases hx : x = init
  · subst hx; simp; ring
  · simp [hx]

/-- The amplitude-amplification iterate `Q = A (2 |init⟩⟨init| - I) A⁻¹ S_χ`, using one call each
to `A` and `A⁻¹`. -/
@[expose] noncomputable def aaIterate (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  ((phaseFlip target).trans A.symm).trans ((reflectKet init).trans A)

/-- Repeated application of `aaIterate` for `k` rounds (using `k` calls to `A⁻¹` and `k` calls
to `A` beyond the initial `A |init⟩`). -/
@[expose] noncomputable def aaIterPow (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι) : ℕ → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι
  | 0, ψ => ψ
  | k + 1, ψ => aaIterate A init target (aaIterPow A init target k ψ)

/-- Orthogonal projection of `ψ` onto the span of basis states in `S`. -/
private noncomputable def subsetProj (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x => if x ∈ S then ψ.ofLp x else 0

private theorem inner_eq_measureProb_subsetProj (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ ψ (subsetProj S ψ) = (measureProb ψ S : ℂ) := by
  rw [PiLp.inner_apply, measureProb]
  push_cast
  have hsum :
      ∑ x : ι, inner ℂ (ψ.ofLp x) ((subsetProj S ψ).ofLp x) =
        ∑ x ∈ S, inner ℂ (ψ.ofLp x) ((subsetProj S ψ).ofLp x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    simp [subsetProj, hx]
  rw [hsum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [subsetProj, hx, ↓reduceIte, RCLike.inner_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private theorem subsetProj_add_compl (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    subsetProj Sᶜ ψ + subsetProj S ψ = ψ := by
  ext x
  by_cases hx : x ∈ S <;> simp [subsetProj, hx]

private theorem phaseFlip_subsetProj (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    phaseFlip S (subsetProj S ψ) = -subsetProj S ψ := by
  ext x
  by_cases hx : x ∈ S <;> simp [phaseFlip, subsetProj, hx]

private theorem phaseFlip_subsetProj_compl (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    phaseFlip S (subsetProj Sᶜ ψ) = subsetProj Sᶜ ψ := by
  ext x
  by_cases hx : x ∈ S <;> simp [phaseFlip, subsetProj, hx]

private theorem aaIterate_formula (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι) (v : EuclideanSpace ℂ ι) :
    aaIterate A init target v =
      ((2 : ℂ) * inner ℂ (A (ket init)) (phaseFlip target v)) • A (ket init) -
        phaseFlip target v := by
  have h1 : A (reflectKet init (A.symm (phaseFlip target v))) =
      ((2 : ℂ) * inner ℂ (ket init) (A.symm (phaseFlip target v))) • A (ket init) -
        phaseFlip target v := by
    rw [reflectKet_eq_two_inner_smul_sub, map_sub, map_smul, A.apply_symm_apply]
  have h2 : inner ℂ (ket init) (A.symm (phaseFlip target v)) =
      inner ℂ (A (ket init)) (phaseFlip target v) := by
    rw [← A.inner_map_map, A.apply_symm_apply]
  simpa [aaIterate, h2] using h1

omit [DecidableEq ι] in
private theorem measureProb_le_one_of_norm_eq_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (target : Finset ι) : measureProb ψ target ≤ 1 := by
  have h := measureProb_le_measureProb_univ ψ target
  rwa [measureProb_univ, hψ, one_pow] at h

/-- Exact state after `k` amplitude-amplification iterations when `0 < a < 1`. -/
private theorem aaIterPow_eq_of_lt_one (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι)
    (ha0 : 0 < measureProb (A (ket init)) target)
    (ha1 : measureProb (A (ket init)) target < 1) :
    let ψ := A (ket init)
    let a := measureProb ψ target
    let θ := Real.arcsin (Real.sqrt a)
    let ψ₀ := (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) • subsetProj targetᶜ ψ
    let ψ₁ := (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • subsetProj target ψ
    ∀ k : ℕ,
      aaIterPow A init target k ψ =
        (Real.cos ((2 * (k : ℝ) + 1) * θ) : ℂ) • ψ₀ +
          (Real.sin ((2 * (k : ℝ) + 1) * θ) : ℂ) • ψ₁ := by
  intro ψ a θ ψ₀ ψ₁
  have hnorm : ‖ψ‖ = 1 := by simp [ψ, norm_ket]
  have hcompl : measureProb ψ targetᶜ = 1 - a := by
    rw [measureProb_compl, hnorm, one_pow]
  have hs : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (by rw [Real.sqrt_le_one]; exact ha1.le)
  have hc : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha0.le]
  have hψ_decomp : ψ = (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁ := by
    have h0 : (Real.cos θ : ℂ) • ψ₀ = subsetProj targetᶜ ψ := by
      simp only [ψ₀, hc, smul_smul, Complex.ofReal_inv]
      have hne : (Real.sqrt (1 - a) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    have h1 : (Real.sin θ : ℂ) • ψ₁ = subsetProj target ψ := by
      simp only [ψ₁, hs, smul_smul, Complex.ofReal_inv]
      have hne : (Real.sqrt a : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr ha0).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    rw [h0, h1, subsetProj_add_compl]
  have hinner0 : inner ℂ ψ ψ₀ = (Real.cos θ : ℂ) := by
    rw [inner_smul_right, inner_eq_measureProb_subsetProj, hcompl, hc]
    have hpos : (0 : ℝ) < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (Real.sqrt (1 - a) : ℂ) * (Real.sqrt (1 - a) : ℂ) = ((1 - a : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    have hne : (Real.sqrt (1 - a) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    calc
      (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)
        = (Real.sqrt (1 - a) : ℂ)⁻¹ * ((Real.sqrt (1 - a) : ℂ) * (Real.sqrt (1 - a) : ℂ)) := by
            rw [Complex.ofReal_inv, hsq]
      _ = (Real.sqrt (1 - a) : ℂ) := by field_simp [hne]
  have hinner1 : inner ℂ ψ ψ₁ = (Real.sin θ : ℂ) := by
    rw [inner_smul_right, inner_eq_measureProb_subsetProj, hs]
    have hpos : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt ha0.le
    have hne : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    calc
      (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (a : ℂ)
        = (Real.sqrt a : ℂ)⁻¹ * ((Real.sqrt a : ℂ) * (Real.sqrt a : ℂ)) := by
            rw [Complex.ofReal_inv, hsq]
      _ = (Real.sqrt a : ℂ) := by field_simp [hne]
  have hQ0 : aaIterate A init target ψ₀ =
      (Real.cos (2 * θ) : ℂ) • ψ₀ + (Real.sin (2 * θ) : ℂ) • ψ₁ := by
    have hflip : phaseFlip target ψ₀ = ψ₀ := by
      simp only [ψ₀, map_smul, phaseFlip_subsetProj_compl]
    rw [aaIterate_formula, hflip]
    change ((2 : ℂ) * inner ℂ ψ ψ₀) • ψ - ψ₀ = _
    rw [hinner0, hψ_decomp, smul_add, add_sub_right_comm]
    have hcoeff0 :
        (2 : ℂ) * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) - 1 = (Real.cos (2 * θ) : ℂ) := by
      have hr : 2 * Real.cos θ * Real.cos θ - 1 = Real.cos (2 * θ) := by
        rw [Real.cos_two_mul]; ring
      exact_mod_cast hr
    have hcoeff1 : (2 : ℂ) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = (Real.sin (2 * θ) : ℂ) := by
      have hr : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) := by
        rw [Real.sin_two_mul]; ring
      exact_mod_cast hr
    have h0 : ((2 : ℂ) * (Real.cos θ : ℂ)) • ((Real.cos θ : ℂ) • ψ₀) - ψ₀ =
        (Real.cos (2 * θ) : ℂ) • ψ₀ := by
      rw [smul_smul, ← hcoeff0, sub_smul, one_smul]
    have h1 : ((2 : ℂ) * (Real.cos θ : ℂ)) • ((Real.sin θ : ℂ) • ψ₁) =
        (Real.sin (2 * θ) : ℂ) • ψ₁ := by
      rw [smul_smul, hcoeff1]
    rw [h0, h1]
  have hQ1 : aaIterate A init target ψ₁ =
      (-(Real.sin (2 * θ) : ℂ)) • ψ₀ + (Real.cos (2 * θ) : ℂ) • ψ₁ := by
    have hflip : phaseFlip target ψ₁ = -ψ₁ := by
      simp only [ψ₁, map_smul, phaseFlip_subsetProj, smul_neg]
    rw [aaIterate_formula, hflip]
    change ((2 : ℂ) * inner ℂ ψ (-ψ₁)) • ψ - -ψ₁ = _
    rw [inner_neg_right, hinner1, hψ_decomp, sub_neg_eq_add, smul_add, add_assoc]
    have hcoeff0 :
        (2 : ℂ) * -(Real.sin θ : ℂ) * (Real.cos θ : ℂ) = -(Real.sin (2 * θ) : ℂ) := by
      have hr : 2 * -(Real.sin θ) * Real.cos θ = -(Real.sin (2 * θ)) := by
        rw [Real.sin_two_mul]; ring
      exact_mod_cast hr
    have hcoeff1 :
        (2 : ℂ) * -(Real.sin θ : ℂ) * (Real.sin θ : ℂ) + 1 = (Real.cos (2 * θ) : ℂ) := by
      have hr : 2 * -(Real.sin θ) * Real.sin θ + 1 = Real.cos (2 * θ) := by
        rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ]
      exact_mod_cast hr
    have h0 : ((2 : ℂ) * -(Real.sin θ : ℂ)) • ((Real.cos θ : ℂ) • ψ₀) =
        (-(Real.sin (2 * θ) : ℂ)) • ψ₀ := by
      rw [smul_smul, hcoeff0]
    have h1 : ((2 : ℂ) * -(Real.sin θ : ℂ)) • ((Real.sin θ : ℂ) • ψ₁) + ψ₁ =
        (Real.cos (2 * θ) : ℂ) • ψ₁ := by
      rw [smul_smul, ← hcoeff1, add_smul, one_smul]
    rw [h0, h1]
  intro k
  induction k with
  | zero =>
    simpa [aaIterPow] using hψ_decomp
  | succ k ih =>
    rw [aaIterPow, ih, map_add]
    set α := (2 * (k : ℝ) + 1) * θ
    have hm0 : aaIterate A init target ((Real.cos α : ℂ) • ψ₀) =
        (Real.cos α : ℂ) • aaIterate A init target ψ₀ := map_smul _ _ _
    have hm1 : aaIterate A init target ((Real.sin α : ℂ) • ψ₁) =
        (Real.sin α : ℂ) • aaIterate A init target ψ₁ := map_smul _ _ _
    rw [hm0, hm1, hQ0, hQ1]
    have hangle : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = α + 2 * θ := by
      push_cast; simp only [α]; ring
    have hcos :
        (Real.cos α : ℂ) * (Real.cos (2 * θ) : ℂ) +
          (Real.sin α : ℂ) * -(Real.sin (2 * θ) : ℂ) =
          (Real.cos (α + 2 * θ) : ℂ) := by
      have hr : Real.cos α * Real.cos (2 * θ) + Real.sin α * -(Real.sin (2 * θ)) =
          Real.cos (α + 2 * θ) := by rw [Real.cos_add]; ring
      exact_mod_cast hr
    have hsin :
        (Real.cos α : ℂ) * (Real.sin (2 * θ) : ℂ) +
          (Real.sin α : ℂ) * (Real.cos (2 * θ) : ℂ) =
          (Real.sin (α + 2 * θ) : ℂ) := by
      have hr : Real.cos α * Real.sin (2 * θ) + Real.sin α * Real.cos (2 * θ) =
          Real.sin (α + 2 * θ) := by rw [Real.sin_add]; ring
      exact_mod_cast hr
    rw [hangle, ← hcos, ← hsin]
    generalize ψ₀ = v₀
    generalize ψ₁ = v₁
    simp only [smul_add, smul_smul, add_smul]
    abel

/-- Exact target measurement probability after `k` applications of `aaIterate`:
`measureProb (Q^k (A |init⟩)) target = sin²((2k + 1) arcsin √a)`. -/
theorem aaIterate_pow_measureProb (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι) (ha0 : 0 < measureProb (A (ket init)) target) (k : ℕ) :
    measureProb (aaIterPow A init target k (A (ket init))) target =
      Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt (measureProb (A (ket init)) target))) ^
        2 := by
  set ψ := A (ket init)
  set a := measureProb ψ target
  have hnorm : ‖ψ‖ = 1 := by simp [ψ, norm_ket]
  have ha_le : a ≤ 1 := measureProb_le_one_of_norm_eq_one hnorm target
  rcases eq_or_lt_of_le ha_le with ha1 | ha1
  · -- Case `a = 1`: `ψ` is already supported on `target`, so `Q^k ψ = (-1)^k ψ` and `θ = π/2`.
    have hsupp : ∀ x, x ∉ target → ψ.ofLp x = 0 := fun x hx =>
      ofLp_eq_zero_of_measureProb_eq_one hnorm ha1 hx
    have hflip : phaseFlip target ψ = -ψ := by
      ext x
      by_cases hx : x ∈ target
      · simp [phaseFlip, hx]
      · simp [phaseFlip, hx, hsupp x hx]
    have hQ : aaIterate A init target ψ = -ψ := by
      rw [aaIterate_formula, hflip]
      change ((2 : ℂ) * inner ℂ ψ (-ψ)) • ψ - -ψ = -ψ
      rw [inner_neg_right, inner_self_eq_norm_sq_to_K, hnorm, sub_neg_eq_add]
      simp only [RCLike.ofReal_one, one_pow, mul_neg, mul_one, neg_smul, two_smul]
      abel
    have hpow : ∀ n : ℕ, aaIterPow A init target n ψ = ((-1 : ℂ) ^ n) • ψ := by
      intro n
      induction n with
      | zero => simp [aaIterPow]
      | succ n ih =>
        rw [aaIterPow, ih, map_smul, hQ, smul_neg, pow_succ, mul_neg, mul_one, neg_smul]
    rw [hpow k, measureProb_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
    change a = _
    rw [ha1, Real.sqrt_one, Real.arcsin_one]
    have harg : (2 * (k : ℝ) + 1) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by ring
    rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    exact hsq.symm
  · -- Case `0 < a < 1`.
    have hstate := aaIterPow_eq_of_lt_one A init target ha0 ha1 k
    rw [hstate, measureProb]
    set θ := Real.arcsin (Real.sqrt a)
    have hterm : ∀ x ∈ target,
        ‖((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℂ) •
            ((((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) • subsetProj targetᶜ ψ) +
          (Real.sin ((2 * (k : ℝ) + 1) * θ) : ℂ) •
            ((((Real.sqrt a)⁻¹ : ℝ) : ℂ) • subsetProj target ψ)).ofLp x‖ ^ 2 =
          (Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 / a) * ‖ψ.ofLp x‖ ^ 2 := by
      intro x hx
      have hnx : x ∉ targetᶜ := by simp [hx]
      simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul, subsetProj,
        hx, hnx, ↓reduceIte, mul_zero, zero_add]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, Real.sq_sqrt ha0.le,
        div_eq_mul_inv, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 / a) * a = _
    field_simp [ha0.ne']

/-- **Theorem 2 (`\label{thm:amplitude-amplification}`, Brassard–Høyer–Mosca–Tapp 2002)**:
given any measurement-free unitary algorithm `A` preparing `A |init⟩` with target success
probability `a = measureProb (A |init⟩) target > 0`, iterating `aaIterate A init target` for
`k = ⌊π / (4 arcsin √a)⌋` rounds uses `k ≤ π / (4 √a) = O(1 / √a)` applications of `A` and `A⁻¹`
and finds a target state with probability at least `max (1 - a) a`. -/
theorem amplitude_amplification (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι)
    (ha0 : 0 < measureProb (A (ket init)) target) :
    let a := measureProb (A (ket init)) target
    let k := ⌊Real.pi / (4 * Real.arcsin (Real.sqrt a))⌋₊
    max (1 - a) a ≤ measureProb (aaIterPow A init target k (A (ket init))) target ∧
      (k : ℝ) ≤ Real.pi / (4 * Real.sqrt a) := by
  intro a k
  have hnorm : ‖A (ket init)‖ = 1 := by simp [norm_ket]
  have ha1 : a ≤ 1 := measureProb_le_one_of_norm_eq_one hnorm target
  set θ := Real.arcsin (Real.sqrt a)
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsqrt_le : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; exact ha1
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hsqrt_pos
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_θ : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hsqrt_le
  have hcos_θ : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha0.le]
  have hsqrt_le_θ : Real.sqrt a ≤ θ := by
    rw [← hsin_θ]
    exact Real.sin_le hθ_pos.le
  have harcsin_pi4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  constructor
  · rw [aaIterate_pow_measureProb A init target ha0 k]
    change max (1 - a) a ≤ Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2
    by_cases hhalf : a ≤ 1 / 2
    · -- `0 < a ≤ 1 / 2`, so `0 < θ ≤ π / 4` and `max (1 - a) a = 1 - a`.
      have hmax : max (1 - a) a = 1 - a := max_eq_left (by linarith)
      rw [hmax]
      have hθ_le_pi4 : θ ≤ Real.pi / 4 := by
        rw [← harcsin_pi4]
        refine Real.arcsin_le_arcsin ?_
        have hsq : Real.sqrt a ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
          rw [Real.sq_sqrt ha0.le, div_pow, Real.sq_sqrt (by norm_num)]
          linarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      have hk_le : (k : ℝ) ≤ Real.pi / (4 * θ) :=
        Nat.floor_le (by positivity)
      have hk_gt : Real.pi / (4 * θ) - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one (Real.pi / (4 * θ))
        linarith
      have hupper : (2 * (k : ℝ) + 1) * θ ≤ Real.pi / 2 + θ := by
        have hmul : (k : ℝ) * θ ≤ Real.pi / 4 := by
          have h1 := mul_le_mul_of_nonneg_right hk_le hθ_pos.le
          have h4 : Real.pi / (4 * θ) * θ = Real.pi / 4 := by field_simp [hθ_pos.ne']
          linarith
        linarith
      have hlower : Real.pi / 2 - θ ≤ (2 * (k : ℝ) + 1) * θ := by
        have hmul : Real.pi / 4 - θ < (k : ℝ) * θ := by
          have h1 := mul_lt_mul_of_pos_right hk_gt hθ_pos
          have h4 : (Real.pi / (4 * θ) - 1) * θ = Real.pi / 4 - θ := by
            field_simp [hθ_pos.ne']
          linarith
        linarith
      set δ := (2 * (k : ℝ) + 1) * θ - Real.pi / 2
      have hδ_abs : |δ| ≤ θ := abs_le.mpr ⟨by simp only [δ]; linarith, by simp only [δ]; linarith⟩
      have hsin_eq : Real.sin ((2 * (k : ℝ) + 1) * θ) = Real.cos δ := by
        have : (2 * (k : ℝ) + 1) * θ = δ + Real.pi / 2 := by simp [δ]
        rw [this, Real.sin_add_pi_div_two]
      rw [hsin_eq, ← Real.cos_abs δ]
      have hcos_ge : Real.cos θ ≤ Real.cos |δ| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hδ_abs
      have hcos_nonneg : 0 ≤ Real.cos θ := by rw [hcos_θ]; exact Real.sqrt_nonneg _
      have hsq : Real.cos θ ^ 2 ≤ Real.cos |δ| ^ 2 :=
        pow_le_pow_left₀ hcos_nonneg hcos_ge 2
      rwa [hcos_θ, Real.sq_sqrt (by linarith)] at hsq
    · -- `1 / 2 < a ≤ 1`, so `θ > π / 4`, `k = 0`, and `max (1 - a) a = a`.
      push Not at hhalf
      have hmax : max (1 - a) a = a := max_eq_right (by linarith)
      rw [hmax]
      have hθ_gt_pi4 : Real.pi / 4 < θ := by
        rw [← harcsin_pi4]
        refine Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg 2]) ?_ hsqrt_le
        have hsq : (Real.sqrt 2 / 2) ^ 2 < Real.sqrt a ^ 2 := by
          rw [Real.sq_sqrt ha0.le, div_pow, Real.sq_sqrt (by norm_num)]
          linarith
        exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
      have hratio : Real.pi / (4 * θ) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hk0 : k = 0 := Nat.floor_eq_zero.mpr hratio
      rw [hk0]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hsin_θ]
      rw [Real.sq_sqrt ha0.le]
  · calc
      (k : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
      _ ≤ Real.pi / (4 * Real.sqrt a) := by
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_le_θ (by norm_num))

/-- Explicit-decomposition version of **Theorem 2**:
if `A |init⟩ = √(1 - a) |ψ₀⟩ + √a |ψ₁⟩` with unit `|ψ₀⟩` supported off `target` and unit `|ψ₁⟩`
supported on `target` (`0 < a ≤ 1`), then `measureProb (A |init⟩) target = a` and `aaIterPow`
finds a target state with probability at least `max (1 - a) a` in `⌊π / (4 arcsin √a)⌋ ≤ π / (4 √a)`
iterations. -/
theorem amplitude_amplification_of_decomp
    (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (init : ι) (target : Finset ι) {a : ℝ} (ha0 : 0 < a)
    {ψ₀ ψ₁ : EuclideanSpace ℂ ι} (hψ₁_norm : ‖ψ₁‖ = 1)
    (hψ₀_supp : ∀ x ∈ target, ψ₀.ofLp x = 0)
    (hψ₁_supp : ∀ x ∉ target, ψ₁.ofLp x = 0)
    (hdecomp : A (ket init) = (Real.sqrt (1 - a) : ℂ) • ψ₀ + (Real.sqrt a : ℂ) • ψ₁) :
    let k := ⌊Real.pi / (4 * Real.arcsin (Real.sqrt a))⌋₊
    max (1 - a) a ≤ measureProb (aaIterPow A init target k (A (ket init))) target ∧
      (k : ℝ) ≤ Real.pi / (4 * Real.sqrt a) := by
  have ha_eq : measureProb (A (ket init)) target = a := by
    rw [hdecomp, measureProb]
    have hterm : ∀ x ∈ target,
        ‖((Real.sqrt (1 - a) : ℂ) • ψ₀ + (Real.sqrt a : ℂ) • ψ₁).ofLp x‖ ^ 2 =
          a * ‖ψ₁.ofLp x‖ ^ 2 := by
      intro x hx
      simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul, hψ₀_supp x hx,
        mul_zero, zero_add]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha0.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 : ∑ x ∈ target, ‖ψ₁.ofLp x‖ ^ 2 = 1 := by
      have huniv : ∑ x : ι, ‖ψ₁.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hψ₁_norm, one_pow]
      rw [← huniv]
      refine Finset.sum_subset (Finset.subset_univ target) fun x _ hx => ?_
      simp [hψ₁_supp x hx]
    rw [hsum1, mul_one]
  simpa [ha_eq] using amplitude_amplification A init target (ha_eq.symm ▸ ha0)

/-- Non-degenerate witness for Theorem 2 (`amplitude_amplification`) on `Fin 4`: starting from the
uniform superposition prepared by the 2-qubit Walsh–Hadamard unitary (`a = 1 / 4`), one round
(`k = 1`) of amplitude amplification succeeds with probability `1 ≥ max (3 / 4) (1 / 4)`. -/
theorem amplitude_amplification_witness_fin4 :
    ∃ (A : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4)),
      measureProb (A (ket (0 : Fin 4))) {(0 : Fin 4)} = 1 / 4 ∧
        measureProb (aaIterPow A 0 {0} 1 (A (ket 0))) {0} = 1 := by
  let H2fun : EuclideanSpace ℂ (Fin 4) → EuclideanSpace ℂ (Fin 4) := fun ψ =>
    WithLp.toLp 2 fun i : Fin 4 =>
      (1 / 2 : ℂ) * match i with
      | ⟨0, _⟩ => ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2 + ψ.ofLp 3
      | ⟨1, _⟩ => ψ.ofLp 0 - ψ.ofLp 1 + ψ.ofLp 2 - ψ.ofLp 3
      | ⟨2, _⟩ => ψ.ofLp 0 + ψ.ofLp 1 - ψ.ofLp 2 - ψ.ofLp 3
      | ⟨3, _⟩ => ψ.ofLp 0 - ψ.ofLp 1 - ψ.ofLp 2 + ψ.ofLp 3
  have hH2_inv : ∀ ψ, H2fun (H2fun ψ) = ψ := by
    intro ψ
    ext i
    match i with
    | 0 | 1 | 2 | 3 =>
      simp only [H2fun, Fin.isValue]
      ring
  have hH2_norm : ∀ ψ, ‖H2fun ψ‖ = ‖ψ‖ := by
    intro ψ
    have hinner : inner ℂ (H2fun ψ) (H2fun ψ) = inner ℂ ψ ψ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [Fin.sum_univ_four, H2fun, RCLike.inner_apply, map_mul, map_add, map_sub,
        map_div₀, map_one, map_ofNat]
      ring
    have hsqC : ((‖H2fun ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner
    have hsq : ‖H2fun ψ‖ ^ 2 = ‖ψ‖ ^ 2 := Complex.ofReal_injective hsqC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let A : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    { toFun := H2fun
      invFun := H2fun
      map_add' := fun ψ₁ ψ₂ => by
        ext i
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [H2fun, WithLp.ofLp_add, Pi.add_apply, Fin.isValue]
          ring
      map_smul' := fun c ψ => by
        ext i
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [H2fun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.isValue]
          ring
      left_inv := hH2_inv
      right_inv := hH2_inv
      norm_map' := hH2_norm }
  have ha : measureProb (A (ket (0 : Fin 4))) {(0 : Fin 4)} = 1 / 4 := by
    have h0 : (A (ket (0 : Fin 4))).ofLp 0 = (1 / 2 : ℂ) := by
      change (1 / 2 : ℂ) * ((ket (0 : Fin 4)).ofLp 0 + (ket (0 : Fin 4)).ofLp 1 +
        (ket (0 : Fin 4)).ofLp 2 + (ket (0 : Fin 4)).ofLp 3) = (1 / 2 : ℂ)
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have h20 : (2 : Fin 4) ≠ 0 := by decide
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      simp [ket_apply, h10, h20, h30]
    rw [measureProb, Finset.sum_singleton, h0]
    norm_num
  refine ⟨A, ha, ?_⟩
  rw [aaIterate_pow_measureProb A 0 {0} (by rw [ha]; norm_num) 1, ha]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have harcsin_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hsqrt, harcsin_half]
  have harg : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by push_cast; ring
  rw [harg, Real.sin_pi_div_two, one_pow]

end AmplitudeAmplification

end Papers.arxiv_2603_16297
