module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_08117.Defs
public import Papers.arxiv_2606_08117.SemigroupGenerator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Normed

/-!
# Classification of Markovian Rebit Channels with a Markovian Affine Component

This module formalizes Section 2.2 of Berthier, Niebel, and Provenzi (`arXiv:2606.08117v1`) on
Markovian rebit channels `𝒞(t)` whose affine component `𝒞_𝔸(t)(v) = D(t) v + w(t)` is itself a
Markovian one-parameter semigroup:

* **Affine component and semigroup equations**: `MarkovianRebitChannel.affinePart`,
  `MarkovianRebitChannel.HasMarkovianAffineComponent`, the functional equations
  `lam₁_add_of_hasMarkovianAffine`, `lam₂_add_of_hasMarkovianAffine`,
  `w_add_of_hasMarkovianAffine`, and the exponential parameter representation
  `exists_neg_exp_of_hasMarkovianAffine`.
* **Proposition 1 (`prop1.1`)**: `classification_of_hasMarkovianAffineComponent`, proving that
  every Markovian rebit channel with a Markovian affine component is either (1) a unital
  depolarizing rotational channel `diag(e^{-a t}, e^{-a t}) R(ω t)` or (2) a fixed-frame
  conjugate `R₂(0)⁻¹ 𝒞_𝔸(t) R₂(0)` with exponential scalings and affine drift, together with
  explicit non-vacuity witnesses `exists_hasMarkovianAffineComponent_unital_rotational_witness`
  and `exists_hasMarkovianAffineComponent_nonunital_witness`.
* **Admissibility inequality and Remark 1 (`rem1.1`)**: `satisfiesChannelConstraints_exp_iff_adm`,
  the global `∀ t ≥ 0` equivalence `forall_satisfiesChannelConstraints_exp_iff_forall_adm`,
  the stationary-state necessity `stationary_mem_blochDisk_of_adm`, and the explicit
  non-sufficiency counterexample `exists_stationary_mem_blochDisk_not_adm` (`a₁ = 1/2`,
  `a₂ = 1/100`, `b₁ = 2/5`, `b₂ = 0`, `t = 10`).
* **Non-Markovian affine component counterexample**: `nonMarkovianAffineChannel` and
  `not_hasMarkovianAffineComponent_nonMarkovianAffineChannel`.

## Main declarations (in `Papers.arxiv_2606_08117`)

* `MarkovianRebitChannel.affinePart`, `MarkovianRebitChannel.HasMarkovianAffineComponent`
* `MarkovianRebitChannel.exists_neg_exp_of_hasMarkovianAffine`
* `MarkovianRebitChannel.classification_of_hasMarkovianAffineComponent`
* `exists_hasMarkovianAffineComponent_unital_rotational_witness`,
  `exists_hasMarkovianAffineComponent_nonunital_witness`
* `satisfiesChannelConstraints_exp_iff_adm`, `stationary_mem_blochDisk_of_adm`,
  `exists_stationary_mem_blochDisk_not_adm`,
  `forall_satisfiesChannelConstraints_exp_iff_forall_adm`
* `nonMarkovianAffineChannel`, `not_hasMarkovianAffineComponent_nonMarkovianAffineChannel`

## Source correspondence

* `arXiv:2606.08117v1`, Section 2.2 (`subsec:classmarkovian^2`): Proposition 1 (`prop1.1`),
  equations `eq:affineCaffineCA1`, `eq:affineCaffineCA2`, `eq:characters`, `eq:wMarkov`,
  `eq:wit`, `eq:adm`, Remark 1 (`rem1.1`, Figure 2), and the Section 2.2 counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Private analytic and geometric helpers -/

private lemma cauchy_eq_mul_of_continuousOn {f : ℝ → ℝ}
    (hadd : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t)
    (hcont : ContinuousOn f (Set.Ici 0)) :
    ∀ t : ℝ, 0 ≤ t → f t = f 1 * t := by
  have hf0 : f 0 = 0 := by
    have h0 := hadd (le_refl 0) (le_refl 0); rw [add_zero] at h0; linarith
  have hnat : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → f (n * x) = n * f x := by
    intro n x hx
    induction n with
    | zero => simp [hf0]
    | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
      push_cast; rw [add_mul, one_mul, hadd hk hx, ih]; ring
  have hrat : ∀ (p q : ℕ), q ≠ 0 → f ((p : ℝ) / q) = f 1 * ((p : ℝ) / q) := by
    intro p q hq
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have h1 := hnat q (div_nonneg (Nat.cast_nonneg p) hq_pos.le)
    rw [mul_div_cancel₀ _ hq_ne, show f (p : ℝ) = p * f 1 by simpa using hnat p zero_le_one] at h1
    have h3 : f ((p : ℝ) / q) = (p : ℝ) * f 1 / q :=
      mul_left_cancel₀ hq_ne (by rw [mul_div_cancel₀ _ hq_ne, ← h1])
    rw [h3]; ring
  intro t ht
  let r : ℕ → ℝ := fun n ↦ (Nat.floor (((n : ℝ) + 1) * t) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ t) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl := Nat.lt_floor_add_one (((n : ℝ) + 1) * t)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      dsimp [r]; rw [hcast, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; linarith
    · intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl := Nat.floor_le (mul_nonneg hn.le ht)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      dsimp [r]; rw [hcast, div_le_iff₀ hn]; linarith
  have hr_within : Filter.Tendsto r Filter.atTop (nhdsWithin t (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_tendsto
      (Filter.Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hfr : Filter.Tendsto (fun n ↦ f (r n)) Filter.atTop (nhds (f t)) :=
    (hcont t ht).tendsto.comp hr_within
  have hlin : Filter.Tendsto (fun n ↦ f 1 * r n) Filter.atTop (nhds (f 1 * t)) :=
    tendsto_const_nhds.mul hr_tendsto
  rw [show (fun n ↦ f (r n)) = fun n ↦ f 1 * r n from
    funext fun n ↦ hrat _ (n + 1) (Nat.succ_ne_zero n)] at hfr
  exact tendsto_nhds_unique hfr hlin

private lemma eq_zero_of_continuousOn_sin_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (hsin : ∀ t : ℝ, 0 ≤ t → Real.sin (f t) = 0) :
    ∀ t : ℝ, 0 ≤ t → f t = 0 := by
  intro t ht
  by_contra hne
  set y := min |f t| (Real.pi / 2)
  have hy_pos : 0 < y := lt_min (abs_pos.mpr hne) (by positivity)
  have hy_lt_pi : y < Real.pi := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  obtain ⟨u, hu, huy⟩ := intermediate_value_Icc (f := fun s ↦ |f s|) ht
    (continuous_abs.comp_continuousOn (hcont.mono Set.Icc_subset_Ici_self))
    (show y ∈ Set.Icc |f 0| |f t| by rw [hf0, abs_zero]; exact ⟨hy_pos.le, min_le_left _ _⟩)
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt_pi
  have hfu0 : Real.sin (f u) = 0 := hsin u hu.1
  rcases eq_or_eq_neg_of_abs_eq huy with h | h
  · rw [h] at hfu0; linarith
  · rw [h, Real.sin_neg] at hfu0; linarith

private lemma rotMat_eq_one_of_fixed_nonzero {α : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hfix : (rotMat α).toEuclideanLin v = v) :
    rotMat α = 1 := by
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hfix
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hfix
  simp only [toEuclideanLin_apply_zero, toEuclideanLin_apply_one, rotMat_zero_zero,
    rotMat_zero_one, rotMat_one_zero, rotMat_one_one] at h0 h1
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rw [← norm_sq_eq_coords]; exact pow_pos (norm_pos_iff.mpr hv) 2
  have ha : (Real.cos α - 1) * v 0 - Real.sin α * v 1 = 0 := by linarith
  have hb : Real.sin α * v 0 + (Real.cos α - 1) * v 1 = 0 := by linarith
  have hsum : ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    nlinarith
  have htrig : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 = 0 :=
    (mul_eq_zero.mp hsum).resolve_right hv_sq.ne'
  have hcos : Real.cos α = 1 := by nlinarith
  have hsin : Real.sin α = 0 := by nlinarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

private lemma exists_nonzero_mulVec_eq_zero_of_det_zero {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : G.det = 0) :
    ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ G *ᵥ x = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h0 : G 0 0 ≠ 0 ∨ G 0 1 ≠ 0
  · refine ⟨![G 0 1, -G 0 0], fun hx ↦ ?_, ?_⟩
    · rcases h0 with h | h
      · exact h (neg_eq_zero.mp (congrFun hx 1))
      · exact h (congrFun hx 0)
    · ext i; fin_cases i <;>
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  · push Not at h0; obtain ⟨h00, h01⟩ := h0
    by_cases h1 : G 1 0 ≠ 0 ∨ G 1 1 ≠ 0
    · refine ⟨![G 1 1, -G 1 0], fun hx ↦ ?_, ?_⟩
      · rcases h1 with h | h
        · exact h (neg_eq_zero.mp (congrFun hx 1))
        · exact h (congrFun hx 0)
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · push Not at h1; obtain ⟨h10, h11⟩ := h1
      refine ⟨![1, 0], fun hx ↦ one_ne_zero (congrFun hx 0), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]

section ExpFixedPoint

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma exp_smul_mulVec_eq_of_mulVec_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : A *ᵥ x = 0) (t : ℝ) :
    (NormedSpace.exp (t • A)) *ᵥ x = x := by
  ext i
  let φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M *ᵥ x) i
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
  have hcont : Continuous φ := by
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * x j
    rw [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
    fun_prop
  let φc : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := ⟨φ, hcont⟩
  let g : ℝ → ℝ := fun s ↦ φc (NormedSpace.exp (s • A))
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun u ↦ NormedSpace.exp (u • A))
        (NormedSpace.exp (s • A) * A) s := by
      simpa [mul_comm] using hasDerivAt_exp_smul_const A s
    have hcomp := φc.hasFDerivAt.comp_hasDerivAt s hexp
    have hzero : φc (NormedSpace.exp (s • A) * A) = 0 := by
      change ((NormedSpace.exp (s • A) * A) *ᵥ x) i = 0
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, Pi.zero_apply]
    rwa [hzero] at hcomp
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simpa [g, φc, φ] using hconst

end ExpFixedPoint

private lemma hasDerivWithinAt_neg_exp_mul (a : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
  simpa using hlin.exp.hasDerivWithinAt (s := Set.Ici 0)

private lemma drift_coord_of_exp {f : ℝ → ℝ} {a : ℝ} (ha_nn : 0 ≤ a)
    (hadd : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → f (s + t) = f s + Real.exp (-a * s) * f t)
    (hzero : a = 0 → ∀ t : ℝ, 0 ≤ t → f t = 0) :
    ∃ b : ℝ,
      HasDerivWithinAt f b (Set.Ici 0) 0 ∧
      (a = 0 → b = 0 ∧ ∀ t : ℝ, 0 ≤ t → f t = 0) ∧
      ∀ t : ℝ, 0 ≤ t → f t = (b / a) * (1 - Real.exp (-a * t)) := by
  by_cases ha0 : a = 0
  · refine ⟨0, ?_, fun _ ↦ ⟨rfl, hzero ha0⟩, fun t ht ↦ by simp [ha0, hzero ha0 t ht]⟩
    exact (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr
      (fun t ht ↦ hzero ha0 t ht) (hzero ha0 0 le_rfl)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hden_pos : 0 < 1 - Real.exp (-a) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)]
    set b := a * (f 1 / (1 - Real.exp (-a)))
    have hba : b / a = f 1 / (1 - Real.exp (-a)) := mul_div_cancel_left₀ _ ha0
    have hfeq : ∀ t : ℝ, 0 ≤ t → f t = (b / a) * (1 - Real.exp (-a * t)) := by
      intro t ht
      have h1 := hadd ht zero_le_one
      have h2 := hadd zero_le_one ht
      rw [add_comm 1 t, mul_one] at h2
      have hrel : (1 - Real.exp (-a)) * f t = f 1 * (1 - Real.exp (-a * t)) := by linarith
      rw [hba]
      exact mul_left_cancel₀ hden_pos.ne' (by rw [hrel]; field_simp [hden_pos.ne'])
    have hd : HasDerivWithinAt f b (Set.Ici 0) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-a * t)) a 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hlin.exp
      have h2 : HasDerivAt (fun t : ℝ ↦ (b / a) * (1 - Real.exp (-a * t))) b 0 := by
        simpa [div_mul_cancel₀ b ha0] using h1.const_mul (b / a)
      exact h2.hasDerivWithinAt.congr (fun t ht ↦ hfeq t ht) (hfeq 0 le_rfl)
    exact ⟨b, hd, fun h ↦ absurd h ha0, hfeq⟩

/-! ### Part 1: Affine component and Markovian affine semigroup equations -/

namespace MarkovianRebitChannel

/-- The affine component `𝒞_𝔸(t)(v) = D(λ₁(t), λ₂(t)) v + w(t)` of a Markovian rebit channel. -/
def affinePart (C : MarkovianRebitChannel) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  affineAction (C.lam₁ t) (C.lam₂ t) (C.w t)

/-- Definitional unfolding of `MarkovianRebitChannel.affinePart`. -/
theorem affinePart_def (C : MarkovianRebitChannel) (t : ℝ) :
    C.affinePart t = affineAction (C.lam₁ t) (C.lam₂ t) (C.w t) := by rfl

@[simp]
theorem affinePart_apply (C : MarkovianRebitChannel) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    C.affinePart t v = affineAction (C.lam₁ t) (C.lam₂ t) (C.w t) v := by rfl

theorem affinePart_zero (C : MarkovianRebitChannel) (v : EuclideanSpace ℝ (Fin 2)) :
    C.affinePart 0 v = v := by
  rw [affinePart_apply, affineAction_def, C.lam₁_zero, C.lam₂_zero, C.w_zero, scaleMat_one_one]
  apply ext_blochVec <;> simp

/-- Predicate that the affine component `C.affinePart` of a Markovian rebit channel satisfies
the one-parameter semigroup law on `blochDisk`. -/
def HasMarkovianAffineComponent (C : MarkovianRebitChannel) : Prop :=
  ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ v ∈ blochDisk,
    C.affinePart (t₁ + t₂) v = C.affinePart t₁ (C.affinePart t₂ v)

/-- Definitional unfolding of `MarkovianRebitChannel.HasMarkovianAffineComponent`. -/
theorem hasMarkovianAffineComponent_def (C : MarkovianRebitChannel) :
    C.HasMarkovianAffineComponent =
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ v ∈ blochDisk,
        C.affinePart (t₁ + t₂) v = C.affinePart t₁ (C.affinePart t₂ v) := by rfl

@[simp]
theorem hasMarkovianAffineComponent_iff (C : MarkovianRebitChannel) :
    C.HasMarkovianAffineComponent ↔
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ v ∈ blochDisk,
        C.affinePart (t₁ + t₂) v = C.affinePart t₁ (C.affinePart t₂ v) := by rfl

private lemma scaleMat_and_w_add_of_hasMarkovianAffine (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    scaleMat (C.lam₁ (t₁ + t₂)) (C.lam₂ (t₁ + t₂)) =
        scaleMat (C.lam₁ t₁) (C.lam₂ t₁) * scaleMat (C.lam₁ t₂) (C.lam₂ t₂) ∧
      C.w (t₁ + t₂) =
        C.w t₁ + (scaleMat (C.lam₁ t₁) (C.lam₂ t₁)).toEuclideanLin (C.w t₂) := by
  refine eq_and_eq_of_eqOn_blochDisk fun v hv ↦ ?_
  have hst := (hasMarkovianAffineComponent_iff C).mp h t₁ t₂ ht₁ ht₂ v hv
  simp only [affinePart_apply, affineAction_def, map_add] at hst
  rw [hst, toEuclideanLin_mul]; abel

/-- Character equation `λ₁(t₁ + t₂) = λ₁(t₁) λ₁(t₂)` (`eq:characters`) when `C.affinePart` is
Markovian. -/
theorem lam₁_add_of_hasMarkovianAffine (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    C.lam₁ (t₁ + t₂) = C.lam₁ t₁ * C.lam₁ t₂ := by
  have hm := (C.scaleMat_and_w_add_of_hasMarkovianAffine h ht₁ ht₂).1
  rw [scaleMat_mul] at hm
  simpa using congr_fun₂ hm 0 0

/-- Character equation `λ₂(t₁ + t₂) = λ₂(t₁) λ₂(t₂)` (`eq:characters`) when `C.affinePart` is
Markovian. -/
theorem lam₂_add_of_hasMarkovianAffine (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    C.lam₂ (t₁ + t₂) = C.lam₂ t₁ * C.lam₂ t₂ := by
  have hm := (C.scaleMat_and_w_add_of_hasMarkovianAffine h ht₁ ht₂).1
  rw [scaleMat_mul] at hm
  simpa using congr_fun₂ hm 1 1

/-- Drift semigroup equation `w_i(t₁ + t₂) = w_i(t₁) + λ_i(t₁) w_i(t₂)` (`eq:wMarkov`) when
`C.affinePart` is Markovian. -/
theorem w_add_of_hasMarkovianAffine (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    C.w (t₁ + t₂) 0 = C.w t₁ 0 + C.lam₁ t₁ * C.w t₂ 0 ∧
      C.w (t₁ + t₂) 1 = C.w t₁ 1 + C.lam₂ t₁ * C.w t₂ 1 := by
  have hw := (C.scaleMat_and_w_add_of_hasMarkovianAffine h ht₁ ht₂).2
  exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw,
    by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw⟩

/-- Exponential characterization of `λ₁, λ₂, w` and their right-derivatives at `0` for a Markovian
rebit channel with a Markovian affine component (`eq:characters`, `eq:wit`). -/
theorem exists_neg_exp_of_hasMarkovianAffine (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) :
    ∃ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧
      HasDerivWithinAt C.lam₁ (-a₁) (Set.Ici 0) 0 ∧
      HasDerivWithinAt C.lam₂ (-a₂) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ C.w t 0) b₁ (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ C.w t 1) b₂ (Set.Ici 0) 0 ∧
      (a₁ = 0 → b₁ = 0 ∧ ∀ t : ℝ, 0 ≤ t → C.w t 0 = 0) ∧
      (a₂ = 0 → b₂ = 0 ∧ ∀ t : ℝ, 0 ≤ t → C.w t 1 = 0) ∧
      (a₁ ≠ 0 → ∀ t : ℝ, 0 ≤ t → C.w t 0 = (b₁ / a₁) * (1 - Real.exp (-a₁ * t))) ∧
      (a₂ ≠ 0 → ∀ t : ℝ, 0 ≤ t → C.w t 1 = (b₂ / a₂) * (1 - Real.exp (-a₂ * t))) ∧
      ∀ t : ℝ, 0 ≤ t →
        C.lam₁ t = Real.exp (-a₁ * t) ∧
        C.lam₂ t = Real.exp (-a₂ * t) ∧
        C.w t 0 = (b₁ / a₁) * (1 - Real.exp (-a₁ * t)) ∧
        C.w t 1 = (b₂ / a₂) * (1 - Real.exp (-a₂ * t)) := by
  have hlog₁_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      Real.log (C.lam₁ (s + t)) = Real.log (C.lam₁ s) + Real.log (C.lam₁ t) := fun hs ht ↦ by
    rw [C.lam₁_add_of_hasMarkovianAffine h hs ht,
      Real.log_mul (C.lam₁_ne_zero hs) (C.lam₁_ne_zero ht)]
  have hlog₂_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      Real.log (C.lam₂ (s + t)) = Real.log (C.lam₂ s) + Real.log (C.lam₂ t) := fun hs ht ↦ by
    rw [C.lam₂_add_of_hasMarkovianAffine h hs ht,
      Real.log_mul (C.lam₂_ne_zero hs) (C.lam₂_ne_zero ht)]
  set a₁ := -Real.log (C.lam₁ 1)
  set a₂ := -Real.log (C.lam₂ 1)
  have ha₁_nn : 0 ≤ a₁ := neg_nonneg.mpr (Real.log_nonpos (C.lam₁_pos zero_le_one).le
    (C.lam₁_le_one zero_le_one))
  have ha₂_nn : 0 ≤ a₂ := neg_nonneg.mpr (Real.log_nonpos (C.lam₂_pos zero_le_one).le
    (C.lam₂_le_one zero_le_one))
  have hlam₁ : ∀ t : ℝ, 0 ≤ t → C.lam₁ t = Real.exp (-a₁ * t) := fun t ht ↦ by
    have hlog := cauchy_eq_mul_of_continuousOn hlog₁_add
      (C.continuousOn_lam₁.log fun s hs ↦ C.lam₁_ne_zero hs) t ht
    rw [show -a₁ = Real.log (C.lam₁ 1) by simp [a₁], ← hlog, Real.exp_log (C.lam₁_pos ht)]
  have hlam₂ : ∀ t : ℝ, 0 ≤ t → C.lam₂ t = Real.exp (-a₂ * t) := fun t ht ↦ by
    have hlog := cauchy_eq_mul_of_continuousOn hlog₂_add
      (C.continuousOn_lam₂.log fun s hs ↦ C.lam₂_ne_zero hs) t ht
    rw [show -a₂ = Real.log (C.lam₂ 1) by simp [a₂], ← hlog, Real.exp_log (C.lam₂_pos ht)]
  have hd_lam₁ : HasDerivWithinAt C.lam₁ (-a₁) (Set.Ici 0) 0 :=
    (hasDerivWithinAt_neg_exp_mul a₁).congr (fun t ht ↦ hlam₁ t ht) (hlam₁ 0 le_rfl)
  have hd_lam₂ : HasDerivWithinAt C.lam₂ (-a₂) (Set.Ici 0) 0 :=
    (hasDerivWithinAt_neg_exp_mul a₂).congr (fun t ht ↦ hlam₂ t ht) (hlam₂ 0 le_rfl)
  obtain ⟨b₁, hd_w₁, ha₁0, hw₁_eq⟩ := drift_coord_of_exp (f := fun t ↦ C.w t 0) ha₁_nn
    (fun hs ht ↦ by rw [← hlam₁ _ hs]; exact (C.w_add_of_hasMarkovianAffine h hs ht).1)
    (fun ha0 t ht ↦ by
      have h1 : C.lam₁ t = 1 := by rw [hlam₁ t ht, ha0]; simp
      have hmax : max (C.lam₁ t) (C.lam₂ t) = 1 := by rw [h1, max_eq_left (C.lam₂_le_one ht)]
      simp [(satisfiesChannelConstraints_iff.mp (C.channel_constraints t ht)).2.2.2.2 hmax])
  obtain ⟨b₂, hd_w₂, ha₂0, hw₂_eq⟩ := drift_coord_of_exp (f := fun t ↦ C.w t 1) ha₂_nn
    (fun hs ht ↦ by rw [← hlam₂ _ hs]; exact (C.w_add_of_hasMarkovianAffine h hs ht).2)
    (fun ha0 t ht ↦ by
      have h2 : C.lam₂ t = 1 := by rw [hlam₂ t ht, ha0]; simp
      have hmax : max (C.lam₁ t) (C.lam₂ t) = 1 := by rw [h2, max_eq_right (C.lam₁_le_one ht)]
      simp [(satisfiesChannelConstraints_iff.mp (C.channel_constraints t ht)).2.2.2.2 hmax])
  exact ⟨a₁, a₂, b₁, b₂, ha₁_nn, ha₂_nn, hd_lam₁, hd_lam₂, hd_w₁, hd_w₂, ha₁0, ha₂0,
    fun _ ↦ hw₁_eq, fun _ ↦ hw₂_eq, fun t ht ↦ ⟨hlam₁ t ht, hlam₂ t ht, hw₁_eq t ht, hw₂_eq t ht⟩⟩

/-- Uniqueness of the decay and drift parameters `(a₁, a₂, b₁, b₂)` determined by right
derivatives at `t = 0`. -/
theorem unique_params_of_hasDerivWithinAt (C : MarkovianRebitChannel)
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℝ}
    (hl1 : HasDerivWithinAt C.lam₁ (-a₁) (Set.Ici 0) 0)
    (hl2 : HasDerivWithinAt C.lam₂ (-a₂) (Set.Ici 0) 0)
    (hw1 : HasDerivWithinAt (fun t ↦ C.w t 0) b₁ (Set.Ici 0) 0)
    (hw2 : HasDerivWithinAt (fun t ↦ C.w t 1) b₂ (Set.Ici 0) 0)
    (hl1' : HasDerivWithinAt C.lam₁ (-a₁') (Set.Ici 0) 0)
    (hl2' : HasDerivWithinAt C.lam₂ (-a₂') (Set.Ici 0) 0)
    (hw1' : HasDerivWithinAt (fun t ↦ C.w t 0) b₁' (Set.Ici 0) 0)
    (hw2' : HasDerivWithinAt (fun t ↦ C.w t 1) b₂' (Set.Ici 0) 0) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 le_rfl
  exact ⟨neg_inj.mp ((hl1.derivWithin hu).symm.trans (hl1'.derivWithin hu)),
    neg_inj.mp ((hl2.derivWithin hu).symm.trans (hl2'.derivWithin hu)),
    (hw1.derivWithin hu).symm.trans (hw1'.derivWithin hu),
    (hw2.derivWithin hu).symm.trans (hw2'.derivWithin hu)⟩

/-! ### Part 2: Proposition 1 classification -/

private lemma conjChannel_rotMat_eq_one_of_ne (C : MarkovianRebitChannel) {a₁ a₂ : ℝ}
    (hne : a₁ ≠ a₂)
    (hlam₁ : ∀ t : ℝ, 0 ≤ t → C.lam₁ t = Real.exp (-a₁ * t))
    (hlam₂ : ∀ t : ℝ, 0 ≤ t → C.lam₂ t = Real.exp (-a₂ * t)) :
    ∀ t : ℝ, 0 ≤ t → rotMat (C.conjChannel.θ₁ t) = 1 ∧ rotMat (C.conjChannel.θ₂ t) = 1 := by
  set C0 := C.conjChannel
  have hlam₁' : ∀ t : ℝ, 0 ≤ t → C0.lam₁ t = Real.exp (-a₁ * t) := fun t ht ↦ by
    simpa [C0] using hlam₁ t ht
  have hlam₂' : ∀ t : ℝ, 0 ≤ t → C0.lam₂ t = Real.exp (-a₂ * t) := fun t ht ↦ by
    simpa [C0] using hlam₂ t ht
  have hnorm_lin : ∀ (τ : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      ‖(C0.linMat τ).toEuclideanLin u‖ ^ 2 =
        C0.lam₁ τ ^ 2 * ((rotMat (C0.θ₂ τ)).toEuclideanLin u 0) ^ 2 +
          C0.lam₂ τ ^ 2 * ((rotMat (C0.θ₂ τ)).toEuclideanLin u 1) ^ 2 := by
    intro τ u
    rw [linMat_def, toEuclideanLin_mul, toEuclideanLin_mul, norm_rotMat_toEuclideanLin,
      norm_sq_eq_coords]
    simp; ring
  have hsin_pair : ∀ {s t : ℝ}, 0 < s → 0 < t →
      Real.sin (C0.θ₂ t - C0.θ₂ (s + t)) = 0 ∧ Real.sin (C0.θ₂ s + C0.θ₁ t) = 0 := by
    intro s t hs ht
    have hst : C0.linMat (s + t) = C0.linMat s * C0.linMat t := C0.linMat_add hs.le ht.le
    have hrot_sq : ∀ (τ : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
        ((rotMat (C0.θ₂ τ)).toEuclideanLin u 0) ^ 2 +
          ((rotMat (C0.θ₂ τ)).toEuclideanLin u 1) ^ 2 = ‖u‖ ^ 2 := fun τ u ↦ by
      rw [← norm_sq_eq_coords, norm_rotMat_toEuclideanLin]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd_lt : ∀ {τ : ℝ}, 0 < τ → C0.lam₂ τ ^ 2 < C0.lam₁ τ ^ 2 := fun {τ} hτ ↦ by
        rw [hlam₁' τ hτ.le, hlam₂' τ hτ.le]
        have he : Real.exp (-a₂ * τ) < Real.exp (-a₁ * τ) := Real.exp_lt_exp.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-a₂ * τ), Real.exp_pos (-a₁ * τ)]
      let v : EuclideanSpace ℝ (Fin 2) := (rotMat (-C0.θ₂ (s + t))).toEuclideanLin (blochVec 1 0)
      have hv_norm : ‖v‖ ^ 2 = 1 := by rw [norm_rotMat_toEuclideanLin, norm_sq_eq_coords]; simp
      have heq : ‖(C0.linMat s).toEuclideanLin ((C0.linMat t).toEuclideanLin v)‖ ^ 2 =
          C0.lam₁ s ^ 2 * C0.lam₁ t ^ 2 := by
        rw [← toEuclideanLin_mul, ← hst, hnorm_lin (s + t) v]
        simp only [v, toEuclideanLin_rotMat_neg, blochVec_zero, blochVec_one, one_pow,
          zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero]
        rw [hlam₁' (s + t) (by linarith), hlam₁' s hs.le, hlam₁' t ht.le, ← mul_pow,
          ← Real.exp_add]
        congr 2; ring
      have hb_s : ‖(C0.linMat s).toEuclideanLin ((C0.linMat t).toEuclideanLin v)‖ ^ 2 =
          C0.lam₁ s ^ 2 * ‖(C0.linMat t).toEuclideanLin v‖ ^ 2 -
            (C0.lam₁ s ^ 2 - C0.lam₂ s ^ 2) *
              ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 1) ^ 2 := by
        rw [hnorm_lin]; linear_combination C0.lam₁ s ^ 2 * hrot_sq s _
      have hb_t : ‖(C0.linMat t).toEuclideanLin v‖ ^ 2 =
          C0.lam₁ t ^ 2 - (C0.lam₁ t ^ 2 - C0.lam₂ t ^ 2) *
            ((rotMat (C0.θ₂ t)).toEuclideanLin v 1) ^ 2 := by
        rw [hnorm_lin]; linear_combination C0.lam₁ t ^ 2 * (hrot_sq t v).trans hv_norm
      have hds := sub_pos.mpr (hd_lt hs); have hdt := sub_pos.mpr (hd_lt ht)
      have hls : 0 < C0.lam₁ s ^ 2 := by rw [hlam₁' s hs.le]; exact pow_pos (Real.exp_pos _) 2
      have hsq1 : 0 ≤ ((rotMat (C0.θ₂ t)).toEuclideanLin v 1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 1) ^ 2 :=
        sq_nonneg _
      have hp1 : 0 ≤ C0.lam₁ s ^ 2 * (C0.lam₁ t ^ 2 - C0.lam₂ t ^ 2) *
          ((rotMat (C0.θ₂ t)).toEuclideanLin v 1) ^ 2 := mul_nonneg (mul_nonneg hls.le hdt.le) hsq1
      have hp2 : 0 ≤ (C0.lam₁ s ^ 2 - C0.lam₂ s ^ 2) *
          ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 1) ^ 2 :=
        mul_nonneg hds.le hsq2
      have hsum0 : C0.lam₁ s ^ 2 * (C0.lam₁ t ^ 2 - C0.lam₂ t ^ 2) *
            ((rotMat (C0.θ₂ t)).toEuclideanLin v 1) ^ 2 +
          (C0.lam₁ s ^ 2 - C0.lam₂ s ^ 2) *
            ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 1) ^ 2 = 0 := by
        linear_combination hb_s - heq + C0.lam₁ s ^ 2 * hb_t
      have hterm1 : ((rotMat (C0.θ₂ t)).toEuclideanLin v 1) ^ 2 = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left (mul_pos hls hdt).ne'
      have hterm2 : ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 1) ^ 2 =
          0 := (mul_eq_zero.mp (by linarith)).resolve_left hds.ne'
      have hsin1 : Real.sin (C0.θ₂ t - C0.θ₂ (s + t)) = 0 := by
        rw [show (rotMat (C0.θ₂ t)).toEuclideanLin v 1 = Real.sin (C0.θ₂ t - C0.θ₂ (s + t)) by
          simp only [v, ← toEuclideanLin_mul, ← rotMat_sub]; simp] at hterm1
        exact sq_eq_zero_iff.mp hterm1
      have hcos1_ne : Real.cos (C0.θ₂ t - C0.θ₂ (s + t)) ≠ 0 := fun hc ↦ by
        have hsq := Real.sin_sq_add_cos_sq (C0.θ₂ t - C0.θ₂ (s + t))
        rw [hsin1, hc] at hsq; norm_num at hsq
      have h1 : (rotMat (C0.θ₂ t)).toEuclideanLin v =
          blochVec (Real.cos (C0.θ₂ t - C0.θ₂ (s + t))) 0 := by
        apply ext_blochVec <;> · simp only [v, ← toEuclideanLin_mul, ← rotMat_sub]; simp [hsin1]
      have hmid : (rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 1 =
          Real.sin (C0.θ₂ s + C0.θ₁ t) * (C0.lam₁ t * Real.cos (C0.θ₂ t - C0.θ₂ (s + t))) := by
        rw [linMat_def, toEuclideanLin_mul, toEuclideanLin_mul, h1, ← toEuclideanLin_mul,
          ← rotMat_add]; simp
      rw [hmid] at hterm2
      exact ⟨hsin1, (mul_eq_zero.mp (sq_eq_zero_iff.mp hterm2)).resolve_right
        (mul_ne_zero (C0.lam₁_ne_zero ht.le) hcos1_ne)⟩
    · have hd_lt : ∀ {τ : ℝ}, 0 < τ → C0.lam₁ τ ^ 2 < C0.lam₂ τ ^ 2 := fun {τ} hτ ↦ by
        rw [hlam₁' τ hτ.le, hlam₂' τ hτ.le]
        have he : Real.exp (-a₁ * τ) < Real.exp (-a₂ * τ) := Real.exp_lt_exp.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-a₁ * τ), Real.exp_pos (-a₂ * τ)]
      let v : EuclideanSpace ℝ (Fin 2) := (rotMat (-C0.θ₂ (s + t))).toEuclideanLin (blochVec 0 1)
      have hv_norm : ‖v‖ ^ 2 = 1 := by rw [norm_rotMat_toEuclideanLin, norm_sq_eq_coords]; simp
      have heq : ‖(C0.linMat s).toEuclideanLin ((C0.linMat t).toEuclideanLin v)‖ ^ 2 =
          C0.lam₂ s ^ 2 * C0.lam₂ t ^ 2 := by
        rw [← toEuclideanLin_mul, ← hst, hnorm_lin (s + t) v]
        simp only [v, toEuclideanLin_rotMat_neg, blochVec_zero, blochVec_one, one_pow,
          zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, zero_add]
        rw [hlam₂' (s + t) (by linarith), hlam₂' s hs.le, hlam₂' t ht.le, ← mul_pow,
          ← Real.exp_add]
        congr 2; ring
      have hb_s : ‖(C0.linMat s).toEuclideanLin ((C0.linMat t).toEuclideanLin v)‖ ^ 2 =
          C0.lam₂ s ^ 2 * ‖(C0.linMat t).toEuclideanLin v‖ ^ 2 -
            (C0.lam₂ s ^ 2 - C0.lam₁ s ^ 2) *
              ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 0) ^ 2 := by
        rw [hnorm_lin]; linear_combination C0.lam₂ s ^ 2 * hrot_sq s _
      have hb_t : ‖(C0.linMat t).toEuclideanLin v‖ ^ 2 =
          C0.lam₂ t ^ 2 - (C0.lam₂ t ^ 2 - C0.lam₁ t ^ 2) *
            ((rotMat (C0.θ₂ t)).toEuclideanLin v 0) ^ 2 := by
        rw [hnorm_lin]; linear_combination C0.lam₂ t ^ 2 * (hrot_sq t v).trans hv_norm
      have hds := sub_pos.mpr (hd_lt hs); have hdt := sub_pos.mpr (hd_lt ht)
      have hls : 0 < C0.lam₂ s ^ 2 := by rw [hlam₂' s hs.le]; exact pow_pos (Real.exp_pos _) 2
      have hsq1 : 0 ≤ ((rotMat (C0.θ₂ t)).toEuclideanLin v 0) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 0) ^ 2 :=
        sq_nonneg _
      have hp1 : 0 ≤ C0.lam₂ s ^ 2 * (C0.lam₂ t ^ 2 - C0.lam₁ t ^ 2) *
          ((rotMat (C0.θ₂ t)).toEuclideanLin v 0) ^ 2 := mul_nonneg (mul_nonneg hls.le hdt.le) hsq1
      have hp2 : 0 ≤ (C0.lam₂ s ^ 2 - C0.lam₁ s ^ 2) *
          ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 0) ^ 2 :=
        mul_nonneg hds.le hsq2
      have hsum0 : C0.lam₂ s ^ 2 * (C0.lam₂ t ^ 2 - C0.lam₁ t ^ 2) *
            ((rotMat (C0.θ₂ t)).toEuclideanLin v 0) ^ 2 +
          (C0.lam₂ s ^ 2 - C0.lam₁ s ^ 2) *
            ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 0) ^ 2 = 0 := by
        linear_combination hb_s - heq + C0.lam₂ s ^ 2 * hb_t
      have hterm1 : ((rotMat (C0.θ₂ t)).toEuclideanLin v 0) ^ 2 = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left (mul_pos hls hdt).ne'
      have hterm2 : ((rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 0) ^ 2 =
          0 := (mul_eq_zero.mp (by linarith)).resolve_left hds.ne'
      have hsin1 : Real.sin (C0.θ₂ t - C0.θ₂ (s + t)) = 0 := by
        rw [show (rotMat (C0.θ₂ t)).toEuclideanLin v 0 = -Real.sin (C0.θ₂ t - C0.θ₂ (s + t)) by
          simp only [v, ← toEuclideanLin_mul, ← rotMat_sub]; simp] at hterm1
        exact neg_eq_zero.mp (sq_eq_zero_iff.mp hterm1)
      have hcos1_ne : Real.cos (C0.θ₂ t - C0.θ₂ (s + t)) ≠ 0 := fun hc ↦ by
        have hsq := Real.sin_sq_add_cos_sq (C0.θ₂ t - C0.θ₂ (s + t))
        rw [hsin1, hc] at hsq; norm_num at hsq
      have h1 : (rotMat (C0.θ₂ t)).toEuclideanLin v =
          blochVec 0 (Real.cos (C0.θ₂ t - C0.θ₂ (s + t))) := by
        apply ext_blochVec <;> · simp only [v, ← toEuclideanLin_mul, ← rotMat_sub]; simp [hsin1]
      have hmid : (rotMat (C0.θ₂ s)).toEuclideanLin ((C0.linMat t).toEuclideanLin v) 0 =
          -Real.sin (C0.θ₂ s + C0.θ₁ t) * (C0.lam₂ t * Real.cos (C0.θ₂ t - C0.θ₂ (s + t))) := by
        rw [linMat_def, toEuclideanLin_mul, toEuclideanLin_mul, h1, ← toEuclideanLin_mul,
          ← rotMat_add]; simp
      rw [hmid] at hterm2
      exact ⟨hsin1, neg_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hterm2)).resolve_right
        (mul_ne_zero (C0.lam₂_ne_zero ht.le) hcos1_ne))⟩
  have hsin_θ₂ : ∀ u : ℝ, 0 ≤ u → Real.sin (C0.θ₂ u) = 0 := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [C.conjChannel_θ₂_zero, Real.sin_zero]
    · have hcont : ContinuousOn (fun t : ℝ ↦ Real.sin (C0.θ₂ t - C0.θ₂ u)) (Set.Ici 0) :=
        Real.continuous_sin.comp_continuousOn (C0.continuousOn_θ₂.sub continuousOn_const)
      have htend := (hcont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hev : (fun t : ℝ ↦ Real.sin (C0.θ₂ t - C0.θ₂ u)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsGT hu_pos] with t ht
        simpa [sub_add_cancel] using (hsin_pair (sub_pos.mpr ht.2) ht.1).1
      have hzero := tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
      rwa [C.conjChannel_θ₂_zero, zero_sub, Real.sin_neg, neg_eq_zero] at hzero
  have hθ₂_zero :=
    eq_zero_of_continuousOn_sin_eq_zero C0.continuousOn_θ₂ C.conjChannel_θ₂_zero hsin_θ₂
  have hsin_θ₁ : ∀ t : ℝ, 0 ≤ t → Real.sin (C0.θ₁ t) = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [C.conjChannel_θ₁_zero, Real.sin_zero]
    · simpa [hθ₂_zero 1 zero_le_one] using (hsin_pair zero_lt_one ht_pos).2
  have hθ₁_zero :=
    eq_zero_of_continuousOn_sin_eq_zero C0.continuousOn_θ₁ C.conjChannel_θ₁_zero hsin_θ₁
  intro t ht
  rw [hθ₁_zero t ht, hθ₂_zero t ht, rotMat_zero]; exact ⟨rfl, rfl⟩

private lemma conjChannel_rotMat_eq_one_of_eq_nonunital (C : MarkovianRebitChannel) {a b₁ b₂ : ℝ}
    (ha : 0 < a) (hv₀_ne : blochVec (b₁ / a) (b₂ / a) ≠ 0)
    (hlam₁ : ∀ t : ℝ, 0 ≤ t → C.lam₁ t = Real.exp (-a * t))
    (hlam₂ : ∀ t : ℝ, 0 ≤ t → C.lam₂ t = Real.exp (-a * t))
    (hw₁ : ∀ t : ℝ, 0 ≤ t → C.w t 0 = (b₁ / a) * (1 - Real.exp (-a * t)))
    (hw₂ : ∀ t : ℝ, 0 ≤ t → C.w t 1 = (b₂ / a) * (1 - Real.exp (-a * t))) :
    ∀ t : ℝ, 0 ≤ t → rotMat (C.conjChannel.θ₁ t) = 1 ∧ rotMat (C.conjChannel.θ₂ t) = 1 := by
  set C0 := C.conjChannel
  set v₀ : EuclideanSpace ℝ (Fin 2) := blochVec (b₁ / a) (b₂ / a)
  have hw_eq : ∀ t : ℝ, 0 ≤ t → C0.w t = (1 - Real.exp (-a * t)) • v₀ := fun t ht ↦
    ext_blochVec (by simpa [C0, v₀, mul_comm] using hw₁ t ht)
      (by simpa [C0, v₀, mul_comm] using hw₂ t ht)
  have hlin_eq : ∀ t : ℝ, 0 ≤ t →
      C0.linMat t = Real.exp (-a * t) • rotMat (C0.θ₁ t + C0.θ₂ t) := by
    intro t ht
    rw [linMat_def, C.conjChannel_lam₁, C.conjChannel_lam₂, hlam₁ t ht, hlam₂ t ht]
    have hsc : scaleMat (Real.exp (-a * t)) (Real.exp (-a * t)) =
        Real.exp (-a * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsc, Matrix.mul_smul, mul_one, Matrix.smul_mul, ← rotMat_add]
  obtain ⟨G, u, _, _, _, hH_exp, hG_exp⟩ := C0.exists_generator
  have hG_det : G.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hx_ne, hx0⟩ := exists_nonzero_mulVec_eq_zero_of_det_zero hdet
    have hexp1 : (C0.linMat 1) *ᵥ x = x := by
      rw [hG_exp 1 zero_le_one]; exact exp_smul_mulVec_eq_of_mulVec_eq_zero hx0 1
    let v : EuclideanSpace ℝ (Fin 2) := blochVec (x 0) (x 1)
    have hv_ne : v ≠ 0 := fun hv0 ↦ hx_ne (by
      ext i; fin_cases i
      · simpa [v] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hv0
      · simpa [v] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hv0)
    have hfix : (C0.linMat 1).toEuclideanLin v = v := ext_blochVec
      (by simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hexp1 0)
      (by simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hexp1 1)
    have hnorm : ‖(C0.linMat 1).toEuclideanLin v‖ = Real.exp (-a) * ‖v‖ := by
      rw [hlin_eq 1 zero_le_one, mul_one,
        show (Real.exp (-a) • rotMat (C0.θ₁ 1 + C0.θ₂ 1)).toEuclideanLin v =
          Real.exp (-a) • (rotMat (C0.θ₁ 1 + C0.θ₂ 1)).toEuclideanLin v from
          by apply ext_blochVec <;> simp,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_rotMat_toEuclideanLin]
    rw [hfix] at hnorm
    nlinarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha), norm_pos_iff.mpr hv_ne]
  let v₁ : EuclideanSpace ℝ (Fin 2) := -((G⁻¹).toEuclideanLin u)
  have hGv₁ : G.toEuclideanLin v₁ + u = 0 := by
    rw [show v₁ = -((G⁻¹).toEuclideanLin u) from rfl, map_neg, ← toEuclideanLin_mul,
      Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_det)]
    apply ext_blochVec <;> simp
  have hfix : ∀ t : ℝ, 0 ≤ t → (C0.linMat t).toEuclideanLin v₁ + C0.shiftVec t = v₁ := by
    intro t ht
    let X : Fin 3 → ℝ := ![1, v₁ 0, v₁ 1]
    have hHX : (homogGenMat G u) *ᵥ X = 0 := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hGv₁
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hGv₁
      simp only [PiLp.add_apply, toEuclideanLin_apply_zero, toEuclideanLin_apply_one,
        PiLp.zero_apply] at h0 h1
      ext i; fin_cases i
      · simp [homogGenMat_def, X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [homogGenMat_def, X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
      · simp [homogGenMat_def, X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
    have hexpH : (C0.homogMat t) *ᵥ X = X := by
      rw [hH_exp t ht]; exact exp_smul_mulVec_eq_of_mulVec_eq_zero hHX t
    apply ext_blochVec
    · have h1 := congrFun hexpH 1
      simp only [homogMat_def, homogAffineMat_def, X, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one] at h1
      simp only [PiLp.add_apply, toEuclideanLin_apply_zero]; linarith
    · have h2 := congrFun hexpH 2
      simp only [homogMat_def, homogAffineMat_def, X, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one] at h2
      simp only [PiLp.add_apply, toEuclideanLin_apply_one]; linarith
  have hrot_eq : ∀ t : ℝ, 0 ≤ t →
      (rotMat (-C0.θ₁ t)).toEuclideanLin v₁ =
        (1 - Real.exp (-a * t)) • v₀ +
          Real.exp (-a * t) • (rotMat (C0.θ₂ t)).toEuclideanLin v₁ := by
    intro t ht
    have hf := hfix t ht
    have hlin_app : (C0.linMat t).toEuclideanLin v₁ =
        (rotMat (C0.θ₁ t)).toEuclideanLin
          (Real.exp (-a * t) • (rotMat (C0.θ₂ t)).toEuclideanLin v₁) := by
      rw [linMat_def, C.conjChannel_lam₁, C.conjChannel_lam₂, hlam₁ t ht, hlam₂ t ht,
        toEuclideanLin_mul, toEuclideanLin_mul]
      congr 1; apply ext_blochVec <;> simp
    rw [hlin_app, shiftVec_def, hw_eq t ht, ← map_add] at hf
    have h := congrArg (rotMat (-C0.θ₁ t)).toEuclideanLin hf
    rw [rotMat_neg_toEuclideanLin] at h; rw [← h, add_comm]
  have hnorm_le : ‖v₁‖ ≤ ‖v₀‖ := by
    have hpos1 : 0 < 1 - Real.exp (-a) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
    have htri : ‖v₁‖ ≤ (1 - Real.exp (-a)) * ‖v₀‖ + Real.exp (-a) * ‖v₁‖ := by
      calc
        ‖v₁‖ = ‖(rotMat (-C0.θ₁ 1)).toEuclideanLin v₁‖ := (norm_rotMat_toEuclideanLin _ _).symm
        _ = ‖(1 - Real.exp (-a)) • v₀ +
              Real.exp (-a) • (rotMat (C0.θ₂ 1)).toEuclideanLin v₁‖ := by
          simpa [mul_one] using congrArg norm (hrot_eq 1 zero_le_one)
        _ ≤ ‖(1 - Real.exp (-a)) • v₀‖ +
              ‖Real.exp (-a) • (rotMat (C0.θ₂ 1)).toEuclideanLin v₁‖ := norm_add_le _ _
        _ = (1 - Real.exp (-a)) * ‖v₀‖ + Real.exp (-a) * ‖v₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1.le,
            Real.norm_of_nonneg (Real.exp_pos _).le, norm_rotMat_toEuclideanLin]
    nlinarith
  have hnorm_ge : ‖v₀‖ ≤ ‖v₁‖ := by
    have hbound : ∀ᶠ t : ℝ in Filter.atTop,
        (1 - Real.exp (-a * t)) * ‖v₀‖ ≤ (1 + Real.exp (-a * t)) * ‖v₁‖ := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hpos1 : 0 ≤ 1 - Real.exp (-a * t) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -a * t ≤ 0)]
      calc
        (1 - Real.exp (-a * t)) * ‖v₀‖ = ‖(1 - Real.exp (-a * t)) • v₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos1]
        _ ≤ ‖(rotMat (-C0.θ₁ t)).toEuclideanLin v₁‖ +
              ‖Real.exp (-a * t) • (rotMat (C0.θ₂ t)).toEuclideanLin v₁‖ := by
          rw [eq_sub_of_add_eq (hrot_eq t ht).symm]; exact norm_sub_le _ _
        _ = (1 + Real.exp (-a * t)) * ‖v₁‖ := by
          rw [norm_rotMat_toEuclideanLin, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            norm_rotMat_toEuclideanLin]; ring
    have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
        Filter.tendsto_id)
    exact le_of_tendsto_of_tendsto
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).mul_const ‖v₀‖)
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).mul_const ‖v₁‖) hbound
  have hnorm_eq : ‖v₁‖ = ‖v₀‖ := le_antisymm hnorm_le hnorm_ge
  have hrot2_v1 : ∀ t : ℝ, 0 < t → (rotMat (C0.θ₂ t)).toEuclideanLin v₁ = v₀ := by
    intro t ht
    set r := Real.exp (-a * t); set u_t := (rotMat (C0.θ₂ t)).toEuclideanLin v₁
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hu_norm : ‖u_t‖ = ‖v₀‖ := by rw [norm_rotMat_toEuclideanLin, hnorm_eq]
    have hsq : ‖(1 - r) • v₀ + r • u_t‖ ^ 2 = ‖v₀‖ ^ 2 := by
      rw [← hrot_eq t ht.le, norm_rotMat_toEuclideanLin, hnorm_eq]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hr_pos.le, hu_norm, inner_smul_left, inner_smul_right,
      conj_trivial] at hsq
    have hinner : ⟪v₀, u_t⟫_ℝ = ‖v₀‖ ^ 2 := by
      have hfac : 2 * r * (1 - r) * (⟪v₀, u_t⟫_ℝ - ‖v₀‖ ^ 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left (by nlinarith : 2 * r * (1 - r) ≠ 0)]
    have hdiff : ‖u_t - v₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, real_inner_comm, hinner]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have hv1_eq_v0 : v₁ = v₀ := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (rotMat (C0.θ₂ t)).toEuclideanLin v₁) (Set.Ici 0) := by
      rw [show (fun t : ℝ ↦ (rotMat (C0.θ₂ t)).toEuclideanLin v₁) =
          fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦
            if i = 0 then Real.cos (C0.θ₂ t) * v₁ 0 - Real.sin (C0.θ₂ t) * v₁ 1
            else Real.sin (C0.θ₂ t) * v₁ 0 + Real.cos (C0.θ₂ t) * v₁ 1 from
        funext fun t ↦ by apply ext_blochVec <;> simp [sub_eq_add_neg]]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact ((Real.continuous_cos.comp_continuousOn C0.continuousOn_θ₂).mul
            continuousOn_const).sub
          ((Real.continuous_sin.comp_continuousOn C0.continuousOn_θ₂).mul continuousOn_const)
      · exact ((Real.continuous_sin.comp_continuousOn C0.continuousOn_θ₂).mul
            continuousOn_const).add
          ((Real.continuous_cos.comp_continuousOn C0.continuousOn_θ₂).mul continuousOn_const)
    have htend := (hcont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hev : (fun t : ℝ ↦ (rotMat (C0.θ₂ t)).toEuclideanLin v₁) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun _ ↦ v₀ := by filter_upwards [self_mem_nhdsWithin] with t ht using hrot2_v1 t ht
    simpa [C0, C.conjChannel_θ₂_zero] using
      tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [C.conjChannel_θ₁_zero, C.conjChannel_θ₂_zero, rotMat_zero]; exact ⟨rfl, rfl⟩
  · have h2 : (rotMat (C0.θ₂ t)).toEuclideanLin v₀ = v₀ := by
      simpa [hv1_eq_v0] using hrot2_v1 t ht_pos
    have h1 : (rotMat (-C0.θ₁ t)).toEuclideanLin v₀ = v₀ := by
      have hr := hrot_eq t ht
      rwa [hv1_eq_v0, h2, ← add_smul, sub_add_cancel, one_smul] at hr
    have hrot1_neg : rotMat (-C0.θ₁ t) = 1 := rotMat_eq_one_of_fixed_nonzero hv₀_ne h1
    exact ⟨by simpa using congrArg Matrix.transpose hrot1_neg,
      rotMat_eq_one_of_fixed_nonzero hv₀_ne h2⟩

/-- **Proposition 1 (`prop1.1`)**: Exhaustive classification of Markovian rebit channels `C` whose
affine component `C.affinePart` is itself Markovian. Either:
1. (`eq:affineCaffineCA1`) `C` is unital and depolarizing-rotational with equal decay rates
   `-a = λ̇₁(0) = λ̇₂(0) ≤ 0` and angular frequency `ω = (θ₁ + θ₂)̇(0)`, or
2. (`eq:affineCaffineCA2`) `C` is conjugate by the fixed rotation `R(θ₂(0))` to its Markovian
   affine component `C.affinePart`, with exponential scalings and drift satisfying
   `SatisfiesChannelConstraints`. -/
theorem classification_of_hasMarkovianAffineComponent (C : MarkovianRebitChannel)
    (h : C.HasMarkovianAffineComponent) :
    ((∀ t : ℝ, 0 ≤ t → C.w t = 0) ∧
      ∃ a ω : ℝ, 0 ≤ a ∧
        HasDerivWithinAt C.lam₁ (-a) (Set.Ici 0) 0 ∧
        HasDerivWithinAt C.lam₂ (-a) (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun t ↦ C.θ₁ t + C.θ₂ t) ω (Set.Ici 0) 0 ∧
        ∀ t : ℝ, 0 ≤ t →
          C.linMat t = scaleMat (Real.exp (-a * t)) (Real.exp (-a * t)) * rotMat (ω * t) ∧
          C.shiftVec t = 0 ∧
          C.action t = fun v ↦
            (scaleMat (Real.exp (-a * t)) (Real.exp (-a * t)) * rotMat (ω * t)).toEuclideanLin v) ∨
    (∃ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
      HasDerivWithinAt C.lam₁ (-a₁) (Set.Ici 0) 0 ∧
      HasDerivWithinAt C.lam₂ (-a₂) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ C.w t 0) b₁ (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ C.w t 1) b₂ (Set.Ici 0) 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        C.lam₁ t = Real.exp (-a₁ * t) ∧
        C.lam₂ t = Real.exp (-a₂ * t) ∧
        C.w t 0 = (b₁ / a₁) * (1 - Real.exp (-a₁ * t)) ∧
        C.w t 1 = (b₂ / a₂) * (1 - Real.exp (-a₂ * t)) ∧
        C.linMat t =
          rotMat (-C.θ₂ 0) * scaleMat (C.lam₁ t) (C.lam₂ t) * rotMat (C.θ₂ 0) ∧
        C.shiftVec t = (rotMat (-C.θ₂ 0)).toEuclideanLin (C.w t) ∧
        C.action t =
          (rotMat (-C.θ₂ 0)).toEuclideanLin ∘ C.affinePart t ∘ (rotMat (C.θ₂ 0)).toEuclideanLin ∧
        SatisfiesChannelConstraints (C.lam₁ t) (C.lam₂ t) (C.w t)) := by
  obtain ⟨a₁, a₂, b₁, b₂, ha₁_nn, ha₂_nn, hd_lam₁, hd_lam₂, hd_w₁, hd_w₂,
    ha₁0, ha₂0, _, _, hformulas⟩ := C.exists_neg_exp_of_hasMarkovianAffine h
  have hcase2 :
      (∀ t : ℝ, 0 ≤ t → rotMat (C.conjChannel.θ₁ t) = 1 ∧ rotMat (C.conjChannel.θ₂ t) = 1) →
      ∃ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
        HasDerivWithinAt C.lam₁ (-a₁) (Set.Ici 0) 0 ∧
        HasDerivWithinAt C.lam₂ (-a₂) (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun t ↦ C.w t 0) b₁ (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun t ↦ C.w t 1) b₂ (Set.Ici 0) 0 ∧
        ∀ t : ℝ, 0 ≤ t →
          C.lam₁ t = Real.exp (-a₁ * t) ∧
          C.lam₂ t = Real.exp (-a₂ * t) ∧
          C.w t 0 = (b₁ / a₁) * (1 - Real.exp (-a₁ * t)) ∧
          C.w t 1 = (b₂ / a₂) * (1 - Real.exp (-a₂ * t)) ∧
          C.linMat t =
            rotMat (-C.θ₂ 0) * scaleMat (C.lam₁ t) (C.lam₂ t) * rotMat (C.θ₂ 0) ∧
          C.shiftVec t = (rotMat (-C.θ₂ 0)).toEuclideanLin (C.w t) ∧
          C.action t =
            (rotMat (-C.θ₂ 0)).toEuclideanLin ∘ C.affinePart t ∘
              (rotMat (C.θ₂ 0)).toEuclideanLin ∧
          SatisfiesChannelConstraints (C.lam₁ t) (C.lam₂ t) (C.w t) := by
    intro hrot
    refine ⟨a₁, a₂, b₁, b₂, ha₁_nn, ha₂_nn, hd_lam₁, hd_lam₂, hd_w₁, hd_w₂, fun t ht ↦ ?_⟩
    obtain ⟨hl1, hl2, hw1, hw2⟩ := hformulas t ht
    obtain ⟨hr1, hr2⟩ := hrot t ht
    have hlin : C.linMat t =
        rotMat (-C.θ₂ 0) * scaleMat (C.lam₁ t) (C.lam₂ t) * rotMat (C.θ₂ 0) := by
      rw [C.linMat_eq_conjChannel t, linMat_def, hr1, hr2, C.conjChannel_lam₁,
        C.conjChannel_lam₂, one_mul, mul_one]
    have hshift : C.shiftVec t = (rotMat (-C.θ₂ 0)).toEuclideanLin (C.w t) := by
      rw [shiftVec_def, show C.θ₁ t = C.conjChannel.θ₁ t + C.θ₁ 0 by simp, rotMat_add, hr1,
        one_mul, C.rotMat_θ₁_zero]
    have hact : C.action t =
        (rotMat (-C.θ₂ 0)).toEuclideanLin ∘ C.affinePart t ∘ (rotMat (C.θ₂ 0)).toEuclideanLin := by
      funext v
      simp only [Function.comp_apply, affinePart_apply, affineAction_def]
      rw [C.action_eq_linMat_add_shiftVec t v, hlin, hshift, map_add,
        toEuclideanLin_mul, toEuclideanLin_mul]
    exact ⟨hl1, hl2, hw1, hw2, hlin, hshift, hact, C.channel_constraints t ht⟩
  by_cases ha_eq : a₁ = a₂
  · subst ha_eq
    by_cases hw_all : ∀ t : ℝ, 0 ≤ t → C.w t = 0
    · left; refine ⟨hw_all, ?_⟩
      set C0 := C.conjChannel
      let θ : ℝ → ℝ := fun t ↦ C0.θ₁ t + C0.θ₂ t
      have hθ0 : θ 0 = 0 := by simp [θ, C0]
      have hθ_cont : ContinuousOn θ (Set.Ici 0) := C0.continuousOn_θ₁.add C0.continuousOn_θ₂
      have hlin_C0 : ∀ t : ℝ, 0 ≤ t → C0.linMat t = Real.exp (-a₁ * t) • rotMat (θ t) := by
        intro t ht
        rw [linMat_def, C.conjChannel_lam₁, C.conjChannel_lam₂, (hformulas t ht).1,
          (hformulas t ht).2.1]
        have hsc : scaleMat (Real.exp (-a₁ * t)) (Real.exp (-a₁ * t)) =
            Real.exp (-a₁ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hsc, Matrix.mul_smul, mul_one, Matrix.smul_mul, ← rotMat_add]
      have hrot_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → rotMat (θ (s + t)) = rotMat (θ s + θ t) := by
        intro s t hs ht
        have hst := C0.linMat_add hs ht
        rw [hlin_C0 (s + t) (add_nonneg hs ht), hlin_C0 s hs, hlin_C0 t ht,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, ← rotMat_add,
          show -a₁ * s + -a₁ * t = -a₁ * (s + t) by ring] at hst
        exact smul_right_injective _ (Real.exp_pos (-a₁ * (s + t))).ne' hst
      have hθ_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → θ (s + t) = θ s + θ t := by
        intro s t hs ht
        let g : ℝ → ℝ := fun u ↦ θ (s + u) - θ s - θ u
        have hg_cont : ContinuousOn g (Set.Ici 0) :=
          ((hθ_cont.comp (continuousOn_const.add continuousOn_id) fun u hu ↦
            add_nonneg hs hu).sub continuousOn_const).sub hθ_cont
        have hg_sin : ∀ u : ℝ, 0 ≤ u → Real.sin (g u) = 0 := fun u hu ↦ by
          have h2 := congrArg (· * rotMat (-(θ s + θ u))) (hrot_add hs hu)
          rw [← rotMat_sub, rotMat_mul_neg] at h2
          have hr : rotMat (g u) = 1 := by simpa [g, sub_sub] using h2
          simpa using congr_fun₂ hr 1 0
        linarith [eq_zero_of_continuousOn_sin_eq_zero hg_cont (by simp [g, hθ0]) hg_sin t ht]
      set ω := θ 1
      have hθ_lin : ∀ t : ℝ, 0 ≤ t → θ t = ω * t :=
        cauchy_eq_mul_of_continuousOn hθ_add hθ_cont
      have hd_θ : HasDerivWithinAt (fun t ↦ C.θ₁ t + C.θ₂ t) ω (Set.Ici 0) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ ω * t + (C.θ₁ 0 + C.θ₂ 0)) ω 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).add_const (C.θ₁ 0 + C.θ₂ 0)
        refine hlin.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp)
        have ht_eq := hθ_lin t ht
        simp only [θ, C0, conjChannel_θ₁, conjChannel_θ₂] at ht_eq; linarith
      refine ⟨a₁, ω, ha₁_nn, hd_lam₁, hd_lam₂, hd_θ, fun t ht ↦ ?_⟩
      have hlin : C.linMat t =
          scaleMat (Real.exp (-a₁ * t)) (Real.exp (-a₁ * t)) * rotMat (ω * t) := by
        rw [C.linMat_eq_conjChannel t, hlin_C0 t ht, hθ_lin t ht, Matrix.mul_smul,
          Matrix.smul_mul, ← rotMat_add, ← rotMat_add, add_comm (-C.θ₂ 0), add_assoc,
          neg_add_cancel, add_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hshift : C.shiftVec t = 0 := by rw [shiftVec_def, hw_all t ht, map_zero]
      exact ⟨hlin, hshift, funext fun v ↦ by
        rw [C.action_eq_linMat_add_shiftVec t v, hlin, hshift, add_zero]⟩
    · right; push Not at hw_all; obtain ⟨t₀, ht₀, hwt₀⟩ := hw_all
      have ha_pos : 0 < a₁ := lt_of_le_of_ne ha₁_nn fun ha0 ↦ hwt₀ (ext_blochVec
        (by simpa using (ha₁0 ha0.symm).2 t₀ ht₀) (by simpa using (ha₂0 ha0.symm).2 t₀ ht₀))
      have hv₀_ne : blochVec (b₁ / a₁) (b₂ / a₁) ≠ 0 := fun hv0 ↦ by
        obtain ⟨_, _, hw1, hw2⟩ := hformulas t₀ ht₀
        rw [show b₁ / a₁ = 0 by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hv0,
          zero_mul] at hw1
        rw [show b₂ / a₁ = 0 by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hv0,
          zero_mul] at hw2
        exact hwt₀ (ext_blochVec (by simpa using hw1) (by simpa using hw2))
      exact hcase2 (C.conjChannel_rotMat_eq_one_of_eq_nonunital ha_pos hv₀_ne
        (fun t ht ↦ (hformulas t ht).1) (fun t ht ↦ (hformulas t ht).2.1)
        (fun t ht ↦ (hformulas t ht).2.2.1) (fun t ht ↦ (hformulas t ht).2.2.2))
  · right
    exact hcase2 (C.conjChannel_rotMat_eq_one_of_ne ha_eq
      (fun t ht ↦ (hformulas t ht).1) (fun t ht ↦ (hformulas t ht).2.1))

end MarkovianRebitChannel

/-- Non-vacuity witness for the unital depolarizing rotational branch of Proposition 1
(`classification_of_hasMarkovianAffineComponent`): `θ₁(t) = t`, `θ₂(t) = 0`,
`λ₁(t) = λ₂(t) = e^{-t}`, `w(t) = 0` yields a `MarkovianRebitChannel` with a Markovian affine
component whose linear part at `t = π / 2` is not diagonal. -/
theorem exists_hasMarkovianAffineComponent_unital_rotational_witness :
    ∃ C : MarkovianRebitChannel,
      C.HasMarkovianAffineComponent ∧
      (∀ t : ℝ, 0 ≤ t → C.w t = 0) ∧
      C.linMat (Real.pi / 2) ≠ scaleMat (C.lam₁ (Real.pi / 2)) (C.lam₂ (Real.pi / 2)) := by
  let C : MarkovianRebitChannel :=
    { θ₁ := fun t ↦ t
      lam₁ := fun t ↦ Real.exp (-t)
      lam₂ := fun t ↦ Real.exp (-t)
      θ₂ := fun _ ↦ 0
      w := fun _ ↦ 0
      semigroup := fun t₁ t₂ _ _ v _ ↦ by
        simp only [rebitChannelAction_eq_linear_add_shift, map_zero, add_zero, rotMat_zero,
          mul_one, ← toEuclideanLin_mul]
        refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.toEuclideanLin v) ?_
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add,
            Real.exp_add] <;> ring
      zero_id := fun v _ ↦ by
        simp [rebitChannelAction_eq_linear_add_shift]
      continuousOn_θ₁ := continuousOn_id
      continuousOn_lam₁ := by fun_prop
      continuousOn_lam₂ := by fun_prop
      continuousOn_θ₂ := continuousOn_const
      continuousOn_w := continuousOn_const
      preserves_blochDisk := fun t ht ↦ by
        rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
        intro v hv
        rw [mem_blochDisk_iff_coords] at hv ⊢
        simp only [affineAction_zero, affineAction_one, PiLp.zero_apply, add_zero]
        have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
        have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hsq : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      channel_constraints := fun t ht ↦ by
        have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
        have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [satisfiesChannelConstraints_iff_div (by positivity) (by norm_num) (by norm_num)]
        refine ⟨abs_le.mpr ⟨by linarith, he_le⟩, abs_le.mpr ⟨by linarith, he_le⟩,
          zero_mem_blochDisk, fun _ ↦ rfl, ?_⟩
        simp }
  refine ⟨C, ?_, fun _ _ ↦ rfl, ?_⟩
  · rw [MarkovianRebitChannel.hasMarkovianAffineComponent_iff]
    intro t₁ t₂ _ _ v _
    apply ext_blochVec <;> · simp [C, Real.exp_add]; ring
  · intro heq
    have h01 := congr_fun₂ heq 0 1
    simp [C, MarkovianRebitChannel.linMat_def, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-vacuity witness for the non-unital fixed-frame conjugate branch of Proposition 1
(`classification_of_hasMarkovianAffineComponent`): `θ₁ = θ₂ = 0`, `λ₁(t) = λ₂(t) = e^{-t}`,
`w(t) = ((1/2)(1 - e^{-t}), 0)` yields a `MarkovianRebitChannel` with a Markovian affine
component and `C.w 1 ≠ 0`. -/
theorem exists_hasMarkovianAffineComponent_nonunital_witness :
    ∃ C : MarkovianRebitChannel,
      C.HasMarkovianAffineComponent ∧
      ∃ t : ℝ, 0 ≤ t ∧ C.w t ≠ 0 := by
  let C : MarkovianRebitChannel :=
    { θ₁ := fun _ ↦ 0
      lam₁ := fun t ↦ Real.exp (-t)
      lam₂ := fun t ↦ Real.exp (-t)
      θ₂ := fun _ ↦ 0
      w := fun t ↦ blochVec ((1 / 2) * (1 - Real.exp (-t))) 0
      semigroup := fun t₁ t₂ _ _ v _ ↦ by
        simp only [rebitChannelAction_def, rotMat_zero]
        apply ext_blochVec <;> · simp [Real.exp_add]; ring
      zero_id := fun v _ ↦ by
        simp only [rebitChannelAction_def, rotMat_zero]
        apply ext_blochVec <;> simp
      continuousOn_θ₁ := continuousOn_const
      continuousOn_lam₁ := by fun_prop
      continuousOn_lam₂ := by fun_prop
      continuousOn_θ₂ := continuousOn_const
      continuousOn_w := by
        rw [show (fun t ↦ blochVec ((1 / 2) * (1 - Real.exp (-t))) 0) =
            fun t ↦ WithLp.toLp 2 ![(1 / 2) * (1 - Real.exp (-t)), 0] by
          funext t; apply ext_blochVec <;> simp]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
          (continuousOn_pi.mpr fun i ↦ ?_)
        fin_cases i
        · change ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (1 - Real.exp (-t))) (Set.Ici 0); fun_prop
        · change ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0); exact continuousOn_const
      preserves_blochDisk := fun t ht ↦ by
        rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
        intro v hv
        rw [mem_blochDisk_iff] at hv ⊢
        have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
        have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h_eq : affineAction (Real.exp (-t)) (Real.exp (-t))
            (blochVec ((1 / 2) * (1 - Real.exp (-t))) 0) v =
            Real.exp (-t) • v + blochVec ((1 / 2) * (1 - Real.exp (-t))) 0 := by
          apply ext_blochVec <;> simp
        rw [h_eq]
        have hnorm_w : ‖blochVec ((1 / 2) * (1 - Real.exp (-t))) 0‖ =
            (1 / 2) * (1 - Real.exp (-t)) := by
          rw [norm_eq_sqrt_coords, blochVec_zero, blochVec_one, zero_pow two_ne_zero, add_zero,
            Real.sqrt_sq (by linarith)]
        calc ‖Real.exp (-t) • v + blochVec ((1 / 2) * (1 - Real.exp (-t))) 0‖
            ≤ ‖Real.exp (-t) • v‖ + ‖blochVec ((1 / 2) * (1 - Real.exp (-t))) 0‖ :=
              norm_add_le _ _
          _ = Real.exp (-t) * ‖v‖ + (1 / 2) * (1 - Real.exp (-t)) := by
              rw [norm_smul, Real.norm_of_nonneg he_pos.le, hnorm_w]
          _ ≤ Real.exp (-t) * 1 + (1 / 2) * (1 - Real.exp (-t)) := by
              gcongr
          _ ≤ 1 := by linarith
      channel_constraints := fun t ht ↦ by
        have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
        have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [satisfiesChannelConstraints_iff_div (by positivity) (by norm_num) (by norm_num)]
        refine ⟨abs_le.mpr ⟨by linarith, he_le⟩, abs_le.mpr ⟨by linarith, he_le⟩, ?_, ?_, ?_⟩
        · rw [blochVec_mem_blochDisk_iff]; nlinarith
        · intro hmax
          have h1 : Real.exp (-t) = 1 := by simpa using hmax
          rw [h1, sub_self, mul_zero, blochVec_zero_zero]
        · simp only [blochVec_zero, blochVec_one, zero_pow two_ne_zero, zero_div, add_zero]
          have hden : 0 < (1 + Real.exp (-t) + Real.exp (-t)) *
              (1 + Real.exp (-t) - Real.exp (-t)) := by nlinarith
          rw [div_le_one hden]
          nlinarith }
  refine ⟨C, ?_, 1, zero_le_one, ?_⟩
  · rw [MarkovianRebitChannel.hasMarkovianAffineComponent_iff]
    intro t₁ t₂ _ _ v _
    apply ext_blochVec <;> · simp [C, Real.exp_add]; ring
  · intro hw
    have hw0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw
    simp only [C, blochVec_zero, PiLp.zero_apply] at hw0
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-! ### Part 3: Admissibility formula (`eq:adm`) and Remark 1 (`rem1.1`) -/

/-- Exact equivalence between `SatisfiesChannelConstraints` for the exponential affine family
`(e^{-a₁ t}, e^{-a₂ t}, w(t))` and the admissibility inequality `eq:adm` for `a₁, a₂, t > 0`. -/
theorem satisfiesChannelConstraints_exp_iff_adm {a₁ a₂ b₁ b₂ t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht : 0 < t) :
    SatisfiesChannelConstraints (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t))
      (blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * t)))
        ((b₂ / a₂) * (1 - Real.exp (-a₂ * t)))) ↔
      |Real.exp (-a₁ * t)| ≤ 1 ∧ |Real.exp (-a₂ * t)| ≤ 1 ∧
      blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * t)))
        ((b₂ / a₂) * (1 - Real.exp (-a₂ * t))) ∈ blochDisk ∧
      (max (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t)) = 1 →
        blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * t)))
          ((b₂ / a₂) * (1 - Real.exp (-a₂ * t))) = 0) ∧
      ((b₁ / a₁) ^ 2 * (1 - Real.exp (-a₁ * t)) ^ 2) /
          ((1 + Real.exp (-a₁ * t)) ^ 2 - Real.exp (-2 * a₂ * t)) +
        ((b₂ / a₂) ^ 2 * (1 - Real.exp (-a₂ * t)) ^ 2) /
          ((1 + Real.exp (-a₂ * t)) ^ 2 - Real.exp (-2 * a₁ * t)) ≤ 1 := by
  have he1_pos : 0 < Real.exp (-a₁ * t) := Real.exp_pos _
  have he2_pos : 0 < Real.exp (-a₂ * t) := Real.exp_pos _
  have he1_lt : Real.exp (-a₁ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he2_lt : Real.exp (-a₂ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [satisfiesChannelConstraints_iff_div (by linarith) (by linarith) (by linarith)]
  have hsq1 : Real.exp (-a₁ * t) ^ 2 = Real.exp (-2 * a₁ * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : Real.exp (-a₂ * t) ^ 2 = Real.exp (-2 * a₂ * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hd1 : (1 + Real.exp (-a₁ * t) + Real.exp (-a₂ * t)) *
      (1 + Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) =
      (1 + Real.exp (-a₁ * t)) ^ 2 - Real.exp (-2 * a₂ * t) := by rw [← hsq2]; ring
  have hd2 : (1 + Real.exp (-a₁ * t) + Real.exp (-a₂ * t)) *
      (1 - Real.exp (-a₁ * t) + Real.exp (-a₂ * t)) =
      (1 + Real.exp (-a₂ * t)) ^ 2 - Real.exp (-2 * a₁ * t) := by rw [← hsq1]; ring
  rw [blochVec_zero, blochVec_one, mul_pow, mul_pow, hd1, hd2]

/-- **Remark 1 (`rem1.1`, necessity)**: If inequality `eq:adm` holds for all `t > 0` with
`0 < a₁, 0 < a₂`, then the stationary state Bloch vector `(b₁ / a₁, b₂ / a₂)` belongs to the
Bloch disk `blochDisk`. -/
theorem stationary_mem_blochDisk_of_adm {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hadm : ∀ t : ℝ, 0 < t →
      ((b₁ / a₁) ^ 2 * (1 - Real.exp (-a₁ * t)) ^ 2) /
          ((1 + Real.exp (-a₁ * t)) ^ 2 - Real.exp (-2 * a₂ * t)) +
        ((b₂ / a₂) ^ 2 * (1 - Real.exp (-a₂ * t)) ^ 2) /
          ((1 + Real.exp (-a₂ * t)) ^ 2 - Real.exp (-2 * a₁ * t)) ≤ 1) :
    blochVec (b₁ / a₁) (b₂ / a₂) ∈ blochDisk := by
  have he : ∀ {c : ℝ}, 0 < c →
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) := fun hc ↦
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      Filter.tendsto_id)
  have hterm : ∀ {c₁ c₂ r : ℝ}, 0 < c₁ → 0 < c₂ →
      Filter.Tendsto (fun t : ℝ ↦
          (r ^ 2 * (1 - Real.exp (-c₁ * t)) ^ 2) /
            ((1 + Real.exp (-c₁ * t)) ^ 2 - Real.exp (-2 * c₂ * t)))
        Filter.atTop (nhds (r ^ 2)) := by
    intro c₁ c₂ r hc₁ hc₂
    have he1 := he hc₁
    have he2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * c₂ * t)) Filter.atTop (nhds 0) := by
      simpa [mul_assoc, neg_mul] using he (by linarith : 0 < 2 * c₂)
    have hnum : Filter.Tendsto (fun t : ℝ ↦ r ^ 2 * (1 - Real.exp (-c₁ * t)) ^ 2)
        Filter.atTop (nhds (r ^ 2)) := by
      have h := (tendsto_const_nhds (x := r ^ 2)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub he1).pow 2)
      simpa using h.congr fun _ ↦ rfl
    have hden : Filter.Tendsto (fun t : ℝ ↦ (1 + Real.exp (-c₁ * t)) ^ 2 - Real.exp (-2 * c₂ * t))
        Filter.atTop (nhds 1) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).add he1).pow 2).sub he2
      simpa using h.congr fun _ ↦ rfl
    have hdiv : Filter.Tendsto (fun t : ℝ ↦
        (r ^ 2 * (1 - Real.exp (-c₁ * t)) ^ 2) /
          ((1 + Real.exp (-c₁ * t)) ^ 2 - Real.exp (-2 * c₂ * t)))
        Filter.atTop (nhds (r ^ 2 / 1)) := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  have hsum : Filter.Tendsto (fun t : ℝ ↦
      ((b₁ / a₁) ^ 2 * (1 - Real.exp (-a₁ * t)) ^ 2) /
          ((1 + Real.exp (-a₁ * t)) ^ 2 - Real.exp (-2 * a₂ * t)) +
        ((b₂ / a₂) ^ 2 * (1 - Real.exp (-a₂ * t)) ^ 2) /
          ((1 + Real.exp (-a₂ * t)) ^ 2 - Real.exp (-2 * a₁ * t)))
      Filter.atTop (nhds ((b₁ / a₁) ^ 2 + (b₂ / a₂) ^ 2)) :=
    ((hterm ha₁ ha₂).add (hterm ha₂ ha₁)).congr fun _ ↦ rfl
  exact blochVec_mem_blochDisk_iff.mpr (le_of_tendsto hsum
    (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht using hadm t ht))

/-- **Remark 1 (`rem1.1`, non-sufficiency / Figure 2)**: Membership `(b₁ / a₁, b₂ / a₂) ∈ blochDisk`
does not imply the admissibility inequality `eq:adm` for all `t > 0`. Explicitly, for `a₁ = 1/2`,
`a₂ = 1/100`, `b₁ = 2/5`, `b₂ = 0`, the stationary vector `(4/5, 0)` lies in `blochDisk`, while
the left-hand side of `eq:adm` exceeds `1` at `t = 10`. -/
theorem exists_stationary_mem_blochDisk_not_adm :
    ∃ a₁ a₂ b₁ b₂ t : ℝ,
      0 < a₁ ∧ 0 < a₂ ∧ 0 < t ∧
      blochVec (b₁ / a₁) (b₂ / a₂) ∈ blochDisk ∧
      1 < ((b₁ / a₁) ^ 2 * (1 - Real.exp (-a₁ * t)) ^ 2) /
            ((1 + Real.exp (-a₁ * t)) ^ 2 - Real.exp (-2 * a₂ * t)) +
          ((b₂ / a₂) ^ 2 * (1 - Real.exp (-a₂ * t)) ^ 2) /
            ((1 + Real.exp (-a₂ * t)) ^ 2 - Real.exp (-2 * a₁ * t)) := by
  refine ⟨1 / 2, 1 / 100, 2 / 5, 0, 10, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [blochVec_mem_blochDisk_iff]; norm_num
  · rw [show -(1 / 2 : ℝ) * 10 = -5 by norm_num,
      show -2 * (1 / 100 : ℝ) * 10 = -(1 / 5 : ℝ) by norm_num]
    have h0 : (0 / (1 / 100 : ℝ)) ^ 2 * (1 - Real.exp (-(1 / 100 : ℝ) * 10)) ^ 2 /
        ((1 + Real.exp (-(1 / 100 : ℝ) * 10)) ^ 2 - Real.exp (-2 * (1 / 2 : ℝ) * 10)) = 0 := by
      simp
    rw [h0, add_zero]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp5 : (32 : ℝ) ≤ Real.exp 5 := by
      rw [show Real.exp 5 = Real.exp 1 ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) hexp1 5
    have he5_pos : 0 < Real.exp (-5 : ℝ) := Real.exp_pos _
    have he5_le : Real.exp (-5 : ℝ) ≤ 1 / 32 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp5
    have he2_ge : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    have he2_lt : Real.exp (-(1 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [lt_div_iff₀ (by nlinarith : 0 < (1 + Real.exp (-5 : ℝ)) ^ 2 - Real.exp (-(1 / 5 : ℝ))),
      one_mul, show ((2 / 5 : ℝ) / (1 / 2 : ℝ)) ^ 2 = 16 / 25 by norm_num]
    nlinarith

/-- Global equivalence between `SatisfiesChannelConstraints` for all `t ≥ 0` on the exponential
affine family `(e^{-a₁ t}, e^{-a₂ t}, w(t))` and the admissibility inequality `eq:adm` for all
`t > 0` (`MarkovRebit.tex:462-467`). -/
theorem forall_satisfiesChannelConstraints_exp_iff_forall_adm {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t))
      (blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * t)))
        ((b₂ / a₂) * (1 - Real.exp (-a₂ * t))))) ↔
      ∀ t : ℝ, 0 < t →
        ((b₁ / a₁) ^ 2 * (1 - Real.exp (-a₁ * t)) ^ 2) /
            ((1 + Real.exp (-a₁ * t)) ^ 2 - Real.exp (-2 * a₂ * t)) +
          ((b₂ / a₂) ^ 2 * (1 - Real.exp (-a₂ * t)) ^ 2) /
            ((1 + Real.exp (-a₂ * t)) ^ 2 - Real.exp (-2 * a₁ * t)) ≤ 1 := by
  constructor
  · intro h t ht
    exact ((satisfiesChannelConstraints_exp_iff_adm ha₁ ha₂ ht).mp (h t ht.le)).2.2.2.2
  · intro hadm t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [mul_zero, Real.exp_zero, sub_self, blochVec_zero_zero]
      rw [satisfiesChannelConstraints_iff_div (by norm_num) (by norm_num) (by norm_num)]
      simp
    · have hstat : (b₁ / a₁) ^ 2 + (b₂ / a₂) ^ 2 ≤ 1 :=
        blochVec_mem_blochDisk_iff.mp (stationary_mem_blochDisk_of_adm ha₁ ha₂ hadm)
      have he1_pos : 0 < Real.exp (-a₁ * t) := Real.exp_pos _
      have he2_pos : 0 < Real.exp (-a₂ * t) := Real.exp_pos _
      have he1_lt : Real.exp (-a₁ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have he2_lt : Real.exp (-a₂ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1_sq : (1 - Real.exp (-a₁ * t)) ^ 2 ≤ 1 := by nlinarith
      have h2_sq : (1 - Real.exp (-a₂ * t)) ^ 2 ≤ 1 := by nlinarith
      have hw_mem : blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * t)))
          ((b₂ / a₂) * (1 - Real.exp (-a₂ * t))) ∈ blochDisk := by
        rw [blochVec_mem_blochDisk_iff, mul_pow, mul_pow]
        have hle1 : (b₁ / a₁) ^ 2 * (1 - Real.exp (-a₁ * t)) ^ 2 ≤ (b₁ / a₁) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) h1_sq
        have hle2 : (b₂ / a₂) ^ 2 * (1 - Real.exp (-a₂ * t)) ^ 2 ≤ (b₂ / a₂) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) h2_sq
        linarith
      refine (satisfiesChannelConstraints_exp_iff_adm ha₁ ha₂ ht_pos).mpr
        ⟨abs_le.mpr ⟨by linarith, he1_lt.le⟩, abs_le.mpr ⟨by linarith, he2_lt.le⟩, hw_mem,
          fun hmax ↦ absurd hmax (max_lt he1_lt he2_lt).ne, hadm t ht_pos⟩

/-! ### Part 4: Non-Markovian affine component counterexample -/

private lemma sqrt_one_add_sq_add_le_exp {t : ℝ} (ht : 0 ≤ t) :
    √(1 + t ^ 2) + t ≤ Real.exp t := by
  let f : ℝ → ℝ := fun s ↦ Real.exp s - Real.exp (-s) - 2 * s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Real.exp s + Real.exp (-s) - 2) s := fun s ↦ by
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h3 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    simpa [f, sub_neg_eq_add] using ((Real.hasDerivAt_exp s).fun_sub h2).fun_sub h3
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hf_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hf_deriv s).deriv]
    have hpos : 0 < Real.exp s := Real.exp_pos s
    have hprod : Real.exp s * (Real.exp s + Real.exp (-s) - 2) = (Real.exp s - 1) ^ 2 := by
      rw [mul_sub, mul_add, Real.exp_neg, mul_inv_cancel₀ hpos.ne']; ring
    nlinarith [sq_nonneg (Real.exp s - 1)]
  have hf_nn : 0 ≤ f t := by linarith [hf_mono ht, show f 0 = 0 by simp [f]]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hexp_id : Real.exp t * f t = (Real.exp t - t) ^ 2 - (1 + t ^ 2) := by
    dsimp [f]; rw [mul_sub, mul_sub, Real.exp_neg, mul_inv_cancel₀ hpos.ne']; ring
  have hsqrt : √(1 + t ^ 2) ≤ Real.exp t - t := by
    rw [Real.sqrt_le_left (by linarith [Real.add_one_le_exp t])]
    nlinarith [mul_nonneg hpos.le hf_nn]
  linarith

private lemma nonMarkovianAffine_mat_eq (t : ℝ) :
    rotMat (Real.arctan t / 2) *
        scaleMat (Real.exp (-t) * (√(1 + t ^ 2) + t))
          (Real.exp (-t) * (√(1 + t ^ 2) - t)) *
        rotMat (Real.arctan t / 2) =
      Real.exp (-t) • (sigma0 + t • (sigma1 + sigma3)) := by
  have hcomm : sigma1 * rotMat (Real.arctan t / 2) =
      rotMat (-(Real.arctan t / 2)) * sigma1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hscale : scaleMat (Real.exp (-t) * (√(1 + t ^ 2) + t))
      (Real.exp (-t) * (√(1 + t ^ 2) - t)) =
      (Real.exp (-t) * √(1 + t ^ 2)) • sigma0 + (Real.exp (-t) * t) • sigma1 := by
    rw [scaleMat_eq_pauli]; congr 1 <;> · congr 1; ring
  have hsqrt_pos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hscale, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_sigma0, ← rotMat_add,
    show Real.arctan t / 2 + Real.arctan t / 2 = Real.arctan t by ring, mul_assoc, hcomm,
    ← mul_assoc, rotMat_mul_neg, one_mul, rotMat_def, Real.cos_arctan, Real.sin_arctan,
    smul_add, smul_smul, smul_smul,
    show Real.exp (-t) * √(1 + t ^ 2) * (1 / √(1 + t ^ 2)) = Real.exp (-t) by
      field_simp [hsqrt_pos.ne'],
    show Real.exp (-t) * √(1 + t ^ 2) * (t / √(1 + t ^ 2)) = Real.exp (-t) * t by
      field_simp [hsqrt_pos.ne']]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma nonMarkovianAffine_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (-t) * (√(1 + t ^ 2) - t) ∧
      Real.exp (-t) * (√(1 + t ^ 2) - t) ≤ Real.exp (-t) * (√(1 + t ^ 2) + t) ∧
      Real.exp (-t) * (√(1 + t ^ 2) + t) ≤ 1 := by
  have hl1_le : Real.exp (-t) * (√(1 + t ^ 2) + t) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t), mul_one]
    exact sqrt_one_add_sq_add_le_exp ht
  have hl2_nn : 0 ≤ Real.exp (-t) * (√(1 + t ^ 2) - t) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr <|
      (Real.sqrt_sq ht).symm.le.trans (Real.sqrt_le_sqrt (by linarith)))
  exact ⟨hl2_nn, mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le, hl1_le⟩

/-- Explicit Markovian rebit channel from Section 2.2 (`arXiv:2606.08117v1`, eqs. (491)–(503))
whose affine component is not Markovian: `θ₁(t) = θ₂(t) = arctan(t) / 2`,
`λ₁(t) = e^{-t} (√(1 + t²) + t)`, `λ₂(t) = e^{-t} (√(1 + t²) - t)`, `w(t) = 0`. -/
def nonMarkovianAffineChannel : MarkovianRebitChannel where
  θ₁ t := Real.arctan t / 2
  lam₁ t := Real.exp (-t) * (√(1 + t ^ 2) + t)
  lam₂ t := Real.exp (-t) * (√(1 + t ^ 2) - t)
  θ₂ t := Real.arctan t / 2
  w _ := 0
  semigroup t₁ t₂ _ _ v _ := by
    simp only [rebitChannelAction_eq_linear_add_shift, map_zero, add_zero,
      nonMarkovianAffine_mat_eq, ← toEuclideanLin_mul]
    congr 1
    have hnilp : (sigma1 + sigma3) * (sigma1 + sigma3) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hmul : (sigma0 + t₁ • (sigma1 + sigma3)) * (sigma0 + t₂ • (sigma1 + sigma3)) =
        sigma0 + (t₁ + t₂) • (sigma1 + sigma3) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sigma0_mul, sigma0_mul, mul_sigma0,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hnilp, smul_zero, add_zero, add_assoc,
        ← add_smul, add_comm t₂ t₁]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, hmul, neg_add]
  zero_id v _ := by simp [rebitChannelAction_eq_linear_add_shift]
  continuousOn_θ₁ := (Real.continuous_arctan.div_const 2).continuousOn
  continuousOn_lam₁ := by fun_prop
  continuousOn_lam₂ := by fun_prop
  continuousOn_θ₂ := (Real.continuous_arctan.div_const 2).continuousOn
  continuousOn_w := continuousOn_const
  preserves_blochDisk t ht := by
    rw [preservesBlochDisk_rebitChannelAction_iff, preservesBlochDisk_iff]
    intro v hv
    obtain ⟨hl2_nn, hl2_le, hl1_le⟩ := nonMarkovianAffine_bounds ht
    rw [mem_blochDisk_iff_coords] at hv ⊢
    simp only [affineAction_zero, affineAction_one, PiLp.zero_apply, add_zero]
    have h1 : (Real.exp (-t) * (√(1 + t ^ 2) + t)) ^ 2 ≤ 1 := by nlinarith
    have h2 : (Real.exp (-t) * (√(1 + t ^ 2) - t)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  channel_constraints t ht := by
    set l1 := Real.exp (-t) * (√(1 + t ^ 2) + t)
    set l2 := Real.exp (-t) * (√(1 + t ^ 2) - t)
    obtain ⟨hl2_nn, hl2_le, hl1_le⟩ := nonMarkovianAffine_bounds ht
    rw [satisfiesChannelConstraints_iff]
    refine ⟨?_, abs_le.mpr ⟨by linarith, hl1_le⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      zero_mem_blochDisk, fun _ ↦ rfl⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_symmChoiMatrix l1 l2 0, fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (symmChoiMatrix l1 l2 0) *ᵥ x =
        (1 + l1 + l2) * x 0 ^ 2 + (1 + l1 - l2) * x 1 ^ 2 + (1 - l1 + l2) * x 2 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hq]
    have ha : 0 ≤ 1 + l1 + l2 := by linarith
    have hb : 0 ≤ 1 + l1 - l2 := by linarith
    have hc : 0 ≤ 1 - l1 + l2 := by linarith
    positivity

@[simp]
theorem nonMarkovianAffineChannel_θ₁ (t : ℝ) :
    nonMarkovianAffineChannel.θ₁ t = Real.arctan t / 2 := by rfl

@[simp]
theorem nonMarkovianAffineChannel_θ₂ (t : ℝ) :
    nonMarkovianAffineChannel.θ₂ t = Real.arctan t / 2 := by rfl

@[simp]
theorem nonMarkovianAffineChannel_lam₁ (t : ℝ) :
    nonMarkovianAffineChannel.lam₁ t = Real.exp (-t) * (√(1 + t ^ 2) + t) := by rfl

@[simp]
theorem nonMarkovianAffineChannel_lam₂ (t : ℝ) :
    nonMarkovianAffineChannel.lam₂ t = Real.exp (-t) * (√(1 + t ^ 2) - t) := by rfl

@[simp]
theorem nonMarkovianAffineChannel_w (t : ℝ) :
    nonMarkovianAffineChannel.w t = 0 := by rfl

/-- Explicit `2 × 2` linear matrix of `nonMarkovianAffineChannel` matching Section 2.2:
`C(t) = e^{-t} ((1 + t, -t), (t, 1 - t))`. -/
theorem nonMarkovianAffineChannel_linMat (t : ℝ) :
    nonMarkovianAffineChannel.linMat t =
      Matrix.of ![![Real.exp (-t) * (1 + t), -(Real.exp (-t) * t)],
        ![Real.exp (-t) * t, Real.exp (-t) * (1 - t)]] := by
  rw [MarkovianRebitChannel.linMat_def, nonMarkovianAffineChannel_θ₁,
    nonMarkovianAffineChannel_lam₁, nonMarkovianAffineChannel_lam₂,
    nonMarkovianAffineChannel_θ₂, nonMarkovianAffine_mat_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add, sub_eq_add_neg]

/-- The affine component of `nonMarkovianAffineChannel` is not Markovian. -/
theorem not_hasMarkovianAffineComponent_nonMarkovianAffineChannel :
    ¬nonMarkovianAffineChannel.HasMarkovianAffineComponent := by
  intro h
  have h11 := nonMarkovianAffineChannel.lam₁_add_of_hasMarkovianAffine h zero_le_one zero_le_one
  simp only [nonMarkovianAffineChannel_lam₁] at h11
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h11
  have hexp : Real.exp (-2 : ℝ) * (√(1 + 2 ^ 2) + 2) =
      Real.exp (-2 : ℝ) * ((√(1 + 1 ^ 2) + 1) ^ 2) := by
    have hmul : Real.exp (-1 : ℝ) * (√(1 + 1 ^ 2) + 1) *
        (Real.exp (-1 : ℝ) * (√(1 + 1 ^ 2) + 1)) =
        (Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ)) * (√(1 + 1 ^ 2) + 1) ^ 2 := by ring
    rw [hmul, ← Real.exp_add] at h11
    simpa [show (-1 : ℝ) + -1 = -2 by norm_num] using h11
  have hrad : √5 + 2 = (√2 + 1) ^ 2 := by
    have hc := mul_left_cancel₀ (Real.exp_pos (-2 : ℝ)).ne' hexp
    norm_num at hc; exact hc
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : √5 = 1 + 2 * √2 := by nlinarith
  linarith [Real.sqrt_nonneg (2 : ℝ), show 4 * √2 = -4 by nlinarith]

end Papers.arxiv_2606_08117

end
