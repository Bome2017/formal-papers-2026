module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_24489.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2607_24489.AsymptoticLimits
import Papers.arxiv_2607_24489.TrigSums

/-!
# Asymptotic Limits of Alternating Harmonic Integral Sums

This module formalizes the asymptotic evaluations of the five alternating harmonic sine and cosine
integral sums over the zero-free subintervals of $[0, \rho\pi]$ and $[\pi/2, \rho\pi]$ as the
frequency parameter $k \to \infty$.

## Main declarations

* `tendsto_sum_sinHarmDiff_odd`: asymptotic limit of the alternating `sinHarmDiff` integral sum
  for odd $j$ and $\rho > 0$.
* `tendsto_sum_cosHarmDiff_even`: asymptotic limit of the alternating `cosHarmDiff` integral sum
  for positive even $j$ and $\rho > 0$.
* `tendsto_sum_cosHarmDiff_two_mul`: asymptotic limit of the double-step alternating
  `cosHarmDiff` integral sum for $j > 0$ and $\rho > 0$.
* `tendsto_sum_sinHarmDiff_half_odd`: asymptotic limit of the half-interval alternating
  `sinHarmDiff` integral sum on $[\pi/2, \rho\pi]$ for odd $j$ and $\rho > 1 / 2$.
* `tendsto_sum_cosHarmDiff_half_odd`: asymptotic limit of the half-interval alternating
  `cosHarmDiff` integral sum on $[\pi/2, \rho\pi]$ for odd $j$ and $\rho > 1 / 2$.

## Source correspondence

Formalized from `arXiv:2607.24489v1` (Section 2.2):

*  (1): `tendsto_sum_sinHarmDiff_odd` (generalized from rational
  $\rho \in (0, 1/2]$ and $r \in \{0, 1\}$ to arbitrary real $\rho > 0$ and $r \in \mathbb{Z}$).
*  (2): `tendsto_sum_cosHarmDiff_even` (generalized to arbitrary real $\rho > 0$,
  positive even $j$, and $r \in \mathbb{Z}$).
* : `tendsto_sum_cosHarmDiff_two_mul` (generalized to arbitrary $j > 0$,
  real $\rho > 0$, and $r \in \mathbb{Z}$).
*  (first and second equations): `tendsto_sum_sinHarmDiff_half_odd`,
  `tendsto_sum_cosHarmDiff_half_odd` (generalized to arbitrary real $\rho > 1 / 2$ and
  $r \in \mathbb{Z}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ### Antiderivatives and endpoint evaluations for `sinHarmDiff` and `cosHarmDiff` -/

private noncomputable def sinHarmAntideriv (j k : ℕ) (x : ℝ) : ℝ :=
  -Real.cos ((j : ℝ) * (k : ℝ) * x) / ((j : ℝ) * (k : ℝ)) + Real.cos ((j : ℝ) * x) / (j : ℝ)

private noncomputable def cosHarmAntideriv (j k : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((j : ℝ) * (k : ℝ) * x) / ((j : ℝ) * (k : ℝ)) - Real.sin ((j : ℝ) * x) / (j : ℝ)

private lemma hasDerivAt_cos_mul_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t) / c) (-Real.sin (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
  convert hlin.cos.div_const c using 1; field_simp [hc]

private lemma hasDerivAt_neg_cos_mul_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / c) (Real.sin (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
  convert hlin.cos.neg.div_const c using 1; field_simp [hc]

private lemma hasDerivAt_sin_mul_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
  convert hlin.sin.div_const c using 1; field_simp [hc]

private lemma integral_sinHarmDiff {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (a b : ℝ) :
    (∫ x in a..b, sinHarmDiff j k x) = sinHarmAntideriv j k b - sinHarmAntideriv j k a := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hjk : (j : ℝ) * (k : ℝ) ≠ 0 := mul_ne_zero hj' (Nat.cast_ne_zero.mpr hk.ne')
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
    (intervalIntegrable_sinHarmDiff j k a b)
  rw [sinHarmDiff_def, sub_eq_add_neg]
  exact (hasDerivAt_neg_cos_mul_div hjk x).add (hasDerivAt_cos_mul_div hj' x)

private lemma integral_cosHarmDiff {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (a b : ℝ) :
    (∫ x in a..b, cosHarmDiff j k x) = cosHarmAntideriv j k b - cosHarmAntideriv j k a := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hjk : (j : ℝ) * (k : ℝ) ≠ 0 := mul_ne_zero hj' (Nat.cast_ne_zero.mpr hk.ne')
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
    (intervalIntegrable_cosHarmDiff j k a b)
  rw [cosHarmDiff_def]
  exact (hasDerivAt_sin_mul_div hjk x).sub (hasDerivAt_sin_mul_div hj' x)

private lemma cos_add_even_mul_pi {z : ℤ} (hz : Even z) (θ : ℝ) :
    Real.cos (θ + (z : ℝ) * Real.pi) = Real.cos θ := by
  rcases hz with ⟨q, rfl⟩
  rw [show θ + ((q + q : ℤ) : ℝ) * Real.pi = θ + (q : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi θ q

private lemma sin_add_even_mul_pi {z : ℤ} (hz : Even z) (θ : ℝ) :
    Real.sin (θ + (z : ℝ) * Real.pi) = Real.sin θ := by
  rcases hz with ⟨q, rfl⟩
  rw [show θ + ((q + q : ℤ) : ℝ) * Real.pi = θ + (q : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.sin_add_int_mul_two_pi θ q

private lemma cos_neg_add_odd_mul_pi {z : ℤ} (hz : Odd z) (θ : ℝ) :
    Real.cos (-θ + (z : ℝ) * Real.pi) = -Real.cos θ := by
  rcases hz with ⟨q, rfl⟩
  rw [show -θ + ((2 * q + 1 : ℤ) : ℝ) * Real.pi =
      -θ + Real.pi + (q : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]

private lemma mul_div_sub_one_pi (j k : ℕ) (hk1 : (k : ℝ) - 1 ≠ 0) (m : ℤ) :
    (j : ℝ) * (k : ℝ) * ((m : ℝ) * Real.pi / ((k : ℝ) - 1)) =
      (j : ℝ) * (m : ℝ) * Real.pi / ((k : ℝ) - 1) + (((j : ℤ) * m : ℤ) : ℝ) * Real.pi := by
  push_cast; field_simp [hk1]; ring

private lemma mul_div_add_one_pi (j k : ℕ) (m : ℤ) :
    (j : ℝ) * (k : ℝ) * ((m : ℝ) * Real.pi / ((k : ℝ) + 1)) =
      -((j : ℝ) * (m : ℝ) * Real.pi / ((k : ℝ) + 1)) + (((j : ℤ) * m : ℤ) : ℝ) * Real.pi := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hk1]; ring

private lemma sinHarmAntideriv_div_sub_one {j k : ℕ} (hj : 0 < j) (hk0 : 0 < k)
    (hk1 : (k : ℝ) - 1 ≠ 0) {m : ℤ} (hm : Even ((j : ℤ) * m)) :
    sinHarmAntideriv j k ((m : ℝ) * Real.pi / ((k : ℝ) - 1)) =
      -(1 / (j : ℝ)) * (1 / (k : ℝ) - 1) *
        Real.cos ((j : ℝ) * (m : ℝ) * Real.pi / ((k : ℝ) - 1)) := by
  rw [sinHarmAntideriv, mul_div_sub_one_pi j k hk1 m, cos_add_even_mul_pi hm, mul_div_assoc']
  field_simp [Nat.cast_ne_zero.mpr hj.ne', Nat.cast_ne_zero.mpr hk0.ne']; ring

private lemma sinHarmAntideriv_div_add_one {j k : ℕ} (hj : 0 < j) (hk0 : 0 < k) {m : ℤ}
    (hm : Odd ((j : ℤ) * m)) :
    sinHarmAntideriv j k ((m : ℝ) * Real.pi / ((k : ℝ) + 1)) =
      1 / (j : ℝ) * (1 / (k : ℝ) + 1) *
        Real.cos ((j : ℝ) * (m : ℝ) * Real.pi / ((k : ℝ) + 1)) := by
  rw [sinHarmAntideriv, mul_div_add_one_pi j k m, cos_neg_add_odd_mul_pi hm, mul_div_assoc']
  field_simp [Nat.cast_ne_zero.mpr hj.ne', Nat.cast_ne_zero.mpr hk0.ne']

private lemma cosHarmAntideriv_div_sub_one {j k : ℕ} (hj : 0 < j) (hk0 : 0 < k)
    (hk1 : (k : ℝ) - 1 ≠ 0) {m : ℤ} (hm : Even ((j : ℤ) * m)) :
    cosHarmAntideriv j k ((m : ℝ) * Real.pi / ((k : ℝ) - 1)) =
      1 / (j : ℝ) * (1 / (k : ℝ) - 1) *
        Real.sin ((j : ℝ) * (m : ℝ) * Real.pi / ((k : ℝ) - 1)) := by
  rw [cosHarmAntideriv, mul_div_sub_one_pi j k hk1 m, sin_add_even_mul_pi hm, mul_div_assoc']
  field_simp [Nat.cast_ne_zero.mpr hj.ne', Nat.cast_ne_zero.mpr hk0.ne']

private lemma cosHarmAntideriv_div_add_one {j k : ℕ} (hj : 0 < j) (hk0 : 0 < k) {m : ℤ}
    (hm : Even ((j : ℤ) * m)) :
    cosHarmAntideriv j k ((m : ℝ) * Real.pi / ((k : ℝ) + 1)) =
      -(1 / (j : ℝ)) * (1 / (k : ℝ) + 1) *
        Real.sin ((j : ℝ) * (m : ℝ) * Real.pi / ((k : ℝ) + 1)) := by
  rw [cosHarmAntideriv, mul_div_add_one_pi j k m, sin_add_even_mul_pi hm, Real.sin_neg,
    mul_div_assoc']
  field_simp [Nat.cast_ne_zero.mpr hj.ne', Nat.cast_ne_zero.mpr hk0.ne']; ring

/-! ### Reindexing, trigonometric product-to-sum helpers, and affine bounded limits -/

private lemma toNat_cast_of_nonneg {M : ℤ} (hM : 0 ≤ M) : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hM

private lemma sum_Icc_int_eq_sum_Icc_toNat {α : Type*} [AddCommMonoid α] {M : ℤ} (hM : 0 ≤ M)
    (f : ℤ → α) :
    ∑ l ∈ Finset.Icc (1 : ℤ) M, f l = ∑ l ∈ Finset.Icc (1 : ℕ) M.toNat, f (l : ℤ) := by
  symm
  refine Finset.sum_nbij (fun l : ℕ ↦ (l : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
  · intro l₁ _ l₂ _ h; exact Int.ofNat.inj h
  · intro m hm
    simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hm ⊢
    exact ⟨m.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩

private lemma sin_odd_mul_pi_div_two_add {j : ℕ} (hj : Odd j) (ψ : ℝ) :
    Real.sin ((j : ℝ) * Real.pi / 2 + ψ) = (-1 : ℝ) ^ ((j - 1) / 2) * Real.cos ψ := by
  obtain ⟨m, rfl⟩ := hj
  rw [show (2 * m + 1 - 1) / 2 = m by omega,
    show ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 + ψ =
      ψ + Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]

private lemma cos_odd_mul_pi_div_two_add {j : ℕ} (hj : Odd j) (ψ : ℝ) :
    Real.cos ((j : ℝ) * Real.pi / 2 + ψ) = -((-1 : ℝ) ^ ((j - 1) / 2) * Real.sin ψ) := by
  obtain ⟨m, rfl⟩ := hj
  rw [show (2 * m + 1 - 1) / 2 = m by omega,
    show ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 + ψ =
      ψ + Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring,
    Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
  ring

private lemma mul_cos_sin_div_two_sin (c₀ θ A : ℝ) (hθ : Real.sin θ ≠ 0) :
    2 * c₀ * Real.cos θ * (Real.sin A / (2 * Real.sin θ)) =
      c₀ * (Real.sin (A + θ) / Real.sin θ) - c₀ * Real.cos A := by
  have h : Real.cos θ * Real.sin A = Real.sin (A + θ) - Real.cos A * Real.sin θ := by
    rw [Real.sin_add]; ring
  calc 2 * c₀ * Real.cos θ * (Real.sin A / (2 * Real.sin θ))
      = c₀ * ((Real.cos θ * Real.sin A) / Real.sin θ) := by field_simp [hθ]
    _ = c₀ * (Real.sin (A + θ) / Real.sin θ) - c₀ * Real.cos A := by rw [h]; field_simp [hθ]

private lemma mul_cos_one_sub_cos_div_two_sin (c₀ θ A : ℝ) (hθ : Real.sin θ ≠ 0) :
    2 * c₀ * Real.cos θ * ((1 - Real.cos A) / (2 * Real.sin θ)) =
      c₀ * ((Real.cos θ - Real.cos (A + θ)) / Real.sin θ) - c₀ * Real.sin A := by
  have h : Real.cos θ * (1 - Real.cos A) =
      (Real.cos θ - Real.cos (A + θ)) - Real.sin A * Real.sin θ := by rw [Real.cos_add]; ring
  calc 2 * c₀ * Real.cos θ * ((1 - Real.cos A) / (2 * Real.sin θ))
      = c₀ * ((Real.cos θ * (1 - Real.cos A)) / Real.sin θ) := by field_simp [hθ]
    _ = _ := by rw [h]; field_simp [hθ]

private lemma mul_cos_sin_sub_cos_div_two_sin (c₀ s θ A B : ℝ) (hθ : Real.sin θ ≠ 0) :
    2 * c₀ * Real.cos θ * ((Real.sin A - s * Real.cos B) / (2 * Real.sin θ)) =
      c₀ * ((Real.sin (A - θ) - s * Real.cos (B + θ)) / Real.sin θ) +
        c₀ * (Real.cos A - s * Real.sin B) := by
  have h : Real.cos θ * (Real.sin A - s * Real.cos B) =
      (Real.sin (A - θ) - s * Real.cos (B + θ)) + (Real.cos A - s * Real.sin B) * Real.sin θ := by
    rw [Real.sin_sub, Real.cos_add]; ring
  calc 2 * c₀ * Real.cos θ * ((Real.sin A - s * Real.cos B) / (2 * Real.sin θ))
      = c₀ * ((Real.cos θ * (Real.sin A - s * Real.cos B)) / Real.sin θ) := by field_simp [hθ]
    _ = _ := by rw [h]; field_simp [hθ]

private lemma mul_cos_neg_sin_sub_cos_div_two_sin (c₀ s θ A B : ℝ) (hθ : Real.sin θ ≠ 0) :
    2 * c₀ * Real.cos θ * ((-(s * Real.sin B) - Real.cos A) / (2 * Real.sin θ)) =
      c₀ * ((-(s * Real.sin (B + θ)) - Real.cos (A + θ)) / Real.sin θ) +
        c₀ * (s * Real.cos B - Real.sin A) := by
  have h : Real.cos θ * (-(s * Real.sin B) - Real.cos A) =
      (-(s * Real.sin (B + θ)) - Real.cos (A + θ)) +
        (s * Real.cos B - Real.sin A) * Real.sin θ := by
    rw [Real.sin_add, Real.cos_add]; ring
  calc 2 * c₀ * Real.cos θ * ((-(s * Real.sin B) - Real.cos A) / (2 * Real.sin θ))
      = c₀ * ((Real.cos θ * (-(s * Real.sin B) - Real.cos A)) / Real.sin θ) := by field_simp [hθ]
    _ = _ := by rw [h]; field_simp [hθ]

private lemma abs_fract_le_one (x : ℝ) : |Int.fract x| ≤ 1 := by
  rw [abs_of_nonneg (Int.fract_nonneg x)]; exact le_of_lt (Int.fract_lt_one x)

private lemma abs_ceil_sub_le_one (x : ℝ) : |(⌈x⌉ : ℝ) - x| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil x))]; linarith [Int.ceil_lt_add_one x]

private lemma bdd_affine_of_le_one {u : ℕ → ℝ} (hu : ∀ k, |u k| ≤ 1) (a b : ℝ) :
    ∃ M : ℝ, ∀ k : ℕ, |a * u k + b| ≤ M := by
  refine ⟨|a| + |b|, fun k ↦ (abs_add_le _ _).trans ?_⟩
  rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (hu k) (abs_nonneg a)]

private lemma tendsto_congr_nhds {α : Type*} {l : Filter α} {f g : α → ℝ} {L₁ L₂ : ℝ}
    (hg : Tendsto g l (𝓝 L₁)) (hL : L₁ = L₂) (hfg : ∀ᶠ k in l, g k = f k) :
    Tendsto f l (𝓝 L₂) :=
  (hL ▸ hg).congr' hfg

private lemma tendsto_cos_div_sin_affine {u : ℕ → ℝ} (hu : ∀ k, |u k| ≤ 1) (a b₁ b₂ γ : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) * Real.cos ((a * u k + b₁) * x / ((k : ℝ) - 1) + γ) /
          Real.sin (x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) * Real.cos ((a * u k + b₂) * x / ((k : ℝ) + 1) + γ) /
          Real.sin (x / ((k : ℝ) + 1)))
      atTop (𝓝 (4 / x * Real.cos γ + (b₁ - b₂) * Real.sin γ)) := by
  have h := tendsto_cos_div_sin_comb_of_bounded (α₁ := fun k ↦ a * u k + b₁)
    (α₂ := fun k ↦ a * u k + b₂) (Δ := b₁ - b₂) (β := 1) γ one_ne_zero hx
    (bdd_affine_of_le_one hu a b₁) (bdd_affine_of_le_one hu a b₂)
    (by
      have hd : (fun k ↦ (a * u k + b₁) - (a * u k + b₂)) = fun _ ↦ b₁ - b₂ := by ext; ring
      rw [hd]; exact tendsto_const_nhds)
  simpa only [one_mul, div_one] using h

private lemma tendsto_sin_div_sin_affine {u : ℕ → ℝ} (hu : ∀ k, |u k| ≤ 1) (a b₁ b₂ γ : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) * Real.sin ((a * u k + b₁) * x / ((k : ℝ) - 1) + γ) /
          Real.sin (x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) * Real.sin ((a * u k + b₂) * x / ((k : ℝ) + 1) + γ) /
          Real.sin (x / ((k : ℝ) + 1)))
      atTop (𝓝 (4 / x * Real.sin γ - (b₁ - b₂) * Real.cos γ)) := by
  have h := tendsto_sin_div_sin_comb_of_bounded (α₁ := fun k ↦ a * u k + b₁)
    (α₂ := fun k ↦ a * u k + b₂) (Δ := b₁ - b₂) (β := 1) γ one_ne_zero hx
    (bdd_affine_of_le_one hu a b₁) (bdd_affine_of_le_one hu a b₂)
    (by
      have hd : (fun k ↦ (a * u k + b₁) - (a * u k + b₂)) = fun _ ↦ b₁ - b₂ := by ext; ring
      rw [hd]; exact tendsto_const_nhds)
  simpa only [one_mul, div_one] using h

private lemma tendsto_sub_one_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma tendsto_add_one_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma eventually_sin_mul_pi_div_ne_zero {c : ℝ} (hc : 0 < c) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) :
    ∀ᶠ k : ℕ in atTop, Real.sin (c * Real.pi / s k) ≠ 0 := by
  filter_upwards [hs.eventually (eventually_gt_atTop c)] with k hk
  have hs_pos : 0 < s k := lt_trans hc hk
  have hpos : 0 < c * Real.pi / s k := div_pos (mul_pos hc Real.pi_pos) hs_pos
  have hlt : c * Real.pi / s k < Real.pi := by
    rw [div_lt_iff₀ hs_pos]; nlinarith [Real.pi_pos]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

private lemma eventually_harmonic_setup {c : ℝ} (hc : 0 < c) {M : ℕ → ℤ}
    (hM : ∀ᶠ k : ℕ in atTop, 0 ≤ M k) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ (k : ℝ) - 1 ≠ 0 ∧ (k : ℝ) + 1 ≠ 0 ∧ 0 ≤ M k ∧
      Real.sin (c * Real.pi / ((k : ℝ) - 1)) ≠ 0 ∧
      Real.sin (c * Real.pi / ((k : ℝ) + 1)) ≠ 0 := by
  filter_upwards [eventually_ge_atTop 2, hM,
    eventually_sin_mul_pi_div_ne_zero hc tendsto_sub_one_atTop,
    eventually_sin_mul_pi_div_ne_zero hc tendsto_add_one_atTop] with k hk2 hMk hsub hadd
  have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  exact ⟨by omega, by linarith, by positivity, hMk, hsub, hadd⟩

private lemma eventually_floor_mul_sub_one_nonneg {a : ℝ} (ha : 0 < a) (r : ℤ) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ ⌊a * ((k : ℝ) - 1)⌋ + r := by
  filter_upwards [(tendsto_sub_one_atTop.const_mul_atTop ha).eventually
    (eventually_ge_atTop (1 - (r : ℝ)))] with k hk
  have hfl := Int.sub_one_lt_floor (a * ((k : ℝ) - 1))
  have hpos : (-1 : ℝ) < ((⌊a * ((k : ℝ) - 1)⌋ + r : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast Int.lt_iff_add_one_le.mp (by exact_mod_cast hpos : (-1 : ℤ) < _)

private lemma eventually_half_upper_nonneg {ρ : ℝ} (hρ : 1 / 2 < ρ) (δ η : ℝ)
    (hδη : δ / 2 - η / 4 = 0) (r : ℤ) :
    ∀ᶠ k : ℕ in atTop,
      0 ≤ ⌊(ρ * ((k : ℝ) + 1) + δ) / 2⌋ - ⌈((k : ℝ) + 1 + η) / 4⌉ + r := by
  have h2ρ : 0 < (2 * ρ - 1) / 4 := by linarith
  filter_upwards [(tendsto_add_one_atTop.const_mul_atTop h2ρ).eventually
    (eventually_ge_atTop (2 - (r : ℝ)))] with k hk
  have hu : Int.fract ((ρ * ((k : ℝ) + 1) + δ) / 2) < 1 := Int.fract_lt_one _
  have ht := Int.ceil_lt_add_one (((k : ℝ) + 1 + η) / 4)
  have hfl : (⌊(ρ * ((k : ℝ) + 1) + δ) / 2⌋ : ℝ) =
      (ρ * ((k : ℝ) + 1) + δ) / 2 - Int.fract ((ρ * ((k : ℝ) + 1) + δ) / 2) := by
    rw [Int.fract]; ring
  have hgt : (-1 : ℝ) < ((⌊(ρ * ((k : ℝ) + 1) + δ) / 2⌋ -
      ⌈((k : ℝ) + 1 + η) / 4⌉ + r : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast Int.lt_iff_add_one_le.mp (by exact_mod_cast hgt : (-1 : ℤ) < _)

private lemma tendsto_arg_of_bounded {α s : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ k : ℕ, |α k| ≤ M)
    (hs : Tendsto s atTop atTop) (x γ : ℝ) :
    Tendsto (fun k : ℕ ↦ α k * x / s k + γ) atTop (𝓝 γ) := by
  obtain ⟨M, hM⟩ := hbdd
  have hdiv : Tendsto (fun k : ℕ ↦ M * |x| / s k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hzero : Tendsto (fun k : ℕ ↦ α k * x / s k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdiv
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with k hk
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM k) (abs_nonneg x)) hk.le
  simpa using hzero.add (tendsto_const_nhds (x := γ))

private lemma tendsto_cos_of_bounded {α s : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ k : ℕ, |α k| ≤ M)
    (hs : Tendsto s atTop atTop) (x γ : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.cos (α k * x / s k + γ)) atTop (𝓝 (Real.cos γ)) :=
  (Real.continuous_cos.tendsto γ).comp (tendsto_arg_of_bounded hbdd hs x γ)

private lemma tendsto_sin_of_bounded {α s : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ k : ℕ, |α k| ≤ M)
    (hs : Tendsto s atTop atTop) (x γ : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.sin (α k * x / s k + γ)) atTop (𝓝 (Real.sin γ)) :=
  (Real.continuous_sin.tendsto γ).comp (tendsto_arg_of_bounded hbdd hs x γ)

private lemma tendsto_one_div_sub_one_local :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) - 1) atTop (𝓝 (-1)) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) - 1) atTop (𝓝 (0 - 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
  rwa [zero_sub] at h

private lemma tendsto_one_div_add_one_local :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) + 1) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rwa [zero_add] at h

/-! ### Section 2.2 asymptotic harmonic integral sum limits -/

/-- Asymptotic limit of the alternating harmonic sine integral sum for odd `j` and `ρ > 0`. -/
theorem tendsto_sum_sinHarmDiff_odd {j : ℕ} (hj : Odd j) {ρ : ℝ} (hρ : 0 < ρ) (r : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦
      ∑ l ∈ Finset.Icc (1 : ℤ) (⌊ρ * ((k : ℝ) - 1) / 2⌋ + r),
        ((∫ x in (2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
              ((2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1)), sinHarmDiff j k x) -
          ∫ x in ((2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1))..
              (2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)), sinHarmDiff j k x))
      Filter.atTop
      (𝓝 (4 / (Real.pi * (j : ℝ) ^ 2) * Real.sin (ρ * (j : ℝ) * Real.pi) -
        2 * ρ / (j : ℝ) * Real.cos (ρ * (j : ℝ) * Real.pi))) := by
  have hj₀ : 0 < j := hj.pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj₀
  have hj_ne : (j : ℝ) ≠ 0 := hjR.ne'
  have hjZ : Odd (j : ℤ) := by obtain ⟨m, rfl⟩ := hj; exact ⟨m, by push_cast; ring⟩
  have hx_ne : (j : ℝ) * Real.pi ≠ 0 := mul_ne_zero hj_ne Real.pi_ne_zero
  let s : ℕ → ℝ := fun k ↦ Int.fract (ρ * ((k : ℝ) - 1) / 2)
  have hs_bdd : ∀ k, |s k| ≤ 1 := fun k ↦ abs_fract_le_one _
  have hmain := tendsto_sin_div_sin_affine hs_bdd (-2) (2 * (r : ℝ) + 1)
    (-2 * ρ + 2 * (r : ℝ)) (ρ * (j : ℝ) * Real.pi) hx_ne
  have hrem_cos := tendsto_cos_of_bounded (bdd_affine_of_le_one hs_bdd (-2) (2 * (r : ℝ)))
    tendsto_sub_one_atTop ((j : ℝ) * Real.pi) (ρ * (j : ℝ) * Real.pi)
  have hcomb := (hmain.const_mul (1 / (j : ℝ))).sub
    ((tendsto_one_div_sub_one_local.mul hrem_cos).const_mul (1 / (j : ℝ)))
  have hM_ev : ∀ᶠ k : ℕ in atTop, 0 ≤ ⌊ρ * ((k : ℝ) - 1) / 2⌋ + r := by
    simpa only [div_mul_eq_mul_div] using eventually_floor_mul_sub_one_nonneg (half_pos hρ) r
  refine tendsto_congr_nhds hcomb (by field_simp [hj_ne, Real.pi_ne_zero]; ring)
    ((eventually_harmonic_setup hjR hM_ev).mono
      fun k ⟨hk0, hk_sub, hk_add, hM, hsin_sub, hsin_add⟩ ↦ ?_)
  set N : ℕ := (⌊ρ * ((k : ℝ) - 1) / 2⌋ + r).toNat
  have hNM : (N : ℝ) = ρ * ((k : ℝ) - 1) / 2 - s k + (r : ℝ) := by
    rw [toNat_cast_of_nonneg hM]; dsimp [s]; rw [Int.fract]; push_cast; ring
  rw [sum_Icc_int_eq_sum_Icc_toNat hM]
  set θ₁ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) - 1)
  set θ₂ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) + 1)
  have hterm : ∀ l : ℕ,
      ((∫ x in (2 * (((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
            ((2 * ((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) + 1)), sinHarmDiff j k x) -
        ∫ x in ((2 * ((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) + 1))..
            (2 * ((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1)), sinHarmDiff j k x) =
      2 / (j : ℝ) * (1 / (k : ℝ) + 1) * Real.cos (0 + (2 * (l : ℝ) - 1) * θ₂) +
        2 * (1 / (j : ℝ) * (1 / (k : ℝ) - 1)) * Real.cos θ₁ *
          Real.cos (0 + (2 * (l : ℝ) - 1) * θ₁) := by
    intro l
    rw [integral_sinHarmDiff hj₀ hk0, integral_sinHarmDiff hj₀ hk0]
    have ha : 2 * (((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) - 1) =
        ((2 * (l : ℤ) - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) := by push_cast; ring
    have hb : (2 * ((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) + 1) =
        ((2 * (l : ℤ) - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) := by push_cast; ring
    have hc : 2 * ((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        ((2 * (l : ℤ) : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) := by push_cast; ring
    rw [ha, hb, hc,
      sinHarmAntideriv_div_sub_one hj₀ hk0 hk_sub ⟨(j : ℤ) * ((l : ℤ) - 1), by ring⟩,
      sinHarmAntideriv_div_add_one hj₀ hk0 (hjZ.mul ⟨(l : ℤ) - 1, by ring⟩),
      sinHarmAntideriv_div_sub_one hj₀ hk0 hk_sub ⟨(j : ℤ) * (l : ℤ), by ring⟩]
    have h1 : (j : ℝ) * ((2 * (l : ℤ) - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        (2 * (l : ℝ) - 1) * θ₁ - θ₁ := by dsimp [θ₁]; push_cast; ring
    have h2 : (j : ℝ) * ((2 * (l : ℤ) - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) =
        0 + (2 * (l : ℝ) - 1) * θ₂ := by dsimp [θ₂]; push_cast; ring
    have h3 : (j : ℝ) * ((2 * (l : ℤ) : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        (2 * (l : ℝ) - 1) * θ₁ + θ₁ := by dsimp [θ₁]; push_cast; ring
    rw [h1, h2, h3, Real.cos_sub ((2 * (l : ℝ) - 1) * θ₁) θ₁,
      Real.cos_add ((2 * (l : ℝ) - 1) * θ₁) θ₁, zero_add ((2 * (l : ℝ) - 1) * θ₁)]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_Icc_cos_add_two_mul_sub_one 0 hsin_add N,
    sum_Icc_cos_add_two_mul_sub_one 0 hsin_sub N]
  simp only [Real.sin_zero, sub_zero, zero_add]
  rw [mul_cos_sin_div_two_sin _ θ₁ (2 * (N : ℝ) * θ₁) hsin_sub,
    show 2 * (N : ℝ) * θ₂ = (-2 * s k + (-2 * ρ + 2 * (r : ℝ))) *
      ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + ρ * (j : ℝ) * Real.pi by
        dsimp [θ₂]; rw [hNM]; field_simp [hk_add]; ring,
    show 2 * (N : ℝ) * θ₁ + θ₁ = (-2 * s k + (2 * (r : ℝ) + 1)) *
      ((j : ℝ) * Real.pi) / ((k : ℝ) - 1) + ρ * (j : ℝ) * Real.pi by
        dsimp [θ₁]; rw [hNM]; field_simp [hk_sub]; ring,
    show 2 * (N : ℝ) * θ₁ = (-2 * s k + 2 * (r : ℝ)) *
      ((j : ℝ) * Real.pi) / ((k : ℝ) - 1) + ρ * (j : ℝ) * Real.pi by
        dsimp [θ₁]; rw [hNM]; field_simp [hk_sub]; ring]
  dsimp [θ₁, θ₂]; field_simp [hj_ne, hsin_sub, hsin_add]; ring

/-- Asymptotic limit of the alternating harmonic cosine integral sum for positive even `j` and
`ρ > 0`. -/
theorem tendsto_sum_cosHarmDiff_even {j : ℕ} (hj₀ : 0 < j) (hj : Even j) {ρ : ℝ}
    (hρ : 0 < ρ) (r : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦
      ∑ l ∈ Finset.Icc (1 : ℤ) (⌊ρ * ((k : ℝ) - 1)⌋ + r),
        ((∫ x in (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
              ((l : ℝ) * Real.pi / ((k : ℝ) + 1)), cosHarmDiff j k x) -
          ∫ x in ((l : ℝ) * Real.pi / ((k : ℝ) + 1))..
              ((l : ℝ) * Real.pi / ((k : ℝ) - 1)), cosHarmDiff j k x))
      Filter.atTop
      (𝓝 ((4 * ρ - 1) / (j : ℝ) * Real.sin (ρ * (j : ℝ) * Real.pi) +
        8 / (Real.pi * (j : ℝ) ^ 2) * (Real.cos (ρ * (j : ℝ) * Real.pi) - 1))) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj₀.ne'
  have hjZ_even : Even (j : ℤ) := by obtain ⟨m, rfl⟩ := hj; exact ⟨m, by push_cast; ring⟩
  set x₀ : ℝ := (j : ℝ) * Real.pi / 2
  have hx₀_ne : x₀ ≠ 0 := by positivity
  let v : ℕ → ℝ := fun k ↦ Int.fract (ρ * ((k : ℝ) - 1))
  have hv_bdd : ∀ k, |v k| ≤ 1 := fun k ↦ abs_fract_le_one _
  have hcot := tendsto_cos_div_sin_comb 1 1 (β := 1) 0 one_ne_zero hx₀_ne
  have hshift := tendsto_cos_div_sin_affine hv_bdd (-2) (2 * (r : ℝ) + 1)
    (-4 * ρ + 2 * (r : ℝ) + 1) (ρ * (j : ℝ) * Real.pi) hx₀_ne
  have hrem_sin := tendsto_sin_of_bounded (bdd_affine_of_le_one hv_bdd (-2) (2 * (r : ℝ)))
    tendsto_sub_one_atTop x₀ (ρ * (j : ℝ) * Real.pi)
  have hcomb := ((hshift.sub hcot).const_mul (1 / (j : ℝ))).add
    ((tendsto_one_div_sub_one_local.mul hrem_sin).const_mul (1 / (j : ℝ)))
  have hj2 : 0 < (j : ℝ) / 2 := by positivity
  refine tendsto_congr_nhds hcomb
    (by rw [Real.cos_zero, Real.sin_zero]; dsimp [x₀]; field_simp [hj_ne, Real.pi_ne_zero]; ring)
    ((eventually_harmonic_setup hj2 (eventually_floor_mul_sub_one_nonneg hρ r)).mono
      fun k ⟨hk0, hk_sub, hk_add, hM, hsin_sub, hsin_add⟩ ↦ ?_)
  set N : ℕ := (⌊ρ * ((k : ℝ) - 1)⌋ + r).toNat
  have hNM : (N : ℝ) = ρ * ((k : ℝ) - 1) - v k + (r : ℝ) := by
    rw [toNat_cast_of_nonneg hM]; dsimp [v]; rw [Int.fract]; push_cast; ring
  rw [sum_Icc_int_eq_sum_Icc_toNat hM]
  set φ₁ : ℝ := x₀ / ((k : ℝ) - 1)
  set φ₂ : ℝ := x₀ / ((k : ℝ) + 1)
  have hsin_φ₁ : Real.sin φ₁ ≠ 0 := by simpa [φ₁, x₀, div_mul_eq_mul_div] using hsin_sub
  have hsin_φ₂ : Real.sin ((2 * φ₂) / 2) ≠ 0 := by
    rw [show (2 * φ₂) / 2 = (j : ℝ) / 2 * Real.pi / ((k : ℝ) + 1) by dsimp [φ₂, x₀]; ring]
    exact hsin_add
  have hsin_φ₂' : Real.sin φ₂ ≠ 0 := by simpa using hsin_φ₂
  have hterm : ∀ l : ℕ,
      ((∫ x in ((((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
            (((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1)), cosHarmDiff j k x) -
        ∫ x in (((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1))..
            (((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1)), cosHarmDiff j k x) =
      (-2 / (j : ℝ) * (1 / (k : ℝ) + 1)) * Real.sin (0 + (l : ℝ) * (2 * φ₂)) +
        2 * (-(1 / (j : ℝ)) * (1 / (k : ℝ) - 1)) * Real.cos φ₁ *
          Real.sin (0 + (2 * (l : ℝ) - 1) * φ₁) := by
    intro l
    rw [integral_cosHarmDiff hj₀ hk0, integral_cosHarmDiff hj₀ hk0]
    have ha : (((l : ℤ) : ℝ) - 1) * Real.pi / ((k : ℝ) - 1) =
        (((l : ℤ) - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) := by push_cast; ring
    rw [ha, cosHarmAntideriv_div_sub_one hj₀ hk0 hk_sub (hjZ_even.mul_right _),
      cosHarmAntideriv_div_add_one hj₀ hk0 (hjZ_even.mul_right _),
      cosHarmAntideriv_div_sub_one hj₀ hk0 hk_sub (hjZ_even.mul_right _)]
    have h1 : (j : ℝ) * (((l : ℤ) - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        (2 * (l : ℝ) - 1) * φ₁ - φ₁ := by dsimp [φ₁, x₀]; push_cast; ring
    have h2 : (j : ℝ) * ((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) =
        0 + (l : ℝ) * (2 * φ₂) := by dsimp [φ₂, x₀]; push_cast; ring
    have h3 : (j : ℝ) * ((l : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        (2 * (l : ℝ) - 1) * φ₁ + φ₁ := by dsimp [φ₁, x₀]; push_cast; ring
    rw [h1, h2, h3, Real.sin_sub ((2 * (l : ℝ) - 1) * φ₁) φ₁,
      Real.sin_add ((2 * (l : ℝ) - 1) * φ₁) φ₁, zero_add ((2 * (l : ℝ) - 1) * φ₁)]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_Icc_sin_add_mul 0 hsin_φ₂ N, sum_Icc_sin_add_two_mul_sub_one 0 hsin_φ₁ N]
  simp only [Real.cos_zero, zero_add, show (2 * φ₂) / 2 = φ₂ by ring]
  rw [mul_cos_one_sub_cos_div_two_sin _ φ₁ (2 * (N : ℝ) * φ₁) hsin_φ₁,
    show ((N : ℝ) + 1 / 2) * (2 * φ₂) = (-2 * v k + (-4 * ρ + 2 * (r : ℝ) + 1)) *
      x₀ / ((k : ℝ) + 1) + ρ * (j : ℝ) * Real.pi by
        dsimp [φ₂, x₀]; rw [hNM]; field_simp [hk_add]; ring,
    show 2 * (N : ℝ) * φ₁ + φ₁ = (-2 * v k + (2 * (r : ℝ) + 1)) * x₀ / ((k : ℝ) - 1) +
      ρ * (j : ℝ) * Real.pi by dsimp [φ₁, x₀]; rw [hNM]; field_simp [hk_sub]; ring,
    show 2 * (N : ℝ) * φ₁ = (-2 * v k + 2 * (r : ℝ)) * x₀ / ((k : ℝ) - 1) +
      ρ * (j : ℝ) * Real.pi by dsimp [φ₁, x₀]; rw [hNM]; field_simp [hk_sub]; ring]
  dsimp [φ₁, φ₂]; simp only [one_mul, add_zero]
  field_simp [hj_ne, hsin_φ₁, hsin_φ₂']; ring

/-- Asymptotic limit of the double-step alternating harmonic cosine integral sum for `j > 0`
and `ρ > 0`. -/
theorem tendsto_sum_cosHarmDiff_two_mul {j : ℕ} (hj : 0 < j) {ρ : ℝ} (hρ : 0 < ρ) (r : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦
      ∑ l ∈ Finset.Icc (1 : ℤ) (⌊ρ * ((k : ℝ) - 1) / 2⌋ + r),
        ((∫ x in (2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1))..
              (2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)), cosHarmDiff j k x) -
          ∫ x in (2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
              (2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1)), cosHarmDiff j k x))
      Filter.atTop
      (𝓝 (4 / (Real.pi * (j : ℝ) ^ 2) * (1 - Real.cos (ρ * (j : ℝ) * Real.pi)) -
        (2 * ρ - 1) / (j : ℝ) * Real.sin (ρ * (j : ℝ) * Real.pi))) := by
  have hj2 : 0 < 2 * j := Nat.mul_pos two_pos hj
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hbase := (tendsto_sum_cosHarmDiff_even hj2 (even_two_mul j) (half_pos hρ) r).const_mul (-2)
  refine tendsto_congr_nhds hbase
    (by
      push_cast
      rw [show ρ / 2 * (2 * (j : ℝ)) * Real.pi = ρ * (j : ℝ) * Real.pi by ring]
      field_simp [hj_ne, Real.pi_ne_zero]; ring)
    (Eventually.of_forall fun k ↦ ?_)
  rw [show ρ / 2 * ((k : ℝ) - 1) = ρ * ((k : ℝ) - 1) / 2 by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcomp : ∀ a b : ℝ,
      (∫ x in (2 * a)..(2 * b), cosHarmDiff j k x) =
        2 * ∫ y in a..b, cosHarmDiff (2 * j) k y := by
    intro a b
    rw [← intervalIntegral.smul_integral_comp_mul_left (cosHarmDiff j k) 2, smul_eq_mul]
    refine congrArg (2 * ·) (intervalIntegral.integral_congr fun y _ ↦ ?_)
    rw [cosHarmDiff_def, cosHarmDiff_def]; push_cast; congr 1 <;> congr 1 <;> ring
  have h1 := hcomp ((l : ℝ) * Real.pi / ((k : ℝ) + 1)) ((l : ℝ) * Real.pi / ((k : ℝ) - 1))
  have h2 := hcomp (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)) ((l : ℝ) * Real.pi / ((k : ℝ) + 1))
  have ha1 : 2 * ((l : ℝ) * Real.pi / ((k : ℝ) + 1)) =
      2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1) := by ring
  have hb1 : 2 * ((l : ℝ) * Real.pi / ((k : ℝ) - 1)) =
      2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1) := by ring
  have ha2 : 2 * (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1)) =
      2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1) := by ring
  rw [ha1, hb1] at h1; rw [ha2, ha1] at h2; linarith

/-- Asymptotic limit of the half-interval alternating harmonic sine integral sum for odd `j`
and `ρ > 1 / 2`. -/
theorem tendsto_sum_sinHarmDiff_half_odd {j : ℕ} (hj : Odd j) {ρ : ℝ} (hρ : 1 / 2 < ρ)
    (r : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦
      let c : ℤ := ⌈((k : ℝ) + 3) / 4⌉
      ∑ l ∈ Finset.Icc (1 : ℤ) (⌊(ρ * ((k : ℝ) + 1) + 1) / 2⌋ - c + r),
        ((∫ x in (((2 * l + 2 * c - 3 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1))..
              (((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1)),
            sinHarmDiff j k x) -
          ∫ x in (((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1))..
              (((2 * l + 2 * c - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1)),
            sinHarmDiff j k x))
      Filter.atTop
      (𝓝 (4 / (Real.pi * (j : ℝ) ^ 2) *
          ((-1 : ℝ) ^ ((j - 1) / 2) - Real.sin (ρ * (j : ℝ) * Real.pi)) -
        2 * (1 - ρ) / (j : ℝ) * Real.cos (ρ * (j : ℝ) * Real.pi))) := by
  have hj₀ : 0 < j := hj.pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj₀
  have hj_ne : (j : ℝ) ≠ 0 := hjR.ne'
  have hjZ : Odd (j : ℤ) := by obtain ⟨m, rfl⟩ := hj; exact ⟨m, by push_cast; ring⟩
  have hx_ne : (j : ℝ) * Real.pi ≠ 0 := mul_ne_zero hj_ne Real.pi_ne_zero
  set sgn : ℝ := (-1 : ℝ) ^ ((j - 1) / 2)
  let u : ℕ → ℝ := fun k ↦ Int.fract ((ρ * ((k : ℝ) + 1) + 1) / 2)
  let t : ℕ → ℝ := fun k ↦ (⌈((k : ℝ) + 3) / 4⌉ : ℝ) - ((k : ℝ) + 3) / 4
  have hu_bdd : ∀ k, |u k| ≤ 1 := fun k ↦ abs_fract_le_one _
  have ht_bdd : ∀ k, |t k| ≤ 1 := fun k ↦ abs_ceil_sub_le_one _
  have hsin_comb := tendsto_sin_div_sin_affine hu_bdd (-2) (2 * ρ + 2 * (r : ℝ) - 2)
    (2 * (r : ℝ) - 1) (ρ * (j : ℝ) * Real.pi) hx_ne
  have hcos_comb := tendsto_cos_div_sin_affine ht_bdd 2 (-1) 1 0 hx_ne
  have hrem_cos := tendsto_cos_of_bounded (bdd_affine_of_le_one hu_bdd (-2) (2 * (r : ℝ)))
    tendsto_add_one_atTop ((j : ℝ) * Real.pi) (ρ * (j : ℝ) * Real.pi)
  have hrem_sin := tendsto_sin_of_bounded (bdd_affine_of_le_one ht_bdd 2 0)
    tendsto_add_one_atTop ((j : ℝ) * Real.pi) 0
  have hcomb := (((hcos_comb.const_mul (sgn / (j : ℝ))).sub
      (hsin_comb.const_mul (1 / (j : ℝ)))).sub
    ((tendsto_one_div_add_one_local.mul (hrem_cos.sub (hrem_sin.const_mul sgn))).const_mul
      (1 / (j : ℝ))))
  have hM_ev : ∀ᶠ k : ℕ in atTop,
      0 ≤ ⌊(ρ * ((k : ℝ) + 1) + 1) / 2⌋ - ⌈((k : ℝ) + 3) / 4⌉ + r := by
    refine (eventually_half_upper_nonneg hρ 1 2 (by norm_num) r).mono fun k hk ↦ ?_
    simpa only [show ∀ x : ℝ, x + 1 + 2 = x + 3 from fun x ↦ by ring] using hk
  refine tendsto_congr_nhds hcomb
    (by rw [Real.cos_zero, Real.sin_zero]; field_simp [hj_ne, Real.pi_ne_zero]; ring)
    ((eventually_harmonic_setup hjR hM_ev).mono
      fun k ⟨hk0, hk_sub, hk_add, hM, hsin_sub, hsin_add⟩ ↦ ?_)
  dsimp only
  set c : ℤ := ⌈((k : ℝ) + 3) / 4⌉
  set N : ℕ := (⌊(ρ * ((k : ℝ) + 1) + 1) / 2⌋ - c + r).toNat
  have hcR : (c : ℝ) = ((k : ℝ) + 3) / 4 + t k := by dsimp [c, t]; ring
  have hNM : (N : ℝ) = (ρ * ((k : ℝ) + 1) + 1) / 2 - u k - (c : ℝ) + (r : ℝ) := by
    rw [toNat_cast_of_nonneg hM]; dsimp [u]; rw [Int.fract]; push_cast; ring
  rw [sum_Icc_int_eq_sum_Icc_toNat hM]
  set θ₁ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) - 1)
  set θ₂ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) + 1)
  have hterm : ∀ l : ℕ,
      ((∫ x in (((2 * (l : ℤ) + 2 * c - 3 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1))..
            (((2 * (l : ℤ) + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1)),
          sinHarmDiff j k x) -
        ∫ x in (((2 * (l : ℤ) + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1))..
            (((2 * (l : ℤ) + 2 * c - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1)),
          sinHarmDiff j k x) =
      (-2 / (j : ℝ) * (1 / (k : ℝ) - 1)) *
          Real.cos ((2 * (c : ℝ) - 3) * θ₁ + (2 * (l : ℝ) - 1) * θ₁) +
        2 * (-(1 / (j : ℝ)) * (1 / (k : ℝ) + 1)) * Real.cos θ₂ *
          Real.cos ((2 * (c : ℝ) - 1) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) := by
    intro l
    rw [integral_sinHarmDiff hj₀ hk0, integral_sinHarmDiff hj₀ hk0,
      sinHarmAntideriv_div_add_one hj₀ hk0 (hjZ.mul ⟨(l : ℤ) + c - 2, by ring⟩),
      sinHarmAntideriv_div_sub_one hj₀ hk0 hk_sub ⟨(j : ℤ) * ((l : ℤ) + c - 2), by ring⟩,
      sinHarmAntideriv_div_add_one hj₀ hk0 (hjZ.mul ⟨(l : ℤ) + c - 1, by ring⟩)]
    have h1 : (j : ℝ) * ((2 * (l : ℤ) + 2 * c - 3 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) =
        ((2 * (c : ℝ) - 1) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) - θ₂ := by dsimp [θ₂]; push_cast; ring
    have h2 : (j : ℝ) * ((2 * (l : ℤ) + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        (2 * (c : ℝ) - 3) * θ₁ + (2 * (l : ℝ) - 1) * θ₁ := by dsimp [θ₁]; push_cast; ring
    have h3 : (j : ℝ) * ((2 * (l : ℤ) + 2 * c - 1 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) =
        ((2 * (c : ℝ) - 1) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) + θ₂ := by dsimp [θ₂]; push_cast; ring
    rw [h1, h2, h3, Real.cos_sub ((2 * (c : ℝ) - 1) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) θ₂,
      Real.cos_add ((2 * (c : ℝ) - 1) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) θ₂]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_Icc_cos_add_two_mul_sub_one ((2 * (c : ℝ) - 3) * θ₁) hsin_sub N,
    sum_Icc_cos_add_two_mul_sub_one ((2 * (c : ℝ) - 1) * θ₂) hsin_add N,
    show (2 * (c : ℝ) - 3) * θ₁ + 2 * (N : ℝ) * θ₁ =
      (-2 * u k + (2 * ρ + 2 * (r : ℝ) - 2)) * ((j : ℝ) * Real.pi) / ((k : ℝ) - 1) +
        ρ * (j : ℝ) * Real.pi by dsimp [θ₁]; rw [hNM]; field_simp [hk_sub]; ring,
    show (2 * (c : ℝ) - 3) * θ₁ =
      (j : ℝ) * Real.pi / 2 + ((2 * t k + (-1)) * ((j : ℝ) * Real.pi) / ((k : ℝ) - 1) + 0) by
        dsimp [θ₁]; rw [hcR]; field_simp [hk_sub]; ring,
    sin_odd_mul_pi_div_two_add hj,
    show (2 * (c : ℝ) - 1) * θ₂ + 2 * (N : ℝ) * θ₂ =
      (-2 * u k + 2 * (r : ℝ)) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + ρ * (j : ℝ) * Real.pi by
        dsimp [θ₂]; rw [hNM]; field_simp [hk_add]; ring,
    show (2 * (c : ℝ) - 1) * θ₂ = (j : ℝ) * Real.pi / 2 +
      ((2 * t k + 0) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + 0) by
        dsimp [θ₂]; rw [hcR]; field_simp [hk_add]; ring,
    sin_odd_mul_pi_div_two_add hj,
    mul_cos_sin_sub_cos_div_two_sin _ ((-1 : ℝ) ^ ((j - 1) / 2)) θ₂ _ _ hsin_add,
    show ((-2 * u k + 2 * (r : ℝ)) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) +
        ρ * (j : ℝ) * Real.pi) - θ₂ =
      (-2 * u k + (2 * (r : ℝ) - 1)) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) +
        ρ * (j : ℝ) * Real.pi by dsimp [θ₂]; field_simp [hk_add]; ring,
    show ((2 * t k + 0) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + 0) + θ₂ =
      (2 * t k + 1) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + 0 by
        dsimp [θ₂]; field_simp [hk_add]; ring]
  dsimp [θ₁, θ₂, sgn]; field_simp [hj_ne, hsin_sub, hsin_add]; ring

/-- Asymptotic limit of the half-interval alternating harmonic cosine integral sum for odd `j`
and `ρ > 1 / 2`. -/
theorem tendsto_sum_cosHarmDiff_half_odd {j : ℕ} (hj : Odd j) {ρ : ℝ} (hρ : 1 / 2 < ρ)
    (r : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦
      let c : ℤ := ⌈((k : ℝ) + 1) / 4⌉
      ∑ l ∈ Finset.Icc (1 : ℤ) (⌊ρ * ((k : ℝ) + 1) / 2⌋ - c + r),
        ((∫ x in (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1))..
              (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1)),
            cosHarmDiff j k x) -
          ∫ x in (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1))..
              (((2 * l + 2 * c : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1)),
            cosHarmDiff j k x))
      Filter.atTop
      (𝓝 (-(4 / (Real.pi * (j : ℝ) ^ 2)) * Real.cos (ρ * (j : ℝ) * Real.pi) +
        (1 - 2 * ρ) / (j : ℝ) * Real.sin (ρ * (j : ℝ) * Real.pi))) := by
  have hj₀ : 0 < j := hj.pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj₀
  have hj_ne : (j : ℝ) ≠ 0 := hjR.ne'
  have hx_ne : (j : ℝ) * Real.pi ≠ 0 := mul_ne_zero hj_ne Real.pi_ne_zero
  set sgn : ℝ := (-1 : ℝ) ^ ((j - 1) / 2)
  let u : ℕ → ℝ := fun k ↦ Int.fract (ρ * ((k : ℝ) + 1) / 2)
  let t : ℕ → ℝ := fun k ↦ (⌈((k : ℝ) + 1) / 4⌉ : ℝ) - ((k : ℝ) + 1) / 4
  have hu_bdd : ∀ k, |u k| ≤ 1 := fun k ↦ abs_fract_le_one _
  have ht_bdd : ∀ k, |t k| ≤ 1 := fun k ↦ abs_ceil_sub_le_one _
  have hsin_comb := tendsto_sin_div_sin_affine ht_bdd 2 0 1 0 hx_ne
  have hcos_comb := tendsto_cos_div_sin_affine hu_bdd (-2) (2 * ρ + 2 * (r : ℝ) - 1)
    (2 * (r : ℝ) + 1) (ρ * (j : ℝ) * Real.pi) hx_ne
  have hrem_cos := tendsto_cos_of_bounded (bdd_affine_of_le_one ht_bdd 2 0)
    tendsto_add_one_atTop ((j : ℝ) * Real.pi) 0
  have hrem_sin := tendsto_sin_of_bounded (bdd_affine_of_le_one hu_bdd (-2) (2 * (r : ℝ)))
    tendsto_add_one_atTop ((j : ℝ) * Real.pi) (ρ * (j : ℝ) * Real.pi)
  have hcomb := (((hsin_comb.const_mul (-(sgn / (j : ℝ)))).sub
      (hcos_comb.const_mul (1 / (j : ℝ)))).add
    ((tendsto_one_div_add_one_local.mul ((hrem_cos.const_mul sgn).sub hrem_sin)).const_mul
      (1 / (j : ℝ))))
  have hM_ev : ∀ᶠ k : ℕ in atTop,
      0 ≤ ⌊ρ * ((k : ℝ) + 1) / 2⌋ - ⌈((k : ℝ) + 1) / 4⌉ + r := by
    simpa only [add_zero] using eventually_half_upper_nonneg hρ 0 0 (by norm_num) r
  refine tendsto_congr_nhds hcomb
    (by rw [Real.cos_zero, Real.sin_zero]; field_simp [hj_ne, Real.pi_ne_zero]; ring)
    ((eventually_harmonic_setup hjR hM_ev).mono
      fun k ⟨hk0, hk_sub, hk_add, hM, hsin_sub, hsin_add⟩ ↦ ?_)
  dsimp only
  set c : ℤ := ⌈((k : ℝ) + 1) / 4⌉
  set N : ℕ := (⌊ρ * ((k : ℝ) + 1) / 2⌋ - c + r).toNat
  have hcR : (c : ℝ) = ((k : ℝ) + 1) / 4 + t k := by dsimp [c, t]; ring
  have hNM : (N : ℝ) = ρ * ((k : ℝ) + 1) / 2 - u k - (c : ℝ) + (r : ℝ) := by
    rw [toNat_cast_of_nonneg hM]; dsimp [u]; rw [Int.fract]; push_cast; ring
  rw [sum_Icc_int_eq_sum_Icc_toNat hM]
  set θ₁ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) - 1)
  set θ₂ : ℝ := (j : ℝ) * Real.pi / ((k : ℝ) + 1)
  have hterm : ∀ l : ℕ,
      ((∫ x in (((2 * (l : ℤ) + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1))..
            (((2 * (l : ℤ) + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1)),
          cosHarmDiff j k x) -
        ∫ x in (((2 * (l : ℤ) + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1))..
            (((2 * (l : ℤ) + 2 * c : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1)),
          cosHarmDiff j k x) =
      2 / (j : ℝ) * (1 / (k : ℝ) - 1) *
          Real.sin ((2 * (c : ℝ) - 1) * θ₁ + (2 * (l : ℝ) - 1) * θ₁) +
        2 * (1 / (j : ℝ) * (1 / (k : ℝ) + 1)) * Real.cos θ₂ *
          Real.sin (2 * (c : ℝ) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) := by
    intro l
    rw [integral_cosHarmDiff hj₀ hk0, integral_cosHarmDiff hj₀ hk0,
      cosHarmAntideriv_div_add_one hj₀ hk0 ⟨(j : ℤ) * ((l : ℤ) + c - 1), by ring⟩,
      cosHarmAntideriv_div_sub_one hj₀ hk0 hk_sub ⟨(j : ℤ) * ((l : ℤ) + c - 1), by ring⟩,
      cosHarmAntideriv_div_add_one hj₀ hk0 ⟨(j : ℤ) * ((l : ℤ) + c), by ring⟩]
    have h1 : (j : ℝ) * ((2 * (l : ℤ) + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) =
        (2 * (c : ℝ) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) - θ₂ := by dsimp [θ₂]; push_cast; ring
    have h2 : (j : ℝ) * ((2 * (l : ℤ) + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((k : ℝ) - 1) =
        (2 * (c : ℝ) - 1) * θ₁ + (2 * (l : ℝ) - 1) * θ₁ := by dsimp [θ₁]; push_cast; ring
    have h3 : (j : ℝ) * ((2 * (l : ℤ) + 2 * c : ℤ) : ℝ) * Real.pi / ((k : ℝ) + 1) =
        (2 * (c : ℝ) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) + θ₂ := by dsimp [θ₂]; push_cast; ring
    rw [h1, h2, h3, Real.sin_sub (2 * (c : ℝ) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) θ₂,
      Real.sin_add (2 * (c : ℝ) * θ₂ + (2 * (l : ℝ) - 1) * θ₂) θ₂]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_Icc_sin_add_two_mul_sub_one ((2 * (c : ℝ) - 1) * θ₁) hsin_sub N,
    sum_Icc_sin_add_two_mul_sub_one (2 * (c : ℝ) * θ₂) hsin_add N,
    show (2 * (c : ℝ) - 1) * θ₁ + 2 * (N : ℝ) * θ₁ =
      (-2 * u k + (2 * ρ + 2 * (r : ℝ) - 1)) * ((j : ℝ) * Real.pi) / ((k : ℝ) - 1) +
        ρ * (j : ℝ) * Real.pi by dsimp [θ₁]; rw [hNM]; field_simp [hk_sub]; ring,
    show (2 * (c : ℝ) - 1) * θ₁ =
      (j : ℝ) * Real.pi / 2 + ((2 * t k + 0) * ((j : ℝ) * Real.pi) / ((k : ℝ) - 1) + 0) by
        dsimp [θ₁]; rw [hcR]; field_simp [hk_sub]; ring,
    cos_odd_mul_pi_div_two_add hj,
    show 2 * (c : ℝ) * θ₂ + 2 * (N : ℝ) * θ₂ =
      (-2 * u k + 2 * (r : ℝ)) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + ρ * (j : ℝ) * Real.pi by
        dsimp [θ₂]; rw [hNM]; field_simp [hk_add]; ring,
    show 2 * (c : ℝ) * θ₂ = (j : ℝ) * Real.pi / 2 +
      ((2 * t k + 0) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + 0) by
        dsimp [θ₂]; rw [hcR]; field_simp [hk_add]; ring,
    cos_odd_mul_pi_div_two_add hj,
    mul_cos_neg_sin_sub_cos_div_two_sin _ ((-1 : ℝ) ^ ((j - 1) / 2)) θ₂ _ _ hsin_add,
    show ((-2 * u k + 2 * (r : ℝ)) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) +
        ρ * (j : ℝ) * Real.pi) + θ₂ =
      (-2 * u k + (2 * (r : ℝ) + 1)) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) +
        ρ * (j : ℝ) * Real.pi by dsimp [θ₂]; field_simp [hk_add]; ring,
    show ((2 * t k + 0) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + 0) + θ₂ =
      (2 * t k + 1) * ((j : ℝ) * Real.pi) / ((k : ℝ) + 1) + 0 by
        dsimp [θ₂]; field_simp [hk_add]; ring]
  dsimp [θ₁, θ₂, sgn]; field_simp [hj_ne, hsin_sub, hsin_add]; ring

end Papers.arxiv_2607_24489

end
