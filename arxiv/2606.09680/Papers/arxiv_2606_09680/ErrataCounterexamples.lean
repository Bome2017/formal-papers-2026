module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haripada Sau, "On de Branges--Rovnyak
   Kernels Admitting a Complete Pick Factor", arXiv:2606.09680,
   https://arxiv.org/abs/2606.09680. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_09680/README.md.
-/

public import Papers.arxiv_2606_09680.MainTheorem
public import Papers.arxiv_2606_09680.SzegoApplications

/-!
# Counterexamples Documenting Source Discrepancies

This module formalizes self-contained counterexamples on `Metric.ball (0 : ℂ) 1` under standard
Lean axioms, verifying the necessity of each mathematical correction documented in
`README.md#formalization-notes` for `arXiv:2606.09680v1`:

1. Omitting contractivity `‖Ψ z‖ ≤ 1` on the holomorphic operator-valued map `Ψ` in the main
   factorization theorem allows non-contractive constant realizations for holomorphic symbols whose
   de Branges--Rovnyak kernel fails positive semi-definiteness and fails
   `AdmitsCompletePickFactor`.
2. Writing unconjugated `c ^ 2` and `c ^ 4` instead of `(‖c‖ : ℂ) ^ 2` and `(‖c‖ : ℂ) ^ 4` for a
   non-real parameter `c ∈ 𝔻 \ {0}` falsifies both the scalar kernel identity and positive
   semi-definiteness of the rank-2 factor in the quadratic monomial example.
3. Writing `1 - φ(x) ψ(x)` instead of `1 - ψ(x)` in the denominator, requiring strict inequality
   `‖α‖ < 1` instead of `‖α‖ ≤ 1`, or writing `z * ψ₀(z)` instead of `z * ψ_tilde(φ(z))` each
   falsifies the complete Pick characterization for Szegő-type de Branges--Rovnyak kernels.

## Main declarations

- `errata_item1_mainTheorem_uncontracted_psi`: counterexample on `𝔻` with `g(z) = z / 2`,
  `f(z) = 0`, and `φ(z) = 3 z / 4` refuting the uncontracted `HilbertTensor` realization condition.
- `errata_item2_example32_unconjugated_c`: counterexample at `c = (1 + I) / 2` refuting the
  unconjugated `c ^ 2` / `c ^ 4` factorization formulas.
- `errata_item3_theorem33_denominator_and_alpha`: three-part counterexample on `𝔻` refuting the
  `1 - φ(x) ψ(x)` denominator, the strict bound `‖α‖ < 1`, and the uncomposed product `z * ψ₀(z)`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 2, Theorem 2.3(2) (`L270–290`): `errata_item1_mainTheorem_uncontracted_psi`.
- Section 3.1, Example 3.2 (`L779–788`): `errata_item2_example32_unconjugated_c`.
- Section 1.3(1) (`L200–217`) and Section 3.1, Theorem 3.3 (`L818–833`):
  `errata_item3_theorem33_denominator_and_alpha`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1, 2, and 3 for `arXiv:2606.09680v1`).
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2606_09680

/-! ### Uncontracted holomorphic operator realization counterexample -/

/-- On `X = Metric.ball (0 : ℂ) 1` with `x₀ = 0`, `g(z) = z / 2`, `f(z) = 0`, `k = k_g`, and
holomorphic `φ(z) = 3 z / 4`, all base hypotheses hold and a constant holomorphic operator-valued
map `Ψ` on completed Hilbert tensor products (of norm `3 / 2 > 1`) satisfies the uncontracted
interpolation equation, yet `k^φ` is not positive semi-definite and `AdmitsCompletePickFactor`
fails. -/
theorem errata_item1_mainTheorem_uncontracted_psi :
    let X := Metric.ball (0 : ℂ) 1
    let x₀ : X := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let g : X → ℂ := fun z ↦ z.1 / 2
    let f : X → ℂ := fun _ ↦ 0
    let k : X → X → ℂ := szegoTypeKernel g
    let φ : X → ℂ := fun z ↦ 3 * z.1 / 4
    (IsPosSemidefKernel k ∧ IsNonvanishingKernel k ∧ IsNormalizedAt k x₀ ∧
      (∀ x y : X, 1 - (k x y)⁻¹ = ⟪g y, g x⟫_ℂ - ⟪f y, f x⟫_ℂ) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ 3 * z / 4) (Metric.ball (0 : ℂ) 1) ∧
      (∀ x : X, ‖φ x‖ < 1) ∧ φ x₀ = 0) ∧
    (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
      (v : X → V)
      (Ψ : ℂ → (WithLp 2 (ℂ × HilbertTensor ℂ V ℂ) →L[ℂ]
        WithLp 2 (ℂ × HilbertTensor ℂ V (WithLp 2 (ℂ × ℂ))))),
      IsNonvanishingVec v ∧ IsNormalizedVecAt v x₀ ∧
      DifferentiableOn ℂ Ψ (Metric.ball (0 : ℂ) 1) ∧
      ∀ x : X,
        Ψ (φ x) (WithLp.toLp 2 (1, HilbertTensor.tmul ℂ (v x) (g x))) =
          WithLp.toLp 2 (φ x, HilbertTensor.tmul ℂ (v x) (WithLp.toLp 2 (1, f x)))) ∧
    ¬ IsPosSemidefKernel (deBrangesRovnyakKernel φ k) ∧
    ¬ AdmitsCompletePickFactor x₀ φ k := by
  intro X x₀ g f k φ
  have hg0 : g x₀ = 0 := by simp [g, x₀]
  have hg : ∀ x : X, ‖g x‖ < 1 := fun x ↦ by
    have hx : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
    rw [show g x = x.1 / 2 from rfl, norm_div, Complex.norm_ofNat]; linarith
  have hφ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 3 * z / 4) (ball (0 : ℂ) 1) :=
    ((differentiableOn_id.const_mul 3).div (differentiableOn_const 4)) fun _ _ ↦ by norm_num
  have hφ : ∀ x : X, ‖φ x‖ < 1 := fun x ↦ by
    have hx : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
    rw [show φ x = 3 * x.1 / 4 from rfl, norm_div, norm_mul,
      Complex.norm_ofNat, Complex.norm_ofNat]; linarith
  have hncp : IsNormalizedCompletePickKernel x₀ k :=
    isNormalizedCompletePickKernel_szegoTypeKernel hg0 hg
  have hnot_psd : ¬ IsPosSemidefKernel (deBrangesRovnyakKernel φ k) := by
    intro hpsd
    let x₁ : X := ⟨4 / 5, by rw [mem_ball_zero_iff]; norm_num⟩
    have hcs := hpsd.norm_sq_le x₀ x₁
    have h00 : (deBrangesRovnyakKernel φ k x₀ x₀).re = 1 := by
      simp [deBrangesRovnyakKernel_apply, k, szegoTypeKernel_apply, φ, g, x₀]
    have h01 : ‖deBrangesRovnyakKernel φ k x₀ x₁‖ = 1 := by
      simp [deBrangesRovnyakKernel_apply, k, szegoTypeKernel_apply, φ, g, x₀]
    have h11 : deBrangesRovnyakKernel φ k x₁ x₁ = (16 / 21 : ℂ) := by
      simp only [deBrangesRovnyakKernel_apply, k, szegoTypeKernel_apply, φ, g, x₁,
        map_div₀, map_mul, map_ofNat]
      norm_num
    rw [h01, h00, h11] at hcs; norm_num at hcs
  refine ⟨⟨hncp.isPosSemidef, hncp.isNonvanishing, hncp.isNormalizedAt, ?_, hφ_diff, hφ,
    by simp [φ, x₀]⟩, ?_, hnot_psd, ?_⟩
  · intro x y; simp [k, szegoTypeKernel_apply, g, f, RCLike.inner_apply]
  · let Ψ_base : ℂ → (ℂ →L[ℂ] WithLp 2 (ℂ × ℂ)) :=
      fun _ ↦ lpInlL ℂ ℂ ∘L ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (3 / 2 : ℂ)
    refine ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, adpBlockLift Ψ_base,
      isNonvanishingVec_iff.mpr fun _ _ ↦ by simp,
      isNormalizedVecAt_iff.mpr fun _ ↦ by simp,
      differentiableOn_adpBlockLift (differentiableOn_const _), fun x ↦ ?_⟩
    rw [adpBlockLift_apply, HilbertTensor.lidIsometry_tmul, one_smul]
    apply (WithLp.equiv 2 _).injective; ext
    · dsimp only [Ψ_base, g, φ]; simp; ring
    · dsimp only [Ψ_base, f]; simp
  · intro hadm
    rcases admitsCompletePickFactor_iff.mp hadm with ⟨ℓ, U, _, _, _, u, hℓ, _, _, hu, hfac⟩
    refine hnot_psd ((hℓ.mul (isPosSemidefKernel_inv_one_sub_inner hu)).congr fun x y ↦ ?_)
    rw [hfac x y, div_eq_mul_inv]

/-! ### Unconjugated complex parameter counterexample -/

/-- At `c = (1 + Complex.I) / 2` (`c ≠ 0` and `‖c‖ < 1`), `s^(c² z²)(1/2, 1/2)` does not equal the
unconjugated expression `(1 - c⁴ (1/2)² conj(1/2)²) / (1 - (1/2) conj(1/2))`, and the unconjugated
kernel `(z, w) ↦ 1 + c² z conj(w)` on `Metric.ball (0 : ℂ) 1` is not positive semi-definite since
its diagonal entry at `z = 1 / 2` has imaginary part `1 / 8 ≠ 0`. -/
theorem errata_item2_example32_unconjugated_c :
    let c : ℂ := (1 + Complex.I) / 2
    c ≠ 0 ∧ ‖c‖ < 1 ∧
    deBrangesRovnyakKernel (fun z : ℂ ↦ c ^ 2 * z ^ 2) szegoKernel (1 / 2) (1 / 2) ≠
      (1 - c ^ 4 * (1 / 2 : ℂ) ^ 2 * starRingEnd ℂ (1 / 2 : ℂ) ^ 2) /
        (1 - (1 / 2 : ℂ) * starRingEnd ℂ (1 / 2 : ℂ)) ∧
    ¬ IsPosSemidefKernel
      (fun z w : Metric.ball (0 : ℂ) 1 ↦ 1 + c ^ 2 * z.1 * starRingEnd ℂ w.1) := by
  intro c
  have hc_ne : c ≠ 0 := fun h0 ↦ by have hre := congr_arg Complex.re h0; simp [c] at hre
  have hc_sq : c ^ 2 = Complex.I / 2 := by dsimp [c]; ring_nf; rw [Complex.I_sq]; ring
  have hc_pow4 : c ^ 4 = -1 / 4 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (Complex.I / 2) ^ 2 := by rw [hc_sq]
      _ = -1 / 4 := by ring_nf; rw [Complex.I_sq]; ring
  have hc_norm : ‖c‖ < 1 := by
    have hnsq : ‖c‖ ^ 2 = 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [c, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg c]
  refine ⟨hc_ne, hc_norm, ?_, ?_⟩
  · intro heq
    have hlhs : deBrangesRovnyakKernel (fun z : ℂ ↦ c ^ 2 * z ^ 2) szegoKernel (1 / 2) (1 / 2) =
        (21 / 16 : ℂ) := by
      rw [deBrangesRovnyakKernel_apply, szegoKernel_apply, hc_sq]
      simp only [map_mul, map_pow, map_div₀, Complex.conj_I, map_ofNat, map_one]
      ring_nf; rw [Complex.I_sq]; norm_num
    have hrhs : (1 - c ^ 4 * (1 / 2 : ℂ) ^ 2 * starRingEnd ℂ (1 / 2 : ℂ) ^ 2) /
          (1 - (1 / 2 : ℂ) * starRingEnd ℂ (1 / 2 : ℂ)) = (65 / 48 : ℂ) := by
      rw [hc_pow4]; simp only [map_div₀, map_one, map_ofNat]; norm_num
    rw [hlhs, hrhs] at heq; norm_num at heq
  · intro hpsd
    let z₀ : Metric.ball (0 : ℂ) 1 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num⟩
    have him := hpsd.diag_im_zero z₀
    dsimp only [z₀] at him; rw [hc_sq] at him
    simp [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im, Complex.div_ofNat_re] at him

/-! ### Denominator, boundary parameter, and composition counterexamples -/

/-- Three-part counterexample on `X = Metric.ball (0 : ℂ) 1` with `g(z) = z`:
(a) `φ(z) = (z / 4) / (1 - z / 2)` makes `k_g^φ` a complete Pick kernel, yet admits no
representation `φ(x) = α g(x) / (1 - φ(x) ψ(x))` with `‖ψ(x)‖ < 1`;
(b) `φ(z) = z` makes `k_g^φ = 1` a complete Pick kernel, yet admits no `scalarBlockOp`
representation with strict inequality `‖α‖ < 1`;
(c) `ψ₀(z) = z / 2` is contractive and holomorphic on `𝔻`, yet `φ(z) = z * ψ₀(z)` does not make
`s^φ` a complete Pick kernel. -/
theorem errata_item3_theorem33_denominator_and_alpha :
    let X := Metric.ball (0 : ℂ) 1
    let x₀ : X := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let g : X → ℂ := fun z ↦ z.1
    let φ_raw : ℂ → ℂ := fun z ↦ (z / 4) / (1 - z / 2)
    let φ_a : X → ℂ := fun z ↦ φ_raw z.1
    let φ_b : X → ℂ := fun z ↦ z.1
    let ψ₀ : ℂ → ℂ := fun z ↦ z / 2
    (DifferentiableOn ℂ φ_raw (Metric.ball (0 : ℂ) 1) ∧
      (∀ z : X, ‖φ_a z‖ < 1) ∧ φ_a x₀ = 0 ∧
      IsCompletePickKernel (deBrangesRovnyakKernel φ_a (szegoTypeKernel g)) ∧
      ¬ ∃ (α : ℂ) (ψ : X → ℂ), (∀ x : X, ‖ψ x‖ < 1) ∧
          ∀ x : X, φ_a x = α * g x / (1 - φ_a x * ψ x)) ∧
    (IsCompletePickKernel (deBrangesRovnyakKernel φ_b (szegoTypeKernel g)) ∧
      ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (b c : H) (D : H →L[ℂ] H) (α : ℂ),
          ‖α‖ < 1 ∧ ‖scalarBlockOp α b c D‖ ≤ 1 ∧
          ∀ x : X, φ_b x = α * g x / (1 - (g x * ⟪b, Ring.inverse (1 - φ_b x • D) c⟫_ℂ))) ∧
    (DifferentiableOn ℂ ψ₀ (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ₀ z‖ ≤ 1) ∧
      ¬ IsCompletePickKernel
        (fun z w : X ↦ deBrangesRovnyakKernel (fun ζ ↦ ζ * ψ₀ ζ) szegoKernel z.1 w.1)) := by
  intro X x₀ g φ_raw φ_a φ_b ψ₀
  have hden_pos : ∀ z : ℂ, ‖z‖ < 1 → 1 / 2 < ‖1 - z / 2‖ := fun z hz ↦ by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - z / 2‖ + ‖z / 2‖ := by
      simpa using norm_add_le (1 - z / 2) (z / 2)
    rw [norm_one, norm_div, Complex.norm_ofNat] at htri; linarith
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z / 2 ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (by linarith [hden_pos z (mem_ball_zero_iff.mp hz)])
  have hid_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z) (ball (0 : ℂ) 1) := differentiableOn_id
  have hhalf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) :=
    hid_diff.div (differentiableOn_const 2) fun _ _ ↦ by norm_num
  have hφ_diff : DifferentiableOn ℂ φ_raw (ball (0 : ℂ) 1) :=
    (hid_diff.div (differentiableOn_const 4) fun _ _ ↦ by norm_num).div
      ((differentiableOn_const 1).sub hhalf_diff) hden_ne
  have hφ_maps : MapsTo φ_raw (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hd_pos : 1 / 2 < ‖1 - z / 2‖ := hden_pos z hz_lt
    rw [mem_ball_zero_iff, show φ_raw z = (z / 4) / (1 - z / 2) from rfl, norm_div,
      div_lt_one (by linarith), norm_div, Complex.norm_ofNat]; linarith
  have hφa_lt : ∀ z : X, ‖φ_a z‖ < 1 := fun z ↦ mem_ball_zero_iff.mp (hφ_maps z.2)
  have hφ_raw0 : φ_raw 0 = 0 := by simp [φ_raw]
  have hcp_a : IsCompletePickKernel (deBrangesRovnyakKernel φ_a (szegoTypeKernel g)) := by
    have htfae := szego_deBrangesRovnyak_completePick_tfae hφ_diff hφ_maps hφ_raw0
    have h21 := htfae _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self
    have hk_sz : IsCompletePickKernel
        (fun z w : X ↦ deBrangesRovnyakKernel φ_raw szegoKernel z.1 w.1) := by
      refine h21.mp ⟨fun w ↦ 1 / 4 + w / 2,
        (differentiableOn_const _).add hhalf_diff, ?_, ?_⟩
      · intro w hw; have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        calc ‖(1 / 4 : ℂ) + w / 2‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖w / 2‖ := norm_add_le _ _
          _ = 1 / 4 + ‖w‖ / 2 := by norm_num
          _ ≤ 1 := by linarith
      · intro z hz; have hne := hden_ne z hz
        have hne2 : (2 : ℂ) - z ≠ 0 := fun h0 ↦ hne (by linear_combination h0 / 2)
        dsimp only [φ_raw]; field_simp [hne, hne2]; ring
    exact hk_sz.congr fun z w ↦ by
      simp [deBrangesRovnyakKernel_apply, szegoKernel_apply, szegoTypeKernel_apply, φ_a, g]
  have hnot_a : ¬ ∃ (α : ℂ) (ψ : X → ℂ), (∀ x : X, ‖ψ x‖ < 1) ∧
      ∀ x : X, φ_a x = α * g x / (1 - φ_a x * ψ x) := by
    rintro ⟨α, ψ, hψ, hrep⟩
    have hden_φψ : ∀ x : X, 1 - φ_a x * ψ x ≠ 0 := fun x h0 ↦ by
      have hlt : ‖φ_a x * ψ x‖ < 1 := by
        rw [norm_mul]
        calc ‖φ_a x‖ * ‖ψ x‖ < 1 * 1 :=
              mul_lt_mul'' (hφa_lt x) (hψ x) (norm_nonneg _) (norm_nonneg _)
          _ = 1 := mul_one 1
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    let z₁ : X := ⟨1 / 4, by rw [mem_ball_zero_iff]; norm_num⟩
    let z₂ : X := ⟨-1 / 4, by rw [mem_ball_zero_iff]; norm_num⟩
    have hz₁_eq : α - 2 / 7 = -(1 / 49 : ℂ) * ψ z₁ := by
      have h1 := (eq_div_iff (hden_φψ z₁)).mp (hrep z₁)
      have hφ1 : φ_a z₁ = 1 / 14 := by dsimp [φ_a, φ_raw, z₁]; norm_num
      rw [hφ1, show g z₁ = 1 / 4 from rfl] at h1; linear_combination -4 * h1
    have hz₂_eq : α - 2 / 9 = (1 / 81 : ℂ) * ψ z₂ := by
      have h2 := (eq_div_iff (hden_φψ z₂)).mp (hrep z₂)
      have hφ2 : φ_a z₂ = -1 / 18 := by dsimp [φ_a, φ_raw, z₂]; norm_num
      rw [hφ2, show g z₂ = -1 / 4 from rfl] at h2; linear_combination 4 * h2
    have hb1 : ‖α - 2 / 7‖ < 1 / 49 := by
      rw [hz₁_eq, norm_mul, show ‖-(1 / 49 : ℂ)‖ = 1 / 49 by norm_num]; nlinarith [hψ z₁]
    have hb2 : ‖α - 2 / 9‖ < 1 / 81 := by
      rw [hz₂_eq, norm_mul, show ‖(1 / 81 : ℂ)‖ = 1 / 81 by norm_num]; nlinarith [hψ z₂]
    have hdiff : ‖(2 / 7 : ℂ) - (2 / 9 : ℂ)‖ ≤ ‖α - 2 / 7‖ + ‖α - 2 / 9‖ := by
      calc ‖(2 / 7 : ℂ) - (2 / 9 : ℂ)‖ = ‖-(α - 2 / 7) + (α - 2 / 9)‖ := by ring_nf
        _ ≤ ‖-(α - 2 / 7)‖ + ‖α - 2 / 9‖ := norm_add_le _ _
        _ = ‖α - 2 / 7‖ + ‖α - 2 / 9‖ := by rw [norm_neg]
    have hval : ‖(2 / 7 : ℂ) - (2 / 9 : ℂ)‖ = 4 / 63 := by norm_num
    linarith
  have hcp_b : IsCompletePickKernel (deBrangesRovnyakKernel φ_b (szegoTypeKernel g)) := by
    rw [isCompletePickKernel_iff]
    refine ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, fun _ ↦ 0,
      fun _ ↦ one_ne_zero, fun _ ↦ by simp, fun x y ↦ ?_⟩
    have hxy : 1 - x.1 * starRingEnd ℂ y.1 ≠ 0 := fun h0 ↦ by
      have hlt : ‖x.1 * starRingEnd ℂ y.1‖ < 1 := by
        calc ‖x.1 * starRingEnd ℂ y.1‖ = ‖x.1‖ * ‖y.1‖ := by simp
          _ < 1 * 1 := mul_lt_mul'' (mem_ball_zero_iff.mp x.2) (mem_ball_zero_iff.mp y.2)
              (norm_nonneg _) (norm_nonneg _)
          _ = 1 := mul_one 1
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    simp [deBrangesRovnyakKernel_apply, szegoTypeKernel_apply, φ_b, g, mul_inv_cancel₀ hxy]
  have hnot_b : ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (b c : H) (D : H →L[ℂ] H) (α : ℂ),
      ‖α‖ < 1 ∧ ‖scalarBlockOp α b c D‖ ≤ 1 ∧
      ∀ x : X, φ_b x = α * g x / (1 - (g x * ⟪b, Ring.inverse (1 - φ_b x • D) c⟫_ℂ)) := by
    rintro ⟨H, _, _, _, b, c, D, α, hα_lt, hV_norm, hrep⟩
    have hV_blk : ‖blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D‖ ≤ 1 := by rwa [← scalarBlockOp_def]
    have hD_le : ‖D‖ ≤ 1 := norm_block22_le_one hV_blk
    have hc_le : ‖c‖ ≤ 1 := by
      have hcol1 := norm_sq_block_col1_le hV_blk (1 : ℂ)
      have hs1 : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α 1 = α := by simp
      have hs2 : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c 1 = c := by simp
      rw [hs1, hs2, norm_one, one_pow] at hcol1
      nlinarith [norm_nonneg c, sq_nonneg ‖α‖]
    have hb_le : ‖b‖ ≤ 1 := by
      have hcol2 := norm_sq_block_col2_le hV_blk b
      have hbb : ‖(innerSL ℂ b) b‖ = ‖b‖ ^ 2 := by
        rw [innerSL_apply_apply]
        have h' : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
        rw [h', Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hbb] at hcol2
      by_contra hb_gt; push Not at hb_gt; have hb2 : 1 < ‖b‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖D b‖]
    let r : ℝ := (1 - ‖α‖) / 3
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_le : r ≤ 1 / 3 := by dsimp [r]; linarith [norm_nonneg α]
    let x_r : X := ⟨(r : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith⟩
    have hrD : ‖(r : ℂ) • D‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      nlinarith [norm_nonneg D]
    let y : H := Ring.inverse (1 - (r : ℂ) • D) c
    have hy_eq : c + ((r : ℂ) • D) y = y := (eq_inverse_one_sub_iff hrD).mpr rfl
    have hy_bound : (1 - r) * ‖y‖ ≤ 1 := by
      have htri : ‖y‖ ≤ ‖c‖ + ‖((r : ℂ) • D) y‖ := by
        conv_lhs => rw [← hy_eq]
        exact norm_add_le _ _
      have hDy : ‖((r : ℂ) • D) y‖ ≤ r * ‖y‖ := by
        calc ‖((r : ℂ) • D) y‖ ≤ ‖(r : ℂ) • D‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
          _ = r * ‖D‖ * ‖y‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          _ ≤ r * 1 * ‖y‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hD_le hr_pos.le) (norm_nonneg y)
          _ = r * ‖y‖ := by ring
      linarith
    let ψ_r : ℂ := (r : ℂ) * ⟪b, y⟫_ℂ
    have hψ_bound : (1 - r) * ‖ψ_r‖ ≤ r := by
      have hby : ‖⟪b, y⟫_ℂ‖ ≤ ‖y‖ := by
        calc ‖⟪b, y⟫_ℂ‖ ≤ ‖b‖ * ‖y‖ := norm_inner_le_norm b y
          _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg y)
          _ = ‖y‖ := one_mul _
      have hψ_le : ‖ψ_r‖ ≤ r * ‖y‖ := by
        dsimp [ψ_r]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_mul_of_nonneg_left hby hr_pos.le
      calc (1 - r) * ‖ψ_r‖ ≤ (1 - r) * (r * ‖y‖) :=
            mul_le_mul_of_nonneg_left hψ_le (by linarith)
        _ = r * ((1 - r) * ‖y‖) := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hy_bound hr_pos.le
        _ = r := mul_one r
    have hψ_lt1 : ‖ψ_r‖ < 1 := by nlinarith [norm_nonneg ψ_r]
    have hden_r : 1 - ψ_r ≠ 0 := fun h0 ↦ by
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hψ_lt1; exact lt_irrefl 1 hψ_lt1
    have hrep_r : (r : ℂ) = α * (r : ℂ) / (1 - ψ_r) := hrep x_r
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hψ_eq : ψ_r = 1 - α := by
      have hmul : (r : ℂ) * (1 - ψ_r) = (r : ℂ) * α := by
        rw [mul_comm (r : ℂ) α]; exact (eq_div_iff hden_r).mp hrep_r
      have h1 : 1 - ψ_r = α := mul_left_cancel₀ hr_ne hmul
      linear_combination -h1
    have hψ_ge : 3 * r ≤ ‖ψ_r‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - α‖ + ‖α‖ := by simpa using norm_add_le (1 - α) α
      rw [norm_one, ← hψ_eq] at htri
      dsimp [r]; linarith
    nlinarith
  have hnot_c : ¬ IsCompletePickKernel
      (fun z w : X ↦ deBrangesRovnyakKernel (fun ζ ↦ ζ * ψ₀ ζ) szegoKernel z.1 w.1) := by
    let c₀ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hc₀_ne : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hsqrt_pos).ne'
    have hc₀_lt : ‖c₀‖ < 1 := by
      dsimp [c₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr hsqrt_pos).le]
      exact div_lt_one hsqrt_pos |>.mpr hsqrt_gt1
    have hfn_eq : (fun ζ : ℂ ↦ ζ * ψ₀ ζ) = example32Symbol c₀ := by
      ext ζ
      have hc₀_sq : c₀ ^ 2 = (1 / 2 : ℂ) := by
        dsimp [c₀]; rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        push_cast; rfl
      rw [example32Symbol_apply, hc₀_sq]; dsimp [ψ₀]; ring
    rw [hfn_eq]
    exact not_isCompletePickKernel_example32 hc₀_ne hc₀_lt
  refine ⟨⟨hφ_diff, hφa_lt, by simp [φ_a, hφ_raw0, x₀], hcp_a, hnot_a⟩, ⟨hcp_b, hnot_b⟩,
    ⟨hhalf_diff, fun z hz ↦ ?_, hnot_c⟩⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [show ψ₀ z = z / 2 from rfl, norm_div, Complex.norm_ofNat]; linarith

end Papers.arxiv_2606_09680
