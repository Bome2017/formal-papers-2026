module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dao Nguyen Van Anh, Steven Senger, Dung The
   Tran, Le Anh Vinh, "Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results",
   arXiv:2603.21292, https://arxiv.org/abs/2603.21292. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21292.Basic

import Mathlib.Tactic.Positivity

/-!
# Quantitative Parabolic Distance Bounds, Fiber-Energy Refinement, and Bipartite Extension

This module proves, under standard Lean axioms, the positive distance-set bounds for the planar
parabolic distance functional `‖x - y‖_P = (x₂ - y₂) + (x₁ - y₁) ^ 2` over finite fields `F` of
characteristic different from `2`:

1. **Master bipartite fiber-alignment second-moment bound**: combining upward and downward
   parabolic shears with discrete Fourier analysis, Plancherel's identity, and fourth-moment fiber
   orthogonality yields
   `∑_t ν_{E, B}(t) ^ 2 ≤ |E| ^ 2 |B| ^ 2 / |F| + |F| √(E_fib(E) E_fib(B))` for the fiber
   alignment energy `E_fib = \mathcal{E}_{\mathrm{fib}}`.
2. **Fiber-alignment energy refinement**: specializing `B = E` bounds the parabolic distance second
   moment by `|E| ^ 4 / |F| + |F| \mathcal{E}_{\mathrm{fib}}(E)` and implies
   `|Δ_P(E)| ≥ |F| / (1 + |F| ^ 2 \mathcal{E}_{\mathrm{fib}}(E) / |E| ^ 4)` for nonempty `E`.
3. **Main vertical-slice theorem and power-slice corollary**: bounding
   `\mathcal{E}_{\mathrm{fib}}(E)` by `K_E |E| ^ 2` gives
   `∑_t ν(t) ^ 2 ≤ |E| ^ 4 / |F| + |F| |E| ^ 2 K_E`,
   `|Δ_P(E)| ≥ |F| / (1 + |F| ^ 2 K_E / |E| ^ 2)`, the positive-proportion consequence whenever
   `|E| ≥ C |F| √K_E`, and the exponent `2 / (2 - α)` corollary under `K_E ≤ C₁ |E| ^ α` for
   `0 ≤ α < 1`.
4. **Bipartite vertical-slice extension**: bounding both fiber alignment energies yields
   `∑_t ν_{E, B}(t) ^ 2 ≤ |E| ^ 2 |B| ^ 2 / |F| + |F| |E| |B| √(K_E K_B)` and the corresponding
   lower bounds on `|Δ_P(E, B)|`.
5. **Prime-field non-vacuity and sharpness witnesses**: an explicit horizontal slice in
   `ZMod 5 × ZMod 5` jointly inhabiting the main theorem and power-slice corollary in the genuinely
   sub-`3 / 2` regime (`|E| = 5 < 5 ^ (3 / 2)` with exact equality `|Δ_P(E)| = 3`), together with
   an empty-set check on `ZMod 3` confirming that `E.Nonempty` is indispensable in the fractional
   lower bounds.

## Main declarations

- `Papers.arxiv_2603_21292.sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy`,
  `Papers.arxiv_2603_21292.sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy_rpow`.
- `Papers.arxiv_2603_21292.sum_parabolicDistCount_sq_le_fiberAlignmentEnergy`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_ge_of_fiberAlignmentEnergy_raw`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_ge_of_fiberAlignmentEnergy`.
- `Papers.arxiv_2603_21292.sum_parabolicDistCount_sq_le`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_ge_raw`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_ge`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_ge_of_ge_const_mul_sqrt`,
  `Papers.arxiv_2603_21292.exists_const_card_parabolicDistSet_ge`,
  `Papers.arxiv_2603_21292.card_parabolicDistSet_ge_of_maxVerticalSlice_le_rpow`,
  `Papers.arxiv_2603_21292.exists_const_card_parabolicDistSet_ge_of_alpha`.
- `Papers.arxiv_2603_21292.sum_bipartiteParabolicDistCount_sq_le`,
  `Papers.arxiv_2603_21292.card_bipartiteParabolicDistSet_ge_raw`,
  `Papers.arxiv_2603_21292.card_bipartiteParabolicDistSet_ge`,
  `Papers.arxiv_2603_21292.card_bipartiteParabolicDistSet_ge_of_ge_const`,
  `Papers.arxiv_2603_21292.exists_const_card_bipartiteParabolicDistSet_ge`.
- `Papers.arxiv_2603_21292.witness_zmod5_main_and_alpha`,
  `Papers.arxiv_2603_21292.not_card_parabolicDistSet_ge_empty_zmod3`.

## Source correspondence

In `parabolicDistances.tex` (`arXiv:2603.21292`):
- `\label{sec:bipartite}` concluding remark (mixed fiber-alignment second-moment bound) and Fourier
  decomposition `\label{eq:nu-fourier-expansion}`, `\label{eq:bipartite-sumS}`:
  `sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy` and
  `sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy_rpow`.
- `\label{sec:fiber-energy}`:
  `sum_parabolicDistCount_sq_le_fiberAlignmentEnergy`,
  `card_parabolicDistSet_ge_of_fiberAlignmentEnergy_raw`, and
  `card_parabolicDistSet_ge_of_fiberAlignmentEnergy`.
- `\label{sec:proof-main}`, Section 1:
  `sum_parabolicDistCount_sq_le`, `card_parabolicDistSet_ge_raw`, `card_parabolicDistSet_ge`,
  `card_parabolicDistSet_ge_of_ge_const_mul_sqrt`, `exists_const_card_parabolicDistSet_ge`,
  `card_parabolicDistSet_ge_of_maxVerticalSlice_le_rpow`, and
  `exists_const_card_parabolicDistSet_ge_of_alpha`.
- `\label{sec:bipartite}`:
  `sum_bipartiteParabolicDistCount_sq_le`, `card_bipartiteParabolicDistSet_ge_raw`,
  `card_bipartiteParabolicDistSet_ge`, `card_bipartiteParabolicDistSet_ge_of_ge_const`, and
  `exists_const_card_bipartiteParabolicDistSet_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_21292

/-! ### 1. Master bipartite fiber-alignment second-moment bound -/

section MasterSecondMoment

private lemma two_ne_zero_of_ringChar_ne_two' {F : Type*} [DivisionRing F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hchar h2'
  · rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by decide)

private def shearedExpSum {F : Type*} [Ring F]
    (χ : AddChar F ℂ) (A B' : Finset (F × F)) (s : F) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ B', χ (s * (a.2 - b.2 - 2 * a.1 * b.1))

private noncomputable def sliceMoment
    {F : Type*} [Mul F] [AddMonoid F] [Fintype F] [DecidableEq F]
    (χ : AddChar F ℂ) (X : Finset (F × F)) (s : F) : ℝ :=
  ∑ x : F, ‖∑ u ∈ verticalFiber X x, χ (s * u)‖ ^ 2

private lemma star_addChar_apply {F : Type*} [AddGroup F] [Finite F]
    (χ : AddChar F ℂ) (x : F) : star (χ x) = χ (-x) := by
  rw [Complex.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

section FourierHelpers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma unnormFourier_bipartiteParabolicDistCount_eq
    (χ : AddChar F ℂ) (E B : Finset (F × F)) (s : F) :
    unnormFourier χ (fun t ↦ (bipartiteParabolicDistCount E B t : ℂ)) s =
      shearedExpSum χ (shearLeftSet E) (shearRightSet B) s := by
  let A := shearLeftSet E
  let B' := shearRightSet B
  let φ : (F × F) × (F × F) → F := fun p ↦ p.1.2 - p.2.2 - 2 * p.1.1 * p.2.1
  rw [unnormFourier_def]
  calc ∑ t : F, (bipartiteParabolicDistCount E B t : ℂ) * χ (s * t)
      = ∑ t : F, ∑ p ∈ (A ×ˢ B').filter (fun p ↦ φ p = t), χ (s * φ p) := by
        refine Finset.sum_congr rfl (fun t _ ↦ ?_)
        rw [bipartiteParabolicDistCount_eq_shear E B t]
        calc (((A ×ˢ B').filter (fun p ↦ φ p = t)).card : ℂ) * χ (s * t)
            = ∑ _p ∈ (A ×ˢ B').filter (fun p ↦ φ p = t), χ (s * t) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ p ∈ (A ×ˢ B').filter (fun p ↦ φ p = t), χ (s * φ p) := by
              refine Finset.sum_congr rfl (fun p hp ↦ ?_)
              rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ A ×ˢ B', χ (s * φ p) :=
        Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ ↦ Finset.mem_univ _) _
    _ = shearedExpSum χ A B' s := by
        rw [Finset.sum_product]
        rfl

private lemma sum_bipartiteParabolicDistCount_sq_eq_parseval
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (E B : Finset (F × F)) :
    ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 =
      (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        (∑ s ∈ Finset.univ.erase 0,
          ‖shearedExpSum χ (shearLeftSet E) (shearRightSet B) s‖ ^ 2) /
            (Fintype.card F : ℝ) := by
  let h : F → ℂ := fun t ↦ (bipartiteParabolicDistCount E B t : ℂ)
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hplanch := sum_norm_unnormFourier_sq hχ h
  have hnorm_h : ∑ t : F, ‖h t‖ ^ 2 = ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    simp [h]
  have hzero : ‖unnormFourier χ h 0‖ ^ 2 = (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by
    have hval : unnormFourier χ h 0 = ((E.card * B.card : ℕ) : ℂ) := by
      rw [unnormFourier_def]
      simp_rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
      rw [← Nat.cast_sum, sum_bipartiteParabolicDistCount]
    rw [hval, Complex.norm_natCast, Nat.cast_mul, mul_pow]
  have hsplit :
      ∑ s : F, ‖unnormFourier χ h s‖ ^ 2 =
        ‖unnormFourier χ h 0‖ ^ 2 +
          ∑ s ∈ Finset.univ.erase 0,
            ‖shearedExpSum χ (shearLeftSet E) (shearRightSet B) s‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    congr 1
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [unnormFourier_bipartiteParabolicDistCount_eq]
  rw [hnorm_h, hsplit, hzero] at hplanch
  rw [← add_div, eq_div_iff hq.ne', mul_comm]
  exact hplanch.symm

private lemma shearedExpSum_eq_sum_unnormFourier
    (χ : AddChar F ℂ) (A B' : Finset (F × F)) (s : F) :
    shearedExpSum χ A B' s =
      ∑ x : F, (∑ u ∈ verticalFiber A x, χ (s * u)) *
        unnormFourier χ (fun y ↦ ∑ v ∈ verticalFiber B' y, χ (-(s * v))) (-2 * s * x) := by
  unfold shearedExpSum
  rw [sum_eq_sum_verticalFiber A]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  simp_rw [unnormFourier_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ ↦ ?_)
  rw [sum_eq_sum_verticalFiber B', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma norm_shearedExpSum_sq_le
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (hchar : ringChar F ≠ 2)
    (A B' : Finset (F × F)) {s : F} (hs : s ≠ 0) :
    ‖shearedExpSum χ A B' s‖ ^ 2 ≤
      (Fintype.card F : ℝ) * (sliceMoment χ A s * sliceMoment χ B' s) := by
  let f : F → ℂ := fun x ↦ ∑ u ∈ verticalFiber A x, χ (s * u)
  let g : F → ℂ := fun y ↦ ∑ v ∈ verticalFiber B' y, χ (-(s * v))
  have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hchar
  have hmul_ne : -2 * s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr htwo) hs
  have htri : ‖shearedExpSum χ A B' s‖ ≤ ∑ x : F, ‖f x‖ * ‖unnormFourier χ g (-2 * s * x)‖ := by
    rw [shearedExpSum_eq_sum_unnormFourier]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum (fun x _ ↦ ?_)
    rw [norm_mul]
  have hcs :
      ‖shearedExpSum χ A B' s‖ ^ 2 ≤
        (∑ x : F, ‖f x‖ ^ 2) * ∑ x : F, ‖unnormFourier χ g (-2 * s * x)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  have hbij :
      ∑ x : F, ‖unnormFourier χ g (-2 * s * x)‖ ^ 2 =
        ∑ ξ : F, ‖unnormFourier χ g ξ‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft₀ (-2 * s) hmul_ne) (fun ξ ↦ ‖unnormFourier χ g ξ‖ ^ 2)
  have hnorm_g : ∑ y : F, ‖g y‖ ^ 2 = sliceMoment χ B' s := by
    unfold sliceMoment
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    have hg_star : g y = star (∑ v ∈ verticalFiber B' y, χ (s * v)) := by
      simp only [g, star_sum, star_addChar_apply]
    rw [hg_star, norm_star]
  calc ‖shearedExpSum χ A B' s‖ ^ 2
      ≤ sliceMoment χ A s * ∑ x : F, ‖unnormFourier χ g (-2 * s * x)‖ ^ 2 := hcs
    _ = sliceMoment χ A s * ((Fintype.card F : ℝ) * sliceMoment χ B' s) := by
        rw [hbij, sum_norm_unnormFourier_sq hχ g, hnorm_g]
    _ = (Fintype.card F : ℝ) * (sliceMoment χ A s * sliceMoment χ B' s) := by ring

private lemma sum_norm_sq_mul_norm_sq_eq_card_mul_addEnergy
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (P Q : Finset F) :
    ∑ s : F, ‖∑ p ∈ P, χ (s * p)‖ ^ 2 * ‖∑ q ∈ Q, χ (s * q)‖ ^ 2 =
      (Fintype.card F : ℝ) * (Finset.addEnergy P Q : ℝ) := by
  have hprod_norm : ∀ s : F,
      ‖∑ p ∈ P, χ (s * p)‖ ^ 2 * ‖∑ q ∈ Q, χ (s * q)‖ ^ 2 =
        ‖∑ x ∈ P ×ˢ Q, χ (s * (x.1 + x.2))‖ ^ 2 := fun s ↦ by
    rw [← mul_pow, ← norm_mul]
    refine congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) ?_
    rw [Finset.sum_mul_sum]
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun p _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
    rw [← AddChar.map_add_eq_mul, mul_add]
  simp_rw [hprod_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_sum]
  have hsq : ∀ s : F,
      ((‖∑ x ∈ P ×ˢ Q, χ (s * (x.1 + x.2))‖ ^ 2 : ℝ) : ℂ) =
        ∑ w ∈ (P ×ˢ Q) ×ˢ (P ×ˢ Q),
          χ (((w.1.1 + w.1.2) - (w.2.1 + w.2.2)) * s) := fun s ↦ by
    rw [ofReal_norm_sq_eq_mul_star, star_sum, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
    rw [star_addChar_apply, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  calc ∑ w ∈ (P ×ˢ Q) ×ˢ (P ×ˢ Q),
          ∑ s : F, χ (((w.1.1 + w.1.2) - (w.2.1 + w.2.2)) * s)
      = ∑ w ∈ (P ×ˢ Q) ×ˢ (P ×ˢ Q),
          (if w.1.1 + w.1.2 = w.2.1 + w.2.2 then (Fintype.card F : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun w _ ↦ ?_)
        rw [sum_addChar_mul_eq_ite hχ]
        simp only [sub_eq_zero]
    _ = (Fintype.card F : ℂ) * (Finset.addEnergy P Q : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, ← Finset.addEnergy_eq_card_filter,
          nsmul_eq_mul, mul_comm]

private lemma sum_sliceMoment_sq {χ : AddChar F ℂ} (hχ : χ ≠ 0) (X : Finset (F × F)) :
    ∑ s : F, sliceMoment χ X s ^ 2 = (Fintype.card F : ℝ) * (fiberAlignmentEnergy X : ℝ) := by
  calc ∑ s : F, sliceMoment χ X s ^ 2
      = ∑ s : F, ∑ x : F, ∑ x' : F,
          ‖∑ u ∈ verticalFiber X x, χ (s * u)‖ ^ 2 *
            ‖∑ u' ∈ verticalFiber X x', χ (s * u')‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun s _ ↦ ?_)
        unfold sliceMoment
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ x : F, ∑ x' : F, ∑ s : F,
          ‖∑ u ∈ verticalFiber X x, χ (s * u)‖ ^ 2 *
            ‖∑ u' ∈ verticalFiber X x', χ (s * u')‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_comm)
    _ = ∑ x : F, ∑ x' : F,
          (Fintype.card F : ℝ) *
            (Finset.addEnergy (verticalFiber X x) (verticalFiber X x') : ℝ) := by
        refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun x' _ ↦
          sum_norm_sq_mul_norm_sq_eq_card_mul_addEnergy hχ _ _))
    _ = (Fintype.card F : ℝ) * (fiberAlignmentEnergy X : ℝ) := by
        simp_rw [← Finset.mul_sum, fiberAlignmentEnergy_def, Nat.cast_sum]

end FourierHelpers

/-- Master bipartite fiber-alignment second-moment bound: over any finite field `F` with
`ringChar F ≠ 2`, for all planar subsets `E, B ⊆ F × F`,
`∑_{t ∈ F} ν_{E, B}(t) ^ 2 ≤ |E| ^ 2 |B| ^ 2 / |F| + |F| √(E_fib(E) E_fib(B))`, where
`E_fib = \mathcal{E}_{\mathrm{fib}}` denotes the fiber alignment energy. -/
theorem sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E B : Finset (F × F)) :
    ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) *
          Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) := by
  obtain ⟨χ, hχ⟩ := exists_ne_zero_addChar F
  let A := shearLeftSet E
  let B' := shearRightSet B
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_bipartiteParabolicDistCount_sq_eq_parseval hχ E B]
  refine add_le_add_right ?_ _
  have hsum_erase :
      ∑ s ∈ Finset.univ.erase 0, ‖shearedExpSum χ A B' s‖ ^ 2 ≤
        q * ∑ s : F, sliceMoment χ A s * sliceMoment χ B' s := by
    calc ∑ s ∈ Finset.univ.erase 0, ‖shearedExpSum χ A B' s‖ ^ 2
        ≤ ∑ s ∈ Finset.univ.erase 0, q * (sliceMoment χ A s * sliceMoment χ B' s) :=
          Finset.sum_le_sum (fun s hs ↦
            norm_shearedExpSum_sq_le hχ hchar A B' (Finset.ne_of_mem_erase hs))
      _ = q * ∑ s ∈ Finset.univ.erase 0, sliceMoment χ A s * sliceMoment χ B' s := by
          rw [← Finset.mul_sum]
      _ ≤ q * ∑ s : F, sliceMoment χ A s * sliceMoment χ B' s := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg (fun s ↦ ?_)) hq.le
          unfold sliceMoment
          positivity
  have hsum_nonneg : 0 ≤ ∑ s : F, sliceMoment χ A s * sliceMoment χ B' s := by
    refine Finset.sum_nonneg (fun s _ ↦ ?_)
    unfold sliceMoment
    positivity
  have hcs_s :
      ∑ s : F, sliceMoment χ A s * sliceMoment χ B' s ≤
        q * Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) := by
    calc ∑ s : F, sliceMoment χ A s * sliceMoment χ B' s
        = Real.sqrt ((∑ s : F, sliceMoment χ A s * sliceMoment χ B' s) ^ 2) :=
          (Real.sqrt_sq hsum_nonneg).symm
      _ ≤ Real.sqrt ((∑ s : F, sliceMoment χ A s ^ 2) * ∑ s : F, sliceMoment χ B' s ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
      _ = Real.sqrt
            (q ^ 2 * ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ))) := by
          rw [sum_sliceMoment_sq hχ A, sum_sliceMoment_sq hχ B',
            fiberAlignmentEnergy_shearLeftSet, fiberAlignmentEnergy_shearRightSet]
          congr 1
          change (q * (fiberAlignmentEnergy E : ℝ)) * (q * (fiberAlignmentEnergy B : ℝ)) =
            q ^ 2 * ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ))
          ring
      _ = q * Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  rw [div_le_iff₀ hq]
  calc ∑ s ∈ Finset.univ.erase 0, ‖shearedExpSum χ A B' s‖ ^ 2
      ≤ q * ∑ s : F, sliceMoment χ A s * sliceMoment χ B' s := hsum_erase
    _ ≤ q * (q * Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ))) :=
        mul_le_mul_of_nonneg_left hcs_s hq.le
    _ = q * Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) * q := by
        ring

/-- Real-power (`(·) ^ (1 / 2)`) form of the master bipartite fiber-alignment second-moment
bound over a finite field `F` with `ringChar F ≠ 2`. -/
theorem sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy_rpow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E B : Finset (F × F)) :
    ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) *
          ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  exact sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy hchar E B

/-! ### 2. Shared fractional second-moment algebra -/

private lemma div_le_of_second_moment {N S M Δ : ℝ}
    (hN : 0 ≤ N) (hS : 0 < S) (hcs : N / S ≤ Δ) (hmom : S ≤ M) :
    N / M ≤ Δ :=
  (div_le_div_of_nonneg_left hN hS hmom).trans hcs

private lemma simplified_div_eq_raw_div {N q D : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hD : 0 ≤ D) :
    q / (1 + q ^ 2 * D / N) = N / (N / q + q * D) := by
  have hsum : 0 < N + q ^ 2 * D := by positivity
  have hN0 : N ≠ 0 := hN.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hsum0 : N + q ^ 2 * D ≠ 0 := hsum.ne'
  field_simp

private lemma div_one_add_le_of_le {q R M Δ : ℝ}
    (hq : 0 ≤ q) (hR : 0 ≤ R) (hle : R ≤ M) (hcard : q / (1 + R) ≤ Δ) :
    q / (1 + M) ≤ Δ :=
  (div_le_div_of_nonneg_left hq (by linarith) (by linarith)).trans hcard

end MasterSecondMoment

/-! ### 3. Fiber-alignment energy refinement -/

section FiberEnergyRefinement

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Fiber-alignment second-moment bound: over any finite field `F` with `ringChar F ≠ 2`,
`∑_{t ∈ F} ν(t) ^ 2 ≤ |E| ^ 4 / |F| + |F| * \mathcal{E}_{\mathrm{fib}}(E)`. -/
theorem sum_parabolicDistCount_sq_le_fiberAlignmentEnergy
    (hchar : ringChar F ≠ 2) (E : Finset (F × F)) :
    ∑ t : F, (parabolicDistCount E t : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) * (fiberAlignmentEnergy E : ℝ) := by
  simp_rw [parabolicDistCount_def]
  refine (sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy hchar E E).trans_eq ?_
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
  ring

/-- Unreduced fractional lower bound
`|E| ^ 4 / (|E| ^ 4 / |F| + |F| * \mathcal{E}_{\mathrm{fib}}(E)) ≤ |Δ_P(E)|` for any nonempty
subset `E ⊆ F × F` over a finite field `F` with `ringChar F ≠ 2`. -/
theorem card_parabolicDistSet_ge_of_fiberAlignmentEnergy_raw
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)} (hE : E.Nonempty) :
    (E.card : ℝ) ^ 4 /
        ((E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * (fiberAlignmentEnergy E : ℝ)) ≤
      ((parabolicDistSet E).card : ℝ) :=
  div_le_of_second_moment (pow_nonneg (Nat.cast_nonneg _) 4)
    (by exact_mod_cast sum_parabolicDistCount_sq_pos hE)
    (div_le_card_parabolicDistSet hE)
    (sum_parabolicDistCount_sq_le_fiberAlignmentEnergy hchar E)

/-- Simplified fractional lower bound
`|F| / (1 + |F| ^ 2 * \mathcal{E}_{\mathrm{fib}}(E) / |E| ^ 4) ≤ |Δ_P(E)|` for any nonempty subset
`E ⊆ F × F` over a finite field `F` with `ringChar F ≠ 2`. -/
theorem card_parabolicDistSet_ge_of_fiberAlignmentEnergy
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)} (hE : E.Nonempty) :
    (Fintype.card F : ℝ) /
        (1 + (Fintype.card F : ℝ) ^ 2 * (fiberAlignmentEnergy E : ℝ) / (E.card : ℝ) ^ 4) ≤
      ((parabolicDistSet E).card : ℝ) := by
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [simplified_div_eq_raw_div (pow_pos hE_pos 4) hq (Nat.cast_nonneg _)]
  exact card_parabolicDistSet_ge_of_fiberAlignmentEnergy_raw hchar hE

end FiberEnergyRefinement

/-! ### 4. Main vertical-slice theorem and `α`-slice corollary -/

section MainVerticalSlice

/-- Vertical-slice second-moment bound: over any finite field `F` with `ringChar F ≠ 2`,
`∑_{t ∈ F} ν(t) ^ 2 ≤ |E| ^ 4 / |F| + |F| * |E| ^ 2 * K_E`. -/
theorem sum_parabolicDistCount_sq_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E : Finset (F × F)) :
    ∑ t : F, (parabolicDistCount E t : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 * (maxVerticalSlice E : ℝ) := by
  have hfib : (fiberAlignmentEnergy E : ℝ) ≤ (maxVerticalSlice E : ℝ) * (E.card : ℝ) ^ 2 := by
    exact_mod_cast fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq E
  calc ∑ t : F, (parabolicDistCount E t : ℝ) ^ 2
      ≤ (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * (fiberAlignmentEnergy E : ℝ) :=
        sum_parabolicDistCount_sq_le_fiberAlignmentEnergy hchar E
    _ ≤ (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * ((maxVerticalSlice E : ℝ) * (E.card : ℝ) ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hfib (Nat.cast_nonneg _)) _
    _ = (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 * (maxVerticalSlice E : ℝ) := by ring

/-- Unreduced fractional lower bound
`|E| ^ 4 / (|E| ^ 4 / |F| + |F| * |E| ^ 2 * K_E) ≤ |Δ_P(E)|` for any nonempty subset
`E ⊆ F × F` over a finite field `F` with `ringChar F ≠ 2`. -/
theorem card_parabolicDistSet_ge_raw
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)} (hE : E.Nonempty) :
    (E.card : ℝ) ^ 4 /
        ((E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 * (maxVerticalSlice E : ℝ)) ≤
      ((parabolicDistSet E).card : ℝ) :=
  div_le_of_second_moment (pow_nonneg (Nat.cast_nonneg _) 4)
    (by exact_mod_cast sum_parabolicDistCount_sq_pos hE)
    (div_le_card_parabolicDistSet hE)
    (sum_parabolicDistCount_sq_le hchar E)

/-- Quantitative lower bound `|F| / (1 + |F| ^ 2 * K_E / |E| ^ 2) ≤ |Δ_P(E)|` on the number of
distinct parabolic distances determined by a nonempty subset `E ⊆ F × F` over a finite field `F`
with `ringChar F ≠ 2`. -/
theorem card_parabolicDistSet_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)} (hE : E.Nonempty) :
    (Fintype.card F : ℝ) /
        (1 + (Fintype.card F : ℝ) ^ 2 * (maxVerticalSlice E : ℝ) / (E.card : ℝ) ^ 2) ≤
      ((parabolicDistSet E).card : ℝ) := by
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hcancel :
      (Fintype.card F : ℝ) ^ 2 * (maxVerticalSlice E : ℝ) / (E.card : ℝ) ^ 2 =
        (Fintype.card F : ℝ) ^ 2 * ((E.card : ℝ) ^ 2 * (maxVerticalSlice E : ℝ)) /
          (E.card : ℝ) ^ 4 := by
    have hE_ne : (E.card : ℝ) ≠ 0 := hE_pos.ne'
    field_simp
  rw [hcancel, simplified_div_eq_raw_div (pow_pos hE_pos 4) hq (by positivity), ← mul_assoc]
  exact card_parabolicDistSet_ge_raw hchar hE

/-- Positive-proportion parabolic distance bound: for `C > 0` and any nonempty subset `E ⊆ F × F`
over a finite field `F` with `ringChar F ≠ 2`, if `|E| ≥ C * |F| * √K_E`, then
`C ^ 2 / (C ^ 2 + 1) * |F| ≤ |Δ_P(E)|`. -/
theorem card_parabolicDistSet_ge_of_ge_const_mul_sqrt
    {C : ℝ} (hC : 0 < C) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)} (hE : E.Nonempty)
    (hcard : C * (Fintype.card F : ℝ) * Real.sqrt (maxVerticalSlice E : ℝ) ≤ (E.card : ℝ)) :
    C ^ 2 / (C ^ 2 + 1) * (Fintype.card F : ℝ) ≤ ((parabolicDistSet E).card : ℝ) := by
  have hE_sq : (0 : ℝ) < (E.card : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hE.card_pos) 2
  have hsq :
      C ^ 2 * ((Fintype.card F : ℝ) ^ 2 * (maxVerticalSlice E : ℝ)) ≤ (E.card : ℝ) ^ 2 := by
    calc C ^ 2 * ((Fintype.card F : ℝ) ^ 2 * (maxVerticalSlice E : ℝ))
        = (C * (Fintype.card F : ℝ) * Real.sqrt (maxVerticalSlice E : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
      _ ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcard 2
  have hratio :
      (Fintype.card F : ℝ) ^ 2 * (maxVerticalSlice E : ℝ) / (E.card : ℝ) ^ 2 ≤ 1 / C ^ 2 := by
    rw [div_le_div_iff₀ hE_sq (pow_pos hC 2), one_mul]
    linarith
  have heq :
      C ^ 2 / (C ^ 2 + 1) * (Fintype.card F : ℝ) =
        (Fintype.card F : ℝ) / (1 + 1 / C ^ 2) := by
    have hC0 : C ≠ 0 := hC.ne'
    have hC2 : C ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  rw [heq]
  exact div_one_add_le_of_le (Nat.cast_nonneg _) (by positivity) hratio
    (card_parabolicDistSet_ge hchar hE)

/-- Uniform-constant asymptotic form of the vertical-slice threshold: for every `C > 0`, there
exists `c > 0` such that over every finite field `F` of characteristic `≠ 2`, every nonempty
subset `E ⊆ F × F` with `|E| ≥ C * |F| * √K_E` satisfies `|Δ_P(E)| ≥ c * |F|`. -/
theorem exists_const_card_parabolicDistSet_ge.{u}
    {C : ℝ} (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {E : Finset (F × F)}, E.Nonempty →
        C * (Fintype.card F : ℝ) * Real.sqrt (maxVerticalSlice E : ℝ) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((parabolicDistSet E).card : ℝ) :=
  ⟨C ^ 2 / (C ^ 2 + 1), by positivity, fun _ _ _ _ hchar _ hE hcard ↦
    card_parabolicDistSet_ge_of_ge_const_mul_sqrt hC hchar hE hcard⟩

/-- Power-bounded vertical-slice corollary: for `0 ≤ α < 1` and `C₁, C₂ > 0`, over any finite
field `F` with `ringChar F ≠ 2`, if `K_E ≤ C₁ * |E| ^ α` and `|E| ≥ C₂ * |F| ^ (2 / (2 - α))`,
then `(1 + C₁ / C₂ ^ (2 - α))⁻¹ * |F| ≤ |Δ_P(E)|`. -/
theorem card_parabolicDistSet_ge_of_maxVerticalSlice_le_rpow
    {α C₁ C₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)}
    (hK : (maxVerticalSlice E : ℝ) ≤ C₁ * (E.card : ℝ) ^ α)
    (hE_ge : C₂ * (Fintype.card F : ℝ) ^ (2 / (2 - α)) ≤ (E.card : ℝ)) :
    (1 + C₁ / C₂ ^ (2 - α))⁻¹ * (Fintype.card F : ℝ) ≤ ((parabolicDistSet E).card : ℝ) := by
  let q : ℝ := Fintype.card F
  let n : ℝ := E.card
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h2α : 0 < 2 - α := by linarith
  have hlow_pos : 0 < C₂ * q ^ (2 / (2 - α)) := mul_pos hC₂ (Real.rpow_pos_of_pos hq _)
  have hn : 0 < n := lt_of_lt_of_le hlow_pos hE_ge
  have hE : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hn)
  have hn_split : n ^ 2 = n ^ α * n ^ (2 - α) := by
    calc n ^ 2 = n ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast n 2).symm
      _ = n ^ (α + (2 - α)) := by congr 1; norm_num
      _ = n ^ α * n ^ (2 - α) := Real.rpow_add_of_nonneg (Nat.cast_nonneg _) hα₀ h2α.le
  have hrpow : C₂ ^ (2 - α) * q ^ 2 ≤ n ^ (2 - α) := by
    calc C₂ ^ (2 - α) * q ^ 2
        = C₂ ^ (2 - α) * q ^ (2 / (2 - α) * (2 - α)) := by
          rw [div_mul_cancel₀ 2 h2α.ne', Real.rpow_two]
      _ = (C₂ * q ^ (2 / (2 - α))) ^ (2 - α) := by
          rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
      _ ≤ n ^ (2 - α) := Real.rpow_le_rpow hlow_pos.le hE_ge h2α.le
  have hC₂_pow : 0 < C₂ ^ (2 - α) := Real.rpow_pos_of_pos hC₂ _
  have hratio : q ^ 2 * (maxVerticalSlice E : ℝ) / n ^ 2 ≤ C₁ / C₂ ^ (2 - α) := by
    rw [div_le_div_iff₀ (pow_pos hn 2) hC₂_pow]
    calc q ^ 2 * (maxVerticalSlice E : ℝ) * C₂ ^ (2 - α)
        ≤ q ^ 2 * (C₁ * n ^ α) * C₂ ^ (2 - α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK (sq_nonneg q)) hC₂_pow.le
      _ = C₁ * n ^ α * (C₂ ^ (2 - α) * q ^ 2) := by ring
      _ ≤ C₁ * n ^ α * n ^ (2 - α) :=
          mul_le_mul_of_nonneg_left hrpow (mul_nonneg hC₁.le (Real.rpow_nonneg hn.le _))
      _ = C₁ * n ^ 2 := by rw [mul_assoc, ← hn_split]
  rw [inv_mul_eq_div]
  exact div_one_add_le_of_le hq.le (by positivity) hratio (card_parabolicDistSet_ge hchar hE)

/-- Uniform-constant asymptotic form of the `2 / (2 - α)` corollary: for `0 ≤ α < 1` and
`C₁, C₂ > 0`, there exists `c > 0` such that `K_E ≤ C₁ * |E| ^ α` and
`|E| ≥ C₂ * |F| ^ (2 / (2 - α))` imply `|Δ_P(E)| ≥ c * |F|` over every finite field `F` of
characteristic `≠ 2`. -/
theorem exists_const_card_parabolicDistSet_ge_of_alpha.{u}
    {α C₁ C₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ c > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {E : Finset (F × F)},
        (maxVerticalSlice E : ℝ) ≤ C₁ * (E.card : ℝ) ^ α →
        C₂ * (Fintype.card F : ℝ) ^ (2 / (2 - α)) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((parabolicDistSet E).card : ℝ) :=
  ⟨(1 + C₁ / C₂ ^ (2 - α))⁻¹, by positivity, fun _ _ _ _ hchar _ hK hE_ge ↦
    card_parabolicDistSet_ge_of_maxVerticalSlice_le_rpow hα₀ hα₁ hC₁ hC₂ hchar hK hE_ge⟩

end MainVerticalSlice

/-! ### 5. Bipartite vertical-slice extension -/

section BipartiteExtension

/-- Bipartite vertical-slice second-moment bound: over any finite field `F` with
`ringChar F ≠ 2`, for all planar subsets `E, B ⊆ F × F`,
`∑_{t ∈ F} ν_{E, B}(t) ^ 2 ≤ |E| ^ 2 |B| ^ 2 / |F| + |F| * |E| * |B| * √(K_E * K_B)`. -/
theorem sum_bipartiteParabolicDistCount_sq_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E B : Finset (F × F)) :
    ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) * (E.card : ℝ) * (B.card : ℝ) *
          Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) := by
  have hfibE : (fiberAlignmentEnergy E : ℝ) ≤ (maxVerticalSlice E : ℝ) * (E.card : ℝ) ^ 2 := by
    exact_mod_cast fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq E
  have hfibB : (fiberAlignmentEnergy B : ℝ) ≤ (maxVerticalSlice B : ℝ) * (B.card : ℝ) ^ 2 := by
    exact_mod_cast fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq B
  have hsqrt :
      Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) ≤
        (E.card : ℝ) * (B.card : ℝ) *
          Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) := by
    calc Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ))
        ≤ Real.sqrt (((maxVerticalSlice E : ℝ) * (E.card : ℝ) ^ 2) *
            ((maxVerticalSlice B : ℝ) * (B.card : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul hfibE hfibB (Nat.cast_nonneg _) (by positivity))
      _ = Real.sqrt (((E.card : ℝ) * (B.card : ℝ)) ^ 2 *
            ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ))) := by ring_nf
      _ = (E.card : ℝ) * (B.card : ℝ) *
            Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  calc ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2
      ≤ (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) *
            Real.sqrt ((fiberAlignmentEnergy E : ℝ) * (fiberAlignmentEnergy B : ℝ)) :=
        sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy hchar E B
    _ ≤ (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * ((E.card : ℝ) * (B.card : ℝ) *
            Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)) _
    _ = (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * (E.card : ℝ) * (B.card : ℝ) *
            Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) := by ring

/-- Unreduced fractional lower bound
`(|E| ^ 2 * |B| ^ 2) / (|E| ^ 2 * |B| ^ 2 / |F| + |F| * |E| * |B| * √(K_E * K_B)) ≤ |Δ_P(E, B)|`
for nonempty planar subsets `E, B ⊆ F × F` over a finite field `F` with `ringChar F ≠ 2`. -/
theorem card_bipartiteParabolicDistSet_ge_raw
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E B : Finset (F × F)} (hE : E.Nonempty) (hB : B.Nonempty) :
    ((E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) /
        ((E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
          (Fintype.card F : ℝ) * (E.card : ℝ) * (B.card : ℝ) *
            Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ))) ≤
      ((bipartiteParabolicDistSet E B).card : ℝ) :=
  div_le_of_second_moment
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (pow_nonneg (Nat.cast_nonneg _) 2))
    (by exact_mod_cast sum_bipartiteParabolicDistCount_sq_pos hE hB)
    (div_le_card_bipartiteParabolicDistSet hE hB)
    (sum_bipartiteParabolicDistCount_sq_le hchar E B)

/-- Simplified fractional lower bound
`|F| / (1 + |F| ^ 2 * √(K_E * K_B) / (|E| * |B|)) ≤ |Δ_P(E, B)|` for nonempty planar subsets
`E, B ⊆ F × F` over a finite field `F` with `ringChar F ≠ 2`. -/
theorem card_bipartiteParabolicDistSet_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E B : Finset (F × F)} (hE : E.Nonempty) (hB : B.Nonempty) :
    (Fintype.card F : ℝ) /
        (1 + (Fintype.card F : ℝ) ^ 2 *
          Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) /
            ((E.card : ℝ) * (B.card : ℝ))) ≤
      ((bipartiteParabolicDistSet E B).card : ℝ) := by
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hcancel :
      (Fintype.card F : ℝ) ^ 2 *
          Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) /
            ((E.card : ℝ) * (B.card : ℝ)) =
        (Fintype.card F : ℝ) ^ 2 *
          ((E.card : ℝ) * (B.card : ℝ) *
            Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ))) /
              ((E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) := by
    have hE_ne : (E.card : ℝ) ≠ 0 := hE_pos.ne'
    have hB_ne : (B.card : ℝ) ≠ 0 := hB_pos.ne'
    field_simp
  rw [hcancel, simplified_div_eq_raw_div (by positivity) hq (by positivity)]
  convert card_bipartiteParabolicDistSet_ge_raw hchar hE hB using 2
  ring

/-- Positive-proportion bipartite parabolic distance bound: for `C > 0` and nonempty subsets
`E, B ⊆ F × F` over a finite field `F` with `ringChar F ≠ 2`, if
`|E| * |B| ≥ C * |F| ^ 2 * √(K_E * K_B)`, then `C / (C + 1) * |F| ≤ |Δ_P(E, B)|`. -/
theorem card_bipartiteParabolicDistSet_ge_of_ge_const
    {C : ℝ} (hC : 0 < C) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E B : Finset (F × F)} (hE : E.Nonempty) (hB : B.Nonempty)
    (hcard :
      C * (Fintype.card F : ℝ) ^ 2 *
          Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) ≤
        (E.card : ℝ) * (B.card : ℝ)) :
    C / (C + 1) * (Fintype.card F : ℝ) ≤ ((bipartiteParabolicDistSet E B).card : ℝ) := by
  have hEB : (0 : ℝ) < (E.card : ℝ) * (B.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hE.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  have hratio :
      (Fintype.card F : ℝ) ^ 2 *
          Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) /
            ((E.card : ℝ) * (B.card : ℝ)) ≤
        1 / C := by
    rw [div_le_div_iff₀ hEB hC, one_mul]
    linarith
  have heq :
      C / (C + 1) * (Fintype.card F : ℝ) = (Fintype.card F : ℝ) / (1 + 1 / C) := by
    have hC0 : C ≠ 0 := hC.ne'
    have hC1 : C + 1 ≠ 0 := by positivity
    field_simp
  rw [heq]
  exact div_one_add_le_of_le (Nat.cast_nonneg _) (by positivity) hratio
    (card_bipartiteParabolicDistSet_ge hchar hE hB)

/-- Uniform-constant asymptotic form of the bipartite threshold: for every `C > 0`, there exists
`c > 0` such that over every finite field `F` of characteristic `≠ 2`, all nonempty subsets
`E, B ⊆ F × F` with `|E| * |B| ≥ C * |F| ^ 2 * √(K_E * K_B)` satisfy
`|Δ_P(E, B)| ≥ c * |F|`. -/
theorem exists_const_card_bipartiteParabolicDistSet_ge.{u}
    {C : ℝ} (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {E B : Finset (F × F)}, E.Nonempty → B.Nonempty →
        C * (Fintype.card F : ℝ) ^ 2 *
            Real.sqrt ((maxVerticalSlice E : ℝ) * (maxVerticalSlice B : ℝ)) ≤
          (E.card : ℝ) * (B.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((bipartiteParabolicDistSet E B).card : ℝ) :=
  ⟨C / (C + 1), by positivity, fun _ _ _ _ hchar _ _ hE hB hcard ↦
    card_bipartiteParabolicDistSet_ge_of_ge_const hC hchar hE hB hcard⟩

end BipartiteExtension

/-! ### 6. Prime-field non-vacuity and non-emptiness sharpness witnesses -/

section Witnesses

/-- Explicit horizontal slice `E = ZMod 5 × {0} ⊆ ZMod 5 × ZMod 5` (`|E| = 5`, `K_E = 1`,
`Δ_P(E) = {0, 1, 4}` of size `3`) jointly inhabiting the hypotheses of `card_parabolicDistSet_ge`,
`card_parabolicDistSet_ge_of_ge_const_mul_sqrt` (`C = 1`), and
`card_parabolicDistSet_ge_of_maxVerticalSlice_le_rpow` (`α = 1 / 2`, `C₁ = 1`, `C₂ = 1 / 2`) in
the genuinely sub-`3 / 2` regime where `Δ_P(E) ≠ ZMod 5`. -/
theorem witness_zmod5_main_and_alpha :
    let E : Finset (ZMod 5 × ZMod 5) := Finset.univ ×ˢ ({0} : Finset (ZMod 5))
    ringChar (ZMod 5) ≠ 2 ∧
      E.Nonempty ∧
      E.card = 5 ∧
      maxVerticalSlice E = 1 ∧
      parabolicDistSet E = ({0, 1, 4} : Finset (ZMod 5)) ∧
      (parabolicDistSet E).card = 3 ∧
      1 * (Fintype.card (ZMod 5) : ℝ) * Real.sqrt (maxVerticalSlice E : ℝ) ≤ (E.card : ℝ) ∧
      (maxVerticalSlice E : ℝ) ≤ 1 * (E.card : ℝ) ^ ((1 : ℝ) / 2) ∧
      (1 / 2 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ (2 / (2 - (1 / 2 : ℝ))) ≤ (E.card : ℝ) ∧
      (5 : ℝ) / 2 ≤ ((parabolicDistSet E).card : ℝ) := by
  intro E
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hne : E.Nonempty := ⟨(0, 0), by simp [E]⟩
  have hcard : E.card = 5 := by decide
  have hK : maxVerticalSlice E = 1 := by
    rw [maxVerticalSlice_product Finset.univ ({0} : Finset (ZMod 5)) Finset.univ_nonempty]
    decide
  have hdist : parabolicDistSet E = ({0, 1, 4} : Finset (ZMod 5)) := by
    ext t
    change t ∈ parabolicDistSet (Finset.univ ×ˢ ({0} : Finset (ZMod 5))) ↔
      t ∈ ({0, 1, 4} : Finset (ZMod 5))
    rw [mem_parabolicDistSet_product_iff]
    revert t
    decide
  have hdist_card : (parabolicDistSet E).card = 3 := by rw [hdist]; decide
  have hsqrt :
      1 * (Fintype.card (ZMod 5) : ℝ) * Real.sqrt (maxVerticalSlice E : ℝ) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hK, hcard]
    simp
  have hK_rpow : (maxVerticalSlice E : ℝ) ≤ 1 * (E.card : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hK, hcard, one_mul, Nat.cast_one, Nat.cast_ofNat]
    have hsq : ((1 : ℝ) ^ 2 : ℝ) ≤ (((5 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 : ℝ) := by
      rw [← Real.rpow_natCast ((5 : ℝ) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hE_rpow :
      (1 / 2 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ (2 / (2 - (1 / 2 : ℝ))) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hcard, Nat.cast_ofNat]
    have hexp : (2 : ℝ) / (2 - (1 / 2 : ℝ)) = 4 / 3 := by norm_num
    rw [hexp]
    have hpow3 :
        (((1 / 2 : ℝ) * (5 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 : ℝ) ≤ ((5 : ℝ) ^ 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ ((4 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow3
  have hbound : (5 : ℝ) / 2 ≤ ((parabolicDistSet E).card : ℝ) := by
    have hmain := card_parabolicDistSet_ge_of_ge_const_mul_sqrt (by norm_num : (0 : ℝ) < 1)
      hchar hne hsqrt
    rw [ZMod.card, Nat.cast_ofNat] at hmain
    linarith
  exact ⟨hchar, hne, hcard, hK, hdist, hdist_card, hsqrt, hK_rpow, hE_rpow, hbound⟩

/-- Sharpness check on `ZMod 3` confirming that the `E.Nonempty` guard is indispensable in both
`card_parabolicDistSet_ge` and `card_parabolicDistSet_ge_of_ge_const_mul_sqrt`. -/
theorem not_card_parabolicDistSet_ge_empty_zmod3 :
    let E : Finset (ZMod 3 × ZMod 3) := ∅
    ringChar (ZMod 3) ≠ 2 ∧
      1 * (Fintype.card (ZMod 3) : ℝ) * Real.sqrt (maxVerticalSlice E : ℝ) ≤ (E.card : ℝ) ∧
      ¬ ((Fintype.card (ZMod 3) : ℝ) /
          (1 + (Fintype.card (ZMod 3) : ℝ) ^ 2 * (maxVerticalSlice E : ℝ) / (E.card : ℝ) ^ 2) ≤
        ((parabolicDistSet E).card : ℝ)) ∧
      ¬ ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1) * (Fintype.card (ZMod 3) : ℝ) ≤
        ((parabolicDistSet E).card : ℝ)) := by
  intro E
  refine ⟨by rw [ZMod.ringChar_zmod_n]; decide, ?_, ?_, ?_⟩
  · simp [E]
  · simp [E, ZMod.card]
  · norm_num [E, ZMod.card]

end Witnesses

end Papers.arxiv_2603_21292
