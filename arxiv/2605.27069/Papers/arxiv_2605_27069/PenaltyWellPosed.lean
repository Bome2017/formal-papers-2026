module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27069.Defs

/-!
# Well-Posedness, Stability Estimates, and Decoupled Solvability of the Penalty Method

This module establishes the Hilbert-space well-posedness, a priori stability estimates, canonical
solution extractors, and decoupled primal operator invertibility for the penalty method applied to
generalized linear saddle-point problems. Every theorem holds on possibly infinite-dimensional real
Hilbert spaces `V` and `Q` without any finite-dimensionality assumption, covering both the general
inf–sup setting (`0 ≤ ε < eps0Gen M_a α β`) and the structural regimes `(A1)`, `(A2)`, and `(A3)`
(`0 ≤ ε`).

## Main declarations

- **Operator-norm, decomposition, and unpenalized saddle-point helpers**:
  `norm_apply_le_of_opNorm_le`, `abs_apply_le_of_opNorm_le`,
  `norm_multiplier_le_of_F_zero`, `decomp_leftAOrth_eq`,
  `existsUnique_saddleSolution`.
- **Well-posedness and stability estimates across all four stability regimes**:
  `penalizedSolution_bounds_gen`,
  `existsUnique_penalizedSolution_gen`,
  `penalizedSolution_bounds_A1`,
  `existsUnique_penalizedSolution_A1`,
  `penalizedSolution_bounds_A2`,
  `existsUnique_penalizedSolution_A2`,
  `penalizedSolution_bounds_A3`,
  `existsUnique_penalizedSolution_A3`.
- **Canonical penalized solution extractors**:
  `penalizedPrimal`, `penalizedMultiplier`,
  `isPenalizedSolution_penalizedPrimal_multiplier`,
  `eq_penalizedPrimal_multiplier`.
- **Invertibility of `augmentedForm` and canonical decoupled primal solver**:
  `isInvertible_augmentedForm_of_existsUnique`,
  `isInvertible_augmentedForm_gen`, `isInvertible_augmentedForm_A1`,
  `isInvertible_augmentedForm_A2`, `isInvertible_augmentedForm_A3`,
  `isInvertible_augmentedForm_of_leftAOrth_apply_zero`,
  `decoupledPenalizedPrimal`,
  `augmentedForm_decoupledPenalizedPrimal`,
  `isPenalizedSolution_decoupledPenalizedPrimal`,
  `eq_decoupledPenalizedPrimal_of_isPenalizedSolution`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - `\label{eqn:a-d-bounded}`,
    `\label{lem:v-z-tildez-decomp}`:
    `norm_apply_le_of_opNorm_le`, `abs_apply_le_of_opNorm_le`, `norm_multiplier_le_of_F_zero`,
    `decomp_leftAOrth_eq`, `existsUnique_saddleSolution`.
  - `\label{thm:saddle-discrete-continuity}`,
    `\label{sec:saddle-discrete-continuity-proof-a-sym-coercive-all}`:
    `penalizedSolution_bounds_{gen,A1,A2,A3}`, `existsUnique_penalizedSolution_{gen,A1,A2,A3}`,
    `penalizedPrimal`, `penalizedMultiplier`, `isPenalizedSolution_penalizedPrimal_multiplier`,
    `eq_penalizedPrimal_multiplier`.
  - `\label{eqn:saddle-discrete-penalty-decoupled}`,
    `\label{eqn:saddle-discrete-penalty-decoupled-2}`:
    `isInvertible_augmentedForm_of_existsUnique`, `isInvertible_augmentedForm_{gen,A1,A2,A3}`,
    `isInvertible_augmentedForm_of_leftAOrth_apply_zero`, `decoupledPenalizedPrimal`,
    `augmentedForm_decoupledPenalizedPrimal`, `isPenalizedSolution_decoupledPenalizedPrimal`,
    `eq_decoupledPenalizedPrimal_of_isPenalizedSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2605_27069

/-! ### 1. Operator-Norm, Decomposition, and Multiplier Helpers -/

private lemma le_div_of_mul_sq_le_mul {c b x : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : c * x ^ 2 ≤ b * x) : x ≤ b / c := by
  rw [le_div_iff₀ hc]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simpa using hb
  · nlinarith

private lemma le_of_sq_le_sq_of_nonneg {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ^ 2 ≤ b ^ 2) :
    x ≤ b := by rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt h

private lemma mul_div_sqrt_sq_mul_sq {Υ β M_D : ℝ} (hβ : 0 < β) (hMD : 0 < M_D) :
    Υ * M_D / Real.sqrt (β ^ 2 * M_D ^ 2) = Υ / β := by
  rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le, Real.sqrt_sq hMD.le]
  field_simp [hβ.ne', hMD.ne']

private lemma le_mul_of_coercive_D_sq {x αt M_D ε nF C2 C3 : ℝ}
    (hMD : 0 < M_D) (hαt : 0 < αt) (hε : 0 < ε) (hx : 0 ≤ x) (hnF : 0 ≤ nF) (hC3 : 0 ≤ C3)
    (h1 : (αt / M_D ^ 2 + 1 / ε) * x ^ 2 ≤ nF * (ε * C2 * nF))
    (hc : (M_D ^ 2 / (ε * αt + M_D ^ 2)) * C2 = C3 ^ 2) : x ≤ ε * (C3 * nF) := by
  have hden : 0 < ε * αt + M_D ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε * M_D ^ 2 / (ε * αt + M_D ^ 2))
  have hL : (ε * M_D ^ 2 / (ε * αt + M_D ^ 2)) * ((αt / M_D ^ 2 + 1 / ε) * x ^ 2) = x ^ 2 := by
    field_simp [hε.ne', hMD.ne', hden.ne']
  have hR : (ε * M_D ^ 2 / (ε * αt + M_D ^ 2)) * (nF * (ε * C2 * nF)) = (ε * (C3 * nF)) ^ 2 := by
    calc _ = ((M_D ^ 2 / (ε * αt + M_D ^ 2)) * C2) * (ε * nF) ^ 2 := by ring
      _ = (ε * (C3 * nF)) ^ 2 := by rw [hc]; ring
  exact le_of_sq_le_sq_of_nonneg hx (mul_nonneg hε.le (mul_nonneg hC3 hnF)) (by linarith)

section NormHelpers

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pointwise dual-norm bound `‖a u‖ ≤ M_a * ‖u‖` for a continuous bilinear form `a` satisfying
`‖a‖ ≤ M_a`. -/
theorem norm_apply_le_of_opNorm_le {a : V →L[ℝ] V →L[ℝ] ℝ} {M_a : ℝ} (hMa : ‖a‖ ≤ M_a) (u : V) :
    ‖a u‖ ≤ M_a * ‖u‖ :=
  (a u).opNorm_le_bound (mul_nonneg ((norm_nonneg a).trans hMa) (norm_nonneg u)) fun v ↦
    (a.le_opNorm₂ u v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMa (norm_nonneg u)) (norm_nonneg v)

/-- Bilinear continuity bound `|a u v| ≤ M_a * ‖u‖ * ‖v‖` from `‖a‖ ≤ M_a`. -/
theorem abs_apply_le_of_opNorm_le {a : V →L[ℝ] V →L[ℝ] ℝ} {M_a : ℝ} (hMa : ‖a‖ ≤ M_a)
    (u v : V) : |a u v| ≤ M_a * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (a.le_opNorm₂ u v).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hMa (norm_nonneg u)) (norm_nonneg v)

end NormHelpers

section BasicSolutionHelpers

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

private lemma D_eq_of_mem_kerD {D : V →L[ℝ] Q} {u z w : V} (hz : z ∈ kerD D) (hu : u = z + w) :
    D u = D w := by rw [hu, map_add, mem_kerD_iff.mp hz, zero_add]
private lemma penalized_z_eq_aOnKer {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {ε : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F G u p) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ∀ w ∈ kerD D, a z w = F w := by
  intro w hw; have h1 := (isPenalizedSolution_def a D ε F G u p ▸ hsol).1 w
  rw [mem_kerD_iff.mp hw, inner_zero_left, add_zero, hu, map_add, add_apply,
    (mem_leftAOrth_iff.mp hzt) w hw, add_zero] at h1; exact h1
private lemma penalized_F_zero_add_identity {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {ε : ℝ} {G : StrongDual ℝ Q} {u : V} {p : Q} (hsol : IsPenalizedSolution a D ε 0 G u p) :
    a u u + ε * ‖p‖ ^ 2 = -G p := by
  rw [isPenalizedSolution_def] at hsol
  have h1 := hsol.1 u; simp only [zero_apply] at h1
  have h2 := hsol.2 p; rw [real_inner_self_eq_norm_sq] at h2; linarith

private lemma coercive_F_zero_zt_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {αt M_D ε C3 C4 : ℝ} (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt)
    (hε_nn : 0 ≤ ε) (hC3_nn : 0 ≤ C3) (hc : (M_D ^ 2 / (αt * (ε * αt + M_D ^ 2))) * C4 = C3 ^ 2)
    {G : StrongDual ℝ Q} {u zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε 0 G u p) (hu_eq : u = zt) (hp_bound : ‖p‖ ≤ C4 * ‖G‖) :
    ‖zt‖ ≤ C3 * ‖G‖ := by
  obtain ⟨hαt, hcoer⟩ := satisfiesA2_def a αt ▸ hA2
  have hsum : a zt zt + ε * ‖p‖ ^ 2 = -G p := by
    simpa [hu_eq] using penalized_F_zero_add_identity hsol
  have hnegG : -G p ≤ ‖G‖ * ‖p‖ := (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ G.le_opNorm p)
  have hazt_le : a zt zt ≤ (M_D ^ 2 / αt) * ‖p‖ ^ 2 := by
    have h2 := (isPenalizedSolution_def a D ε 0 G u p ▸ hsol).1 zt
    simp only [zero_apply, hu_eq] at h2
    have h3 : a zt zt ≤ (M_D * ‖p‖) * ‖zt‖ := by
      have h4 : a zt zt = -⟪D zt, p⟫_ℝ := by linarith
      rw [h4]
      calc -⟪D zt, p⟫_ℝ ≤ ‖D zt‖ * ‖p‖ := (neg_le_abs _).trans (abs_real_inner_le_norm (D zt) p)
        _ ≤ (M_D * ‖zt‖) * ‖p‖ := mul_le_mul_of_nonneg_right ((D.le_opNorm zt).trans
              (mul_le_mul_of_nonneg_right hMD (norm_nonneg zt))) (norm_nonneg p)
        _ = (M_D * ‖p‖) * ‖zt‖ := by ring
    have hzt_p := le_div_of_mul_sq_le_mul hαt (mul_nonneg hMD_pos.le (norm_nonneg p))
      (norm_nonneg zt) ((hcoer zt).trans h3)
    calc a zt zt ≤ (M_D * ‖p‖) * ((M_D * ‖p‖) / αt) :=
          h3.trans (mul_le_mul_of_nonneg_left hzt_p (mul_nonneg hMD_pos.le (norm_nonneg p)))
      _ = (M_D ^ 2 / αt) * ‖p‖ ^ 2 := by ring
  have hcoeff_a : (1 + ε * αt / M_D ^ 2) * a zt zt ≤ ‖G‖ * ‖p‖ := by
    have hmul := mul_le_mul_of_nonneg_left hazt_le (by positivity : 0 ≤ ε * αt / M_D ^ 2)
    have hR : (ε * αt / M_D ^ 2) * ((M_D ^ 2 / αt) * ‖p‖ ^ 2) = ε * ‖p‖ ^ 2 := by
      field_simp [hMD_pos.ne', hαt.ne']
    rw [add_mul, one_mul]; linarith
  have hlow : αt * (1 + ε * αt / M_D ^ 2) * ‖zt‖ ^ 2 ≤ ‖G‖ * (C4 * ‖G‖) := by
    calc αt * (1 + ε * αt / M_D ^ 2) * ‖zt‖ ^ 2
        = (1 + ε * αt / M_D ^ 2) * (αt * ‖zt‖ ^ 2) := by ring
      _ ≤ (1 + ε * αt / M_D ^ 2) * a zt zt := mul_le_mul_of_nonneg_left (hcoer zt) (by positivity)
      _ ≤ ‖G‖ * (C4 * ‖G‖) := hcoeff_a.trans (mul_le_mul_of_nonneg_left hp_bound (norm_nonneg G))
  have hden_D : 0 < ε * αt + M_D ^ 2 := by positivity
  have hfac : 0 ≤ M_D ^ 2 / (αt * (ε * αt + M_D ^ 2)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlow hfac
  have hL : (M_D ^ 2 / (αt * (ε * αt + M_D ^ 2))) *
      (αt * (1 + ε * αt / M_D ^ 2) * ‖zt‖ ^ 2) = ‖zt‖ ^ 2 := by
    field_simp [hMD_pos.ne', hαt.ne', hden_D.ne']; ring
  have hR : (M_D ^ 2 / (αt * (ε * αt + M_D ^ 2))) * (‖G‖ * (C4 * ‖G‖)) = (C3 * ‖G‖) ^ 2 := by
    calc _ = ((M_D ^ 2 / (αt * (ε * αt + M_D ^ 2))) * C4) * ‖G‖ ^ 2 := by ring
      _ = (C3 * ‖G‖) ^ 2 := by rw [hc]; ring
  exact le_of_sq_le_sq_of_nonneg (norm_nonneg zt) (mul_nonneg hC3_nn (norm_nonneg G)) (by linarith)

end BasicSolutionHelpers

section PreHilbertHelpers

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private lemma DStar_eq_neg_of_F_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {ε : ℝ}
    {G : StrongDual ℝ Q} {u : V} {p : Q} (hsol : IsPenalizedSolution a D ε 0 G u p) :
    DStar D p = -a u := by
  ext v; simp only [DStar_apply, neg_apply]
  have hv := (isPenalizedSolution_def a D ε 0 G u p ▸ hsol).1 v
  simp only [zero_apply] at hv; linarith

/-- Multiplier stability bound `‖p‖ ≤ (M_a / β) * ‖u‖` for any solution `(u, p)` of the
homogeneous-primal (`F = 0`) penalized saddle-point problem under `‖a‖ ≤ M_a` and
`(DStar D).SatisfiesInfSupWith β`. -/
theorem norm_multiplier_le_of_F_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a β ε : ℝ} (hMa : ‖a‖ ≤ M_a) (hβ : (DStar D).SatisfiesInfSupWith β)
    {G : StrongDual ℝ Q} {u : V} {p : Q} (hsol : IsPenalizedSolution a D ε 0 G u p) :
    ‖p‖ ≤ (M_a / β) * ‖u‖ := by
  have h1 : β * ‖p‖ ≤ M_a * ‖u‖ :=
    (beta_mul_norm_le_norm_DStar hβ p).trans <|
      (by rw [DStar_eq_neg_of_F_zero hsol, norm_neg] : ‖DStar D p‖ = ‖a u‖) ▸
        norm_apply_le_of_opNorm_le hMa u
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ.pos]; linarith

/-- Uniqueness of components in the direct-sum decomposition `V = kerD D ⊕ leftAOrth a D` under
`IsSaddleWellPosed a D α β`. -/
theorem decomp_leftAOrth_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) {u z₁ z₂ zt₁ zt₂ : V}
    (hz₁ : z₁ ∈ kerD D) (hzt₁ : zt₁ ∈ leftAOrth a D) (hu₁ : u = z₁ + zt₁)
    (hz₂ : z₂ ∈ kerD D) (hzt₂ : zt₂ ∈ leftAOrth a D) (hu₂ : u = z₂ + zt₂) :
    z₁ = z₂ ∧ zt₁ = zt₂ := by
  have hsub : z₁ - z₂ = zt₂ - zt₁ := by
    calc z₁ - z₂ = (z₁ + zt₁) - (z₂ + zt₂) + (zt₂ - zt₁) := by abel
      _ = zt₂ - zt₁ := by rw [← hu₁, ← hu₂, sub_self, zero_add]
  have hz_zero : z₁ - z₂ = 0 :=
    (Submodule.eq_bot_iff _).mp (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) _
      ⟨Submodule.sub_mem _ hz₁ hz₂, hsub ▸ Submodule.sub_mem _ hzt₂ hzt₁⟩
  exact ⟨sub_eq_zero.mp hz_zero, (sub_eq_zero.mp (hsub.symm.trans hz_zero)).symm⟩

private lemma penalized_z_bound_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β ε : ℝ}
    (hwp : IsSaddleWellPosed a D α β) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D ε F G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1Gen α * dualNormOn (kerD D) F := by
  have heq : aOnKer a D ⟨z, hz⟩ = F.comp (kerD D).subtypeL := by
    ext w; rw [aOnKer_apply]; exact penalized_z_eq_aOnKer hsol hzt hu w.1 w.2
  have h1 : α * ‖z‖ ≤ dualNormOn (kerD D) F := by
    simpa [dualNormOn_def, heq] using hwp.aOnKer_infSup.mul_norm_le ⟨z, hz⟩
  rw [c1Gen_def, one_div_mul_eq_div, le_div_iff₀ hwp.alpha_pos]; linarith

private lemma penalized_z_zero_of_F_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β ε : ℝ}
    (hwp : IsSaddleWellPosed a D α β) {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε 0 G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) : z = 0 := by
  have hle := penalized_z_bound_gen hwp hsol hz hzt hu
  rw [dualNormOn_zero, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg z))

private lemma penalized_F_zero_p_bound_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε) {G : StrongDual ℝ Q}
    {u : V} {p : Q} (hsol : IsPenalizedSolution a D ε 0 G u p) :
    ‖p‖ ≤ c4A1 M_a β ε * ‖G‖ := by
  rw [satisfiesA1_def] at hA1
  have hβ_pos := hβ.pos
  have h1 : β ^ 2 * ‖p‖ ^ 2 ≤ M_a * a u u := by
    have hβ_le : β * ‖p‖ ≤ ‖a u‖ := by
      simpa [DStar_eq_neg_of_F_zero hsol, norm_neg] using beta_mul_norm_le_norm_DStar hβ p
    calc β ^ 2 * ‖p‖ ^ 2 = (β * ‖p‖) ^ 2 := by ring
      _ ≤ ‖a u‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hβ_pos.le (norm_nonneg _)) hβ_le 2
      _ ≤ M_a * a u u := norm_apply_sq_le_mul_self_of_symm_nonneg hA1.1 hA1.2.2.1 hMa u
  have hsum := penalized_F_zero_add_identity hsol
  have hsq : (β ^ 2 / M_a + ε) * ‖p‖ ^ 2 ≤ ‖G‖ * ‖p‖ := by
    have hdiv : (β ^ 2 / M_a) * ‖p‖ ^ 2 ≤ a u u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hMa_pos]; linarith
    have hneg : -G p ≤ ‖G‖ * ‖p‖ :=
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ G.le_opNorm p)
    rw [add_mul]; linarith
  refine (le_div_of_mul_sq_le_mul (add_pos_of_pos_of_nonneg (by positivity) hε_nn)
    (norm_nonneg G) (norm_nonneg p) hsq).trans_eq ?_
  rw [c4A1_def]; field_simp [hMa_pos.ne']; ring

private lemma penalized_F_zero_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hε_nn : 0 ≤ ε) {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε 0 G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ c3A2 M_a αt β M_D ε * ‖G‖ ∧ ‖p‖ ≤ c4A2 M_a αt β ε * ‖G‖ := by
  obtain ⟨hαt, hcoer⟩ := satisfiesA2_def a αt ▸ hA2; have hβ_pos := hβ.pos
  have hu_eq : u = zt := by
    rw [hu, penalized_z_zero_of_F_zero (hA2.isSaddleWellPosed hβ) hsol hz hzt hu, zero_add]
  have hsum : a zt zt + ε * ‖p‖ ^ 2 = -G p := by
    simpa [hu_eq] using penalized_F_zero_add_identity hsol
  have hnegG : -G p ≤ ‖G‖ * ‖p‖ := (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ G.le_opNorm p)
  have hp_le_zt : ‖p‖ ≤ (M_a / β) * ‖zt‖ := by
    simpa [hu_eq] using norm_multiplier_le_of_F_zero hMa hβ hsol
  have h1 : (αt * β ^ 2 / M_a ^ 2) * ‖p‖ ^ 2 ≤ a zt zt := by
    have hsq : ‖p‖ ^ 2 ≤ (M_a / β) ^ 2 * ‖zt‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg p) hp_le_zt 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ αt * β ^ 2 / M_a ^ 2)
    have hsimp : (αt * β ^ 2 / M_a ^ 2) * ((M_a / β) ^ 2 * ‖zt‖ ^ 2) = αt * ‖zt‖ ^ 2 := by
      field_simp [hMa_pos.ne', hβ_pos.ne']
    linarith [hcoer zt]
  have hp_bound : ‖p‖ ≤ c4A2 M_a αt β ε * ‖G‖ := by
    have hsq : (αt * β ^ 2 / M_a ^ 2 + ε) * ‖p‖ ^ 2 ≤ ‖G‖ * ‖p‖ := by rw [add_mul]; linarith
    refine (le_div_of_mul_sq_le_mul (add_pos_of_pos_of_nonneg (by positivity) hε_nn)
      (norm_nonneg G) (norm_nonneg p) hsq).trans_eq ?_
    rw [c4A2_def, upsilonA2_def]; field_simp [hMa_pos.ne', hαt.ne']; ring
  have hzt_bound : ‖zt‖ ≤ c3A2 M_a αt β M_D ε * ‖G‖ := by
    have hden_D : 0 < ε * αt + M_D ^ 2 := by positivity
    refine coercive_F_zero_zt_le hMD_pos hMD hA2 hε_nn
      (c3A2_pos hMa_pos hαt hβ_pos hMD_pos hε_nn).le ?_ hsol hu_eq hp_bound
    rw [c3A2_def, c4A2_def, div_pow, mul_pow, Real.sq_sqrt (by positivity), upsilonA2_def]
    have hden_eq : ε * M_a * (M_a / αt) + β ^ 2 = ε * αt * (M_a / αt) ^ 2 + β ^ 2 := by
      field_simp [hαt.ne']
    have hden_ne : ε * M_a * (M_a / αt) + β ^ 2 ≠ 0 := by
      rw [hden_eq]; exact (by positivity : 0 < ε * αt * (M_a / αt) ^ 2 + β ^ 2).ne'
    rw [← hden_eq]; field_simp [hαt.ne', hden_D.ne', hden_ne]
  exact ⟨hzt_bound, hp_bound⟩

private lemma penalized_F_zero_zt_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hε_nn : 0 ≤ ε) {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε 0 G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ c3A3 M_a αt β M_D ε * ‖G‖ := by
  have hαt : 0 < αt := (satisfiesA2_def a αt ▸ hA3.satisfiesA2).1; have hβ_pos := hβ.pos
  have hA1 := hA3.satisfiesA1 (D := D)
  have hu_eq : u = zt := by
    rw [hu, penalized_z_zero_of_F_zero (hA1.isSaddleWellPosed hβ) hsol hz hzt hu, zero_add]
  have hp_bound := penalized_F_zero_p_bound_A1 hMa_pos hMa hA1 hβ hε_nn hsol
  have hden_V : 0 < ε * M_a + β ^ 2 := by positivity
  have hden_D : 0 < ε * αt + M_D ^ 2 := by positivity
  have hυ_sq : upsilonA3 M_a αt ^ 2 = M_a / αt := by
    rw [upsilonA3_def, Real.sq_sqrt (div_nonneg hMa_pos.le hαt.le)]
  have hden_V' : ε * αt * upsilonA3 M_a αt ^ 2 + β ^ 2 = ε * M_a + β ^ 2 := by
    rw [hυ_sq]; field_simp [hαt.ne']
  refine coercive_F_zero_zt_le hMD_pos hMD hA3.satisfiesA2 hε_nn
    (c3A3_pos hMa_pos hαt hβ_pos hMD_pos hε_nn).le ?_ hsol hu_eq hp_bound
  rw [c3A3_def, c4A1_def, hden_V', div_pow, mul_pow, Real.sq_sqrt (by positivity), hυ_sq]
  field_simp [hαt.ne', hden_D.ne', hden_V.ne']

private lemma norm_D_eq_norm_G_of_saddle {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u : V} {p : Q}
    (hsol : IsPenalizedSolution a D 0 F G u p) : ‖D u‖ = ‖G‖ := by
  rw [isPenalizedSolution_zero_iff, isSaddleSolution_def] at hsol
  have hG : (InnerProductSpace.toDual ℝ Q) (D u) = G := by ext q; exact hsol.2 q
  rw [← hG, LinearIsometryEquiv.norm_map]
private lemma penalizedForm_eq_F_of_rightAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {ε : ℝ} {F : StrongDual ℝ V} {u z zt wh : V}
    (hdec : ∀ v : V, penalizedForm a D ε u v = F v + ε⁻¹ * (0 : StrongDual ℝ Q) (D v))
    (hz : z ∈ kerD D) (hu : u = z + zt) (hwh : wh ∈ rightAOrth a D) :
    penalizedForm a D ε zt wh = F wh := by
  have h1 := hdec wh; simp only [zero_apply, mul_zero, add_zero] at h1
  rw [hu, penalizedForm_apply, map_add, add_apply, (mem_rightAOrth_iff.mp hwh) z hz, zero_add,
    map_add, mem_kerD_iff.mp hz, zero_add, ← penalizedForm_apply] at h1; exact h1
private lemma norm_inv_smul_D_le {D : V →L[ℝ] Q} {ε B : ℝ} (hε_pos : 0 < ε) {u w : V} {p : Q}
    (hDu : D u = D w) (hp : p = ε⁻¹ • (D u - (InnerProductSpace.toDual ℝ Q).symm 0))
    (hDw : ‖D w‖ ≤ ε * B) : ‖p‖ ≤ B := by
  have hp' : p = ε⁻¹ • D w := by simpa [hDu] using hp
  rw [hp', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos)]
  calc ε⁻¹ * ‖D w‖ ≤ ε⁻¹ * (ε * B) := mul_le_mul_of_nonneg_left hDw (inv_nonneg.mpr hε_pos.le)
    _ = B := by field_simp [hε_pos.ne']

end PreHilbertHelpers

/-! ### 2. General-Case Well-Posedness and Stability Estimates -/

section WellPosedness

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private def DLeftEquiv {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) : leftAOrth a D ≃L[ℝ] Q :=
  ContinuousLinearEquiv.ofBijective (D.comp (leftAOrth a D).subtypeL)
    (LinearMap.ker_eq_bot.mpr (D_bijective_leftAOrth hwp).1)
    (LinearMap.range_eq_top.mpr (D_bijective_leftAOrth hwp).2)
private def DRightEquiv {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) : rightAOrth a D ≃L[ℝ] Q :=
  ContinuousLinearEquiv.ofBijective (D.comp (rightAOrth a D).subtypeL)
    (LinearMap.ker_eq_bot.mpr (D_bijective_rightAOrth hwp).1)
    (LinearMap.range_eq_top.mpr (D_bijective_rightAOrth hwp).2)

private lemma saddle_zero_G_bounds_aux {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β C : ℝ} (hwp : IsSaddleWellPosed a D α β) (hC : 0 ≤ C)
    (hnorm : ∀ zh ∈ rightAOrth a D, ‖zh‖ ≤ C * ‖D zh‖)
    {F : StrongDual ℝ V} {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D 0 F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    zt = 0 ∧ ‖p‖ ≤ C * dualNormOn (rightAOrth a D) F := by
  rw [isPenalizedSolution_def] at hsol
  have hu_ker : u ∈ kerD D := by rw [mem_kerD_iff_inner]; intro q; simpa using hsol.2 q
  have hzt0 : zt = 0 :=
    (decomp_leftAOrth_eq hwp hz hzt hu hu_ker (Submodule.zero_mem _) (add_zero u).symm).2
  obtain ⟨zh, hDzh⟩ := (D_bijective_rightAOrth hwp).2 p
  have hDzh' : D zh.1 = p := hDzh
  have hzh_norm : ‖zh.1‖ ≤ C * ‖p‖ := by simpa [hDzh'] using hnorm zh.1 zh.2
  have hFzh : F zh.1 = ‖p‖ ^ 2 := by
    have h1 := hsol.1 zh.1
    rw [(mem_rightAOrth_iff.mp zh.2) u hu_ker, zero_add, hDzh', real_inner_self_eq_norm_sq] at h1
    exact h1.symm
  have hsq : 1 * ‖p‖ ^ 2 ≤ (C * dualNormOn (rightAOrth a D) F) * ‖p‖ := by
    calc 1 * ‖p‖ ^ 2 = F zh.1 := by rw [one_mul, hFzh]
      _ ≤ dualNormOn (rightAOrth a D) F * ‖zh.1‖ :=
          (le_abs_self _).trans (abs_apply_le_dualNormOn zh.2)
      _ ≤ dualNormOn (rightAOrth a D) F * (C * ‖p‖) :=
          mul_le_mul_of_nonneg_left hzh_norm (dualNormOn_nonneg _ _)
      _ = (C * dualNormOn (rightAOrth a D) F) * ‖p‖ := by ring
  have hp := le_div_of_mul_sq_le_mul zero_lt_one (mul_nonneg hC (dualNormOn_nonneg _ _))
    (norm_nonneg p) hsq
  exact ⟨hzt0, by simpa using hp⟩

private lemma saddle_zero_G_bounds_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    {F : StrongDual ℝ V} {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D 0 F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    zt = 0 ∧ ‖p‖ ≤ (upsilonGen M_a α / β) * dualNormOn (rightAOrth a D) F :=
  saddle_zero_G_bounds_aux hwp
    (div_nonneg (upsilonGen_pos ((norm_nonneg a).trans hMa) hwp.alpha_pos).le hwp.beta_pos.le)
    (fun _ hzh ↦ norm_rightAOrth_le_norm_D_gen hMa hwp hzh) hsol hz hzt hu

private lemma penalized_exists_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃ up : V × Q, IsPenalizedSolution a D 0 F G up.1 up.2 := by
  obtain ⟨z, hz_eq, -⟩ := (aOnKer a D).existsUnique_of_satisfiesInfSupWith hwp.aOnKer_infSup
    hwp.aOnKer_adjointNondegenerate (F.comp (kerD D).subtypeL)
  let rG : Q := (InnerProductSpace.toDual ℝ Q).symm G
  obtain ⟨zt, hDzt⟩ := (D_bijective_leftAOrth hwp).2 rG
  let u : V := z.1 + zt.1
  let Dright := DRightEquiv hwp
  let ℓ : StrongDual ℝ Q :=
    (F - a u).comp ((rightAOrth a D).subtypeL.comp Dright.symm.toContinuousLinearMap)
  let p : Q := (InnerProductSpace.toDual ℝ Q).symm ℓ
  refine ⟨(u, p), (isPenalizedSolution_def a D 0 F G u p).mpr ⟨fun v ↦ ?_, fun q ↦ ?_⟩⟩
  · obtain ⟨⟨w, wh⟩, hv_eq, -⟩ := existsUnique_decomp_rightAOrth hwp v
    dsimp only at hv_eq
    have hker_eq : a u w.1 = F w.1 := by
      change a (z.1 + zt.1) w.1 = F w.1
      rw [map_add, add_apply, (mem_leftAOrth_iff.mp zt.2) w.1 w.2, add_zero, ← aOnKer_apply]
      exact hz_eq w
    have hDwh : Dright wh = D v := (D_eq_of_mem_kerD w.2 hv_eq).symm
    have hpv : ⟪D v, p⟫_ℝ = F wh.1 - a u wh.1 := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      change (F - a u) (Dright.symm (D v)).1 = F wh.1 - a u wh.1
      rw [← hDwh, ContinuousLinearEquiv.symm_apply_apply]; rfl
    linarith [show a u v = a u w.1 + a u wh.1 by rw [hv_eq, map_add],
      show F v = F w.1 + F wh.1 by rw [hv_eq, map_add]]
  · have hDu : D u = rG := (D_eq_of_mem_kerD z.2 rfl).trans hDzt
    simp only [zero_mul, sub_zero, hDu]; exact InnerProductSpace.toDual_symm_apply

private lemma penalized_exists_pos_of_coercive {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β ε c_left c_right : ℝ} (hwp : IsSaddleWellPosed a D α β) (hε : ε ≠ 0)
    (hcl : 0 < c_left) (hcr : 0 < c_right)
    (hcoer_l : ∀ zt ∈ leftAOrth a D, c_left * ‖zt‖ ^ 2 ≤ penalizedForm a D ε zt zt)
    (hcoer_r : ∀ zh ∈ rightAOrth a D, c_right * ‖zh‖ ^ 2 ≤ penalizedForm a D ε zh zh)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃ up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 := by
  let B : leftAOrth a D →L[ℝ] rightAOrth a D →L[ℝ] ℝ :=
    (penalizedForm a D ε).bilinearComp (leftAOrth a D).subtypeL (rightAOrth a D).subtypeL
  let T : leftAOrth a D ≃L[ℝ] rightAOrth a D := (DLeftEquiv hwp).trans (DRightEquiv hwp).symm
  have hDT (zt : leftAOrth a D) : D (T zt).1 = D zt.1 := by
    change DRightEquiv hwp ((DRightEquiv hwp).symm (DLeftEquiv hwp zt)) = D zt.1
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hT_pos : 0 < ‖T.toContinuousLinearMap‖ + 1 := by positivity
  have hB_infsup : B.SatisfiesInfSupWith (c_left / (‖T.toContinuousLinearMap‖ + 1)) := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨div_pos hcl hT_pos, fun zt ↦ ?_⟩
    have hdiag : B zt (T zt) = penalizedForm a D ε zt.1 zt.1 :=
      ((penalizedForm_apply_eq_of_D_eq ε zt.2 (T zt).2 (hDT zt).symm).1).symm
    have hnormT : ‖T zt‖ ≤ (‖T.toContinuousLinearMap‖ + 1) * ‖zt‖ :=
      (T.toContinuousLinearMap.le_opNorm zt).trans (by nlinarith [norm_nonneg zt])
    have h1 : c_left * ‖zt‖ ^ 2 ≤ (‖B zt‖ * (‖T.toContinuousLinearMap‖ + 1)) * ‖zt‖ := by
      calc c_left * ‖zt‖ ^ 2 ≤ B zt (T zt) := (hcoer_l zt.1 zt.2).trans_eq hdiag.symm
        _ ≤ ‖B zt‖ * ‖T zt‖ :=
            ((Real.norm_eq_abs _).symm ▸ le_abs_self _).trans ((B zt).le_opNorm (T zt))
        _ ≤ ‖B zt‖ * ((‖T.toContinuousLinearMap‖ + 1) * ‖zt‖) :=
            mul_le_mul_of_nonneg_left hnormT (norm_nonneg (B zt))
        _ = (‖B zt‖ * (‖T.toContinuousLinearMap‖ + 1)) * ‖zt‖ := by ring
    have hle := le_div_of_mul_sq_le_mul hcl (by positivity) (norm_nonneg zt) h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hT_pos]; rw [le_div_iff₀ hcl] at hle; linarith
  have hB_nd : B.IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro zh hzh
    let zt := T.symm zh
    have hD_eq : D zt.1 = D zh.1 := (hDT zt).symm.trans (by simp [zt])
    have h0 : penalizedForm a D ε zh.1 zh.1 = 0 := by
      rw [← (penalizedForm_apply_eq_of_D_eq ε zt.2 zh.2 hD_eq).2]; exact hzh zt
    have hsq : ‖zh.1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hcoer_r zh.1 zh.2).trans_eq h0) hcr
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  obtain ⟨z, hz_eq, -⟩ := (aOnKer a D).existsUnique_of_satisfiesInfSupWith hwp.aOnKer_infSup
    hwp.aOnKer_adjointNondegenerate (F.comp (kerD D).subtypeL)
  let rhs : StrongDual ℝ V := F + ε⁻¹ • (G.comp D)
  obtain ⟨zt, hzt_eq, -⟩ := B.existsUnique_of_satisfiesInfSupWith hB_infsup hB_nd
    (rhs.comp (rightAOrth a D).subtypeL)
  let u : V := z.1 + zt.1
  let p : Q := ε⁻¹ • (D u - (InnerProductSpace.toDual ℝ Q).symm G)
  refine ⟨(u, p), (isPenalizedSolution_iff_decoupled hε F G u p).mpr ⟨fun v ↦ ?_, rfl⟩⟩
  obtain ⟨⟨w, wh⟩, hv_eq, -⟩ := existsUnique_decomp_rightAOrth hwp v
  dsimp only at hv_eq
  have hker_part : penalizedForm a D ε u w.1 = rhs w.1 := by
    rw [penalizedForm_apply, mem_kerD_iff.mp w.2, inner_zero_right, mul_zero, add_zero]
    change a (z.1 + zt.1) w.1 = F w.1 + ε⁻¹ * G (D w.1)
    rw [map_add, add_apply, (mem_leftAOrth_iff.mp zt.2) w.1 w.2, add_zero,
      mem_kerD_iff.mp w.2, map_zero, mul_zero, add_zero, ← aOnKer_apply]
    exact hz_eq w
  have horth_part : penalizedForm a D ε u wh.1 = rhs wh.1 := by
    change penalizedForm a D ε (z.1 + zt.1) wh.1 = rhs wh.1
    rw [penalizedForm_apply, map_add, add_apply, (mem_rightAOrth_iff.mp wh.2) z.1 z.2, zero_add,
      map_add, mem_kerD_iff.mp z.2, zero_add, ← penalizedForm_apply]
    exact hzt_eq wh
  calc penalizedForm a D ε u v
      = penalizedForm a D ε u w.1 + penalizedForm a D ε u wh.1 := by
          rw [hv_eq]; exact (penalizedForm a D ε u).map_add w.1 wh.1
    _ = rhs w.1 + rhs wh.1 := by rw [hker_part, horth_part]
    _ = rhs v := (hv_eq ▸ rhs.map_add w.1 wh.1).symm

private lemma penalized_pos_G_zero_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_pos : 0 < ε) (hε_lt : ε < eps0Gen M_a α β) {F : StrongDual ℝ V}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D ε F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ ε * c2Gen M_a α β ε * dualNormOn (rightAOrth a D) F ∧
      ‖p‖ ≤ c3Gen M_a α β ε * dualNormOn (rightAOrth a D) F := by
  have hdec := (isPenalizedSolution_iff_decoupled hε_pos.ne' F 0 u p).mp hsol
  obtain ⟨⟨z', zh⟩, hu_r, -⟩ := existsUnique_decomp_rightAOrth hwp u
  dsimp only at hu_r
  have hDu_zt : D u = D zt := D_eq_of_mem_kerD hz hu
  have hD_eq : D zt = D zh.1 := hDu_zt.symm.trans (D_eq_of_mem_kerD z'.2 hu_r)
  have haeps_eq : penalizedForm a D ε zt zt = F zh.1 :=
    (penalizedForm_apply_eq_of_D_eq ε hzt zh.2 hD_eq).1.trans
      (penalizedForm_eq_F_of_rightAOrth hdec.1 hz hu zh.2)
  have hcoer := (penalizedForm_coercivity_leftAOrth_gen hMa_pos hMa hwp hε_pos hε_lt hzt).1
  have hzh_le : ‖zh.1‖ ≤ (upsilonGen M_a α / β) * ‖D zt‖ :=
    hD_eq ▸ norm_rightAOrth_le_norm_D_gen hMa hwp zh.2
  have hυ := upsilonGen_pos hMa_pos.le hwp.alpha_pos
  have hε0 := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hsub : 0 < eps0Gen M_a α β - ε := sub_pos.mpr hε_lt
  have hDzt_bound : ‖D zt‖ ≤ ε * (c3Gen M_a α β ε * dualNormOn (rightAOrth a D) F) := by
    have hce : (eps0Gen M_a α β - ε) / (ε * eps0Gen M_a α β) = 1 / ε - 1 / eps0Gen M_a α β := by
      field_simp [hε_pos.ne', hε0.ne']
    have hsq : ((eps0Gen M_a α β - ε) / (ε * eps0Gen M_a α β)) * ‖D zt‖ ^ 2 ≤
        (dualNormOn (rightAOrth a D) F * (upsilonGen M_a α / β)) * ‖D zt‖ := by
      calc _ = (1 / ε - 1 / eps0Gen M_a α β) * ‖D zt‖ ^ 2 := by rw [hce]
        _ ≤ F zh.1 := hcoer.trans_eq haeps_eq
        _ ≤ dualNormOn (rightAOrth a D) F * ‖zh.1‖ :=
            (le_abs_self _).trans (abs_apply_le_dualNormOn zh.2)
        _ ≤ dualNormOn (rightAOrth a D) F * ((upsilonGen M_a α / β) * ‖D zt‖) :=
            mul_le_mul_of_nonneg_left hzh_le (dualNormOn_nonneg _ _)
        _ = (dualNormOn (rightAOrth a D) F * (upsilonGen M_a α / β)) * ‖D zt‖ := by ring
    refine (le_div_of_mul_sq_le_mul (by positivity)
      (mul_nonneg (dualNormOn_nonneg _ _) (div_nonneg hυ.le hwp.beta_pos.le))
      (norm_nonneg _) hsq).trans_eq ?_
    rw [c3Gen_def]; field_simp [hε_pos.ne', hε0.ne', hsub.ne', hwp.beta_pos.ne']
  have hzt_bound : ‖zt‖ ≤ ε * c2Gen M_a α β ε * dualNormOn (rightAOrth a D) F := by
    calc ‖zt‖ ≤ (upsilonGen M_a α / β) * (ε * (c3Gen M_a α β ε * dualNormOn (rightAOrth a D) F)) :=
          (norm_leftAOrth_le_norm_D_gen hMa hwp hzt).trans
            (mul_le_mul_of_nonneg_left hDzt_bound (div_nonneg hυ.le hwp.beta_pos.le))
      _ = ε * c2Gen M_a α β ε * dualNormOn (rightAOrth a D) F := by
          rw [c2Gen_def, c3Gen_def]; ring
  exact ⟨hzt_bound, norm_inv_smul_D_le hε_pos hDu_zt hdec.2 hDzt_bound⟩

private lemma penalized_pos_F_zero_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_pos : 0 < ε) (hε_lt : ε < eps0Gen M_a α β) {G : StrongDual ℝ Q}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D ε 0 G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ c3Gen M_a α β ε * ‖G‖ ∧ ‖p‖ ≤ c4Gen M_a α β ε * ‖G‖ := by
  have hu_eq : u = zt := by rw [hu, penalized_z_zero_of_F_zero hwp hsol hz hzt hu, zero_add]
  have hdec := (isPenalizedSolution_iff_decoupled hε_pos.ne' 0 G u p).mp hsol
  have hcoer := (penalizedForm_coercivity_leftAOrth_gen hMa_pos hMa hwp hε_pos hε_lt hzt).1
  have hε0 := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hsub : 0 < eps0Gen M_a α β - ε := sub_pos.mpr hε_lt
  have hυ := upsilonGen_pos hMa_pos.le hwp.alpha_pos
  have hDzt_bound : ‖D zt‖ ≤ (eps0Gen M_a α β / (eps0Gen M_a α β - ε)) * ‖G‖ := by
    have haeps : penalizedForm a D ε zt zt = ε⁻¹ * G (D zt) := by simpa [hu_eq] using hdec.1 zt
    have hce : (eps0Gen M_a α β - ε) / (ε * eps0Gen M_a α β) = 1 / ε - 1 / eps0Gen M_a α β := by
      field_simp [hε_pos.ne', hε0.ne']
    have hsq : ((eps0Gen M_a α β - ε) / (ε * eps0Gen M_a α β)) * ‖D zt‖ ^ 2 ≤
        (ε⁻¹ * ‖G‖) * ‖D zt‖ := by
      calc _ = (1 / ε - 1 / eps0Gen M_a α β) * ‖D zt‖ ^ 2 := by rw [hce]
        _ ≤ ε⁻¹ * G (D zt) := hcoer.trans_eq haeps
        _ ≤ (ε⁻¹ * ‖G‖) * ‖D zt‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (((Real.norm_eq_abs _).symm ▸ le_abs_self _).trans (G.le_opNorm _))
              (inv_nonneg.mpr hε_pos.le)
    refine (le_div_of_mul_sq_le_mul (by positivity) (by positivity) (norm_nonneg _) hsq).trans_eq ?_
    field_simp [hε_pos.ne', hε0.ne', hsub.ne']
  have hzt_bound : ‖zt‖ ≤ c3Gen M_a α β ε * ‖G‖ := by
    calc ‖zt‖ ≤ (upsilonGen M_a α / β) * ((eps0Gen M_a α β / (eps0Gen M_a α β - ε)) * ‖G‖) :=
          (norm_leftAOrth_le_norm_D_gen hMa hwp hzt).trans
            (mul_le_mul_of_nonneg_left hDzt_bound (div_nonneg hυ.le hwp.beta_pos.le))
      _ = c3Gen M_a α β ε * ‖G‖ := by rw [c3Gen_def]; ring
  have hp_bound : ‖p‖ ≤ c4Gen M_a α β ε * ‖G‖ := by
    calc ‖p‖ ≤ (M_a / β) * (c3Gen M_a α β ε * ‖G‖) :=
          (hu_eq ▸ norm_multiplier_le_of_F_zero hMa hwp.DStar_infSup hsol).trans
            (mul_le_mul_of_nonneg_left hzt_bound (div_nonneg hMa_pos.le hwp.beta_pos.le))
      _ = c4Gen M_a α β ε * ‖G‖ := by rw [c3Gen_def, c4Gen_def]; ring
  exact ⟨hzt_bound, hp_bound⟩

private lemma penalized_bounds_combine {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β ε C2 C3 C4 : ℝ} (hwp : IsSaddleWellPosed a D α β)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt)
    (hexF : ∃ up : V × Q, IsPenalizedSolution a D ε F 0 up.1 up.2)
    (hF : ∀ (u₁ z₁ zt₁ : V) (p₁ : Q), IsPenalizedSolution a D ε F 0 u₁ p₁ →
      z₁ ∈ kerD D → zt₁ ∈ leftAOrth a D → u₁ = z₁ + zt₁ →
      ‖zt₁‖ ≤ ε * C2 * dualNormOn (rightAOrth a D) F ∧
        ‖p₁‖ ≤ C3 * dualNormOn (rightAOrth a D) F)
    (hG : ∀ (u₂ z₂ zt₂ : V) (p₂ : Q), IsPenalizedSolution a D ε 0 G u₂ p₂ →
      z₂ ∈ kerD D → zt₂ ∈ leftAOrth a D → u₂ = z₂ + zt₂ →
      ‖zt₂‖ ≤ C3 * ‖G‖ ∧ ‖p₂‖ ≤ C4 * ‖G‖) :
    ‖zt‖ ≤ ε * C2 * dualNormOn (rightAOrth a D) F + C3 * ‖G‖ ∧
      ‖p‖ ≤ C3 * dualNormOn (rightAOrth a D) F + C4 * ‖G‖ := by
  obtain ⟨⟨u₁, p₁⟩, hsol₁⟩ := hexF
  rw [isPenalizedSolution_def] at hsol hsol₁
  have hsol₂ : IsPenalizedSolution a D ε 0 G (u - u₁) (p - p₁) := by
    rw [isPenalizedSolution_def]
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · simp only [map_sub, sub_apply, inner_sub_right, zero_apply]; linarith [hsol.1 v, hsol₁.1 v]
    · simp only [map_sub, inner_sub_left]
      have h2 := hsol₁.2 q; simp only [zero_apply] at h2; linarith [hsol.2 q]
  obtain ⟨⟨z₁, zt₁⟩, hu₁, -⟩ := existsUnique_decomp_leftAOrth hwp u₁
  obtain ⟨⟨z₂, zt₂⟩, hu₂, -⟩ := existsUnique_decomp_leftAOrth hwp (u - u₁)
  dsimp only at hu₁ hu₂
  have hzt_eq : zt = zt₁.1 + zt₂.1 := by
    have hu_sum : u = (z₁.1 + z₂.1) + (zt₁.1 + zt₂.1) := by
      calc u = u₁ + (u - u₁) := (add_sub_cancel u₁ u).symm
        _ = (z₁.1 + z₂.1) + (zt₁.1 + zt₂.1) := by rw [hu₂, hu₁]; abel
    exact (decomp_leftAOrth_eq hwp hz hzt hu (Submodule.add_mem _ z₁.2 z₂.2)
      (Submodule.add_mem _ zt₁.2 zt₂.2) hu_sum).2
  have hb₁ := hF u₁ z₁.1 zt₁.1 p₁ ((isPenalizedSolution_def a D ε F 0 u₁ p₁).mpr hsol₁)
    z₁.2 zt₁.2 hu₁
  have hb₂ := hG (u - u₁) z₂.1 zt₂.1 (p - p₁) hsol₂ z₂.2 zt₂.2 hu₂
  exact ⟨(by rw [hzt_eq] : ‖zt‖ = ‖zt₁.1 + zt₂.1‖).trans_le
      ((norm_add_le _ _).trans (add_le_add hb₁.1 hb₂.1)),
    (by abel_nf : ‖p‖ = ‖p₁ + (p - p₁)‖).trans_le
      ((norm_add_le _ _).trans (add_le_add hb₁.2 hb₂.2))⟩

private lemma penalized_exists_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < eps0Gen M_a α β) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃ up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 := by
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · exact penalized_exists_zero hwp F G
  · have hc_pos : 0 < M_a * ((eps0Gen M_a α β - ε) / ε) :=
      mul_pos hMa_pos (div_pos (sub_pos.mpr hε_lt) hε_pos)
    refine penalized_exists_pos_of_coercive hwp hε_pos.ne' hc_pos hc_pos (fun zt hzt ↦ ?_)
      (fun zh hzh ↦ ?_) F G
    · obtain ⟨h1, h2⟩ := penalizedForm_coercivity_leftAOrth_gen hMa_pos hMa hwp hε_pos hε_lt hzt
      exact h2.trans h1
    · obtain ⟨h1, h2⟩ := penalizedForm_coercivity_rightAOrth_gen hMa_pos hMa hwp hε_pos hε_lt hzh
      exact h2.trans h1

/-- A priori stability estimates for any solution `(u, p)` to the penalized saddle-point problem
in the general well-posed case (`0 ≤ ε < eps0Gen M_a α β`). -/
theorem penalizedSolution_bounds_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < eps0Gen M_a α β) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D ε F G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1Gen α * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2Gen M_a α β ε * dualNormOn (rightAOrth a D) F + c3Gen M_a α β ε * ‖G‖ ∧
      ‖p‖ ≤ c3Gen M_a α β ε * dualNormOn (rightAOrth a D) F + c4Gen M_a α β ε * ‖G‖ := by
  refine ⟨penalized_z_bound_gen hwp hsol hz hzt hu, ?_⟩
  have hε0 := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · refine penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_zero hwp F 0) (fun u₁ z₁ zt₁ p₁ hs₁ hz₁ hzt₁ hu₁ ↦ ?_)
      (fun u₂ z₂ zt₂ p₂ hs₂ hz₂ hzt₂ hu₂ ↦ ?_)
    · obtain ⟨hzt₁0, hp₁⟩ := saddle_zero_G_bounds_gen hMa hwp hs₁ hz₁ hzt₁ hu₁
      exact ⟨by rw [hzt₁0, norm_zero, zero_mul, zero_mul],
        by simpa [c3Gen_def, div_self hε0.ne'] using hp₁⟩
    · have hu₂_eq : u₂ = zt₂ := by
        rw [hu₂, penalized_z_zero_of_F_zero hwp hs₂ hz₂ hzt₂ hu₂, zero_add]
      have hDzt₂ : ‖D zt₂‖ = ‖G‖ := hu₂_eq ▸ norm_D_eq_norm_G_of_saddle hs₂
      have hzt₂_le : ‖zt₂‖ ≤ c3Gen M_a α β 0 * ‖G‖ := by
        rw [c3Gen_def, sub_zero, div_self hε0.ne', mul_one, ← hDzt₂]
        exact norm_leftAOrth_le_norm_D_gen hMa hwp hzt₂
      have hp₂_le : ‖p₂‖ ≤ c4Gen M_a α β 0 * ‖G‖ := by
        calc ‖p₂‖ ≤ (M_a / β) * (c3Gen M_a α β 0 * ‖G‖) :=
              (hu₂_eq ▸ norm_multiplier_le_of_F_zero hMa hwp.DStar_infSup hs₂).trans
                (mul_le_mul_of_nonneg_left hzt₂_le (div_nonneg hMa_pos.le hwp.beta_pos.le))
          _ = c4Gen M_a α β 0 * ‖G‖ := by rw [c3Gen_def, c4Gen_def]; ring
      exact ⟨hzt₂_le, hp₂_le⟩
  · exact penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_gen hMa_pos hMa hwp hε_pos.le hε_lt F 0)
      (fun _ _ _ _ hs₁ hz₁ hzt₁ hu₁ ↦
        penalized_pos_G_zero_gen hMa_pos hMa hwp hε_pos hε_lt hs₁ hz₁ hzt₁ hu₁)
      (fun _ _ _ _ hs₂ hz₂ hzt₂ hu₂ ↦
        penalized_pos_F_zero_gen hMa_pos hMa hwp hε_pos hε_lt hs₂ hz₂ hzt₂ hu₂)

private lemma existsUnique_of_exists_and_zero_bounds {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β ε C1 C2 C3 C4 : ℝ} (hwp : IsSaddleWellPosed a D α β)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (hex : ∃ up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2)
    (hb : ∀ (u z zt : V) (p : Q), IsPenalizedSolution a D ε 0 0 u p →
      z ∈ kerD D → zt ∈ leftAOrth a D → u = z + zt →
      ‖z‖ ≤ C1 * dualNormOn (kerD D) 0 ∧
        ‖zt‖ ≤ ε * C2 * dualNormOn (rightAOrth a D) 0 + C3 * ‖(0 : StrongDual ℝ Q)‖ ∧
        ‖p‖ ≤ C3 * dualNormOn (rightAOrth a D) 0 + C4 * ‖(0 : StrongDual ℝ Q)‖) :
    ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 := by
  obtain ⟨up, hup⟩ := hex
  refine ⟨up, hup, fun up' hup' ↦ ?_⟩
  rw [isPenalizedSolution_def] at hup hup'
  have hdiff : IsPenalizedSolution a D ε 0 0 (up'.1 - up.1) (up'.2 - up.2) := by
    rw [isPenalizedSolution_def]
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · simp only [map_sub, sub_apply, inner_sub_right, zero_apply]; linarith [hup'.1 v, hup.1 v]
    · simp only [map_sub, inner_sub_left, zero_apply]; linarith [hup'.2 q, hup.2 q]
  obtain ⟨⟨z, zt⟩, hu, -⟩ := existsUnique_decomp_leftAOrth hwp (up'.1 - up.1)
  dsimp only at hu
  obtain ⟨hz0, hzt0, hp0⟩ := hb _ z.1 zt.1 _ hdiff z.2 zt.2 hu
  simp only [dualNormOn_zero, norm_zero, mul_zero, add_zero] at hz0 hzt0 hp0
  have hz_eq : z.1 = 0 := norm_eq_zero.mp (le_antisymm hz0 (norm_nonneg _))
  have hzt_eq : zt.1 = 0 := norm_eq_zero.mp (le_antisymm hzt0 (norm_nonneg _))
  have hp_eq : up'.2 - up.2 = 0 := norm_eq_zero.mp (le_antisymm hp0 (norm_nonneg _))
  exact Prod.ext (sub_eq_zero.mp (by rw [hu, hz_eq, hzt_eq, add_zero])) (sub_eq_zero.mp hp_eq)

/-- Existence and uniqueness of the solution to the penalized saddle-point problem in the general
well-posed case (`0 ≤ ε < eps0Gen M_a α β`). -/
theorem existsUnique_penalizedSolution_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < eps0Gen M_a α β) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 :=
  existsUnique_of_exists_and_zero_bounds hwp
    (penalized_exists_gen hMa_pos hMa hwp hε_nn hε_lt F G) fun _ _ _ _ hs hz hzt hu ↦
      penalizedSolution_bounds_gen hMa_pos hMa hwp hε_nn hε_lt hs hz hzt hu

/-- Existence and uniqueness of the solution `(u, p) : V × Q` to the unpenalized linear
saddle-point problem under `IsSaddleWellPosed a D α β`. -/
theorem existsUnique_saddleSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃! up : V × Q, IsSaddleSolution a D F G up.1 up.2 := by
  have hMa_pos : 0 < ‖a‖ + 1 := by positivity
  have hε0 : 0 < eps0Gen (‖a‖ + 1) α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  simpa only [isPenalizedSolution_zero_iff] using
    existsUnique_penalizedSolution_gen hMa_pos (by linarith) hwp le_rfl hε0 F G

/-! ### 3. Well-Posedness and Stability under `(A1)` -/

private lemma penalized_exists_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃ up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 := by
  have hwp := hA1.isSaddleWellPosed hβ
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · exact penalized_exists_zero hwp F G
  · have hυ := upsilonA1_pos M_a αt; have hβ_pos := hβ.pos
    have hc_pos : 0 < (1 / ε) * (β / upsilonA1 M_a αt) ^ 2 := by positivity
    have hlr : leftAOrth a D = rightAOrth a D :=
      leftAOrth_eq_rightAOrth_of_symm (satisfiesA1_def a D αt ▸ hA1).1
    refine penalized_exists_pos_of_coercive hwp hε_pos.ne' hc_pos hc_pos (fun zt hzt ↦ ?_)
      (fun zh hzh ↦ ?_) F G
    · obtain ⟨h1, h2⟩ := penalizedForm_coercivity_leftAOrth_A1 hMa hA1 hβ hε_pos hzt
      exact h2.trans h1
    · obtain ⟨h1, h2⟩ := penalizedForm_coercivity_leftAOrth_A1 hMa hA1 hβ hε_pos (hlr.symm ▸ hzh)
      exact h2.trans h1

private lemma saddle_zero_G_bounds_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) {F : StrongDual ℝ V}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D 0 F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    zt = 0 ∧ ‖p‖ ≤ c3A1 M_a αt β * dualNormOn (rightAOrth a D) F := by
  have hlr : leftAOrth a D = rightAOrth a D :=
    leftAOrth_eq_rightAOrth_of_symm (satisfiesA1_def a D αt ▸ hA1).1
  exact saddle_zero_G_bounds_aux (hA1.isSaddleWellPosed hβ) (c3A1_pos M_a αt hβ.pos).le
    (fun _ hzh ↦ c3A1_def M_a αt β ▸ norm_leftAOrth_le_norm_D_A1 hMa hA1 hβ (hlr.symm ▸ hzh))
    hsol hz hzt hu

private lemma penalized_pos_G_zero_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {F : StrongDual ℝ V}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D ε F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ ε * c2A1 M_a αt β * dualNormOn (rightAOrth a D) F ∧
      ‖p‖ ≤ c3A1 M_a αt β * dualNormOn (rightAOrth a D) F := by
  have hlr : leftAOrth a D = rightAOrth a D :=
    leftAOrth_eq_rightAOrth_of_symm (satisfiesA1_def a D αt ▸ hA1).1
  have hdec := (isPenalizedSolution_iff_decoupled hε_pos.ne' F 0 u p).mp hsol
  have haeps : penalizedForm a D ε zt zt = F zt :=
    penalizedForm_eq_F_of_rightAOrth hdec.1 hz hu (hlr ▸ hzt)
  obtain ⟨hcoer_D, hcoer_V⟩ := penalizedForm_coercivity_leftAOrth_A1 hMa hA1 hβ hε_pos hzt
  have hFzt : F zt ≤ dualNormOn (rightAOrth a D) F * ‖zt‖ :=
    (le_abs_self _).trans (abs_apply_le_dualNormOn (hlr ▸ hzt))
  have hυ := upsilonA1_pos M_a αt; have hβ_pos := hβ.pos
  have hzt_bound : ‖zt‖ ≤ ε * c2A1 M_a αt β * dualNormOn (rightAOrth a D) F := by
    have hsq : ((1 / ε) * (β / upsilonA1 M_a αt) ^ 2) * ‖zt‖ ^ 2 ≤
        dualNormOn (rightAOrth a D) F * ‖zt‖ := (hcoer_V.trans hcoer_D).trans (haeps ▸ hFzt)
    refine (le_div_of_mul_sq_le_mul (by positivity) (dualNormOn_nonneg _ _) (norm_nonneg zt)
      hsq).trans_eq ?_
    rw [c2A1_def]; field_simp [hε_pos.ne', hβ_pos.ne', hυ.ne']
  have hD_le : ‖D zt‖ ≤ ε * (c3A1 M_a αt β * dualNormOn (rightAOrth a D) F) := by
    have h1 : (1 / ε) * ‖D zt‖ ^ 2 ≤ dualNormOn (rightAOrth a D) F *
        (ε * c2A1 M_a αt β * dualNormOn (rightAOrth a D) F) :=
      hcoer_D.trans <| (haeps ▸ hFzt).trans <|
        mul_le_mul_of_nonneg_left hzt_bound (dualNormOn_nonneg _ _)
    have hmul := mul_le_mul_of_nonneg_left h1 hε_pos.le
    have hL : ε * ((1 / ε) * ‖D zt‖ ^ 2) = ‖D zt‖ ^ 2 := by field_simp [hε_pos.ne']
    have hR : ε * (dualNormOn (rightAOrth a D) F *
        (ε * c2A1 M_a αt β * dualNormOn (rightAOrth a D) F)) =
        (ε * (c3A1 M_a αt β * dualNormOn (rightAOrth a D) F)) ^ 2 := by
      rw [c2A1_def, c3A1_def]; ring
    exact le_of_sq_le_sq_of_nonneg (norm_nonneg _)
      (mul_nonneg hε_pos.le (mul_nonneg (c3A1_pos M_a αt hβ_pos).le (dualNormOn_nonneg _ _)))
      (by linarith)
  exact ⟨hzt_bound, norm_inv_smul_D_le hε_pos (D_eq_of_mem_kerD hz hu) hdec.2 hD_le⟩

private lemma penalized_pos_F_zero_zt_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {G : StrongDual ℝ Q}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D ε 0 G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ c3A1 M_a αt β * ‖G‖ := by
  have hu_eq : u = zt := by
    rw [hu, penalized_z_zero_of_F_zero (hA1.isSaddleWellPosed hβ) hsol hz hzt hu, zero_add]
  have hdec := (isPenalizedSolution_iff_decoupled hε_pos.ne' 0 G u p).mp hsol
  obtain ⟨hcoer_D, -⟩ := penalizedForm_coercivity_leftAOrth_A1 hMa hA1 hβ hε_pos hzt
  have haeps : penalizedForm a D ε zt zt = ε⁻¹ * G (D zt) := by simpa [hu_eq] using hdec.1 zt
  have hG_le : ε⁻¹ * G (D zt) ≤ (ε⁻¹ * ‖G‖) * ‖D zt‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((Real.norm_eq_abs _).symm ▸ le_abs_self _).trans (G.le_opNorm _))
      (inv_nonneg.mpr hε_pos.le)
  have hD_le : ‖D zt‖ ≤ ‖G‖ := by
    rw [one_div] at hcoer_D
    refine (le_div_of_mul_sq_le_mul (inv_pos.mpr hε_pos) (by positivity)
      (norm_nonneg _) (hcoer_D.trans (haeps ▸ hG_le))).trans_eq ?_
    field_simp [hε_pos.ne']
  calc ‖zt‖ ≤ (upsilonA1 M_a αt / β) * ‖G‖ :=
        (norm_leftAOrth_le_norm_D_A1 hMa hA1 hβ hzt).trans
          (mul_le_mul_of_nonneg_left hD_le (div_nonneg (upsilonA1_pos M_a αt).le hβ.pos.le))
    _ = c3A1 M_a αt β * ‖G‖ := by rw [c3A1_def]

/-- A priori stability estimates for any solution `(u, p)` to the penalized saddle-point problem
under assumption `(A1)` for all `ε ≥ 0`. -/
theorem penalizedSolution_bounds_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1A1 αt * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2A1 M_a αt β * dualNormOn (rightAOrth a D) F + c3A1 M_a αt β * ‖G‖ ∧
      ‖p‖ ≤ c3A1 M_a αt β * dualNormOn (rightAOrth a D) F + c4A1 M_a β ε * ‖G‖ := by
  have hwp := hA1.isSaddleWellPosed hβ
  refine ⟨by simpa [c1A1_def, c1Gen_def] using penalized_z_bound_gen hwp hsol hz hzt hu, ?_⟩
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · refine penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_zero hwp F 0) (fun u₁ z₁ zt₁ p₁ hs₁ hz₁ hzt₁ hu₁ ↦ ?_)
      (fun u₂ z₂ zt₂ p₂ hs₂ hz₂ hzt₂ hu₂ ↦ ?_)
    · obtain ⟨hzt₁0, hp₁⟩ := saddle_zero_G_bounds_A1 hMa hA1 hβ hs₁ hz₁ hzt₁ hu₁
      exact ⟨by rw [hzt₁0, norm_zero, zero_mul, zero_mul], hp₁⟩
    · have hu₂_eq : u₂ = zt₂ := by
        rw [hu₂, penalized_z_zero_of_F_zero hwp hs₂ hz₂ hzt₂ hu₂, zero_add]
      have hDzt₂ : ‖D zt₂‖ = ‖G‖ := hu₂_eq ▸ norm_D_eq_norm_G_of_saddle hs₂
      have hzt₂_le : ‖zt₂‖ ≤ c3A1 M_a αt β * ‖G‖ := by
        rw [c3A1_def, ← hDzt₂]; exact norm_leftAOrth_le_norm_D_A1 hMa hA1 hβ hzt₂
      exact ⟨hzt₂_le, penalized_F_zero_p_bound_A1 hMa_pos hMa hA1 hβ le_rfl hs₂⟩
  · exact penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_A1 hMa hA1 hβ hε_pos.le F 0)
      (fun _ _ _ _ hs₁ hz₁ hzt₁ hu₁ ↦
        penalized_pos_G_zero_A1 hMa hA1 hβ hε_pos hs₁ hz₁ hzt₁ hu₁)
      (fun _ _ _ _ hs₂ hz₂ hzt₂ hu₂ ↦
        ⟨penalized_pos_F_zero_zt_A1 hMa hA1 hβ hε_pos hs₂ hz₂ hzt₂ hu₂,
          penalized_F_zero_p_bound_A1 hMa_pos hMa hA1 hβ hε_pos.le hs₂⟩)

/-- Existence and uniqueness of the solution to the penalized saddle-point problem under
assumption `(A1)` for all `ε ≥ 0`. -/
theorem existsUnique_penalizedSolution_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 :=
  existsUnique_of_exists_and_zero_bounds (hA1.isSaddleWellPosed hβ)
    (penalized_exists_A1 hMa hA1 hβ hε_nn F G) fun _ _ _ _ hs hz hzt hu ↦
      penalizedSolution_bounds_A1 hMa_pos hMa hA1 hβ hε_nn hs hz hzt hu

/-! ### 4. Well-Posedness and Stability under `(A2)` and `(A3)` -/

private lemma penalized_exists_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃ up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 := by
  have hwp := hA2.isSaddleWellPosed hβ
  have hαt : 0 < αt := (satisfiesA2_def a αt ▸ hA2).1
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · exact penalized_exists_zero hwp F G
  · have hυ := upsilonA2_pos hMa_pos hαt; have hβ_pos := hβ.pos
    have hc_pos : 0 < αt + (1 / ε) * (β / upsilonA2 M_a αt) ^ 2 := by positivity
    exact penalized_exists_pos_of_coercive hwp hε_pos.ne' hc_pos hc_pos
      (fun zt hzt ↦ penalizedForm_coercivity_leftAOrth_V_A2 hMa_pos hMa hA2 hβ hε_pos hzt)
      (fun zh hzh ↦ penalizedForm_coercivity_rightAOrth_V_A2 hMa_pos hMa hA2 hβ hε_pos hzh) F G

private lemma saddle_zero_G_bounds_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) {F : StrongDual ℝ V}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D 0 F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    zt = 0 ∧ ‖p‖ ≤ c3A2 M_a αt β M_D 0 * dualNormOn (rightAOrth a D) F := by
  have hc3 : c3A2 M_a αt β M_D 0 = upsilonA2 M_a αt / β := by
    simpa only [c3A2_def, zero_mul, zero_add] using mul_div_sqrt_sq_mul_sq hβ.pos hMD_pos
  rw [hc3]
  exact saddle_zero_G_bounds_aux (hA2.isSaddleWellPosed hβ)
    (div_nonneg (upsilonA2_pos hMa_pos (satisfiesA2_def a αt ▸ hA2).1).le hβ.pos.le)
    (fun _ hzh ↦ norm_rightAOrth_le_norm_D_A2 hMa hA2 hβ hzh) hsol hz hzt hu

private lemma saddle_zero_G_bounds_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) {F : StrongDual ℝ V}
    {u z zt : V} {p : Q} (hsol : IsPenalizedSolution a D 0 F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    zt = 0 ∧ ‖p‖ ≤ c3A3 M_a αt β M_D 0 * dualNormOn (rightAOrth a D) F := by
  have hlr : leftAOrth a D = rightAOrth a D :=
    leftAOrth_eq_rightAOrth_of_symm (satisfiesA3_def a αt ▸ hA3).1
  have hc3 : c3A3 M_a αt β M_D 0 = upsilonA3 M_a αt / β := by
    simpa only [c3A3_def, zero_mul, zero_add] using mul_div_sqrt_sq_mul_sq hβ.pos hMD_pos
  rw [hc3]
  exact saddle_zero_G_bounds_aux ((hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ)
    (div_nonneg (upsilonA3_pos hMa_pos (satisfiesA2_def a αt ▸ hA3.satisfiesA2).1).le hβ.pos.le)
    (fun _ hzh ↦ norm_leftAOrth_le_norm_D_A3 hMa hA3 hβ (hlr.symm ▸ hzh)) hsol hz hzt hu

private lemma penalized_pos_G_zero_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hε_pos : 0 < ε) {F : StrongDual ℝ V} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ ε * c2A2 M_a αt β ε * dualNormOn (rightAOrth a D) F ∧
      ‖p‖ ≤ c3A2 M_a αt β M_D ε * dualNormOn (rightAOrth a D) F := by
  have hwp := hA2.isSaddleWellPosed hβ
  have hαt : 0 < αt := (satisfiesA2_def a αt ▸ hA2).1; have hβ_pos := hβ.pos
  have hdec := (isPenalizedSolution_iff_decoupled hε_pos.ne' F 0 u p).mp hsol
  obtain ⟨⟨z', zh⟩, hu_r, -⟩ := existsUnique_decomp_rightAOrth hwp u
  dsimp only at hu_r
  have hDu_zh : D u = D zh.1 := D_eq_of_mem_kerD z'.2 hu_r
  have hD_eq : D zt = D zh.1 := (D_eq_of_mem_kerD hz hu).symm.trans hDu_zh
  have haeps_zh : penalizedForm a D ε zh.1 zh.1 = F zh.1 :=
    (penalizedForm_apply_eq_of_D_eq ε hzt zh.2 hD_eq).2.symm.trans
      (penalizedForm_eq_F_of_rightAOrth hdec.1 hz hu zh.2)
  have hFzh : F zh.1 ≤ dualNormOn (rightAOrth a D) F * ‖zh.1‖ :=
    (le_abs_self _).trans (abs_apply_le_dualNormOn zh.2)
  have hυ := upsilonA2_pos hMa_pos hαt
  have hden_V : 0 < ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2 := by positivity
  let czh : ℝ := upsilonA2 M_a αt ^ 2 / (ε * αt * upsilonA2 M_a αt ^ 2 + β ^ 2)
  have hzh_bound : ‖zh.1‖ ≤ ε * czh * dualNormOn (rightAOrth a D) F := by
    have hcoer := penalizedForm_coercivity_rightAOrth_V_A2 hMa_pos hMa hA2 hβ hε_pos zh.2
    have hsq : (αt + (1 / ε) * (β / upsilonA2 M_a αt) ^ 2) * ‖zh.1‖ ^ 2 ≤
        dualNormOn (rightAOrth a D) F * ‖zh.1‖ := hcoer.trans (haeps_zh ▸ hFzh)
    refine (le_div_of_mul_sq_le_mul (by positivity) (dualNormOn_nonneg _ _) (norm_nonneg _)
      hsq).trans_eq ?_
    dsimp only [czh]; field_simp [hε_pos.ne', hυ.ne', hden_V.ne']
  have hzt_le_zh : ‖zt‖ ≤ upsilonA2 M_a αt * ‖zh.1‖ := by
    have hdiff_ker : zh.1 - zt ∈ kerD D := by rw [mem_kerD_iff, map_sub, hD_eq, sub_self]
    exact (decomp_leftAOrth_bounds_A2 hMa hA2 hdiff_ker hzt (sub_add_cancel zh.1 zt).symm).2
  have hzt_bound : ‖zt‖ ≤ ε * c2A2 M_a αt β ε * dualNormOn (rightAOrth a D) F := by
    calc ‖zt‖ ≤ upsilonA2 M_a αt * (ε * czh * dualNormOn (rightAOrth a D) F) :=
          hzt_le_zh.trans (mul_le_mul_of_nonneg_left hzh_bound hυ.le)
      _ = ε * c2A2 M_a αt β ε * dualNormOn (rightAOrth a D) F := by
          dsimp only [czh]; rw [c2A2_def]; ring
  have hD_le : ‖D zh.1‖ ≤ ε * (c3A2 M_a αt β M_D ε * dualNormOn (rightAOrth a D) F) := by
    have hden_D : 0 < ε * αt + M_D ^ 2 := by positivity
    refine le_mul_of_coercive_D_sq hMD_pos hαt hε_pos (norm_nonneg _) (dualNormOn_nonneg _ _)
      (c3A2_pos hMa_pos hαt hβ_pos hMD_pos hε_pos.le).le
      ((penalizedForm_coercivity_D_A2 hA2 hMD_pos hMD (ε := ε) zh.1).trans <|
        (haeps_zh ▸ hFzh).trans (mul_le_mul_of_nonneg_left hzh_bound (dualNormOn_nonneg _ _))) ?_
    dsimp only [czh]; rw [c3A2_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hden_V.ne', hden_D.ne']
  exact ⟨hzt_bound, norm_inv_smul_D_le hε_pos hDu_zh hdec.2 hD_le⟩

/-- A priori stability estimates for any solution `(u, p)` to the penalized saddle-point problem
under assumption `(A2)` for all `ε ≥ 0`. -/
theorem penalizedSolution_bounds_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hε_nn : 0 ≤ ε) {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1A1 αt * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2A2 M_a αt β ε * dualNormOn (rightAOrth a D) F +
        c3A2 M_a αt β M_D ε * ‖G‖ ∧
      ‖p‖ ≤ c3A2 M_a αt β M_D ε * dualNormOn (rightAOrth a D) F +
        c4A2 M_a αt β ε * ‖G‖ := by
  have hwp := hA2.isSaddleWellPosed hβ
  refine ⟨by simpa [c1A1_def, c1Gen_def] using penalized_z_bound_gen hwp hsol hz hzt hu, ?_⟩
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · refine penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_zero hwp F 0) (fun u₁ z₁ zt₁ p₁ hs₁ hz₁ hzt₁ hu₁ ↦ ?_)
      (fun u₂ z₂ zt₂ p₂ hs₂ hz₂ hzt₂ hu₂ ↦
        penalized_F_zero_A2 hMa_pos hMa hMD_pos hMD hA2 hβ le_rfl hs₂ hz₂ hzt₂ hu₂)
    obtain ⟨hzt₁0, hp₁⟩ := saddle_zero_G_bounds_A2 hMa_pos hMa hMD_pos hA2 hβ hs₁ hz₁ hzt₁ hu₁
    exact ⟨by rw [hzt₁0, norm_zero, zero_mul, zero_mul], hp₁⟩
  · exact penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_A2 hMa_pos hMa hA2 hβ hε_pos.le F 0)
      (fun _ _ _ _ hs₁ hz₁ hzt₁ hu₁ ↦
        penalized_pos_G_zero_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hε_pos hs₁ hz₁ hzt₁ hu₁)
      (fun _ _ _ _ hs₂ hz₂ hzt₂ hu₂ ↦
        penalized_F_zero_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hε_pos.le hs₂ hz₂ hzt₂ hu₂)

/-- Existence and uniqueness of the solution to the penalized saddle-point problem under
assumption `(A2)` for all `ε ≥ 0`. -/
theorem existsUnique_penalizedSolution_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 :=
  existsUnique_of_exists_and_zero_bounds (hA2.isSaddleWellPosed hβ)
    (penalized_exists_A2 hMa_pos hMa hA2 hβ hε_nn F G) fun _ _ _ _ hs hz hzt hu ↦
      penalizedSolution_bounds_A2 hMa_pos hMa (by positivity : 0 < ‖D‖ + 1) (by linarith)
        hA2 hβ hε_nn hs hz hzt hu

private lemma penalized_pos_G_zero_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hε_pos : 0 < ε) {F : StrongDual ℝ V} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F 0 u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖zt‖ ≤ ε * c2A3 M_a αt β ε * dualNormOn (rightAOrth a D) F ∧
      ‖p‖ ≤ c3A3 M_a αt β M_D ε * dualNormOn (rightAOrth a D) F := by
  have hαt : 0 < αt := (satisfiesA2_def a αt ▸ hA3.satisfiesA2).1; have hβ_pos := hβ.pos
  have hlr : leftAOrth a D = rightAOrth a D :=
    leftAOrth_eq_rightAOrth_of_symm (satisfiesA3_def a αt ▸ hA3).1
  have hdec := (isPenalizedSolution_iff_decoupled hε_pos.ne' F 0 u p).mp hsol
  have haeps : penalizedForm a D ε zt zt = F zt :=
    penalizedForm_eq_F_of_rightAOrth hdec.1 hz hu (hlr ▸ hzt)
  have hFzt : F zt ≤ dualNormOn (rightAOrth a D) F * ‖zt‖ :=
    (le_abs_self _).trans (abs_apply_le_dualNormOn (hlr ▸ hzt))
  have hυ := upsilonA3_pos hMa_pos hαt
  have hυ_sq : upsilonA3 M_a αt ^ 2 = M_a / αt := by
    rw [upsilonA3_def, Real.sq_sqrt (div_nonneg hMa_pos.le hαt.le)]
  have hden_V : 0 < ε * M_a + β ^ 2 := by positivity
  have hden_V' : ε * αt * upsilonA3 M_a αt ^ 2 + β ^ 2 = ε * M_a + β ^ 2 := by
    rw [hυ_sq]; field_simp [hαt.ne']
  have hzt_bound : ‖zt‖ ≤ ε * c2A3 M_a αt β ε * dualNormOn (rightAOrth a D) F := by
    have hcoer := penalizedForm_coercivity_leftAOrth_V_A3 hMa_pos hMa hA3 hβ hε_pos hzt
    have hsq : (αt + (1 / ε) * (β / upsilonA3 M_a αt) ^ 2) * ‖zt‖ ^ 2 ≤
        dualNormOn (rightAOrth a D) F * ‖zt‖ := hcoer.trans (haeps ▸ hFzt)
    refine (le_div_of_mul_sq_le_mul (by positivity) (dualNormOn_nonneg _ _) (norm_nonneg zt)
      hsq).trans_eq ?_
    rw [c2A3_def, ← hden_V']; field_simp [hε_pos.ne', hυ.ne', (hden_V'.symm ▸ hden_V).ne']
  have hD_le : ‖D zt‖ ≤ ε * (c3A3 M_a αt β M_D ε * dualNormOn (rightAOrth a D) F) := by
    have hden_D : 0 < ε * αt + M_D ^ 2 := by positivity
    refine le_mul_of_coercive_D_sq hMD_pos hαt hε_pos (norm_nonneg _) (dualNormOn_nonneg _ _)
      (c3A3_pos hMa_pos hαt hβ_pos hMD_pos hε_pos.le).le
      ((penalizedForm_coercivity_D_A2 hA3.satisfiesA2 hMD_pos hMD (ε := ε) zt).trans <|
        (haeps ▸ hFzt).trans <| mul_le_mul_of_nonneg_left hzt_bound (dualNormOn_nonneg _ _)) ?_
    rw [c2A3_def, c3A3_def, hden_V', div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hden_V.ne', hden_D.ne']
  exact ⟨hzt_bound, norm_inv_smul_D_le hε_pos (D_eq_of_mem_kerD hz hu) hdec.2 hD_le⟩

/-- A priori stability estimates for any solution `(u, p)` to the penalized saddle-point problem
under assumption `(A3)` for all `ε ≥ 0`. -/
theorem penalizedSolution_bounds_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β M_D ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hε_nn : 0 ≤ ε) {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedSolution a D ε F G u p)
    (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1A1 αt * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2A3 M_a αt β ε * dualNormOn (rightAOrth a D) F +
        c3A3 M_a αt β M_D ε * ‖G‖ ∧
      ‖p‖ ≤ c3A3 M_a αt β M_D ε * dualNormOn (rightAOrth a D) F +
        c4A1 M_a β ε * ‖G‖ := by
  have hA1 := hA3.satisfiesA1 (D := D)
  have hwp := hA1.isSaddleWellPosed hβ
  refine ⟨by simpa [c1A1_def, c1Gen_def] using penalized_z_bound_gen hwp hsol hz hzt hu, ?_⟩
  rcases hε_nn.eq_or_lt with rfl | hε_pos
  · refine penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_zero hwp F 0) (fun u₁ z₁ zt₁ p₁ hs₁ hz₁ hzt₁ hu₁ ↦ ?_)
      (fun u₂ z₂ zt₂ p₂ hs₂ hz₂ hzt₂ hu₂ ↦
        ⟨penalized_F_zero_zt_A3 hMa_pos hMa hMD_pos hMD hA3 hβ le_rfl hs₂ hz₂ hzt₂ hu₂,
          penalized_F_zero_p_bound_A1 hMa_pos hMa hA1 hβ le_rfl hs₂⟩)
    obtain ⟨hzt₁0, hp₁⟩ := saddle_zero_G_bounds_A3 hMa_pos hMa hMD_pos hA3 hβ hs₁ hz₁ hzt₁ hu₁
    exact ⟨by rw [hzt₁0, norm_zero, zero_mul, zero_mul], hp₁⟩
  · exact penalized_bounds_combine hwp hsol hz hzt hu
      (penalized_exists_A1 hMa hA1 hβ hε_pos.le F 0)
      (fun _ _ _ _ hs₁ hz₁ hzt₁ hu₁ ↦
        penalized_pos_G_zero_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hε_pos hs₁ hz₁ hzt₁ hu₁)
      (fun _ _ _ _ hs₂ hz₂ hzt₂ hu₂ ↦
        ⟨penalized_F_zero_zt_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hε_pos.le hs₂ hz₂ hzt₂ hu₂,
          penalized_F_zero_p_bound_A1 hMa_pos hMa hA1 hβ hε_pos.le hs₂⟩)

/-- Existence and uniqueness of the solution to the penalized saddle-point problem under
assumption `(A3)` for all `ε ≥ 0`. -/
theorem existsUnique_penalizedSolution_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_nn : 0 ≤ ε)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2 :=
  existsUnique_penalizedSolution_A1 hMa_pos hMa (hA3.satisfiesA1 (D := D)) hβ hε_nn F G

end WellPosedness

/-! ### 5. Canonical Solution Extractors -/

section SolutionExtractors

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Canonical primal solution `u_{X, ε}` extracted from an existence-and-uniqueness witness for the
penalized saddle-point problem. -/
def penalizedPrimal {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {ε : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (h : ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2) : V := h.choose.1
/-- Definitional unfolding of `penalizedPrimal`. -/
lemma penalizedPrimal_def {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {ε : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (h : ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2) :
    penalizedPrimal h = h.choose.1 := by rfl
/-- Canonical multiplier solution `p_{X, ε}` extracted from an existence-and-uniqueness witness
for the penalized saddle-point problem. -/
def penalizedMultiplier {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {ε : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (h : ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2) : Q := h.choose.2
/-- Definitional unfolding of `penalizedMultiplier`. -/
lemma penalizedMultiplier_def {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {ε : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (h : ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2) :
    penalizedMultiplier h = h.choose.2 := by rfl
/-- The canonical pair `(penalizedPrimal h, penalizedMultiplier h)` solves the penalized
saddle-point problem. -/
theorem isPenalizedSolution_penalizedPrimal_multiplier {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {ε : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (h : ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2) :
    IsPenalizedSolution a D ε F G (penalizedPrimal h) (penalizedMultiplier h) := h.choose_spec.1
/-- Any solution `(u, p)` agrees with `(penalizedPrimal h, penalizedMultiplier h)`. -/
theorem eq_penalizedPrimal_multiplier {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {ε : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (h : ∃! up : V × Q, IsPenalizedSolution a D ε F G up.1 up.2)
    {u : V} {p : Q} (hsol : IsPenalizedSolution a D ε F G u p) :
    u = penalizedPrimal h ∧ p = penalizedMultiplier h := by
  have heq : (u, p) = h.choose := h.choose_spec.2 (u, p) hsol
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end SolutionExtractors

/-! ### 6. Invertibility of `augmentedForm` and Canonical Decoupled Primal Solver -/

section AugmentedFormInvertibility

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Bridge from unique solvability of the `G = 0` penalized saddle-point problem at `ε = lam⁻¹`
(`0 < lam`) to invertibility of `augmentedForm a D lam : V →L[ℝ] StrongDual ℝ V`. -/
theorem isInvertible_augmentedForm_of_existsUnique {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {lam : ℝ} (hlam : 0 < lam)
    (hex : ∀ F : StrongDual ℝ V, ∃! up : V × Q, IsPenalizedSolution a D lam⁻¹ F 0 up.1 up.2) :
    (augmentedForm a D lam).IsInvertible := by
  have hε : lam⁻¹ ≠ 0 := inv_ne_zero hlam.ne'
  have hiff (F : StrongDual ℝ V) (u : V) (p : Q) :
      IsPenalizedSolution a D lam⁻¹ F 0 u p ↔
        augmentedForm a D lam u = F ∧ p = lam • D u := by
    rw [isPenalizedSolution_iff_decoupled hε, inv_inv, map_zero, sub_zero]
    refine and_congr ?_ Iff.rfl
    rw [ContinuousLinearMap.ext_iff]; refine forall_congr' fun v ↦ ?_
    rw [penalizedForm_inv, zero_apply, mul_zero, add_zero]
  have hker : (augmentedForm a D lam).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hu0 := (hiff 0 u (lam • D u)).mpr ⟨hu, rfl⟩
    have h00 := (hiff 0 0 0).mpr ⟨map_zero _, by rw [map_zero, smul_zero]⟩
    have heq : (u, lam • D u) = (0, 0) := (hex 0).unique hu0 h00
    exact congrArg Prod.fst heq
  have hrange : (augmentedForm a D lam).range = ⊤ := by
    rw [Submodule.eq_top_iff']; intro F
    obtain ⟨⟨u, p⟩, hsol, -⟩ := hex F
    exact ⟨u, ((hiff F u p).mp hsol).1⟩
  exact ⟨ContinuousLinearEquiv.ofBijective (augmentedForm a D lam) hker hrange, rfl⟩
/-- Invertibility of `augmentedForm a D lam` in the general well-posed case whenever
`1 / eps0Gen M_a α β < lam`. -/
theorem isInvertible_augmentedForm_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hwp : IsSaddleWellPosed a D α β) (hlam : 1 / eps0Gen M_a α β < lam) :
    (augmentedForm a D lam).IsInvertible := by
  have hε0 : 0 < eps0Gen M_a α β := eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
  have hlam_pos : 0 < lam := (one_div_pos.mpr hε0).trans hlam
  have hinv_lt : lam⁻¹ < eps0Gen M_a α β := by
    rw [div_lt_iff₀ hε0] at hlam; rw [inv_eq_one_div, div_lt_iff₀ hlam_pos]; linarith
  exact isInvertible_augmentedForm_of_existsUnique hlam_pos fun F ↦
    existsUnique_penalizedSolution_gen hMa_pos hMa hwp (inv_nonneg.mpr hlam_pos.le) hinv_lt F 0
/-- Invertibility of `augmentedForm a D lam` under assumption `(A1)` for every `0 < lam`. -/
theorem isInvertible_augmentedForm_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam) :
    (augmentedForm a D lam).IsInvertible :=
  isInvertible_augmentedForm_of_existsUnique hlam fun F ↦
    existsUnique_penalizedSolution_A1 hMa_pos hMa hA1 hβ (inv_nonneg.mpr hlam.le) F 0
/-- Invertibility of `augmentedForm a D lam` under assumption `(A2)` for every `0 < lam`. -/
theorem isInvertible_augmentedForm_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam) :
    (augmentedForm a D lam).IsInvertible :=
  isInvertible_augmentedForm_of_existsUnique hlam fun F ↦
    existsUnique_penalizedSolution_A2 hMa_pos hMa hA2 hβ (inv_nonneg.mpr hlam.le) F 0
/-- Invertibility of `augmentedForm a D lam` under assumption `(A3)` for every `0 < lam`. -/
theorem isInvertible_augmentedForm_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β lam : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hlam : 0 < lam) :
    (augmentedForm a D lam).IsInvertible :=
  isInvertible_augmentedForm_A1 hMa_pos hMa (hA3.satisfiesA1 (D := D)) hβ hlam
/-- Invertibility of `augmentedForm a D lam` for every `0 < lam` when `a` vanishes identically on
`leftAOrth a D` (`∀ zt ∈ leftAOrth a D, a zt = 0`) under `IsSaddleWellPosed a D α β`. -/
theorem isInvertible_augmentedForm_of_leftAOrth_apply_zero {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {α β lam : ℝ} (hwp : IsSaddleWellPosed a D α β)
    (hzero : ∀ zt ∈ leftAOrth a D, a zt = 0) (hlam : 0 < lam) :
    (augmentedForm a D lam).IsInvertible := by
  have hker : (augmentedForm a D lam).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hu_apply (v : V) : augmentedForm a D lam u v = 0 := by
      have hu' : augmentedForm a D lam u = 0 := hu; simpa using congr($hu' v)
    obtain ⟨⟨z, zt⟩, hu_eq, -⟩ := existsUnique_decomp_leftAOrth hwp u
    dsimp only at hu_eq
    have hz_ker : z ∈ (aOnKer a D).ker := by
      rw [LinearMap.mem_ker]; ext w; have hw := hu_apply w.1
      rw [augmentedForm_apply, mem_kerD_iff.mp w.2, inner_zero_right, mul_zero, add_zero,
        hu_eq, map_add, add_apply, hzero zt.1 zt.2, zero_apply, add_zero] at hw
      change aOnKer a D z w = 0; rw [aOnKer_apply]; exact hw
    have hz0 : z.1 = 0 :=
      congrArg Subtype.val ((Submodule.eq_bot_iff _).mp hwp.aOnKer_infSup.ker_eq_bot z hz_ker)
    have hu_zt : u = zt.1 := by rw [hu_eq, hz0, zero_add]
    have hDzt_sq : ‖D zt.1‖ ^ 2 = 0 := by
      have hzt_eq := hu_apply zt.1
      rw [hu_zt, augmentedForm_apply, hzero zt.1 zt.2, zero_apply, zero_add,
        real_inner_self_eq_norm_sq] at hzt_eq
      exact (mul_eq_zero.mp hzt_eq).resolve_left hlam.ne'
    have hzt_ker : zt.1 ∈ kerD D :=
      mem_kerD_iff.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hDzt_sq))
    have hzt0 : zt.1 = 0 :=
      (Submodule.eq_bot_iff _).mp (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) _ ⟨hzt_ker, zt.2⟩
    rw [hu_zt, hzt0]
  have hrange : (augmentedForm a D lam).range = ⊤ := by
    rw [Submodule.eq_top_iff']; intro F
    obtain ⟨z, hz_eq, -⟩ := (aOnKer a D).existsUnique_of_satisfiesInfSupWith hwp.aOnKer_infSup
      hwp.aOnKer_adjointNondegenerate (F.comp (kerD D).subtypeL)
    let Dright := DRightEquiv hwp
    let ℓ : StrongDual ℝ Q :=
      lam⁻¹ • (F.comp ((rightAOrth a D).subtypeL.comp Dright.symm.toContinuousLinearMap))
    let q₀ : Q := (InnerProductSpace.toDual ℝ Q).symm ℓ
    obtain ⟨zt, hDzt⟩ := (D_bijective_leftAOrth hwp).2 q₀
    have hDzt' : D zt.1 = q₀ := hDzt
    refine ⟨z.1 + zt.1, ?_⟩; ext v
    obtain ⟨⟨w, wh⟩, hv_eq, -⟩ := existsUnique_decomp_rightAOrth hwp v
    dsimp only at hv_eq
    have hsum (x : V) : augmentedForm a D lam (z.1 + zt.1) x = a z.1 x + lam * ⟪q₀, D x⟫_ℝ := by
      rw [augmentedForm_apply, map_add, add_apply, hzero zt.1 zt.2, zero_apply, add_zero,
        D_eq_of_mem_kerD z.2 rfl, hDzt']
    have hw_part : augmentedForm a D lam (z.1 + zt.1) w.1 = F w.1 := by
      rw [hsum, mem_kerD_iff.mp w.2, inner_zero_right, mul_zero, add_zero, ← aOnKer_apply]
      exact hz_eq w
    have hwh_part : augmentedForm a D lam (z.1 + zt.1) wh.1 = F wh.1 := by
      have hDwh : Dright wh = D wh.1 := rfl
      rw [hsum, (mem_rightAOrth_iff.mp wh.2) z.1 z.2, zero_add, InnerProductSpace.toDual_symm_apply]
      change lam * (lam⁻¹ * F (Dright.symm (D wh.1)).1) = F wh.1
      rw [← hDwh, ContinuousLinearEquiv.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hlam.ne',
        one_mul]
    calc augmentedForm a D lam (z.1 + zt.1) v
        = augmentedForm a D lam (z.1 + zt.1) w.1 + augmentedForm a D lam (z.1 + zt.1) wh.1 := by
            rw [hv_eq]; exact (augmentedForm a D lam (z.1 + zt.1)).map_add w.1 wh.1
      _ = F w.1 + F wh.1 := by rw [hw_part, hwh_part]
      _ = F v := (hv_eq ▸ F.map_add w.1 wh.1).symm
  exact ⟨ContinuousLinearEquiv.ofBijective (augmentedForm a D lam) hker hrange, rfl⟩

end AugmentedFormInvertibility

section DecoupledSolver

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Canonical primal solution `(augmentedForm a D lam).inverse (F + lam • (G.comp D))` of the
decoupled penalized problem with penalty weight `lam`. -/
def decoupledPenalizedPrimal (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) : V :=
  (augmentedForm a D lam).inverse (F + lam • (G.comp D))
/-- Definitional unfolding of `decoupledPenalizedPrimal`. -/
lemma decoupledPenalizedPrimal_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (lam : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    decoupledPenalizedPrimal a D lam F G =
      (augmentedForm a D lam).inverse (F + lam • (G.comp D)) := by rfl
/-- When `augmentedForm a D lam` is invertible, `decoupledPenalizedPrimal a D lam F G` satisfies
the decoupled primal variational equation for every test vector `v : V`. -/
theorem augmentedForm_decoupledPenalizedPrimal {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {lam : ℝ} (hinv : (augmentedForm a D lam).IsInvertible)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (v : V) :
    augmentedForm a D lam (decoupledPenalizedPrimal a D lam F G) v = F v + lam * G (D v) := by
  rw [decoupledPenalizedPrimal_def]
  have heq := hinv.self_apply_inverse (F + lam • (G.comp D)); simpa using congr($heq v)
/-- When `0 < lam` and `augmentedForm a D lam` is invertible, `decoupledPenalizedPrimal` together
with the eliminated multiplier `lam • (D u - R_Q⁻¹ G)` solves the penalized saddle-point problem
with penalty parameter `lam⁻¹`. -/
theorem isPenalizedSolution_decoupledPenalizedPrimal {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {lam : ℝ} (hlam : 0 < lam) (hinv : (augmentedForm a D lam).IsInvertible)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    IsPenalizedSolution a D lam⁻¹ F G (decoupledPenalizedPrimal a D lam F G)
      (lam • (D (decoupledPenalizedPrimal a D lam F G) -
        (InnerProductSpace.toDual ℝ Q).symm G)) := by
  rw [isPenalizedSolution_iff_decoupled (inv_ne_zero hlam.ne'), inv_inv]
  exact ⟨fun v ↦ penalizedForm_inv a D lam ▸ augmentedForm_decoupledPenalizedPrimal hinv F G v, rfl⟩
/-- Uniqueness of the primal component: when `0 < lam` and `augmentedForm a D lam` is invertible,
any solution `(u, p)` of `IsPenalizedSolution a D lam⁻¹ F G u p` has
`u = decoupledPenalizedPrimal a D lam F G`. -/
theorem eq_decoupledPenalizedPrimal_of_isPenalizedSolution {a : V →L[ℝ] V →L[ℝ] ℝ}
    {D : V →L[ℝ] Q} {lam : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u : V} {p : Q}
    (hlam : 0 < lam) (hinv : (augmentedForm a D lam).IsInvertible)
    (hsol : IsPenalizedSolution a D lam⁻¹ F G u p) :
    u = decoupledPenalizedPrimal a D lam F G := by
  have hdec := (isPenalizedSolution_iff_decoupled (inv_ne_zero hlam.ne') F G u p).mp hsol
  have happly : augmentedForm a D lam u = F + lam • (G.comp D) := by
    ext v; have hv := hdec.1 v; rw [penalizedForm_inv, inv_inv] at hv; simpa using hv
  rw [decoupledPenalizedPrimal_def, ← happly, hinv.inverse_apply_self]

end DecoupledSolver

end Papers.arxiv_2605_27069
end
