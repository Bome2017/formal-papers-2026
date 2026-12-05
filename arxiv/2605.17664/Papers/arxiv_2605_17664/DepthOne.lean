module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664v2, https://arxiv.org/abs/2605.17664v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.GainAndAdaptiveDepth

/-!
# Depth-One Convergence Theory for Blended Anderson Acceleration (`AAg(1)`)

Exact difference identities, weak dual-space nonlinear residual expansion, intermediate
square-of-sum estimate, and the repaired depth-one convergence theorem for unit-sum constrained
nonlinear-residual Anderson acceleration (`AAg(1)`) applied to the steady Navier–Stokes
Oseen–Picard iteration, together with a finite-dimensional trajectory specialization and a
compiling counterexample demonstrating the necessity of the trilinear continuity constant `M`.
All results are proved under standard Lean axioms.

## Main declarations

- **Depth-one step and difference identities**: `aagConsStep_depth_one`,
  `aagConstrainedResidualComb_depth_one`, `aagConsStep_sub_picard_curr_depth_one`,
  `aagConsStep_sub_picard_prev_depth_one`, `nsNonlinearResidual_aagConsStep_depth_one`.
- **Intermediate estimate and repaired depth-one convergence theorem**:
  `dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_comb_add_sq`,
  `dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_theta`,
  `dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_gamma`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le`.
- **Sharpness counterexample**: `exists_counterexample_depthOne_without_M`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664v2`, Section 3.1):
  - Eqs. (21)–(22): `aagConsStep_sub_picard_curr_depth_one`,
    `aagConsStep_sub_picard_prev_depth_one`.
  - Weak `V'` residual identity: `nsNonlinearResidual_aagConsStep_depth_one`.
  - Intermediate square-of-sum bound:
    `dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_comb_add_sq`.
  - Theorem 3.1:
    `dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_theta`,
    `dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_gamma`,
    `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

/-! ### Depth-one difference and weak residual identities -/

section DepthOneIdentities

private theorem sum_fin_min_one_add_one {G : Type*} [AddCommMonoid G] {k : ℕ} (hk : 1 ≤ k)
    (f : Fin (min k 1 + 1) → G) :
    ∑ j : Fin (min k 1 + 1), f j = f 0 + f (Fin.last (min k 1)) := by
  have hmin : min k 1 = 1 := Nat.min_eq_right hk
  rw [Fin.sum_univ_succ]
  have h0 : Finset.univ = ({⟨0, by omega⟩} : Finset (Fin (min k 1))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
  rw [h0, Finset.sum_singleton,
    show (⟨0, by omega⟩ : Fin (min k 1)).succ = Fin.last (min k 1) from Fin.ext (by simp [hmin])]

private theorem isAffineWeight_depth_one_add {k : ℕ} (hk : 1 ≤ k)
    {α : Fin (min k 1 + 1) → ℝ} (hα : IsAffineWeight α) :
    α 0 + α (Fin.last (min k 1)) = 1 := by
  rwa [isAffineWeight_iff, sum_fin_min_one_add_one hk] at hα

/-- Expansion of the constrained `AAg(1)` iterate update at step `k ≥ 1` as
`α 0 • q (u k) + α (Fin.last (min k 1)) • q (u (k - 1))`. -/
theorem aagConsStep_depth_one {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E → E) (u : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (α : Fin (min k 1 + 1) → ℝ) :
    aagConsStep q u 1 k α = α 0 • q (u k) + α (Fin.last (min k 1)) • q (u (k - 1)) := by
  have hmin : min k 1 = 1 := Nat.min_eq_right hk
  rw [aagConsStep_apply, sum_fin_min_one_add_one hk]; simp [hmin]

/-- Expansion of the constrained `AAg(1)` residual combination at step `k ≥ 1` as
`α 0 • g (q (u k)) + α (Fin.last (min k 1)) • g (q (u (k - 1)))`. -/
theorem aagConstrainedResidualComb_depth_one {E G : Type*} [AddCommGroup G] [Module ℝ G]
    (g : E → G) (q : E → E) (u : ℕ → E) {k : ℕ} (hk : 1 ≤ k) (α : Fin (min k 1 + 1) → ℝ) :
    aagConstrainedResidualComb g q u 1 k α =
      α 0 • g (q (u k)) + α (Fin.last (min k 1)) • g (q (u (k - 1))) := by
  have hmin : min k 1 = 1 := Nat.min_eq_right hk
  rw [aagConstrainedResidualComb_apply, sum_fin_min_one_add_one hk]; simp [hmin]

/-- Depth-one difference identity relative to the current Picard update: for `1 ≤ k` and unit-sum
weights `α`, `u_{k+1} - q (u k) = -(α (Fin.last (min k 1))) • (q (u k) - q (u (k - 1)))`. -/
theorem aagConsStep_sub_picard_curr_depth_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) {k : ℕ} (hk : 1 ≤ k) {α : Fin (min k 1 + 1) → ℝ}
    (hα : IsAffineWeight α) :
    aagConsStep q u 1 k α - q (u k) =
      -(α (Fin.last (min k 1))) • (q (u k) - q (u (k - 1))) := by
  have h0 : α 0 = 1 - α (Fin.last (min k 1)) := by linarith [isAffineWeight_depth_one_add hk hα]
  rw [aagConsStep_depth_one q u hk α, h0, sub_smul, one_smul, neg_smul, smul_sub]; abel

/-- Depth-one difference identity relative to the previous Picard update: for `1 ≤ k` and unit-sum
weights `α`, `u_{k+1} - q (u (k - 1)) = α 0 • (q (u k) - q (u (k - 1)))`. -/
theorem aagConsStep_sub_picard_prev_depth_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) {k : ℕ} (hk : 1 ≤ k) {α : Fin (min k 1 + 1) → ℝ}
    (hα : IsAffineWeight α) :
    aagConsStep q u 1 k α - q (u (k - 1)) = α 0 • (q (u k) - q (u (k - 1))) := by
  have h1 : α (Fin.last (min k 1)) = 1 - α 0 := by linarith [isAffineWeight_depth_one_add hk hα]
  rw [aagConsStep_depth_one q u hk α, h1, sub_smul, one_smul, smul_sub]; abel

/-- Exact dual-space nonlinear residual identity for constrained `AAg(1)`: for `1 ≤ k` and
unit-sum weights `α`, `g (u_{k+1})` equals the affine residual combination minus
`(α (Fin.last (min k 1)) * α 0) • b* (ũ_{k+1} - ũ_k) (ũ_{k+1} - ũ_k)`. -/
theorem nsNonlinearResidual_aagConsStep_depth_one {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (q : Vh → Vh) (u : ℕ → Vh) {k : ℕ} (hk : 1 ≤ k)
    {α : Fin (min k 1 + 1) → ℝ} (hα : IsAffineWeight α) :
    nsNonlinearResidual A bStar ν f (aagConsStep q u 1 k α) =
      aagConstrainedResidualComb (nsNonlinearResidual A bStar ν f) q u 1 k α -
        (α (Fin.last (min k 1)) * α 0) •
          bStar (q (u k) - q (u (k - 1))) (q (u k) - q (u (k - 1))) := by
  set uNext := aagConsStep q u 1 k α; set uCurr := q (u k); set uPrev := q (u (k - 1))
  set α₀ := α 0; set α₁ := α (Fin.last (min k 1))
  have hsum : α₀ + α₁ = 1 := isAffineWeight_depth_one_add hk hα
  have huNext : uNext = α₀ • uCurr + α₁ • uPrev := aagConsStep_depth_one q u hk α
  have hsubCurr := aagConsStep_sub_picard_curr_depth_one q u hk hα
  have hsubPrev := aagConsStep_sub_picard_prev_depth_one q u hk hα
  have huNextCurr : uNext = uCurr + (uNext - uCurr) := by abel
  have huNextPrev : uNext = uPrev + (uNext - uPrev) := by abel
  ext χ
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    aagConstrainedResidualComb_depth_one _ q u hk α, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    nsNonlinearResidual_apply, nsNonlinearResidual_apply, nsNonlinearResidual_apply]
  have hA_exp : A uNext χ = α₀ * A uCurr χ + α₁ * A uPrev χ := by
    rw [huNext, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have hb_first : bStar uNext uNext χ =
      α₀ * bStar uCurr uNext χ + α₁ * bStar uPrev uNext χ := by
    rw [show bStar uNext = bStar (α₀ • uCurr + α₁ • uPrev) from congrArg bStar huNext]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hb_c : bStar uCurr uNext χ =
      bStar uCurr uCurr χ - α₁ * bStar uCurr (uCurr - uPrev) χ := by
    rw [show bStar uCurr uNext = bStar uCurr (uCurr + (uNext - uCurr)) from
      congrArg (bStar uCurr) huNextCurr, map_add, LinearMap.add_apply, hsubCurr, map_smul,
      LinearMap.smul_apply, smul_eq_mul]; ring
  have hb_p : bStar uPrev uNext χ =
      bStar uPrev uPrev χ + α₀ * bStar uPrev (uCurr - uPrev) χ := by
    rw [show bStar uPrev uNext = bStar uPrev (uPrev + (uNext - uPrev)) from
      congrArg (bStar uPrev) huNextPrev, map_add, LinearMap.add_apply, hsubPrev, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  have hb_diff : bStar (uCurr - uPrev) (uCurr - uPrev) χ =
      bStar uCurr (uCurr - uPrev) χ - bStar uPrev (uCurr - uPrev) χ := by
    rw [show bStar (uCurr - uPrev) = bStar uCurr - bStar uPrev from map_sub bStar uCurr uPrev]
    rfl
  have hf_exp : f χ = α₀ * f χ + α₁ * f χ := by
    calc f χ = (α₀ + α₁) * f χ := by rw [hsum, one_mul]
      _ = α₀ * f χ + α₁ * f χ := add_mul _ _ _
  rw [hA_exp, hb_first, hb_c, hb_p, hb_diff]; conv_lhs => rw [hf_exp]
  ring

end DepthOneIdentities

/-! ### Intermediate square-of-sum estimate and repaired depth-one convergence theorem -/

section DepthOneConvergence

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

private theorem two_mul_quad_rem_le {M ν κ αBar a b : ℝ} (hM : 0 ≤ M) :
    M * αBar ^ 2 * κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) * (a + b) ^ 2 ≤
      2 * M * αBar ^ 2 * κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) * (a ^ 2 + b ^ 2) := by
  have hcoeff : 0 ≤ M * αBar ^ 2 * κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) := by positivity
  have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  exact (mul_le_mul_of_nonneg_left hsq hcoeff).trans_eq (by ring)

/-- Intermediate depth-one residual estimate in terms of the minimized residual combination and
the squared sum of the two previous dual residual norms, including the trilinear factor `M`. -/
theorem dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_comb_add_sq
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hκ : oseenKappa M ν F < 1)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    {q : Vh → Vh} {u : ℕ → Vh} {k : ℕ} (hk : 1 ≤ k) {α : Fin (min k 1 + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A (nsNonlinearResidual A bStar ν f) q u 1 k α)
    (hαBar : ∀ j : Fin (min k 1 + 1), |α j| ≤ αBar)
    (hstepCurr : IsOseenPicardStep A bStar ν f (u k) (q (u k)))
    (hstepPrev : IsOseenPicardStep A bStar ν f (u (k - 1)) (q (u (k - 1))))
    (hskewCurr : ∀ w : Vh, bStar (u k) w w = 0)
    (hskewPrev : ∀ w : Vh, bStar (u (k - 1)) w w = 0)
    (hqPrev : formNorm A (q (u (k - 1))) ≤ ν⁻¹ * F) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (aagConsStep q u 1 k α)) ≤
      dualFormNorm A (aagConstrainedResidualComb (nsNonlinearResidual A bStar ν f) q u 1 k α) +
        M * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1)))) ^ 2 := by
  set g := nsNonlinearResidual A bStar ν f; set κ := oseenKappa M ν F
  set eTilde := q (u k) - q (u (k - 1)); set i1 : Fin (min k 1 + 1) := Fin.last (min k 1)
  have heq : g (aagConsStep q u 1 k α) =
      aagConstrainedResidualComb g q u 1 k α - (α i1 * α 0) • bStar eTilde eTilde :=
    nsNonlinearResidual_aagConsStep_depth_one A bStar ν f q u hk hα.isAffineWeight
  rw [heq]
  have hcomb_bdd :
      ∃ C : ℝ, ∀ χ : Vh, |aagConstrainedResidualComb g q u 1 k α χ| ≤ C * formNorm A χ := by
    simpa only [aagConstrainedResidualComb_apply] using dualFormNorm_bddAbove_sum fun j _ ↦
      dualFormNorm_bddAbove_smul (α j) (nsNonlinearResidual_bddAbove hA hbBound hf _)
  have hb_bdd : ∃ C : ℝ, ∀ χ : Vh, |((α i1 * α 0) • bStar eTilde eTilde) χ| ≤
      C * formNorm A χ := dualFormNorm_bddAbove_smul (α i1 * α 0)
    ⟨M * formNorm A eTilde * formNorm A eTilde, fun χ ↦ hbBound eTilde eTilde χ⟩
  have htri := dualFormNorm_sub_le hcomb_bdd hb_bdd
  have hF : 0 ≤ F :=
    (mul_nonneg_iff_of_pos_left (inv_pos.mpr hν)).mp ((formNorm_nonneg A _).trans hqPrev)
  have hκ0 : 0 ≤ κ := oseenKappa_nonneg hM hF; have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  have hαBar0 : 0 ≤ αBar := (abs_nonneg (α 0)).trans (hαBar 0)
  have hα_prod : |α i1 * α 0| ≤ αBar ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hαBar i1) (hαBar 0) (abs_nonneg _) hαBar0
  have heTilde_diff :=
    formNorm_picardStep_diff_le hA hν hM hskewCurr hbBound hqPrev hstepCurr hstepPrev
  have he_diff := formNorm_sub_le_of_nsNonlinearResidual hA hν hM hκ hbBound hf
    hskewCurr (hskewPrev _) hqPrev hstepCurr hstepPrev
  have heTilde_bound : formNorm A eTilde ≤
      κ * (ν⁻¹ / (1 - κ)) * (dualFormNorm A (g (u k)) + dualFormNorm A (g (u (k - 1)))) :=
    heTilde_diff.trans ((mul_le_mul_of_nonneg_left he_diff hκ0).trans_eq (mul_assoc _ _ _).symm)
  have heTilde_sq : formNorm A eTilde ^ 2 ≤ κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) *
      (dualFormNorm A (g (u k)) + dualFormNorm A (g (u (k - 1)))) ^ 2 := by
    refine (pow_le_pow_left₀ (formNorm_nonneg A eTilde) heTilde_bound 2).trans_eq ?_
    rw [mul_pow, mul_pow, div_pow, inv_pow]; field_simp [hν.ne', h1κ.ne']
  have hb_norm : dualFormNorm A (bStar eTilde eTilde) ≤ M * formNorm A eTilde ^ 2 :=
    (dualFormNorm_bStar_le hM hbBound eTilde eTilde).trans_eq (by ring)
  have hrem : dualFormNorm A ((α i1 * α 0) • bStar eTilde eTilde) ≤
      M * αBar ^ 2 * κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) *
        (dualFormNorm A (g (u k)) + dualFormNorm A (g (u (k - 1)))) ^ 2 := by
    rw [dualFormNorm_smul]
    calc |α i1 * α 0| * dualFormNorm A (bStar eTilde eTilde)
        ≤ αBar ^ 2 * (M * formNorm A eTilde ^ 2) :=
          mul_le_mul hα_prod hb_norm (dualFormNorm_nonneg A _) (sq_nonneg αBar)
      _ ≤ αBar ^ 2 * (M * (κ ^ 2 / (ν ^ 2 * (1 - κ) ^ 2) *
            (dualFormNorm A (g (u k)) + dualFormNorm A (g (u (k - 1)))) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heTilde_sq hM) (sq_nonneg αBar)
      _ = _ := by ring
  exact htri.trans (add_le_add_right hrem _)

/-- Repaired depth-one convergence bound in terms of the optimization gain `aagTheta` and the
Picard contraction factor `oseenKappa`, including the trilinear continuity constant `M` and an
explicit weight bound `|α j| ≤ αBar`. -/
theorem dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_theta
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hκ : oseenKappa M ν F < 1)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    {q : Vh → Vh} {u : ℕ → Vh} {k : ℕ} (hk : 1 ≤ k) {α : Fin (min k 1 + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A (nsNonlinearResidual A bStar ν f) q u 1 k α)
    (hαBar : ∀ j : Fin (min k 1 + 1), |α j| ≤ αBar)
    (hstepCurr : IsOseenPicardStep A bStar ν f (u k) (q (u k)))
    (hstepPrev : IsOseenPicardStep A bStar ν f (u (k - 1)) (q (u (k - 1))))
    (hskewCurr : ∀ w : Vh, bStar (u k) w w = 0)
    (hskewPrev : ∀ w : Vh, bStar (u (k - 1)) w w = 0)
    (hqCurr : formNorm A (q (u k)) ≤ ν⁻¹ * F) (hqPrev : formNorm A (q (u (k - 1))) ≤ ν⁻¹ * F) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (aagConsStep q u 1 k α)) ≤
      aagTheta A (nsNonlinearResidual A bStar ν f) q u 1 k α * oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
        2 * M * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1))) ^ 2) := by
  have hbase := dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_comb_add_sq
    hA hν hM hκ hbBound hf hk hα hαBar hstepCurr hstepPrev hskewCurr hskewPrev hqPrev
  have hpic := dualFormNorm_nsNonlinearResidual_picardStep_le hA hν hM hbBound hf
    (hskewCurr _) hqCurr hstepCurr
  have hlin : dualFormNorm A (aagConstrainedResidualComb
        (nsNonlinearResidual A bStar ν f) q u 1 k α) ≤
      aagTheta A (nsNonlinearResidual A bStar ν f) q u 1 k α * oseenKappa M ν F *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) := by
    rw [hα.dualFormNorm_aagConstrainedResidualComb_eq_aagTheta_mul]
    exact (mul_le_mul_of_nonneg_left hpic (aagTheta_nonneg _ _ _ _ _ _ _)).trans_eq
      (mul_assoc _ _ _).symm
  exact hbase.trans (add_le_add hlin (two_mul_quad_rem_le hM))

/-- Repaired depth-one convergence bound in terms of the sharp linear rate predictor `aagGamma`,
including the trilinear continuity constant `M` and an explicit weight bound `|α j| ≤ αBar`. -/
theorem dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_gamma
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hκ : oseenKappa M ν F < 1)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    {q : Vh → Vh} {u : ℕ → Vh} {k : ℕ} (hk : 1 ≤ k) {α : Fin (min k 1 + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A (nsNonlinearResidual A bStar ν f) q u 1 k α)
    (hαBar : ∀ j : Fin (min k 1 + 1), |α j| ≤ αBar)
    (hstepCurr : IsOseenPicardStep A bStar ν f (u k) (q (u k)))
    (hstepPrev : IsOseenPicardStep A bStar ν f (u (k - 1)) (q (u (k - 1))))
    (hskewCurr : ∀ w : Vh, bStar (u k) w w = 0)
    (hskewPrev : ∀ w : Vh, bStar (u (k - 1)) w w = 0)
    (hqCurr : formNorm A (q (u k)) ≤ ν⁻¹ * F) (hqPrev : formNorm A (q (u (k - 1))) ≤ ν⁻¹ * F) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (aagConsStep q u 1 k α)) ≤
      aagGamma A (nsNonlinearResidual A bStar ν f) q u 1 k α *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
        2 * M * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1))) ^ 2) := by
  have hbase := dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_comb_add_sq
    hA hν hM hκ hbBound hf hk hα hαBar hstepCurr hstepPrev hskewCurr hskewPrev hqPrev
  have hpic := dualFormNorm_nsNonlinearResidual_picardStep_le hA hν hM hbBound hf
    (hskewCurr _) hqCurr hstepCurr
  have hcomb := (hα.dualFormNorm_aagConstrainedResidualComb_le_min hpic).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (dualFormNorm_nonneg A _))
  exact hbase.trans (add_le_add hcomb (two_mul_quad_rem_le hM))

/-- Trajectory specialization of the repaired depth-one convergence bounds for `1 < k` on a
finite-dimensional velocity space with `q = oseenPicardMap hA hν hskew f`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_depth_one_le
    [FiniteDimensional ℝ Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hκ : oseenKappa M ν (dualFormNorm A f) < 1)
    {u : ℕ → Vh} {α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f)
      (oseenPicardMap hA hν hskew f) 1 u α)
    {k : ℕ} (hk : 1 < k) {αBar : ℝ} (hαBar : ∀ j : Fin (min k 1 + 1), |α k j| ≤ αBar) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
        aagTheta A (nsNonlinearResidual A bStar ν f)
            (oseenPicardMap hA hν hskew f) u 1 k (α k) *
          oseenKappa M ν (dualFormNorm A f) *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
        2 * M * αBar ^ 2 * oseenKappa M ν (dualFormNorm A f) ^ 2 /
          (ν ^ 2 * (1 - oseenKappa M ν (dualFormNorm A f)) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1))) ^ 2) ∧
      dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
        aagGamma A (nsNonlinearResidual A bStar ν f)
            (oseenPicardMap hA hν hskew f) u 1 k (α k) *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
        2 * M * αBar ^ 2 * oseenKappa M ν (dualFormNorm A f) ^ 2 /
          (ν ^ 2 * (1 - oseenKappa M ν (dualFormNorm A f)) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 1))) ^ 2) := by
  have hf := abs_apply_le_dualFormNorm_mul_of_finiteDimensional hA f
  have hstepCurr := oseenPicardMap_spec hA hν hskew f (u k)
  have hstepPrev := oseenPicardMap_spec hA hν hskew f (u (k - 1))
  have hqCurr := formNorm_oseenPicardMap_le hA hν hskew f (u k)
  have hqPrev := formNorm_oseenPicardMap_le hA hν hskew f (u (k - 1))
  rw [isAAgConsDualTrajectory_iff] at hu; obtain ⟨hmin, hstep⟩ := hu k; rw [hstep]
  exact ⟨dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_theta hA hν hM hκ hbBound hf
      hk.le hmin hαBar hstepCurr hstepPrev (hskew (u k)) (hskew (u (k - 1))) hqCurr hqPrev,
    dualFormNorm_nsNonlinearResidual_aagConsStep_depth_one_le_gamma hA hν hM hκ hbBound hf
      hk.le hmin hαBar hstepCurr hstepPrev (hskew (u k)) (hskew (u (k - 1))) hqCurr hqPrev⟩

end DepthOneConvergence

/-! ### Compiling counterexample without trilinear continuity factor `M` -/

section Counterexample

private def ceA : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

private theorem ceA_apply (x y : Fin 2 → ℝ) : ceA x y = x 0 * y 0 + x 1 * y 1 := rfl

private theorem ceA_isInnerProductForm : IsInnerProductForm ceA := by
  refine ⟨fun x y ↦ by rw [ceA_apply, ceA_apply]; ring, fun x hx ↦ ?_⟩
  rw [ceA_apply]; by_contra hle; push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  apply hx; ext i; fin_cases i <;> assumption

private theorem ceFormNorm_eq (x : Fin 2 → ℝ) :
    formNorm ceA x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [formNorm_def, ceA_apply]; congr 1; ring

private theorem ceDualFormNorm_eq (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    dualFormNorm ceA φ = Real.sqrt (φ ![1, 0] ^ 2 + φ ![0, 1] ^ 2) := by
  have hrepr : ceA ![φ ![1, 0], φ ![0, 1]] = φ := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [ceA_apply]; conv_rhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  conv_lhs => rw [← hrepr, dualFormNorm_apply_left ceA_isInnerProductForm]
  rw [ceFormNorm_eq]; simp

private def ceBStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ { toFun := fun w ↦ 100 * u 0 * (-v 1 * w 0 + v 0 * w 1)
                 map_add' := fun _ _ ↦ by simp; ring
                 map_smul' := fun _ _ ↦ by simp; ring })
    (fun _ _ _ ↦ by ext _; simp; ring) (fun _ _ _ ↦ by ext _; simp; ring)
    (fun _ _ _ ↦ by ext _; simp; ring) (fun _ _ _ ↦ by ext _; simp; ring)

private theorem ceBStar_apply (u v w : Fin 2 → ℝ) :
    ceBStar u v w = 100 * u 0 * (-v 1 * w 0 + v 0 * w 1) := rfl

private theorem ceBStar_skew (u v : Fin 2 → ℝ) : ceBStar u v v = 0 := by rw [ceBStar_apply]; ring

private theorem ceBStar_bound (x y z : Fin 2 → ℝ) :
    |ceBStar x y z| ≤ 100 * formNorm ceA x * formNorm ceA y * formNorm ceA z := by
  rw [ceBStar_apply, ceFormNorm_eq, ceFormNorm_eq, ceFormNorm_eq]
  have hx : x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hyz : (-y 1 * z 0 + y 0 * z 1) ^ 2 ≤ (y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
    nlinarith [sq_nonneg (y 0 * z 0 + y 1 * z 1)]
  have hsq : |100 * x 0 * (-y 1 * z 0 + y 0 * z 1)| ^ 2 ≤
      (100 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.sqrt (y 0 ^ 2 + y 1 ^ 2) *
        Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) ^ 2 := by
    simp only [mul_pow, sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hmul := mul_le_mul hx hyz (sq_nonneg _) (by positivity)
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

private def ceF : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun z := (1 / 200 : ℝ) * z 1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

private theorem ceDualFormNorm_ceF : (1 / 200 : ℝ) = dualFormNorm ceA ceF := by
  rw [ceDualFormNorm_eq]
  change (1 / 200 : ℝ) = Real.sqrt (((1 / 200 : ℝ) * 0) ^ 2 + ((1 / 200 : ℝ) * 1) ^ 2)
  rw [show ((1 / 200 : ℝ) * 0) ^ 2 + ((1 / 200 : ℝ) * 1) ^ 2 = (1 / 200 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private def ceQ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  oseenPicardMap ceA_isInnerProductForm one_pos ceBStar_skew ceF

private theorem ceQ_apply (u : Fin 2 → ℝ) :
    ceQ u = ![(1 / 200) * (100 * u 0) / (1 + (100 * u 0) ^ 2),
      (1 / 200) / (1 + (100 * u 0) ^ 2)] := by
  refine (eq_oseenPicardMap_of_isOseenPicardStep ceA_isInnerProductForm one_pos ceBStar_skew
    fun χ ↦ ?_).symm
  have hd : 0 < 1 + (100 * u 0) ^ 2 := by positivity
  change 1 * ceA _ χ + ceBStar u _ χ = ceF χ
  simp only [ceA_apply, ceBStar_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change _ = (1 / 200 : ℝ) * χ 1
  field_simp [hd.ne']; ring

private def ceGVec (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 * (1 - 100 * v 1), v 1 + 100 * v 0 ^ 2 - 1 / 200]

private theorem ceG_eq_ceA_ceGVec (v : Fin 2 → ℝ) :
    nsNonlinearResidual ceA ceBStar 1 ceF v = ceA (ceGVec v) := by
  refine LinearMap.ext fun χ ↦ ?_
  rw [nsNonlinearResidual_apply, ceA_apply, ceBStar_apply, ceA_apply]
  change 1 * _ + _ - (1 / 200 : ℝ) * χ 1 = _
  simp only [ceGVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private theorem ceDualFormNorm_g (v : Fin 2 → ℝ) :
    dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF v) =
      Real.sqrt (ceGVec v 0 ^ 2 + ceGVec v 1 ^ 2) := by
  rw [ceG_eq_ceA_ceGVec, dualFormNorm_apply_left ceA_isInnerProductForm, ceFormNorm_eq]

private theorem ceDualFormNorm_g_sq (v : Fin 2 → ℝ) :
    dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF v) ^ 2 =
      ceGVec v 0 ^ 2 + ceGVec v 1 ^ 2 := by
  rw [ceG_eq_ceA_ceGVec, dualFormNorm_apply_left ceA_isInnerProductForm,
    formNorm_sq ceA_isInnerProductForm, ceA_apply]; ring

private theorem ceDualFormNorm_comb_eq (c₀ c₁ : ℝ) (v₀ v₁ : Fin 2 → ℝ) :
    dualFormNorm ceA (c₀ • nsNonlinearResidual ceA ceBStar 1 ceF v₀ +
        c₁ • nsNonlinearResidual ceA ceBStar 1 ceF v₁) =
      formNorm ceA (c₀ • ceGVec v₀ + c₁ • ceGVec v₁) := by
  rw [ceG_eq_ceA_ceGVec, ceG_eq_ceA_ceGVec]
  have heq : c₀ • ceA (ceGVec v₀) + c₁ • ceA (ceGVec v₁) =
      ceA (c₀ • ceGVec v₀ + c₁ • ceGVec v₁) := by ext χ; simp [map_add, map_smul]
  rw [heq, dualFormNorm_apply_left ceA_isInnerProductForm]

private def ceTwoVecMin (r₀ r₁ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if r₀ = r₁ then ![1, 0]
  else let d := r₀ - r₁; let t := (r₀ 0 * d 0 + r₀ 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2); ![1 - t, t]

private theorem ceTwoVecMin_optimal (r₀ r₁ : Fin 2 → ℝ) {β₀ β₁ : ℝ} (hβ : β₀ + β₁ = 1) :
    formNorm ceA (ceTwoVecMin r₀ r₁ 0 • r₀ + ceTwoVecMin r₀ r₁ 1 • r₁) ^ 2 ≤
      formNorm ceA (β₀ • r₀ + β₁ • r₁) ^ 2 := by
  rw [ceTwoVecMin]; split_ifs with heq
  · have hβ0 : β₀ = 1 - β₁ := by linarith
    simp [heq, hβ0, sub_smul, one_smul]
  · set d := r₀ - r₁
    have hD_pos : 0 < d 0 ^ 2 + d 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
      have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
      exact sub_ne_zero.mpr heq (by ext i; fin_cases i <;> assumption)
    set t := (r₀ 0 * d 0 + r₀ 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2)
    have ht : t * (d 0 ^ 2 + d 1 ^ 2) = r₀ 0 * d 0 + r₀ 1 * d 1 :=
      div_mul_cancel₀ _ hD_pos.ne'
    have hβ0 : β₀ = 1 - β₁ := by linarith
    change formNorm ceA ((1 - t) • r₀ + t • r₁) ^ 2 ≤ formNorm ceA (β₀ • r₀ + β₁ • r₁) ^ 2
    rw [formNorm_sq ceA_isInnerProductForm, formNorm_sq ceA_isInnerProductForm,
      ceA_apply, ceA_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ0]
    have hdiff : ((1 - β₁) * r₀ 0 + β₁ * r₁ 0) * ((1 - β₁) * r₀ 0 + β₁ * r₁ 0) +
          ((1 - β₁) * r₀ 1 + β₁ * r₁ 1) * ((1 - β₁) * r₀ 1 + β₁ * r₁ 1) -
          (((1 - t) * r₀ 0 + t * r₁ 0) * ((1 - t) * r₀ 0 + t * r₁ 0) +
            ((1 - t) * r₀ 1 + t * r₁ 1) * ((1 - t) * r₀ 1 + t * r₁ 1)) =
          ((t - β₁) * d 0) ^ 2 + ((t - β₁) * d 1) ^ 2 -
            2 * (t - β₁) * (t * (d 0 ^ 2 + d 1 ^ 2) - (r₀ 0 * d 0 + r₀ 1 * d 1)) := by
      simp only [d, Pi.sub_apply]; ring
    rw [ht, sub_self, mul_zero, sub_zero] at hdiff
    linarith [sq_nonneg ((t - β₁) * d 0), sq_nonneg ((t - β₁) * d 1)]

private def ceSeqAux : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0 => (![1 / 100, 0], ceQ ![1 / 100, 0])
  | k + 1 =>
    let prev := (ceSeqAux k).1; let curr := (ceSeqAux k).2
    let w := ceTwoVecMin (ceGVec (ceQ curr)) (ceGVec (ceQ prev))
    (curr, w 0 • ceQ curr + w 1 • ceQ prev)

private def ceSeq (k : ℕ) : Fin 2 → ℝ := (ceSeqAux k).1

private theorem ceSeq_succ (k : ℕ) : ceSeq (k + 1) = (ceSeqAux k).2 := by cases k <;> rfl

private theorem ceSeq_add_two (k : ℕ) : ceSeq (k + 2) =
    ceTwoVecMin (ceGVec (ceQ (ceSeq (k + 1)))) (ceGVec (ceQ (ceSeq k))) 0 • ceQ (ceSeq (k + 1)) +
      ceTwoVecMin (ceGVec (ceQ (ceSeq (k + 1)))) (ceGVec (ceQ (ceSeq k))) 1 • ceQ (ceSeq k) := by
  rw [ceSeq_succ (k + 1), ceSeqAux, ← ceSeq_succ k]; rfl

private def ceAlpha : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 =>
    fun j ↦ ceTwoVecMin (ceGVec (ceQ (ceSeq (k + 1)))) (ceGVec (ceQ (ceSeq k))) ⟨j.1, by omega⟩

private theorem ceTraj :
    IsAAgConsDualTrajectory ceA (nsNonlinearResidual ceA ceBStar 1 ceF) ceQ 1 ceSeq ceAlpha := by
  rw [isAAgConsDualTrajectory_iff]; intro k
  cases k with
  | zero =>
    have hj0 : ∀ j : Fin (min 0 1 + 1), j = 0 := fun j ↦
      Fin.ext (by have := j.2; have h0 : min 0 1 = 0 := rfl; rw [Fin.val_zero]; omega)
    rw [isAAgConsDualMinimizer_iff]
    refine ⟨⟨by simp [isAffineWeight_iff, ceAlpha], fun α' hα' ↦ ?_⟩, ?_⟩
    · have hu : Finset.univ = ({0} : Finset (Fin (min 0 1 + 1))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hj0 j
      have hα'_eq : α' = ceAlpha 0 := by
        ext j; rw [hj0 j]; simpa [isAffineWeight_iff, hu, ceAlpha] using hα'
      rw [hα'_eq]
    · rw [ceSeq_succ, ceSeqAux, aagConsStep_apply]; simp [ceAlpha, ceSeq, ceSeqAux]
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_pos k; have hmin : min (k + 1) 1 = 1 := Nat.min_eq_right hk
    set r₀ := ceGVec (ceQ (ceSeq (k + 1))); set r₁ := ceGVec (ceQ (ceSeq k))
    have hsum_w : ceTwoVecMin r₀ r₁ 0 + ceTwoVecMin r₀ r₁ 1 = 1 := by
      rw [ceTwoVecMin]; split_ifs <;> simp
    have h0 : (⟨(0 : Fin (min (k + 1) 1 + 1)).1, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨(Fin.last (min (k + 1) 1)).1, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
    have haff : IsAffineWeight (ceAlpha (k + 1)) := by
      rw [isAffineWeight_iff, sum_fin_min_one_add_one hk]
      simpa only [ceAlpha, h0, h1] using hsum_w
    rw [isAAgConsDualMinimizer_iff]
    refine ⟨⟨haff, fun α' hα' ↦ ?_⟩, ?_⟩
    · rw [aagConstrainedResidualComb_depth_one _ ceQ ceSeq hk,
        aagConstrainedResidualComb_depth_one _ ceQ ceSeq hk,
        ceDualFormNorm_comb_eq, ceDualFormNorm_comb_eq]
      have hsum' := isAffineWeight_depth_one_add hk hα'
      simpa only [ceAlpha, h0, h1, Nat.add_sub_cancel] using ceTwoVecMin_optimal r₀ r₁ hsum'
    · rw [aagConsStep_depth_one ceQ ceSeq hk]
      simpa only [ceAlpha, h0, h1, Nat.add_sub_cancel] using ceSeq_add_two k

private theorem ceSeq_one : ceSeq 1 = ![1 / 400, 1 / 400] := by
  rw [ceSeq_succ, ceSeqAux, ceQ_apply]; ext i; fin_cases i <;> norm_num

private theorem ceSeq_two : ceSeq 2 = ![11 / 12644, 1649 / 316100] := by
  have hq0 : ceQ (ceSeq 0) = ![1 / 400, 1 / 400] := by
    rw [ceQ_apply, ceSeq, ceSeqAux]; ext i; fin_cases i <;> norm_num
  have hq1 : ceQ (ceSeq 1) = ![1 / 850, 2 / 425] := by
    rw [ceQ_apply, ceSeq_one]; ext i; fin_cases i <;> norm_num
  have hgq0 : ceGVec (ceQ (ceSeq 0)) = ![3 / 1600, -3 / 1600] := by
    rw [hq0, ceGVec]; ext i; fin_cases i <;> norm_num
  have hgq1 : ceGVec (ceQ (ceSeq 1)) = ![9 / 14450, -9 / 57800] := by
    rw [hq1, ceGVec]; ext i; fin_cases i <;> norm_num
  have hne : ceGVec (ceQ (ceSeq 1)) ≠ ceGVec (ceQ (ceSeq 0)) := by
    intro h; have h0 := congrFun h 0; rw [hgq1, hgq0] at h0; norm_num at h0
  have hw : ceTwoVecMin (ceGVec (ceQ (ceSeq 1))) (ceGVec (ceQ (ceSeq 0))) =
      ![3893 / 3161, -732 / 3161] := by
    rw [ceTwoVecMin, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hgq1, hgq0]
    ext i; fin_cases i <;> norm_num
  rw [ceSeq_add_two 0, hw, hq1, hq0]; ext i; fin_cases i <;> norm_num

private theorem ceGVec_ceQ_one : ceGVec (ceQ (ceSeq 1)) = ![9 / 14450, -9 / 57800] := by
  rw [ceQ_apply, ceSeq_one, ceGVec]; ext i; fin_cases i <;> norm_num

private theorem ceGVec_ceQ_two : ceGVec (ceQ (ceSeq 2)) =
    ![352688198841 / 1621687719393856, -30683092275 / 1621687719393856] := by
  rw [ceQ_apply, ceSeq_two, ceGVec]; ext i; fin_cases i <;> norm_num

private theorem ceW2 : ceTwoVecMin (ceGVec (ceQ (ceSeq 2))) (ceGVec (ceQ (ceSeq 1))) =
    ![11838656751235160036 / 7914531218297852261,
      -3924125532937307775 / 7914531218297852261] := by
  have hne : ceGVec (ceQ (ceSeq 2)) ≠ ceGVec (ceQ (ceSeq 1)) := by
    intro h; have h0 := congrFun h 0; rw [ceGVec_ceQ_two, ceGVec_ceQ_one] at h0; norm_num at h0
  rw [ceTwoVecMin, ite_eq_right_iff.mpr fun h ↦ absurd h hne, ceGVec_ceQ_two, ceGVec_ceQ_one]
  ext i; fin_cases i <;> norm_num

private theorem ceSeq_three : ceSeq 3 =
    ![8635513180613 / 138245086782495236, 17590465002681617 / 3456127169562380900] := by
  have hq1 : ceQ (ceSeq 1) = ![1 / 850, 2 / 425] := by
    rw [ceQ_apply, ceSeq_one]; ext i; fin_cases i <;> norm_num
  have hq2 : ceQ (ceSeq 2) = ![34771 / 80540368, 9991921 / 2013509200] := by
    rw [ceQ_apply, ceSeq_two]; ext i; fin_cases i <;> norm_num
  rw [ceSeq_add_two 1, ceW2, hq2, hq1]; ext i; fin_cases i <;> norm_num

/-- Concrete two-dimensional contractive steady Navier–Stokes `AAg(1)` trajectory with `M = 100`,
`ν = 1`, `F = 1 / 200`, and `κ = 1 / 2 < 1` at which both depth-one upper bounds fail strictly at
step `k = 2` if the factor `M` is omitted from the quadratic remainder. -/
theorem exists_counterexample_depthOne_without_M :
    ∃ (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (ν M F : ℝ)
      (hA : IsInnerProductForm A) (hν : 0 < ν)
      (hskew : ∀ u v : Fin 2 → ℝ, bStar u v v = 0)
      (u : ℕ → Fin 2 → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ) (αBar : ℝ),
      0 < M ∧
      (∀ x y z : Fin 2 → ℝ, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      (∃ x y z : Fin 2 → ℝ,
        formNorm A x = 1 ∧ formNorm A y = 1 ∧ formNorm A z = 1 ∧ |bStar x y z| = M) ∧
      F = dualFormNorm A f ∧ (∀ χ : Fin 2 → ℝ, |f χ| ≤ F * formNorm A χ) ∧
      oseenKappa M ν F < 1 ∧
      IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f)
        (oseenPicardMap hA hν hskew f) 1 u α ∧
      (∀ j : Fin (min 2 1 + 1), |α 2 j| ≤ αBar) ∧
      aagTheta A (nsNonlinearResidual A bStar ν f)
            (oseenPicardMap hA hν hskew f) u 1 2 (α 2) *
          oseenKappa M ν F * dualFormNorm A (nsNonlinearResidual A bStar ν f (u 2)) +
        2 * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u 2)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u 1)) ^ 2) <
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u 3)) ∧
      aagGamma A (nsNonlinearResidual A bStar ν f)
            (oseenPicardMap hA hν hskew f) u 1 2 (α 2) *
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u 2)) +
        2 * αBar ^ 2 * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
          (dualFormNorm A (nsNonlinearResidual A bStar ν f (u 2)) ^ 2 +
            dualFormNorm A (nsNonlinearResidual A bStar ν f (u 1)) ^ 2) <
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u 3)) := by
  let a0 : ℝ := 11838656751235160036 / 7914531218297852261
  let a1 : ℝ := -3924125532937307775 / 7914531218297852261
  let αBar : ℝ := max |a0| |a1|
  have hbSharp : ∃ x y z : Fin 2 → ℝ,
      formNorm ceA x = 1 ∧ formNorm ceA y = 1 ∧ formNorm ceA z = 1 ∧ |ceBStar x y z| = 100 :=
    ⟨![1, 0], ![1, 0], ![0, 1], by norm_num [ceFormNorm_eq], by norm_num [ceFormNorm_eq],
      by norm_num [ceFormNorm_eq], by norm_num [ceBStar_apply]⟩
  have hfBnd : ∀ χ : Fin 2 → ℝ, |ceF χ| ≤ (1 / 200 : ℝ) * formNorm ceA χ := fun χ ↦ by
    rw [ceDualFormNorm_ceF]
    exact abs_apply_le_dualFormNorm_mul_of_finiteDimensional ceA_isInnerProductForm ceF χ
  refine ⟨ceA, ceBStar, ceF, 1, 100, 1 / 200, ceA_isInnerProductForm, one_pos, ceBStar_skew,
    ceSeq, ceAlpha, αBar, by norm_num, ceBStar_bound, hbSharp, ceDualFormNorm_ceF, hfBnd,
    by norm_num [oseenKappa_def], ceTraj, ?_, ?_, ?_⟩
  · have hα20 : ceAlpha 2 0 = a0 := by simp [ceAlpha, ceW2, a0]
    have hα21 : ceAlpha 2 (Fin.last (min 2 1)) = a1 := by simp [ceAlpha, ceW2, a1]
    intro j; fin_cases j
    · change |ceAlpha 2 0| ≤ αBar; rw [hα20]; exact le_max_left _ _
    · change |ceAlpha 2 (Fin.last (min 2 1))| ≤ αBar; rw [hα21]; exact le_max_right _ _
  all_goals
    rw [show oseenPicardMap ceA_isInnerProductForm one_pos ceBStar_skew ceF = ceQ from rfl]
    have hα20 : ceAlpha 2 0 = a0 := by simp [ceAlpha, ceW2, a0]
    have hα21 : ceAlpha 2 (Fin.last (min 2 1)) = a1 := by simp [ceAlpha, ceW2, a1]
    have hκ_eq : oseenKappa 100 1 (1 / 200) = 1 / 2 := by norm_num [oseenKappa_def]
    have hαBar_eq : αBar = a0 := by
      dsimp only [αBar]; rw [max_eq_left]; norm_num [a0, a1]; norm_num [a0, a1]
    have hgu1_sq : dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 1)) ^ 2 =
        9 / 1280000 := by rw [ceDualFormNorm_g_sq, ceSeq_one, ceGVec]; norm_num
    have hgu2_sq : dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 2)) ^ 2 =
        1032973230249 / 3993539410809640000 := by
      rw [ceDualFormNorm_g_sq, ceSeq_two, ceGVec]; norm_num
    have hgu3_lb : (9511 / 100000000 : ℝ) ≤
        dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 3)) := by
      rw [ceDualFormNorm_g, ceSeq_three, ceGVec]; exact Real.le_sqrt_of_sq_le (by norm_num)
    have hcomb_ub : dualFormNorm ceA (aagConstrainedResidualComb
          (nsNonlinearResidual ceA ceBStar 1 ceF) ceQ ceSeq 1 2 (ceAlpha 2)) ≤
        (2581 / 50000000 : ℝ) := by
      rw [aagConstrainedResidualComb_depth_one _ ceQ ceSeq (by omega), hα20, hα21,
        ceDualFormNorm_comb_eq, ceFormNorm_eq, ceGVec_ceQ_two, ceGVec_ceQ_one]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [a0, a1]⟩
    have hgu2_pos : 0 < dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 2)) := by
      rw [ceDualFormNorm_g, ceSeq_two, ceGVec]; exact Real.sqrt_pos.mpr (by norm_num)
  · have hgqu2_lb : (2183 / 10000000 : ℝ) ≤
        dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceQ (ceSeq 2))) := by
      rw [ceDualFormNorm_g, ceGVec_ceQ_two]; exact Real.le_sqrt_of_sq_le (by norm_num)
    have hgu2_ub : dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 2)) ≤
        (50859 / 100000000 : ℝ) := by
      rw [ceDualFormNorm_g, ceSeq_two, ceGVec]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hθ_ub : aagTheta ceA (nsNonlinearResidual ceA ceBStar 1 ceF) ceQ ceSeq 1 2 (ceAlpha 2) ≤
        (2581 / 50000000 : ℝ) / (2183 / 10000000 : ℝ) := by
      rw [aagTheta_def]; exact div_le_div₀ (by norm_num) hcomb_ub (by norm_num) hgqu2_lb
    have hlin_ub :
        aagTheta ceA (nsNonlinearResidual ceA ceBStar 1 ceF) ceQ ceSeq 1 2 (ceAlpha 2) *
          (1 / 2 : ℝ) * dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 2)) ≤
        ((2581 / 50000000 : ℝ) / (2183 / 10000000 : ℝ)) * (1 / 2 : ℝ) *
          (50859 / 100000000 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hθ_ub (by norm_num)) hgu2_ub
        hgu2_pos.le (by positivity)
    rw [hκ_eq, hαBar_eq, hgu2_sq, hgu1_sq]
    linarith [show ((2581 / 50000000 : ℝ) / (2183 / 10000000 : ℝ)) * (1 / 2 : ℝ) *
        (50859 / 100000000 : ℝ) +
        2 * a0 ^ 2 * (1 / 2) ^ 2 / (1 ^ 2 * (1 - 1 / 2) ^ 2) *
          (1032973230249 / 3993539410809640000 + 9 / 1280000) <
        (9511 / 100000000 : ℝ) by norm_num [a0]]
  · have hγ_eq :
        aagGamma ceA (nsNonlinearResidual ceA ceBStar 1 ceF) ceQ ceSeq 1 2 (ceAlpha 2) *
            dualFormNorm ceA (nsNonlinearResidual ceA ceBStar 1 ceF (ceSeq 2)) =
          dualFormNorm ceA (aagConstrainedResidualComb
            (nsNonlinearResidual ceA ceBStar 1 ceF) ceQ ceSeq 1 2 (ceAlpha 2)) := by
      rw [aagGamma_def, div_mul_cancel₀ _ hgu2_pos.ne']
    rw [hγ_eq, hκ_eq, hαBar_eq, hgu2_sq, hgu1_sq]
    linarith [show (2581 / 50000000 : ℝ) +
        2 * a0 ^ 2 * (1 / 2) ^ 2 / (1 ^ 2 * (1 - 1 / 2) ^ 2) *
          (1032973230249 / 3993539410809640000 + 9 / 1280000) <
        (9511 / 100000000 : ℝ) by norm_num [a0]]

end Counterexample

end Papers.arxiv_2605_17664

end
