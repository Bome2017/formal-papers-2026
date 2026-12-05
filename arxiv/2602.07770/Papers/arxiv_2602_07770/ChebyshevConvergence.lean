module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.ChebyshevSetting

import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# End-to-End Chebyshev Convergence on Exponential Distance (`Section 5.2`)

Formalization in Lean with standard Lean axioms of the Section 5.2 (`subsec:setting`)
end-to-end convergence and Log-Sum-Exp contrast for `chebyshevTensorSetting` on
`expDistDomain 2 = (-1, 1)^2`:

* `exists_chebyshev_moreauRegMinApprox_convergence`: combines
  `isUniversalSettingSeq_chebyshevTensorSetting` with `ExponentialDistance` to obtain
  `C(closure Ω)` and `L^1(Ω)` gradient convergence, fixed-`ε` `L^∞(Ω_δ)` gradient convergence,
  uniform HJB residual convergence on `marginActiveSet Ω (expDistPhi 2) δ` and pointwise on
  `closure Ω` along the coupled schedule `E₀(m) / ε_m → 0`, and failure of the Log-Sum-Exp
  approximation at `x₀ = (-1 / 2, -1 / 2)` (`-1 / 2 * Real.exp (-5 / 2) < 0`).
* `not_linf_conv_chebyshev_moreau_fixed_eps`: witnesses that fixed-`ε` `L^∞(Ω_δ)` value
  convergence fails for any convergent Chebyshev approximation sequence (`main.tex:1477–1478`).
* `not_tendsto_expDistH_chebyshev_uncoupled_joint`: witnesses that an uncoupled `(ε, m) → (0⁺, ∞)`
  limit without `E₀(m) / ε_m → 0` can fail along diagonal tie points (`main.tex:1480, 1483`).

## Main declarations

* `Papers.«arxiv-2602.07770».exists_chebyshev_moreauRegMinApprox_convergence`
* `Papers.«arxiv-2602.07770».not_linf_conv_chebyshev_moreau_fixed_eps`
* `Papers.«arxiv-2602.07770».not_tendsto_expDistH_chebyshev_uncoupled_joint`

## Source correspondence

Corresponds to Section 5.2 (`subsec:setting`, lines 1455–1512) of
`main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

* `main.tex:1477–1478` claims `W^{1,∞}(Ω_δ)` convergence for fixed `ε ∈ (0, δ / (2 (2d - 1)))`;
  gradient `L^∞(Ω_δ)` convergence holds (`exists_chebyshev_moreauRegMinApprox_convergence`
  conjunct 2), whereas `L^∞(Ω_δ)` value convergence fails by `≥ ε > 0`
  (`not_linf_conv_chebyshev_moreau_fixed_eps`).
* `main.tex:1480, 1483` write the joint limit `ε → 0⁺, m → ∞` via Remark 4.3 (`main.tex:1341`),
  which requires the coupled decay rate `E₀(m) / ε_m → 0`: uncoupled `(ε_m, θ'_m)` sequences
  can converge to `-1 / 2 * exp(-5 / 2) < 0` at `(-1 / 2, -1 / 2)`
  (`not_tendsto_expDistH_chebyshev_uncoupled_joint`).
* `main.tex:1511` prints `-1 / 2 * exp(-5)` at `(-1 / 2, -1 / 2)`, whereas exact evaluation gives
  `-1 / 2 * exp(-5 / 2) < 0` (`exists_chebyshev_moreauRegMinApprox_convergence` conjunct 4).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

private lemma differentiableAt_chebyshevTensorSetting (m : ℕ)
    (θ : (chebyshevTensorSetting m).Θ) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ ((chebyshevTensorSetting m).ξ θ) x := by
  have heq : (chebyshevTensorSetting m).ξ θ = fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (y.ofLp 0) *
          (Polynomial.Chebyshev.T ℝ j.1).eval (y.ofLp 1) :=
    funext (chebyshevTensorSetting_apply m θ)
  rw [heq]
  have hT : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ k).eval t) :=
    fun k ↦ by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        (Polynomial.Chebyshev.T ℝ k).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        θ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (y.ofLp 0) *
          (Polynomial.Chebyshev.T ℝ j.1).eval (y.ofLp 1)) := by
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    exact (contDiff_const.mul ((hT i.1).comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)).mul
        ((hT j.1).comp
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  exact (hcd.differentiable (by simp)) x

/-- **Section 5.2 (`subsec:setting`) end-to-end Chebyshev convergence & Log-Sum-Exp contrast**:
there exist Chebyshev parameter sequences `θ m : Fin 4 → (chebyshevTensorSetting m).Θ`
approximating the 2D exponential distance components `expDistPhi 2` in `C²(closure Ω)` such that:
1. For every `ε_seq → 0⁺`, `moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m)` converges
   to `expDistEnv 2` in `C(closure Ω)` and its gradient converges in `L^1(Ω)` (`ℝ≥0∞`,
   `main.tex:1476`).
2. For every `δ > 0` and fixed `0 < ε` with `3 * ε ≤ δ / 2`,
   `∇ (moreauRegMinApprox chebyshevTensorSetting m ε (θ m))` converges to `∇ (expDistEnv 2)` in
   `L^∞(Ω_δ)` (`ℝ≥0∞`, `main.tex:1477–1478`; value convergence fails for fixed `ε`, see
   `not_linf_conv_chebyshev_moreau_fixed_eps`).
3. Along the coupled schedule `ε_seq m = max (1 / (m + 1)) √(E₀ m) → 0⁺` (`E₀(m) / ε_m → 0`),
   the HJB residual converges uniformly to `0` on all of `marginActiveSet Ω (expDistPhi 2) δ` for
   every `δ > 0` (`main.tex:1480`) and pointwise to `0` at every `x ∈ closure Ω`
   (`main.tex:1483–1485`).
4. At `x₀ = (-1 / 2, -1 / 2)`, along `ε_lse m = max (1 / (m + 1)) √|ξ(θ m 0) - ξ(θ m 1)| → 0⁺`,
   the Log-Sum-Exp Hamiltonian converges to `-1 / 2 * Real.exp (-5 / 2) < 0` (`main.tex:1511`). -/
theorem exists_chebyshev_moreauRegMinApprox_convergence :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := expDistDomain 2
    ∃ θ : ∀ m : ℕ, Fin 4 → (chebyshevTensorSetting m).Θ,
      (∀ (ε_seq : ℕ → ℝ), Tendsto ε_seq atTop (𝓝[>] 0) →
        Tendsto (fun m ↦
          sSup ((fun x ↦
            |moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m) x - expDistEnv 2 x|) ''
              closure Ω)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦
          eLpNorm (fun x ↦ ∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m)) x -
            ∇ (expDistEnv 2) x) 1 (volume.restrict Ω)) atTop (𝓝 0)) ∧
      (∀ {δ ε : ℝ}, 0 < δ → 0 < ε → 3 * ε ≤ δ / 2 →
        Tendsto (fun m ↦
          eLpNorm (fun x ↦ ∇ (moreauRegMinApprox chebyshevTensorSetting m ε (θ m)) x -
            ∇ (expDistEnv 2) x) ⊤
            (volume.restrict (marginActiveSet Ω (expDistPhi 2) δ))) atTop (𝓝 0)) ∧
      (∃ ε_seq : ℕ → ℝ, (∀ m, 0 < ε_seq m) ∧ Tendsto ε_seq atTop (𝓝[>] 0) ∧
        (∀ {δ : ℝ}, 0 < δ →
          TendstoUniformlyOn
            (fun m x ↦ expDistH
              (∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m)) x)
              (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m) x))
            (fun _ ↦ (0 : ℝ)) atTop
            (marginActiveSet Ω (expDistPhi 2) δ)) ∧
        (∀ x ∈ closure Ω,
          Tendsto (fun m ↦ expDistH
            (∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m)) x)
            (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m) x))
            atTop (𝓝 0))) ∧
      (∃ ε_lse : ℕ → ℝ, (∀ m, 0 < ε_lse m) ∧ Tendsto ε_lse atTop (𝓝 0) ∧
        let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
        Tendsto (fun m ↦ expDistH
          (∇ (logSumExpApprox chebyshevTensorSetting m (ε_lse m) (θ m)) x₀)
          (logSumExpApprox chebyshevTensorSetting m (ε_lse m) (θ m) x₀))
          atTop (𝓝 (-1 / 2 * Real.exp (-5 / 2))) ∧ -1 / 2 * Real.exp (-5 / 2) < 0) := by
  intro Ω
  have hΩ : IsPaperDomain Ω := isPaperDomain_expDistDomain
  have : Nonempty ↥(closure Ω) := ⟨⟨_, hΩ.closure_nonempty.some_mem⟩⟩
  have hφ_c2 : ∀ i : Fin 4, ContDiffOn ℝ 2 (expDistPhi 2 i) (closure Ω) :=
    fun i ↦ ((expDistPhi_contDiff 2 i).of_le le_top).contDiffOn
  choose θi hθi0 hθi1 _ hθi2 using fun i : Fin 4 ↦
    IsUniversalSettingSeq.exists_tendstoUniformlyOn_c2 hΩ
      isUniversalSettingSeq_chebyshevTensorSetting (hφ_c2 i)
  let θ : ∀ m : ℕ, Fin 4 → (chebyshevTensorSetting m).Θ := fun m i ↦ θi i m
  have hunif0 : ∀ i : Fin 4, TendstoUniformlyOn
      (fun m x ↦ (chebyshevTensorSetting m).ξ (θ m i) x) (expDistPhi 2 i) atTop (closure Ω) :=
    hθi0
  have hunif1 : ∀ i : Fin 4, TendstoUniformlyOn
      (fun m x ↦ fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x)
      (fderivWithin ℝ (expDistPhi 2 i) (closure Ω)) atTop (closure Ω) := hθi1
  have hunif2 : ∀ i : Fin 4, TendstoUniformlyOn
      (fun m x ↦ iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x)
      (iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω)) atTop (closure Ω) := hθi2
  have hbdd1_phi : ∀ i : Fin 4, ∃ M : ℝ, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x‖ ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ_c2 i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure (by norm_num)).norm
    exact ⟨M, fun x hx ↦ (le_abs_self _).trans (hM x hx)⟩
  choose M1 hM1 using hbdd1_phi
  set L₀ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty M1)
  have hL₀ : ∀ i x, x ∈ closure Ω → ‖fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x‖ ≤ L₀ :=
    fun i x hx ↦
      (hM1 i x hx).trans ((Finset.le_sup' M1 (Finset.mem_univ i)).trans (le_max_right _ _))
  have hbdd2_phi : ∀ i : Fin 4, ∃ M : ℝ, ∀ x ∈ closure Ω,
      ‖iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω) x‖ ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ_c2 i).continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn_closure).norm
    exact ⟨M, fun x hx ↦ (le_abs_self _).trans (hM x hx)⟩
  choose M2 hM2 using hbdd2_phi
  set C₀ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty M2)
  have hC₀ : ∀ i x, x ∈ closure Ω →
      ‖iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω) x‖ ≤ C₀ :=
    fun i x hx ↦
      (hM2 i x hx).trans ((Finset.le_sup' M2 (Finset.mem_univ i)).trans (le_max_right _ _))
  have hL1_bdd_x : ∀ m (i : Fin 4), BddAbove (Set.range fun x : ↥(closure Ω) ↦
      ‖fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖) := fun m i ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      (((chebyshevTensorSetting m).contDiffOn_two (θ m i)).continuousOn_fderivWithin
        hΩ.uniqueDiffOn_closure (by norm_num)).norm
    exact ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM x.1 x.2)⟩
  have hC2_bdd_x : ∀ m (i : Fin 4), BddAbove (Set.range fun x : ↥(closure Ω) ↦
      ‖iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖) :=
    fun m i ↦ by
      obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
        (((chebyshevTensorSetting m).contDiffOn_two (θ m i)).continuousOn_iteratedFDerivWithin
          le_rfl hΩ.uniqueDiffOn_closure).norm
      exact ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM x.1 x.2)⟩
  have hL_ev : ∀ᶠ m in atTop,
      (⨆ i : Fin 4, ⨆ x : ↥(closure Ω),
        ‖fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖) ≤ L₀ + 1 := by
    have hall : ∀ᶠ m in atTop, ∀ i : Fin 4, ∀ x ∈ closure Ω,
        dist (fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x)
          (fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x) < 1 :=
      Filter.eventually_all.2 fun i ↦ (Metric.tendstoUniformlyOn_iff.1 (hunif1 i)) 1 zero_lt_one
    filter_upwards [hall] with m hm
    refine ciSup_le fun i ↦ ciSup_le fun x ↦ ?_
    have hd := hm i x.1 x.2
    rw [dist_eq_norm] at hd
    have htri := norm_sub_norm_le
      (fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1)
      (fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x.1)
    rw [norm_sub_rev] at hd
    linarith [hL₀ i x.1 x.2]
  have hC_ev : ∀ᶠ m in atTop,
      (⨆ i : Fin 4, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖) ≤
        C₀ + 1 := by
    have hall : ∀ᶠ m in atTop, ∀ i : Fin 4, ∀ x ∈ closure Ω,
        dist (iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω) x)
          (iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x) < 1 :=
      Filter.eventually_all.2 fun i ↦ (Metric.tendstoUniformlyOn_iff.1 (hunif2 i)) 1 zero_lt_one
    filter_upwards [hall] with m hm
    refine ciSup_le fun i ↦ ciSup_le fun x ↦ ?_
    have hd := hm i x.1 x.2
    rw [dist_eq_norm] at hd
    have htri := norm_sub_norm_le
      (iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1)
      (iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω) x.1)
    rw [norm_sub_rev] at hd
    linarith [hC₀ i x.1 x.2]
  have hL_nn : ∀ m : ℕ, 0 ≤ ⨆ i : Fin 4, ⨆ x : ↥(closure Ω),
      ‖fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖ := fun m ↦
    le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 0 <|
      le_ciSup_of_le (hL1_bdd_x m 0) ⟨_, hΩ.closure_nonempty.some_mem⟩ (norm_nonneg _)
  have hC_nn : ∀ m : ℕ, 0 ≤ ⨆ i : Fin 4, ⨆ x : ↥(closure Ω),
      ‖iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖ := fun m ↦
    le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 0 <|
      le_ciSup_of_le (hC2_bdd_x m 0) ⟨_, hΩ.closure_nonempty.some_mem⟩ (norm_nonneg _)
  let E₀ : ℕ → ℝ := fun m ↦ ⨆ i : Fin 4, ⨆ x : ↥(closure Ω),
    |expDistPhi 2 i x.1 - (chebyshevTensorSetting m).ξ (θ m i) x.1|
  let E₁ : ℕ → ℝ := fun m ↦ ⨆ i : Fin 4, ⨆ x : ↥(closure Ω),
    ‖fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x.1 -
      fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖
  have hE₀_bdd_x : ∀ m (i : Fin 4), BddAbove (Set.range fun x : ↥(closure Ω) ↦
      |expDistPhi 2 i x.1 - (chebyshevTensorSetting m).ξ (θ m i) x.1|) := fun m i ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((((expDistPhi_contDiff 2 i).continuous.continuousOn.sub
        ((chebyshevTensorSetting m).contDiffOn_two (θ m i)).continuousOn)).abs)
    exact ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM x.1 x.2)⟩
  have hE₁_bdd_x : ∀ m (i : Fin 4), BddAbove (Set.range fun x : ↥(closure Ω) ↦
      ‖fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x.1 -
        fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x.1‖) := fun m i ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((((hφ_c2 i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure (by norm_num)).sub
        (((chebyshevTensorSetting m).contDiffOn_two (θ m i)).continuousOn_fderivWithin
          hΩ.uniqueDiffOn_closure (by norm_num))).norm)
    exact ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM x.1 x.2)⟩
  have hE₀_bd : ∀ m i, ∀ x ∈ closure Ω,
      |expDistPhi 2 i x - (chebyshevTensorSetting m).ξ (θ m i) x| ≤ E₀ m := by
    intro m i x hx
    dsimp only [E₀]
    exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) i
      (le_ciSup (hE₀_bdd_x m i) ⟨x, hx⟩)
  have hE₁_bd : ∀ m i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x -
        fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x‖ ≤ E₁ m := by
    intro m i x hx
    dsimp only [E₁]
    exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) i
      (le_ciSup (hE₁_bdd_x m i) ⟨x, hx⟩)
  have hE₀_nn : ∀ m, 0 ≤ E₀ m := fun m ↦
    (abs_nonneg _).trans (hE₀_bd m 0 _ hΩ.closure_nonempty.some_mem)
  have hE₁_nn : ∀ m, 0 ≤ E₁ m := fun m ↦
    (norm_nonneg _).trans (hE₁_bd m 0 _ hΩ.closure_nonempty.some_mem)
  have hE₀_lim : Tendsto E₀ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hall : ∀ᶠ m in atTop, ∀ i : Fin 4, ∀ x ∈ closure Ω,
        dist (expDistPhi 2 i x) ((chebyshevTensorSetting m).ξ (θ m i) x) < η / 2 :=
      Filter.eventually_all.2 fun i ↦
        (Metric.tendstoUniformlyOn_iff.1 (hunif0 i)) (η / 2) (half_pos hη)
    filter_upwards [hall] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE₀_nn m)]
    have hle : E₀ m ≤ η / 2 := ciSup_le fun i ↦ ciSup_le fun x ↦ by
      simpa [Real.dist_eq] using (hm i x.1 x.2).le
    linarith
  have hE₁_lim : Tendsto E₁ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hall : ∀ᶠ m in atTop, ∀ i : Fin 4, ∀ x ∈ closure Ω,
        dist (fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x)
          (fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i)) (closure Ω) x) < η / 2 :=
      Filter.eventually_all.2 fun i ↦
        (Metric.tendstoUniformlyOn_iff.1 (hunif1 i)) (η / 2) (half_pos hη)
    filter_upwards [hall] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE₁_nn m)]
    have hle : E₁ m ≤ η / 2 := ciSup_le fun i ↦ ciSup_le fun x ↦ by
      simpa [dist_eq_norm] using (hm i x.1 x.2).le
    linarith
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro ε_seq hε_tendsto
    have hpair : Tendsto (fun m ↦ (m, ε_seq m)) atTop (atTop ×ˢ 𝓝[>] 0) :=
      tendsto_id.prodMk hε_tendsto
    have hunif_env : TendstoUniformlyOn
        (fun m x ↦ moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m) x)
        (expDistEnv 2) atTop (closure Ω) := by
      have hunif_raw := tendsto_smoothMinEnvelope_joint (by norm_num : 1 ≤ 4) hunif0
        (fun ε hε ↦ isPositivePartReg_moreauPosPart hε)
      rw [Metric.tendstoUniformlyOn_iff] at hunif_raw ⊢
      exact fun η hη ↦ hpair.eventually (hunif_raw η hη)
    have hsup : Tendsto (fun m ↦
        sSup ((fun x ↦
          |moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m) x - expDistEnv 2 x|) ''
            closure Ω)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
      filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif_env) (η / 2) (half_pos hη)] with
        m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg]
      · have hle : sSup ((fun x ↦
            |moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m) x - expDistEnv 2 x|) ''
              closure Ω) ≤ η / 2 := by
          refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hmx := hm x hx
          rw [Real.dist_eq, abs_sub_comm] at hmx
          exact hmx.le
        linarith
      · exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
    have hp1_ne_top : (1 : ℝ≥0∞) ≠ ⊤ := by simp
    have hjoint := tendsto_eLpNorm_gradient_smoothMinEnvelope_joint (p := 1) hΩ
      (by norm_num : 1 ≤ 4) le_rfl hp1_ne_top
      (fun m i ↦ (chebyshevTensorSetting m).contDiffOn_two (θ m i)) hunif0
      ⟨L₀ + 1, hL_ev⟩
      (Filter.limsup_le_of_le
        ⟨0, fun _ hx ↦ let ⟨m, hm⟩ := (Filter.eventually_map.1 hx).exists; (hL_nn m).trans hm⟩
        hL_ev)
      ⟨C₀ + 1, hC_ev⟩
      (Filter.limsup_le_of_le
        ⟨0, fun _ hx ↦ let ⟨m, hm⟩ := (Filter.eventually_map.1 hx).exists; (hC_nn m).trans hm⟩
        hC_ev)
      (fun ε hε ↦ isPositivePartReg_moreauPosPart hε)
    have hl1_enn : Tendsto (fun m ↦
        eLpNorm (fun x ↦ ∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ m)) x -
          ∇ (expDistEnv 2) x) 1 (volume.restrict Ω)) atTop (𝓝 0) :=
      (hjoint.comp hpair).congr fun m ↦ rfl
    exact ⟨hsup, hl1_enn⟩
  · intro δ ε _ hε hε_le
    exact tendsto_moreauRegMinApprox_w1inf_margin (by norm_num : 1 ≤ 2) chebyshevTensorSetting θ
      hE₀_bd hE₁_bd hE₀_lim hE₁_lim hε (by norm_num; linarith)
  · let ε_seq : ℕ → ℝ := fun m ↦ max (1 / ((m : ℝ) + 1)) (Real.sqrt (E₀ m))
    have hε_pos : ∀ m, 0 < ε_seq m := fun m ↦ lt_max_of_lt_left (by positivity)
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m ↦ Real.sqrt (E₀ m)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hE₀_lim
      simpa [ε_seq, one_div] using h1.max h2
    have hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hε_lim, Eventually.of_forall hε_pos⟩
    have hhess_lim :
        Tendsto (fun m ↦ hessianBound (moreauPosPart (ε_seq m)) * E₀ m) atTop (𝓝 0) := by
      have hle_sqrt : ∀ m, ‖hessianBound (moreauPosPart (ε_seq m)) * E₀ m‖ ≤ Real.sqrt (E₀ m) :=
        fun m ↦ by
          rw [hessianBound_moreauPosPart (hε_pos m), Real.norm_of_nonneg
            (mul_nonneg (one_div_nonneg.2 (hε_pos m).le) (hE₀_nn m)), one_div_mul_eq_div]
          by_cases h0 : E₀ m = 0
          · simp [h0]
          · have hpos : 0 < E₀ m := lt_of_le_of_ne (hE₀_nn m) (Ne.symm h0)
            have hsq_pos : 0 < Real.sqrt (E₀ m) := Real.sqrt_pos.2 hpos
            have hle_max : Real.sqrt (E₀ m) ≤ ε_seq m := le_max_right _ _
            calc E₀ m / ε_seq m ≤ E₀ m / Real.sqrt (E₀ m) :=
                  div_le_div_of_nonneg_left hpos.le hsq_pos hle_max
              _ = Real.sqrt (E₀ m) := by
                  rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hpos.le]
      exact squeeze_zero_norm hle_sqrt
        (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hE₀_lim)
    have hξ_diff : ∀ m i, ∀ x ∈ closure Ω,
        DifferentiableAt ℝ ((chebyshevTensorSetting m).ξ (θ m i)) x := fun m i x _ ↦
      differentiableAt_chebyshevTensorSetting m (θ m i) x
    refine ⟨ε_seq, hε_pos, hε_tendsto, fun {δ} hδ ↦ ?_, fun x hx ↦ ?_⟩
    · exact tendsto_expDistH_gradient_moreauRegMinApprox (by norm_num : 1 ≤ 2)
        chebyshevTensorSetting θ hξ_diff hε_pos hε_tendsto hE₀_bd hE₁_bd hE₀_lim hE₁_lim
        hhess_lim hδ
    · exact tendsto_expDistH_gradient_moreauRegMinApprox_pointwise (by norm_num : 1 ≤ 2)
        chebyshevTensorSetting θ hξ_diff hε_pos hε_tendsto hE₀_bd hE₁_bd hE₀_lim hE₁_lim
        hhess_lim hx
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
    have hx₀Ω : x₀ ∈ Ω := fun i ↦ by
      rcases i with ⟨_ | _ | i, hi⟩ <;> simp [x₀] <;> norm_num
    let d : ℕ → ℝ := fun m ↦
      |(chebyshevTensorSetting m).ξ (θ m 0) x₀ - (chebyshevTensorSetting m).ξ (θ m 1) x₀|
    let ε_lse : ℕ → ℝ := fun m ↦ max (1 / ((m : ℝ) + 1)) (Real.sqrt (d m))
    have hconv : ∀ i : Fin 4, Tendsto (fun m ↦ (chebyshevTensorSetting m).ξ (θ m i) x₀)
        atTop (𝓝 (expDistPhi 2 i x₀)) := fun i ↦ (hunif0 i).tendsto_at (subset_closure hx₀Ω)
    have hgrad_conv : ∀ i : Fin 4,
        Tendsto (fun m ↦ ∇ ((chebyshevTensorSetting m).ξ (θ m i)) x₀)
          atTop (𝓝 (∇ (expDistPhi 2 i) x₀)) := fun i ↦ by
      have hfd : Tendsto (fun m ↦ fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m i))
          (closure Ω) x₀) atTop (𝓝 (fderivWithin ℝ (expDistPhi 2 i) (closure Ω) x₀)) :=
        (hunif1 i).tendsto_at (subset_closure hx₀Ω)
      have hgw := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.tendsto
        _).comp hfd
      rw [← gradWithin_eq_gradient hΩ.isOpen (expDistPhi 2 i) hx₀Ω]
      exact hgw.congr' (Eventually.of_forall fun m ↦ gradWithin_eq_gradient hΩ.isOpen _ hx₀Ω)
    have hφ01 : expDistPhi 2 0 x₀ = expDistPhi 2 1 x₀ := by
      obtain ⟨_, h0, h1, _, _⟩ := expDistPhi_neg_half_norms
      rw [expDistPhi_def, expDistPhi_def, h0, h1]
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      have hdiff : Tendsto (fun m ↦
          (chebyshevTensorSetting m).ξ (θ m 0) x₀ - (chebyshevTensorSetting m).ξ (θ m 1) x₀)
          atTop (𝓝 0) := by
        simpa [hφ01] using (hconv 0).sub (hconv 1)
      simpa using hdiff.abs
    have hε_pos : ∀ m, 0 < ε_lse m := fun m ↦ lt_max_of_lt_left (by positivity)
    have hε_lim : Tendsto ε_lse atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m ↦ Real.sqrt (d m)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hd_lim
      simpa [ε_lse, one_div] using h1.max h2
    have hgap_lim : Tendsto (fun m ↦ d m / ε_lse m) atTop (𝓝 0) := by
      have hbd : ∀ m, ‖d m / ε_lse m‖ ≤ Real.sqrt (d m) := fun m ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hε_pos m).le)]
        by_cases h0 : d m = 0
        · dsimp only [d] at h0; simp [h0]
        · have hpos : 0 < d m := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          have hsq_pos : 0 < Real.sqrt (d m) := Real.sqrt_pos.2 hpos
          calc d m / ε_lse m ≤ d m / Real.sqrt (d m) :=
                div_le_div_of_nonneg_left hpos.le hsq_pos (le_max_right _ _)
            _ = Real.sqrt (d m) := by
                rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hpos.le]
      exact squeeze_zero_norm hbd
        (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hd_lim)
    refine ⟨ε_lse, hε_pos, hε_lim, ?_⟩
    exact tendsto_expDistH_logSumExpApprox_diag_neg_half chebyshevTensorSetting θ hconv hgrad_conv
      hε_pos hε_lim hgap_lim

/-- **Counterexample for fixed-`ε` `L^∞(Ω_δ)` value convergence (`main.tex:1477–1478`)**:
for any Chebyshev parameter sequence `θ` approximating `expDistPhi 2` uniformly on
`closure (expDistDomain 2)`, any `0 < δ ≤ 1 / 16`, and any fixed `0 < ε` with `3 * ε ≤ δ / 2`,
`‖moreauRegMinApprox chebyshevTensorSetting m ε (θ m) - expDistEnv 2‖_{L^∞(Ω_δ)}` remains
bounded below by `ε` eventually as `m → ∞`. -/
theorem not_linf_conv_chebyshev_moreau_fixed_eps
    (θ : ∀ m : ℕ, Fin 4 → (chebyshevTensorSetting m).Θ)
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ (chebyshevTensorSetting m).ξ (θ m i) x)
      (expDistPhi 2 i) atTop (closure (expDistDomain 2)))
    {δ ε : ℝ} (hδ_le : δ ≤ 1 / 16) (hε : 0 < ε) (hε_le : 3 * ε ≤ δ / 2) :
    (∀ᶠ m in atTop,
      ENNReal.ofReal ε ≤ eLpNorm (fun x ↦
        moreauRegMinApprox chebyshevTensorSetting m ε (θ m) x - expDistEnv 2 x) ⊤
        (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ))) ∧
    ¬ Tendsto (fun m ↦ eLpNorm (fun x ↦
      moreauRegMinApprox chebyshevTensorSetting m ε (θ m) x - expDistEnv 2 x) ⊤
      (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ))) atTop (𝓝 0) :=
  not_linf_conv_moreauRegMinApprox_fixed_eps chebyshevTensorSetting θ hunif hδ_le hε
    (by norm_num; linarith)

/-- **Counterexample showing necessity of `E₀(m) / ε_m → 0` (`main.tex:1480, 1483`)**:
there exist `C²`-convergent Chebyshev parameter sequences `θ'` and `0 < ε_seq → 0⁺` for which
the Moreau HJB residual at `x₀ = (-1 / 2, -1 / 2) ∈ Ω_{1/6}` converges to
`-1 / 2 * Real.exp (-5 / 2) < 0` instead of `0`, violating both pointwise and uniform HJB
convergence when `E₀(m) / ε_m` does not vanish. -/
theorem not_tendsto_expDistH_chebyshev_uncoupled_joint :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := expDistDomain 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
    ∃ (θ' : ∀ m : ℕ, Fin 4 → (chebyshevTensorSetting m).Θ) (ε_seq : ℕ → ℝ),
      (∀ m, 0 < ε_seq m) ∧ Tendsto ε_seq atTop (𝓝[>] 0) ∧
      (∀ i : Fin 4, TendstoUniformlyOn
        (fun m x ↦ (chebyshevTensorSetting m).ξ (θ' m i) x)
        (expDistPhi 2 i) atTop (closure Ω)) ∧
      (∀ i : Fin 4, TendstoUniformlyOn
        (fun m x ↦ fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ' m i)) (closure Ω) x)
        (fderivWithin ℝ (expDistPhi 2 i) (closure Ω)) atTop (closure Ω)) ∧
      (∀ i : Fin 4, TendstoUniformlyOn
        (fun m x ↦ iteratedFDerivWithin ℝ 2
          ((chebyshevTensorSetting m).ξ (θ' m i)) (closure Ω) x)
        (iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω)) atTop (closure Ω)) ∧
      x₀ ∈ marginActiveSet Ω (expDistPhi 2) (1 / 6) ∧
      Tendsto (fun m ↦ expDistH
        (∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m)) x₀)
        (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀))
        atTop (𝓝 (-1 / 2 * Real.exp (-5 / 2))) ∧
      -1 / 2 * Real.exp (-5 / 2) < 0 ∧
      ¬ TendstoUniformlyOn
        (fun m x ↦ expDistH
          (∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m)) x)
          (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x))
        (fun _ ↦ (0 : ℝ)) atTop
        (marginActiveSet Ω (expDistPhi 2) (1 / 6)) := by
  intro Ω x₀
  have hΩ : IsPaperDomain Ω := isPaperDomain_expDistDomain
  have hφ_c2 : ∀ i : Fin 4, ContDiffOn ℝ 2 (expDistPhi 2 i) (closure Ω) :=
    fun i ↦ ((expDistPhi_contDiff 2 i).of_le le_top).contDiffOn
  choose θi hθi0 hθi1 _ hθi2 using fun i : Fin 4 ↦
    IsUniversalSettingSeq.exists_tendstoUniformlyOn_c2 hΩ
      isUniversalSettingSeq_chebyshevTensorSetting (hφ_c2 i)
  let θ : ∀ m : ℕ, Fin 4 → (chebyshevTensorSetting m).Θ := fun m i ↦ θi i m
  let c : ℕ → ℝ := fun m ↦
    (chebyshevTensorSetting m).ξ (θ m 0) x₀ -
      (chebyshevTensorSetting m).ξ (θ m 1) x₀ + 1 / ((m : ℝ) + 1)
  let θ' : ∀ m : ℕ, Fin 4 → (chebyshevTensorSetting m).Θ := fun m i ↦
    if i = 1 then
      Function.update (fun k ↦ θ m 1 k) (0, 0) (θ m 1 (0, 0) + c m)
    else θ m i
  let ε_seq : ℕ → ℝ := fun m ↦ 2 / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε_seq m := fun m ↦ by positivity
  have hε_lim : Tendsto ε_seq atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h1
    exact h1.congr fun m ↦ by simp [ε_seq]; ring
  have hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε_lim, Eventually.of_forall hε_pos⟩
  obtain ⟨hx₀Ω, hnorm0, hnorm1, hnorm2, hnorm3⟩ := expDistPhi_neg_half_norms
  have hshift : ∀ m x, (chebyshevTensorSetting m).ξ (θ' m 1) x =
      (chebyshevTensorSetting m).ξ (θ m 1) x + c m := by
    intro m x
    have hdiff : (chebyshevTensorSetting m).ξ (θ' m 1) x -
        (chebyshevTensorSetting m).ξ (θ m 1) x = c m := by
      have h1 : (chebyshevTensorSetting m).ξ (θ' m 1) x =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (Function.update (fun k ↦ θ m 1 k) (0, 0) (θ m 1 (0, 0) + c m)) (i, j) *
              (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
              (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1) := by
        simpa [θ'] using chebyshevTensorSetting_apply m (θ' m 1) x
      have h2 : (chebyshevTensorSetting m).ξ (θ m 1) x =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            θ m 1 (i, j) *
              (Polynomial.Chebyshev.T ℝ i.1).eval (x.ofLp 0) *
              (Polynomial.Chebyshev.T ℝ j.1).eval (x.ofLp 1) :=
        chebyshevTensorSetting_apply m (θ m 1) x
      rw [h1, h2, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [Function.update, Polynomial.Chebyshev.T_zero]
        · intro j _ hj0
          have hne : ((0 : Fin (m + 1)), j) ≠ ((0 : Fin (m + 1)), (0 : Fin (m + 1))) := by
            simp [hj0]
          rw [Function.update_of_ne hne, sub_self]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · intro i _ hi0
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (i, j) ≠ ((0 : Fin (m + 1)), (0 : Fin (m + 1))) := by simp [hi0]
        rw [Function.update_of_ne hne, sub_self]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    linarith
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hφ01 : expDistPhi 2 0 (WithLp.toLp 2 ![-1 / 2, -1 / 2]) =
        expDistPhi 2 1 (WithLp.toLp 2 ![-1 / 2, -1 / 2]) := by
      rw [expDistPhi_def, expDistPhi_def, hnorm0, hnorm1]
    have h0 := (hθi0 0).tendsto_at (subset_closure hx₀Ω)
    have h1 := (hθi0 1).tendsto_at (subset_closure hx₀Ω)
    have h2 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hcomb := (h0.sub h1).add h2
    rw [hφ01, sub_self, zero_add] at hcomb
    exact hcomb.congr fun m ↦ by simp [c, θ, x₀]
  have hunif'0 : ∀ i : Fin 4, TendstoUniformlyOn
      (fun m x ↦ (chebyshevTensorSetting m).ξ (θ' m i) x)
      (expDistPhi 2 i) atTop (closure Ω) := fun i ↦ by
    rcases eq_or_ne i 1 with rfl | hi
    · rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hθi0 1)) (η / 2) (half_pos hη),
        (Metric.tendsto_nhds.1 hc_lim) (η / 2) (half_pos hη)] with m hm hcm x hx
      rw [hshift m x, Real.dist_eq]
      have hm1 := hm x hx
      rw [Real.dist_eq, abs_sub_comm] at hm1
      rw [Real.dist_eq, sub_zero] at hcm
      have htri := abs_sub_le (expDistPhi 2 1 x) ((chebyshevTensorSetting m).ξ (θ m 1) x)
        ((chebyshevTensorSetting m).ξ (θ m 1) x + c m)
      have hsub : |(chebyshevTensorSetting m).ξ (θ m 1) x -
          ((chebyshevTensorSetting m).ξ (θ m 1) x + c m)| = |c m| := by
        rw [sub_add_cancel_left, abs_neg]
      rw [abs_sub_comm] at hm1
      linarith
    · simpa [θ', hi] using hθi0 i
  have hfd_eq1 : ∀ m, ∀ x ∈ closure Ω,
      fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ' m 1)) (closure Ω) x =
        fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ m 1)) (closure Ω) x := fun m x hx ↦ by
    have hfun : (chebyshevTensorSetting m).ξ (θ' m 1) =
        fun y ↦ (chebyshevTensorSetting m).ξ (θ m 1) y + c m := funext (hshift m)
    rw [hfun]
    have hdw : DifferentiableWithinAt ℝ ((chebyshevTensorSetting m).ξ (θ m 1)) (closure Ω) x :=
      (differentiableAt_chebyshevTensorSetting m (θ m 1) x).differentiableWithinAt
    exact (hdw.hasFDerivWithinAt.add_const (c m)).fderivWithin (hΩ.uniqueDiffOn_closure x hx)
  have hunif'1 : ∀ i : Fin 4, TendstoUniformlyOn
      (fun m x ↦ fderivWithin ℝ ((chebyshevTensorSetting m).ξ (θ' m i)) (closure Ω) x)
      (fderivWithin ℝ (expDistPhi 2 i) (closure Ω)) atTop (closure Ω) := fun i ↦ by
    rcases eq_or_ne i 1 with rfl | hi
    · exact (hθi1 1).congr (Eventually.of_forall fun m x hx ↦ (hfd_eq1 m x hx).symm)
    · simpa [θ', hi] using hθi1 i
  have h2_eq1 : ∀ m, ∀ x ∈ closure Ω,
      iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ' m 1)) (closure Ω) x =
        iteratedFDerivWithin ℝ 2 ((chebyshevTensorSetting m).ξ (θ m 1)) (closure Ω) x :=
    fun m x hx ↦ by
      have hcd : ∀ (ϑ : (chebyshevTensorSetting m).Θ),
          ContDiff ℝ 2 ((chebyshevTensorSetting m).ξ ϑ) := fun ϑ ↦ by
        have heq : (chebyshevTensorSetting m).ξ ϑ = fun y : EuclideanSpace ℝ (Fin 2) ↦
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              ϑ (i, j) * (Polynomial.Chebyshev.T ℝ i.1).eval (y.ofLp 0) *
                (Polynomial.Chebyshev.T ℝ j.1).eval (y.ofLp 1) :=
          funext (chebyshevTensorSetting_apply m ϑ)
        rw [heq]
        have hT : ∀ k : ℕ, ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ k).eval t) :=
          fun k ↦ by
            simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
              (Polynomial.Chebyshev.T ℝ k).contDiff_aeval (𝕜 := ℝ) (2 : ℕ∞)
        refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
        exact (contDiff_const.mul ((hT i.1).comp
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)).mul
            ((hT j.1).comp
              (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure (hcd (θ' m 1)).contDiffAt
          hx,
        iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure (hcd (θ m 1)).contDiffAt hx]
      have hfun : (chebyshevTensorSetting m).ξ (θ' m 1) =
          (chebyshevTensorSetting m).ξ (θ m 1) + fun _ ↦ c m := funext (hshift m)
      rw [hfun, iteratedFDeriv_add (hcd (θ m 1)) contDiff_const, Pi.add_apply,
        iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), Pi.zero_apply, add_zero]
  have hunif'2 : ∀ i : Fin 4, TendstoUniformlyOn
      (fun m x ↦ iteratedFDerivWithin ℝ 2
        ((chebyshevTensorSetting m).ξ (θ' m i)) (closure Ω) x)
      (iteratedFDerivWithin ℝ 2 (expDistPhi 2 i) (closure Ω)) atTop (closure Ω) := fun i ↦ by
    rcases eq_or_ne i 1 with rfl | hi
    · exact (hθi2 1).congr (Eventually.of_forall fun m x hx ↦ (h2_eq1 m x hx).symm)
    · simpa [θ', hi] using hθi2 i
  have hφ0_eq : expDistPhi 2 0 x₀ = Real.exp (-5 / 4) := by
    simp only [expDistPhi_def, x₀, hnorm0]; ring_nf
  have hφ1_eq : expDistPhi 2 1 x₀ = Real.exp (-5 / 4) := by
    simp only [expDistPhi_def, x₀, hnorm1]; ring_nf
  have hφ2_eq : expDistPhi 2 2 x₀ = Real.exp (-1 / 4) := by
    simp only [expDistPhi_def, x₀, hnorm2]; ring_nf
  have hφ3_eq : expDistPhi 2 3 x₀ = Real.exp (-1 / 4) := by
    simp only [expDistPhi_def, x₀, hnorm3]; ring_nf
  have hexp_gap : 1 / 6 < Real.exp (-1 / 4) - Real.exp (-5 / 4) := by
    have h1 : (11 / 16 : ℝ) < Real.exp (-5 / 16) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-5 / 16 : ℝ) ≠ 0)]
    have h2 : (11 / 16 : ℝ) ^ 4 < Real.exp (-5 / 4) := by
      have hpow : Real.exp (-5 / 16) ^ 4 = Real.exp (-5 / 4) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [← hpow]
      exact pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    have h3 : (1 : ℝ) < Real.exp 1 - 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hprod : Real.exp (-1 / 4) - Real.exp (-5 / 4) =
        Real.exp (-5 / 4) * (Real.exp 1 - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; norm_num
    rw [hprod]; nlinarith
  have hx₀_margin : x₀ ∈ marginActiveSet Ω (expDistPhi 2) (1 / 6) := by
    have hv_x₀ : expDistEnv 2 x₀ = Real.exp (-5 / 4) := by
      refine (le_antisymm (minEnvelope_le (expDistPhi 2) x₀ 0)
        (le_minEnvelope (by norm_num) fun j ↦ ?_)).trans hφ0_eq
      rcases j with ⟨_ | _ | _ | _ | j, hj⟩
      · exact le_rfl
      · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 1 x₀; linarith [hφ0_eq, hφ1_eq]
      · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 2 x₀; linarith [hφ0_eq, hφ2_eq]
      · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 3 x₀; linarith [hφ0_eq, hφ3_eq]
      · omega
    rw [mem_marginActiveSet_iff]
    refine ⟨subset_closure hx₀Ω, fun j hne ↦ ?_⟩
    change minEnvelope (expDistPhi 2) x₀ = Real.exp (-5 / 4) at hv_x₀
    rw [hv_x₀] at hne ⊢
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · change Real.exp (-5 / 4) ≠ expDistPhi 2 0 x₀ at hne; exact absurd hφ0_eq.symm hne
    · change Real.exp (-5 / 4) ≠ expDistPhi 2 1 x₀ at hne; exact absurd hφ1_eq.symm hne
    · change Real.exp (-5 / 4) ≤ expDistPhi 2 2 x₀ - 1 / 6; linarith [hφ2_eq]
    · change Real.exp (-5 / 4) ≤ expDistPhi 2 3 x₀ - 1 / 6; linarith [hφ3_eq]
    · omega
  have hval_lim : Tendsto (fun m ↦
      moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀)
      atTop (𝓝 (Real.exp (-5 / 4))) := by
    have hdiff_zero : Tendsto (fun m ↦
        moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀ - expDistEnv 2 x₀)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hconv_at : ∀ i : Fin 4, Tendsto
          (fun m ↦ (chebyshevTensorSetting m).ξ (θ' m i) x₀)
          atTop (𝓝 (expDistPhi 2 i x₀)) := fun i ↦ (hunif'0 i).tendsto_at (subset_closure hx₀Ω)
      have hbound : ∀ m : ℕ,
          ‖moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀ - expDistEnv 2 x₀‖ ≤
            3 * ε_seq m + ∑ i : Fin 4, |(chebyshevTensorSetting m).ξ (θ' m i) x₀ -
              expDistPhi 2 i x₀| := by
        intro m
        rw [Real.norm_eq_abs]
        have h1 : |moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀ -
            minEnvelope (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i)) x₀| ≤ 3 * ε_seq m := by
          have h := abs_smoothMinEnvelope_sub_minEnvelope_le (by norm_num : 1 ≤ 4)
            (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i))
            (isPositivePartReg_moreauPosPart (hε_pos m)) x₀ (subset_closure hx₀Ω)
          simpa [moreauRegMinApprox_def, paramApprox_def] using h.trans_eq (by norm_num)
        have h2 : |minEnvelope (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i)) x₀ -
            expDistEnv 2 x₀| ≤ ∑ i : Fin 4,
              |(chebyshevTensorSetting m).ξ (θ' m i) x₀ - expDistPhi 2 i x₀| := by
          have hsup_le : |minEnvelope (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i)) x₀ -
              expDistEnv 2 x₀| ≤ Finset.univ.sup' Finset.univ_nonempty
                (fun i : Fin 4 ↦ |(chebyshevTensorSetting m).ξ (θ' m i) x₀ -
                  expDistPhi 2 i x₀|) := by
            rw [abs_le]
            obtain ⟨i₀, hi₀⟩ := activeIndices_nonempty (by norm_num : 0 < 4)
              (WithLp.toLp 2 fun k ↦ (chebyshevTensorSetting m).ξ (θ' m k) x₀)
            obtain ⟨j₀, hj₀⟩ := activeIndices_nonempty (by norm_num : 0 < 4)
              (WithLp.toLp 2 fun k ↦ expDistPhi 2 k x₀)
            have hi₀_eq : minEnvelope (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i)) x₀ =
                (chebyshevTensorSetting m).ξ (θ' m i₀) x₀ := by
              simpa [minEnvelope_def] using
                (mem_activeIndices_iff _ i₀).1 hi₀
            have hj₀_eq : expDistEnv 2 x₀ = expDistPhi 2 j₀ x₀ := by
              simpa [expDistEnv_def, minEnvelope_def] using
                (mem_activeIndices_iff _ j₀).1 hj₀
            refine ⟨?_, ?_⟩
            · have hle1 : (chebyshevTensorSetting m).ξ (θ' m i₀) x₀ - expDistPhi 2 i₀ x₀ ≤
                  (chebyshevTensorSetting m).ξ (θ' m i₀) x₀ - expDistEnv 2 x₀ :=
                sub_le_sub_left (minEnvelope_le (expDistPhi 2) x₀ i₀) _
              have hle2 := neg_abs_le ((chebyshevTensorSetting m).ξ (θ' m i₀) x₀ -
                expDistPhi 2 i₀ x₀)
              have hle3 := Finset.le_sup' (f := fun i : Fin 4 ↦
                |(chebyshevTensorSetting m).ξ (θ' m i) x₀ - expDistPhi 2 i x₀|)
                (Finset.mem_univ i₀)
              linarith
            · have hle1 : minEnvelope (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i)) x₀ -
                  expDistPhi 2 j₀ x₀ ≤
                  (chebyshevTensorSetting m).ξ (θ' m j₀) x₀ - expDistPhi 2 j₀ x₀ :=
                sub_le_sub_right (minEnvelope_le _ x₀ j₀) _
              have hle2 := le_abs_self ((chebyshevTensorSetting m).ξ (θ' m j₀) x₀ -
                expDistPhi 2 j₀ x₀)
              have hle3 := Finset.le_sup' (f := fun i : Fin 4 ↦
                |(chebyshevTensorSetting m).ξ (θ' m i) x₀ - expDistPhi 2 i x₀|)
                (Finset.mem_univ j₀)
              linarith
          exact hsup_le.trans (Finset.sup'_le _ _ fun i _ ↦
            Finset.single_le_sum (f := fun k : Fin 4 ↦
              |(chebyshevTensorSetting m).ξ (θ' m k) x₀ - expDistPhi 2 k x₀|)
              (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i))
        exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
      have hrhs_lim : Tendsto (fun m ↦ 3 * ε_seq m + ∑ i : Fin 4,
          |(chebyshevTensorSetting m).ξ (θ' m i) x₀ - expDistPhi 2 i x₀|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ 3 * ε_seq m) atTop (𝓝 0) := by
          simpa using hε_lim.const_mul 3
        have h2 : Tendsto (fun m ↦ ∑ i : Fin 4,
            |(chebyshevTensorSetting m).ξ (θ' m i) x₀ - expDistPhi 2 i x₀|) atTop (𝓝 0) := by
          have hs := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun i _ ↦
            tendsto_zero_iff_norm_tendsto_zero.1 (sub_self (expDistPhi 2 i x₀) ▸
              (hconv_at i).sub_const (expDistPhi 2 i x₀))
          simpa [Real.norm_eq_abs] using hs
        simpa using h1.add h2
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
    have hv_x₀ : expDistEnv 2 x₀ = Real.exp (-5 / 4) := by
      refine (le_antisymm (minEnvelope_le (expDistPhi 2) x₀ 0)
        (le_minEnvelope (by norm_num) fun j ↦ ?_)).trans hφ0_eq
      rcases j with ⟨_ | _ | _ | _ | j, hj⟩
      · exact le_rfl
      · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 1 x₀; linarith [hφ0_eq, hφ1_eq]
      · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 2 x₀; linarith [hφ0_eq, hφ2_eq]
      · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 3 x₀; linarith [hφ0_eq, hφ3_eq]
      · omega
    simpa [hv_x₀] using hdiff_zero.add_const (expDistEnv 2 x₀)
  have hev_grad : ∀ᶠ m in atTop,
      ∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m)) x₀ =
        (1 / 2 : ℝ) • ∇ ((chebyshevTensorSetting m).ξ (θ' m 0)) x₀ +
          (1 / 2 : ℝ) • ∇ ((chebyshevTensorSetting m).ξ (θ' m 1)) x₀ := by
    have hconv_at : ∀ i : Fin 4, Tendsto
        (fun m ↦ (chebyshevTensorSetting m).ξ (θ' m i) x₀)
        atTop (𝓝 (expDistPhi 2 i x₀)) := fun i ↦ (hunif'0 i).tendsto_at (subset_closure hx₀Ω)
    have hgap2 : ∀ᶠ m in atTop, 1 / 12 ≤ (chebyshevTensorSetting m).ξ (θ' m 2) x₀ -
        (chebyshevTensorSetting m).ξ (θ' m 0) x₀ := by
      have ht := (hconv_at 2).sub (hconv_at 0)
      rw [hφ2_eq, hφ0_eq] at ht
      exact (tendsto_order.1 ht).1 (1 / 12) (by linarith) |>.mono fun _ hm ↦ hm.le
    have hgap3 : ∀ᶠ m in atTop, 1 / 12 ≤ (chebyshevTensorSetting m).ξ (θ' m 3) x₀ -
        (chebyshevTensorSetting m).ξ (θ' m 0) x₀ := by
      have ht := (hconv_at 3).sub (hconv_at 0)
      rw [hφ3_eq, hφ0_eq] at ht
      exact (tendsto_order.1 ht).1 (1 / 12) (by linarith) |>.mono fun _ hm ↦ hm.le
    have hev_eps : ∀ᶠ m in atTop, 2 * ε_seq m ≤ 1 / 12 :=
      (tendsto_order.1 (by simpa using hε_lim.const_mul 2)).2 (1 / 12) (by norm_num) |>.mono
        fun _ hm ↦ hm.le
    filter_upwards [hgap2, hgap3, hev_eps] with m hg2 hg3 hε_sm
    let a : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun k ↦ (chebyshevTensorSetting m).ξ (θ' m k) x₀
    have ha01 : a.ofLp 1 - a.ofLp 0 = ε_seq m / 2 := by
      change (chebyshevTensorSetting m).ξ (θ' m 1) x₀ -
        (chebyshevTensorSetting m).ξ (θ' m 0) x₀ = ε_seq m / 2
      have hθ0 : θ' m 0 = θ m 0 := by simp [θ']
      rw [hshift m x₀, hθ0]
      dsimp only [c, ε_seq]
      ring
    have hs1 : smoothMin (moreauPosPart (ε_seq m)) 1 (prefixVec 1 (by norm_num : 1 ≤ 4) a) =
        a.ofLp 0 := by rw [smoothMin_prefixVec_one]; rfl
    have hd1 : deriv (moreauPosPart (ε_seq m))
        (a.ofLp 1 - smoothMin (moreauPosPart (ε_seq m)) 1 (prefixVec 1 (by norm_num : 1 ≤ 4) a)) =
        1 / 2 := by
      rw [hs1, ha01, deriv_moreauPosPart (hε_pos m)]
      have hdiv : (ε_seq m / 2) / ε_seq m = 1 / 2 := by field_simp [(hε_pos m).ne']
      rw [hdiv, max_eq_right (by norm_num), min_eq_right (by norm_num)]
    have hs2 : smoothMin (moreauPosPart (ε_seq m)) 2 (prefixVec 2 (by norm_num : 2 ≤ 4) a) =
        a.ofLp 0 + 3 * ε_seq m / 8 := by
      rw [smoothMin_prefixVec_succ _ le_rfl (by norm_num : 2 ≤ 4), hs1]
      change a.ofLp 1 - moreauPosPart (ε_seq m) (a.ofLp 1 - a.ofLp 0) = a.ofLp 0 + 3 * ε_seq m / 8
      rw [ha01, moreauPosPart_of_nonneg_of_lt (ε_seq m) (half_pos (hε_pos m)).le
        (half_lt_self (hε_pos m))]
      have hsq : (ε_seq m / 2) ^ 2 / (2 * ε_seq m) = ε_seq m / 8 := by
        field_simp [(hε_pos m).ne']; ring
      rw [hsq]; linarith
    have hd2 : deriv (moreauPosPart (ε_seq m))
        (a.ofLp 2 - smoothMin (moreauPosPart (ε_seq m)) 2 (prefixVec 2 (by norm_num : 2 ≤ 4) a)) =
        1 := by
      rw [hs2, deriv_moreauPosPart (hε_pos m)]
      have hge1 : 1 ≤ (a.ofLp 2 - (a.ofLp 0 + 3 * ε_seq m / 8)) / ε_seq m := by
        rw [one_le_div (hε_pos m)]
        change ε_seq m ≤ (chebyshevTensorSetting m).ξ (θ' m 2) x₀ -
          ((chebyshevTensorSetting m).ξ (θ' m 0) x₀ + 3 * ε_seq m / 8)
        linarith
      rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
    have hs3 : smoothMin (moreauPosPart (ε_seq m)) 3 (prefixVec 3 (by norm_num : 3 ≤ 4) a) =
        a.ofLp 0 + 7 * ε_seq m / 8 := by
      rw [smoothMin_prefixVec_succ _ (by norm_num : 1 ≤ 2) (by norm_num : 3 ≤ 4), hs2]
      change a.ofLp 2 - moreauPosPart (ε_seq m) (a.ofLp 2 - (a.ofLp 0 + 3 * ε_seq m / 8)) =
        a.ofLp 0 + 7 * ε_seq m / 8
      have hge : ε_seq m ≤ a.ofLp 2 - (a.ofLp 0 + 3 * ε_seq m / 8) := by
        change ε_seq m ≤ (chebyshevTensorSetting m).ξ (θ' m 2) x₀ -
          ((chebyshevTensorSetting m).ξ (θ' m 0) x₀ + 3 * ε_seq m / 8)
        linarith
      rw [moreauPosPart_of_le (hε_pos m).le hge]
      ring
    have hd3 : deriv (moreauPosPart (ε_seq m))
        (a.ofLp 3 - smoothMin (moreauPosPart (ε_seq m)) 3 (prefixVec 3 (by norm_num : 3 ≤ 4) a)) =
        1 := by
      rw [hs3, deriv_moreauPosPart (hε_pos m)]
      have hge1 : 1 ≤ (a.ofLp 3 - (a.ofLp 0 + 7 * ε_seq m / 8)) / ε_seq m := by
        rw [one_le_div (hε_pos m)]
        change ε_seq m ≤ (chebyshevTensorSetting m).ξ (θ' m 3) x₀ -
          ((chebyshevTensorSetting m).ξ (θ' m 0) x₀ + 7 * ε_seq m / 8)
        linarith
      rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
    have hcd_m := (isPositivePartReg_moreauPosPart (hε_pos m)).contDiff
    have hw0 : probWeight (moreauPosPart (ε_seq m)) 4 0 a = 1 / 2 := by
      erw [probWeight_zero_eq_prod hcd_m (by norm_num : 1 ≤ 4) a]
      have hfilt : Finset.univ.filter (fun k : Fin 4 ↦ (0 : ℕ) < k.1) = {1, 2, 3} := by
        ext k; fin_cases k <;> simp
      rw [hfilt, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      erw [hd1, hd2, hd3]; norm_num
    have hw1 : probWeight (moreauPosPart (ε_seq m)) 4 1 a = 1 / 2 := by
      rw [probWeight_eq_prod_of_pos hcd_m (by norm_num : 1 ≤ 4) (by norm_num : 0 < (1 : Fin 4).1) a]
      have hfilt : Finset.univ.filter (fun k : Fin 4 ↦ ((1 : Fin 4) : ℕ) < k.1) = {2, 3} := by
        ext k; fin_cases k <;> simp
      rw [hfilt, Finset.prod_insert (by decide), Finset.prod_singleton]
      erw [hd1, hd2, hd3]; norm_num
    have hw2 : probWeight (moreauPosPart (ε_seq m)) 4 2 a = 0 := by
      rw [probWeight_eq_prod_of_pos hcd_m (by norm_num : 1 ≤ 4) (by norm_num : 0 < (2 : Fin 4).1) a]
      erw [hd2]; simp
    have hw3 : probWeight (moreauPosPart (ε_seq m)) 4 3 a = 0 := by
      rw [probWeight_eq_prod_of_pos hcd_m (by norm_num : 1 ≤ 4) (by norm_num : 0 < (3 : Fin 4).1) a]
      erw [hd3]; simp
    have hpa : moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) =
        smoothMinEnvelope (moreauPosPart (ε_seq m)) (fun i ↦ (chebyshevTensorSetting m).ξ (θ' m i))
          :=
      funext (paramApprox_def (chebyshevTensorSetting m) (moreauPosPart (ε_seq m)) 4 (θ' m))
    rw [hpa, gradient_smoothMinEnvelope_eq hΩ
      (fun i ↦ (chebyshevTensorSetting m).contDiffOn_two (θ' m i))
      (isPositivePartReg_moreauPosPart (hε_pos m)) hx₀Ω, Fin.sum_univ_four]
    change probWeight (moreauPosPart (ε_seq m)) 4 0 a •
        ∇ ((chebyshevTensorSetting m).ξ (θ' m 0)) x₀ +
      probWeight (moreauPosPart (ε_seq m)) 4 1 a •
        ∇ ((chebyshevTensorSetting m).ξ (θ' m 1)) x₀ +
      probWeight (moreauPosPart (ε_seq m)) 4 2 a •
        ∇ ((chebyshevTensorSetting m).ξ (θ' m 2)) x₀ +
      probWeight (moreauPosPart (ε_seq m)) 4 3 a •
        ∇ ((chebyshevTensorSetting m).ξ (θ' m 3)) x₀ = _
    rw [hw0, hw1, hw2, hw3, zero_smul, zero_smul, add_zero, add_zero]
  have hgrad_lim : Tendsto (fun m ↦
      ∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m)) x₀)
      atTop (𝓝 (Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1])) := by
    have hgc : ∀ i : Fin 4, Tendsto (fun m ↦ ∇ ((chebyshevTensorSetting m).ξ (θ' m i)) x₀)
        atTop (𝓝 (∇ (expDistPhi 2 i) x₀)) := fun i ↦ by
      have hfd := (hunif'1 i).tendsto_at (subset_closure hx₀Ω)
      have hgw := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.tendsto
        _).comp hfd
      rw [← gradWithin_eq_gradient hΩ.isOpen (expDistPhi 2 i) hx₀Ω]
      exact hgw.congr' (Eventually.of_forall fun m ↦ gradWithin_eq_gradient hΩ.isOpen _ hx₀Ω)
    have htarget : (1 / 2 : ℝ) • ∇ (expDistPhi 2 0) x₀ + (1 / 2 : ℝ) • ∇ (expDistPhi 2 1) x₀ =
        Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1] := by
      rw [gradient_expDistPhi, gradient_expDistPhi]
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          expDistPhi_def, x₀, hnorm0, hnorm1]
        simp [expDistBasisVec_def]; ring_nf
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          expDistPhi_def, x₀, hnorm0, hnorm1]
        simp [expDistBasisVec_def]; ring_nf
    have hcomb := ((hgc 0).const_smul (1 / 2 : ℝ)).add ((hgc 1).const_smul (1 / 2 : ℝ))
    rw [htarget] at hcomb
    exact hcomb.congr' (hev_grad.mono fun _ hm ↦ hm.symm)
  have hH_lim : Tendsto (fun m ↦ expDistH
      (∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m)) x₀)
      (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀))
      atTop (𝓝 (-1 / 2 * Real.exp (-5 / 2))) := by
    have hH_val :
        expDistH (Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1]) (Real.exp (-5 / 4)) =
          -1 / 2 * Real.exp (-5 / 2) := by
      have hpos : Real.exp (-5 / 4) ≠ 0 := Real.exp_ne_zero _
      have hnorm : ‖Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1]‖ ^ 2 =
          2 * Real.exp (-5 / 2) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, ← Real.exp_nat_mul]
        simp; ring_nf
      rw [expDistH_def, hnorm]
      split_ifs
      · contradiction
      · rw [abs_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul]
        ring_nf
    have hpair : Tendsto (fun m ↦
        (∇ (moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m)) x₀,
          moreauRegMinApprox chebyshevTensorSetting m (ε_seq m) (θ' m) x₀))
        atTop (𝓝 (Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1], Real.exp (-5 / 4))) := by
      simpa [nhds_prod_eq] using hgrad_lim.prodMk hval_lim
    have hres := (expDistH_continuous.tendsto _).comp hpair
    rw [hH_val] at hres
    exact hres
  have hneg : -1 / 2 * Real.exp (-5 / 2) < 0 := by
    have := Real.exp_pos (-5 / 2 : ℝ); linarith
  refine ⟨θ', ε_seq, hε_pos, hε_tendsto, hunif'0, hunif'1, hunif'2, hx₀_margin, hH_lim, hneg,
    fun hunif_H ↦ ?_⟩
  have h0 := hunif_H.tendsto_at hx₀_margin
  have heq := tendsto_nhds_unique hH_lim h0
  linarith

end Papers.arxiv_2602_07770
