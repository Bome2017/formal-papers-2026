module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2606_01827.PerturbationBounds

/-!
# Deterministic and Stochastic Normalized SAM Polyak Schedulers

Formalization of the ReLU-safeguarded deterministic and stochastic Polyak schedulers
(`\eqref{eq:nsam-sps}`) for normalized Sharpness-Aware Minimization (`SAM`, `\eqref{eq:nsam}`) from
Section 4.3 of *Adaptive Sharpness-Aware Minimization with a Polyak-type
Step size* (`arXiv:2606.01827`), together with one-step convex squared-distance bounds and an
explicit convex `1`-smooth witness showing that the `SAM` Polyak numerator can become strictly
negative even when `ρ ≤ 1 / L` (justifying retention of the `[·]_+` safeguard).

## Main declarations

- Deterministic normalized `SAM` Polyak scheduler:
  `Papers.arxiv_2606_01827.nsamDetPolyakNumerator`,
  `Papers.arxiv_2606_01827.nsamDetPolyakStepsize`,
  `Papers.arxiv_2606_01827.nsamDetPolyakStep`,
  `Papers.arxiv_2606_01827.norm_nsamDetPolyakStep_sub_sq_le`,
  `Papers.arxiv_2606_01827.nsamDetPolyakNumerator_neg_witness`.
- Stochastic normalized `SAM` Polyak scheduler:
  `Papers.arxiv_2606_01827.nsamStochPolyakStepsize`,
  `Papers.arxiv_2606_01827.nsamStochPolyakStep`,
  `Papers.arxiv_2606_01827.norm_nsamStochPolyakStep_sub_sq_le`.

## Source correspondence

Formalizes Section 4.3 (`\label{sec:exps-sam}`, `\eqref{eq:nsam-sps}`) of
`main.tex` (`arXiv:2606.01827`).

## Formalization Notes

None.
-/

public section

open PaperLib.Optimization.FirstOrder Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_01827

section NormalizedDeterministicSAM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Numerator of the deterministic Polyak scheduler for normalized `SAM`:
`f (nsamPerturb f ρ x) - fStar - ⟪∇ f (nsamPerturb f ρ x), nsamPerturb f ρ x - x⟫_ℝ`. -/
noncomputable def nsamDetPolyakNumerator (f : E → ℝ) (fStar ρ : ℝ) (x : E) : ℝ :=
  f (nsamPerturb f ρ x) - fStar - ⟪∇ f (nsamPerturb f ρ x), nsamPerturb f ρ x - x⟫_ℝ

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamDetPolyakNumerator`. -/
theorem nsamDetPolyakNumerator_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    nsamDetPolyakNumerator f fStar ρ x =
      f (nsamPerturb f ρ x) - fStar - ⟪∇ f (nsamPerturb f ρ x), nsamPerturb f ρ x - x⟫_ℝ := by
  rfl

/-- Deterministic ReLU-safeguarded Polyak step size for normalized `SAM`. -/
noncomputable def nsamDetPolyakStepsize (f : E → ℝ) (fStar ρ : ℝ) (x : E) : ℝ :=
  max (nsamDetPolyakNumerator f fStar ρ x) 0 / ‖∇ f (nsamPerturb f ρ x)‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamDetPolyakStepsize`. -/
theorem nsamDetPolyakStepsize_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    nsamDetPolyakStepsize f fStar ρ x =
      max (nsamDetPolyakNumerator f fStar ρ x) 0 / ‖∇ f (nsamPerturb f ρ x)‖ ^ 2 := by
  rfl

/-- Single normalized `SAM` step with the deterministic Polyak scheduler. -/
noncomputable def nsamDetPolyakStep (f : E → ℝ) (fStar ρ : ℝ) (x : E) : E :=
  nsamStep f ρ (nsamDetPolyakStepsize f fStar ρ x) x

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamDetPolyakStep`. -/
theorem nsamDetPolyakStep_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    nsamDetPolyakStep f fStar ρ x = nsamStep f ρ (nsamDetPolyakStepsize f fStar ρ x) x := by
  rfl

/-- One-step convex squared-distance decrease for deterministic normalized `SAM` equipped with the
ReLU-safeguarded Polyak scheduler:
`‖nsamDetPolyakStep f (f xStar) ρ x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2`. -/
theorem norm_nsamDetPolyakStep_sub_sq_le {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (xStar : E) (ρ : ℝ) (x : E) :
    ‖nsamDetPolyakStep f (f xStar) ρ x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 := by
  set e := nsamPerturb f ρ x
  set num := nsamDetPolyakNumerator f (f xStar) ρ x
  set γ := nsamDetPolyakStepsize f (f xStar) ρ x
  have hγ_nn : 0 ≤ γ := div_nonneg (le_max_right _ _) (sq_nonneg _)
  have hstep := norm_sub_smul_grad_sub_sq_le_of_convexOn hf_conv hf_diff hγ_nn x xStar e
  rw [nsamDetPolyakStep_def, nsamStep_def]
  rw [← nsamDetPolyakNumerator_def] at hstep
  change ‖x - γ • ∇ f e - xStar‖ ^ 2 ≤ _
  have hstep' : ‖x - γ • ∇ f e - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -2 * γ * num + γ ^ 2 * ‖∇ f e‖ ^ 2 := hstep
  have hnonpos : -2 * γ * num + γ ^ 2 * ‖∇ f e‖ ^ 2 ≤ 0 := by
    by_cases hnum : 0 ≤ num
    · have hγ_eq : γ = num / ‖∇ f e‖ ^ 2 := by
        dsimp only [γ]
        rw [nsamDetPolyakStepsize_def, max_eq_left hnum]
      by_cases hge : ‖∇ f e‖ = 0
      · simp [hγ_eq, hge]
      · have hge2 : ‖∇ f e‖ ^ 2 ≠ 0 := pow_ne_zero 2 hge
        have hid : -2 * (num / ‖∇ f e‖ ^ 2) * num +
            (num / ‖∇ f e‖ ^ 2) ^ 2 * ‖∇ f e‖ ^ 2 = -(num ^ 2 / ‖∇ f e‖ ^ 2) := by
          field_simp
          ring
        rw [hγ_eq, hid]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hγ0 : γ = 0 := by
        dsimp only [γ]
        rw [nsamDetPolyakStepsize_def, max_eq_right (le_of_not_ge hnum), zero_div]
      simp [hγ0]
  linarith

/-- Concrete `ℝ` witness showing that, unlike `USAM`, the normalized `SAM` Polyak numerator
`nsamDetPolyakNumerator` can be strictly negative even for convex `1`-smooth
`f x = (1 / 2) * x ^ 2` with `ρ = 1 ≤ 1 / L` (at `x = 1 / 4`, the numerator equals
`-15 / 32 < 0`), justifying retention of the ReLU safeguard `[·]_+`. -/
theorem nsamDetPolyakNumerator_neg_witness :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) f (∇ f) ∧
      IsMinOn f univ (0 : ℝ) ∧
      nsamDetPolyakNumerator f (f 0) 1 (1 / 4 : ℝ) = -(15 / 32 : ℝ) ∧
      nsamDetPolyakNumerator f (f 0) 1 (1 / 4 : ℝ) < 0 := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  have heq : f = fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    simp [f]
  have hf_grad : ∀ x : ℝ, HasGradientAt f x x := fun x ↦ by
    rw [heq]
    simpa [one_smul] using TauCeti.hasGradientAt_mul_norm_sq_add (E := ℝ) 1 0 x
  have hgrad_eq : ∇ f = id := by
    ext x
    exact (hf_grad x).gradient
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) f (∇ f) := by
    rw [hgrad_eq]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_grad x)
  have heq' : (fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2) = f := by
    ext x
    simp [f]
  have hconv : ConvexOn ℝ univ f :=
    heq' ▸ strongConvexOn_zero.mp ((TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1).mono
      zero_le_one)
  have hmin : IsMinOn f univ (0 : ℝ) := fun x _ ↦ by
    dsimp only [f]
    norm_num
    positivity
  have hval : nsamDetPolyakNumerator f (f 0) 1 (1 / 4 : ℝ) = -(15 / 32 : ℝ) := by
    rw [nsamDetPolyakNumerator_def, nsamPerturb_def, hgrad_eq]
    simp only [id_eq, Real.norm_eq_abs, smul_eq_mul, Real.inner_apply]
    dsimp only [f]
    norm_num
  exact ⟨hconv, hsmooth, hmin, hval, by rw [hval]; norm_num⟩

end NormalizedDeterministicSAM

section NormalizedStochasticSAM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Stochastic Polyak Scheduler for normalized `SAM`, capping `nsamDetPolyakStepsize` on a
mini-batch `S` at `γ_b`. -/
noncomputable def nsamStochPolyakStepsize {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) : ℝ :=
  min (nsamDetPolyakStepsize (miniBatchObj f_comp S) (ellStar S) ρ x) γ_b

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamStochPolyakStepsize`. -/
theorem nsamStochPolyakStepsize_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) :
    nsamStochPolyakStepsize f_comp ellStar ρ γ_b S x =
      min (nsamDetPolyakStepsize (miniBatchObj f_comp S) (ellStar S) ρ x) γ_b := by
  rfl

/-- Single stochastic normalized `SAM` step using `nsamStochPolyakStepsize`. -/
noncomputable def nsamStochPolyakStep {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) : E :=
  nsamStep (miniBatchObj f_comp S) ρ (nsamStochPolyakStepsize f_comp ellStar ρ γ_b S x) x

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamStochPolyakStep`. -/
theorem nsamStochPolyakStep_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) :
    nsamStochPolyakStep f_comp ellStar ρ γ_b S x =
      nsamStep (miniBatchObj f_comp S) ρ (nsamStochPolyakStepsize f_comp ellStar ρ γ_b S x) x := by
  rfl

/-- One-step convex squared-distance bound for stochastic normalized `SAM` equipped with
`nsamStochPolyakStepsize`. -/
theorem norm_nsamStochPolyakStep_sub_sq_le {n : ℕ} {f_comp : Fin n → E → ℝ}
    {ellStar : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hf_diff : ∀ i ∈ S, Differentiable ℝ (f_comp i))
    (ρ : ℝ) {γ_b : ℝ} (hγb : 0 ≤ γ_b) (x xStar : E)
    (hlow : ellStar S ≤ miniBatchObj f_comp S xStar) :
    ‖nsamStochPolyakStep f_comp ellStar ρ γ_b S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      2 * γ_b * (miniBatchObj f_comp S xStar - ellStar S) := by
  set f_S := miniBatchObj f_comp S
  have hS_conv : ConvexOn ℝ univ f_S := convexOn_miniBatchObj hf_conv
  have hS_diff : Differentiable ℝ f_S := differentiable_miniBatchObj hf_diff
  set γ := nsamStochPolyakStepsize f_comp ellStar ρ γ_b S x
  set e := nsamPerturb f_S ρ x
  set num := nsamDetPolyakNumerator f_S (ellStar S) ρ x
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]
    rw [nsamStochPolyakStepsize_def, nsamDetPolyakStepsize_def]
    exact le_min (div_nonneg (le_max_right _ _) (sq_nonneg _)) hγb
  have hγ_le : γ ≤ γ_b := by
    dsimp only [γ]
    rw [nsamStochPolyakStepsize_def]
    exact min_le_right _ _
  have hstep := norm_sub_smul_grad_sub_sq_le_of_convexOn hS_conv hS_diff hγ_nn x xStar e
  rw [nsamStochPolyakStep_def, nsamStep_def]
  have hsplit : f_S e - f_S xStar - ⟪∇ f_S e, e - x⟫_ℝ = num - (f_S xStar - ellStar S) := by
    dsimp only [num, e]
    rw [nsamDetPolyakNumerator_def]
    ring
  rw [hsplit] at hstep
  have hquad : -2 * γ * num + γ ^ 2 * ‖∇ f_S e‖ ^ 2 ≤ 0 := by
    by_cases hnum : 0 ≤ num
    · have hunc : nsamDetPolyakStepsize f_S (ellStar S) ρ x = num / ‖∇ f_S e‖ ^ 2 := by
        rw [nsamDetPolyakStepsize_def, max_eq_left hnum]
      by_cases hcase : num / ‖∇ f_S e‖ ^ 2 ≤ γ_b
      · have hγ_eq : γ = num / ‖∇ f_S e‖ ^ 2 := by
          dsimp only [γ]
          rw [nsamStochPolyakStepsize_def, hunc]
          exact min_eq_left hcase
        by_cases hge : ‖∇ f_S e‖ = 0
        · simp [hγ_eq, hge]
        · have hge2 : ‖∇ f_S e‖ ^ 2 ≠ 0 := pow_ne_zero 2 hge
          have hid : -2 * (num / ‖∇ f_S e‖ ^ 2) * num +
              (num / ‖∇ f_S e‖ ^ 2) ^ 2 * ‖∇ f_S e‖ ^ 2 = -(num ^ 2 / ‖∇ f_S e‖ ^ 2) := by
            field_simp
            ring
          rw [hγ_eq, hid]
          exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))
      · have hle_cap : γ_b ≤ num / ‖∇ f_S e‖ ^ 2 := le_of_not_ge hcase
        have hγ_eq : γ = γ_b := by
          dsimp only [γ]
          rw [nsamStochPolyakStepsize_def, hunc]
          exact min_eq_right hle_cap
        by_cases hge : ‖∇ f_S e‖ = 0
        · rw [hγ_eq, hge, zero_pow two_ne_zero, mul_zero, add_zero]
          have : 0 ≤ 2 * γ_b * num := mul_nonneg (mul_nonneg zero_le_two hγb) hnum
          linarith
        · have hge_sq_pos : 0 < ‖∇ f_S e‖ ^ 2 :=
            sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hge))
          have hmul : γ_b * ‖∇ f_S e‖ ^ 2 ≤ num := (le_div_iff₀ hge_sq_pos).mp hle_cap
          rw [hγ_eq]
          nlinarith
    · have hγ0 : γ = 0 := by
        dsimp only [γ]
        rw [nsamStochPolyakStepsize_def, nsamDetPolyakStepsize_def,
          max_eq_right (le_of_not_ge hnum), zero_div, min_eq_left hγb]
      simp [hγ0]
  have hvar : 2 * γ * (f_S xStar - ellStar S) ≤ 2 * γ_b * (f_S xStar - ellStar S) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le zero_le_two) (sub_nonneg.mpr hlow)
  linarith

end NormalizedStochasticSAM

end Papers.arxiv_2606_01827
