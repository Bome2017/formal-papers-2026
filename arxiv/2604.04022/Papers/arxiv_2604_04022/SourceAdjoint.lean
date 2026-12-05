module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, "A
   Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator", arXiv:2604.04022,
   https://arxiv.org/abs/2604.04022. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2604_04022.RegularizedDirac
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Photoacoustic Source Operator and Its $L^2$ Adjoint (`arXiv:2604.04022`)

Formalizes the photoacoustic source operator $\mathcal{Q}$ mapping an initial pressure
distribution $p_0$ to a temporally regularized acoustic source $s_{\mathcal{Q}}$, together with
its $L^2$ adjoint operator $\mathcal{Q}^*$ derived via integration by parts in time.

## Main declarations

- `Papers.arxiv_2604_04022.patSourceSmooth`: photoacoustic source operator
  $\mathcal{Q}[p_0](\bx, t) = c(\bx)^{-2} p_0(\bx) \delta'(t)$ for a differentiable temporal
  regularization kernel $\delta$.
- `Papers.arxiv_2604_04022.patSourceDistPair`: distributional pairing of $\mathcal{Q}[p_0]$
  with a test function $f$ for the boxcar pulse $\delta_q$.
- `Papers.arxiv_2604_04022.patSourceAdjoint`, `patSourceAdjointSmooth`: exact $L^2$ adjoint
  operators
  $\mathcal{Q}^*[f_t](\bx) = -c(\bx)^{-2} \int_{-q}^q \delta_q(t)\partial_t f(\bx, t)\,dt$.
- `Papers.arxiv_2604_04022.patSourceAdjointSmooth_inner_eq`,
  `patSourceAdjoint_inner_eq_distPair`: Lemma 1 ($L^2$ adjointness of $\mathcal{Q}$ and
  $\mathcal{Q}^*$).
- `Papers.arxiv_2604_04022.patSourceAdjoint_timeReversed_sign`: sign cancellation under time
  reversal $t' \mapsto T - t'$.
- `Papers.arxiv_2604_04022.patSourceAdjointPointwise`,
  `patSourceAdjointPointwise_not_adjoint`: counterexample showing that dropping the time integral
  $\int_{-q}^q dt$ in the printed formula violates the $L^2$ adjoint identity.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:photoacoustic-op}`, lines 276–294): `patSourceSmooth`,
  `patSourceDistPair`.
- `main.tex`, Section 3.3, Lemma 1
  (`\label{eq:adjoint-photoacoustic}`, lines 334–370):
  `patSourceAdjoint`, `patSourceAdjointSmooth_inner_eq`, `patSourceAdjoint_inner_eq_distPair`.
- `main.tex`, Section 3.3 (`\label{eq:full-operator-adjoint}`,
  lines 405–412): `patSourceAdjoint_timeReversed_sign`.

## Formalization Notes

In `main.tex` (`arXiv:2604.04022v1`), Section 3.3, Lemma 1
(`\label{eq:adjoint-photoacoustic}`, line 342) drops the time integral $\int_{\mathbb{R}} dt$
present in Eq. (`\label{eq:photoacoustic-adj-2}`, line 362) and evaluates at $t = 0$, while
Eq. (`\label{eq:photoacoustic-adj-1}`, line 355) carries a redundant outer $\int_{\mathbb{R}} dt$.
`patSourceAdjoint` implements the integral form from line 362 and
`patSourceAdjointPointwise_not_adjoint` demonstrates why the pointwise formula fails exact $L^2$
adjointness.
-/

@[expose] public section

namespace Papers.arxiv_2604_04022

/-! ### Photoacoustic Source Operator -/

/-- Photoacoustic source operator $\mathcal{Q}$ acting on an initial pressure field
$p_0 : \mathbb{R}^d \to \mathbb{R}$ with sound speed $c : \mathbb{R}^d \to \mathbb{R}$ and
temporal pulse derivative $\delta' : \mathbb{R} \to \mathbb{R}$:
$$\mathcal{Q}[p_0](\bx, t) = \frac{1}{c(\bx)^2}\,p_0(\bx)\,\delta'(t).$$ -/
noncomputable def patSourceSmooth {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ' : ℝ → ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (1 / c x ^ 2) * p₀ x * δ' t

/-- Unfolding lemma for `patSourceSmooth`. -/
theorem patSourceSmooth_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ' : ℝ → ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    patSourceSmooth c δ' p₀ x t = (1 / c x ^ 2) * p₀ x * δ' t :=
  rfl

/-- Linearity of `patSourceSmooth` in the initial pressure field $p_0$. -/
theorem patSourceSmooth_linear {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ' : ℝ → ℝ) (a b : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    patSourceSmooth c δ' (fun y ↦ a * p₁ y + b * p₂ y) x t =
      a * patSourceSmooth c δ' p₁ x t + b * patSourceSmooth c δ' p₂ x t := by
  simp only [patSourceSmooth_def]
  ring

/-- Distributional action of the boxcar-regularized photoacoustic source operator
$\mathcal{Q}[p_0](\bx, t) = c(\bx)^{-2} p_0(\bx) \frac{d}{dt}\delta_q(t)$ on a test function
$f(\bx, t)$ with time derivative $f_t = \partial_t f$:
$$\langle \mathcal{Q}[p_0], f \rangle = -\int_{\mathbb{R}^d} \frac{1}{c(\bx)^2}\,p_0(\bx)
\left(\int_{-q}^q \delta_q(t)\,f_t(\bx, t)\,dt\right) d\bx.$$ -/
noncomputable def patSourceDistPair {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  -∫ x : EuclideanSpace ℝ (Fin d),
    (1 / c x ^ 2) * p₀ x * ∫ t in (-q)..q, regDiracTime q t * f_t x t

/-! ### Exact Adjoint of the Photoacoustic Source Operator (Lemma 1) -/

/-- Exact $L^2$ adjoint $\mathcal{Q}^*$ of the boxcar-regularized photoacoustic source operator
(integral form of Section 3.3, Eq. `\label{eq:photoacoustic-adj-2}`):
$$\mathcal{Q}^*[f_t](\bx) = -\frac{1}{c(\bx)^2} \int_{-q}^q \delta_q(t)\,f_t(\bx, t)\,dt.$$ -/
noncomputable def patSourceAdjoint {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ) (f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / c x ^ 2) * ∫ t in (-q)..q, regDiracTime q t * f_t x t

/-- Unfolding lemma for `patSourceAdjoint`. -/
theorem patSourceAdjoint_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ) (f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    patSourceAdjoint c q f_t x =
      -(1 / c x ^ 2) * ∫ t in (-q)..q, regDiracTime q t * f_t x t :=
  rfl

/-- Exact $L^2$ adjoint $\mathcal{Q}_\delta^*$ for a smooth temporal regularization pulse $\delta$
supported in $[-q, q]$:
$$\mathcal{Q}_\delta^*[f_t](\bx) = -\frac{1}{c(\bx)^2} \int_{-q}^q \delta(t)\,f_t(\bx, t)\,dt.$$ -/
noncomputable def patSourceAdjointSmooth {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ → ℝ) (q : ℝ) (f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / c x ^ 2) * ∫ t in (-q)..q, δ t * f_t x t

/-- Linearity of `patSourceAdjoint` in the time-derivative test field $f_t$. -/
theorem patSourceAdjoint_linear {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q a b : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hint₁ : IntervalIntegrable (fun t ↦ regDiracTime q t * f₁ x t)
      MeasureTheory.volume (-q) q)
    (hint₂ : IntervalIntegrable (fun t ↦ regDiracTime q t * f₂ x t)
      MeasureTheory.volume (-q) q) :
    patSourceAdjoint c q (fun y t ↦ a * f₁ y t + b * f₂ y t) x =
      a * patSourceAdjoint c q f₁ x + b * patSourceAdjoint c q f₂ x := by
  simp only [patSourceAdjoint_def]
  have hfun : (fun t ↦ regDiracTime q t * (a * f₁ x t + b * f₂ x t)) =
      (fun t ↦ a * (regDiracTime q t * f₁ x t) + b * (regDiracTime q t * f₂ x t)) := by
    ext t
    ring
  rw [hfun, intervalIntegral.integral_add (hint₁.const_mul a) (hint₂.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Evaluation of `patSourceAdjoint` via the Fundamental Theorem of Calculus when $f(\bx, \cdot)$
is $C^1$ on $[-q, q]$:
$$\mathcal{Q}^*[f_t](\bx) = -\frac{1}{c(\bx)^2}\,\frac{f(\bx, q) - f(\bx, -q)}{2q}.$$ -/
theorem patSourceAdjoint_eq_sub_div {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    {q : ℝ} (hq : 0 < q) {f f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin d))
    (hderiv : ∀ t ∈ Set.uIcc (-q) q, HasDerivAt (f x) (f_t x t) t)
    (hint : IntervalIntegrable (f_t x) MeasureTheory.volume (-q) q) :
    patSourceAdjoint c q f_t x = -(1 / c x ^ 2) * ((f x q - f x (-q)) / (2 * q)) := by
  rw [patSourceAdjoint_def, integral_regDiracTime_mul_deriv hq hderiv hint]

/-- Exact $L^2$ adjointness of $\mathcal{Q}$ and $\mathcal{Q}^*$ for the boxcar temporal pulse
$\delta_q$ (Lemma 1):
$$\int_{\mathbb{R}^d} \mathcal{Q}^*[f_t](\bx)\,p_0(\bx)\,d\bx =
\langle \mathcal{Q}[p_0], f \rangle.$$ -/
theorem patSourceAdjoint_inner_eq_distPair {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), patSourceAdjoint c q f_t x * p₀ x =
      patSourceDistPair c q p₀ f_t := by
  unfold patSourceDistPair
  rw [← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [patSourceAdjoint_def]
  ring

/-- Integration-by-parts proof of Lemma 1 for any smooth compactly supported temporal pulse
$\delta$ vanishing at $\pm q$:
$$\int_{\mathbb{R}^d} \left(\int_{-q}^q f(\bx, t)\,\mathcal{Q}_\delta[p_0](\bx, t)\,dt\right) d\bx
= \int_{\mathbb{R}^d} \mathcal{Q}_\delta^*[f_t](\bx)\,p_0(\bx)\,d\bx.$$ -/
theorem patSourceAdjointSmooth_inner_eq {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ δ' : ℝ → ℝ} {q : ℝ}
    (hδ_deriv : ∀ t ∈ Set.uIcc (-q) q, HasDerivAt δ (δ' t) t)
    (hδ'_int : IntervalIntegrable δ' MeasureTheory.volume (-q) q)
    (hδ_neg : δ (-q) = 0) (hδ_pos : δ q = 0)
    (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {f f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_deriv : ∀ x, ∀ t ∈ Set.uIcc (-q) q, HasDerivAt (f x) (f_t x t) t)
    (hf_int : ∀ x, IntervalIntegrable (f_t x) MeasureTheory.volume (-q) q) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      ∫ t in (-q)..q, f x t * patSourceSmooth c δ' p₀ x t) =
    ∫ x : EuclideanSpace ℝ (Fin d), patSourceAdjointSmooth c δ q f_t x * p₀ x := by
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hcongr : (fun t ↦ f x t * patSourceSmooth c δ' p₀ x t) =
      (fun t ↦ ((1 / c x ^ 2) * p₀ x) * (f x t * δ' t)) := by
    ext t
    rw [patSourceSmooth_def]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (hf_deriv x) hδ_deriv (hf_int x) hδ'_int,
    hδ_pos, hδ_neg]
  unfold patSourceAdjointSmooth
  simp_rw [mul_comm (f_t x _)]
  ring

/-- Sign cancellation under time reversal $t' \mapsto T - t'$ in the composite adjoint formula
(Section 3.3, Eq. `\label{eq:full-operator-adjoint}`): differentiating
$t' \mapsto p^*(\bx', T - t')$ introduces a factor $-1$ that cancels the leading minus sign of
$\mathcal{Q}^*$. -/
theorem patSourceAdjoint_timeReversed_sign {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ) (pStar_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    patSourceAdjoint c q (fun y t' ↦ -pStar_t y (T - t')) x =
      (1 / c x ^ 2) * ∫ t' in (-q)..q, regDiracTime q t' * pStar_t x (T - t') := by
  rw [patSourceAdjoint_def]
  have hfun : (fun t' ↦ regDiracTime q t' * -pStar_t x (T - t')) =
      (fun t' ↦ -(regDiracTime q t' * pStar_t x (T - t'))) := by
    ext t'
    ring
  rw [hfun, intervalIntegral.integral_neg]
  ring

/-! ### Counterexample to the Pointwise-at-$t=0$ Formula -/

/-- Pointwise evaluation at $t = 0$ printed in Eq. (`\label{eq:adjoint-photoacoustic}`, line 342):
$$\mathcal{Q}_{\mathrm{pt}}^*[f_t](\bx) = -\frac{1}{c(\bx)^2}\,\delta_q(0)\,f_t(\bx, 0).$$ -/
noncomputable def patSourceAdjointPointwise {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ) (f_t : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / c x ^ 2) * regDiracTime q 0 * f_t x 0

/-- Counterexample showing that `patSourceAdjointPointwise` does not satisfy the $L^2$ adjoint
identity of Lemma 1 on $\Omega = (-1, 1) \subset \mathbb{R}^1$ with $c \equiv 1$ and $q = 1$:
taking $p_0(x) = \max(0, 1 - x^2)^2$ and $f(x, t) = p_0(x)\,t^3$ gives $\partial_t f(x, 0) = 0$
(so $\mathcal{Q}_{\mathrm{pt}}^*[\partial_t f] \equiv 0$ and its $L^2$ pairing with $p_0$ is $0$),
whereas the true $L^2$ adjoint gives $\mathcal{Q}^*[\partial_t f](x) = -p_0(x)$ and a strictly
negative $L^2$ pairing $-\int_{-1}^1 p_0(x)^2\,dx < 0$. -/
theorem patSourceAdjointPointwise_not_adjoint :
    ∃ (c : EuclideanSpace ℝ (Fin 1) → ℝ) (q : ℝ)
      (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (f f_t : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      0 < q ∧
      (∀ x, 0 < c x) ∧
      (∀ x, ∀ t, HasDerivAt (f x) (f_t x t) t) ∧
      (∀ x, patSourceAdjointPointwise c q f_t x = 0) ∧
      (∫ x in (-1 : ℝ)..1,
        patSourceAdjointPointwise c q f_t ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x)) *
          p₀ ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x))) ≠
      (∫ x in (-1 : ℝ)..1,
        patSourceAdjoint c q f_t ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x)) *
          p₀ ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x))) := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x)
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let q : ℝ := 1
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max (0 : ℝ) (1 - (x 0) ^ 2) ^ 2
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ p₀ x * t ^ 3
  let f_t : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ 3 * p₀ x * t ^ 2
  have hf_deriv : ∀ (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ), HasDerivAt (f x) (f_t x t) t := by
    intro x t
    have hd : HasDerivAt (fun s : ℝ ↦ s * (s * s))
        (1 * (t * t) + t * (1 * t + t * 1)) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).mul (hasDerivAt_id t))
    have hd' : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      have hfun : (fun s : ℝ ↦ s ^ 3) = (fun s : ℝ ↦ s * (s * s)) := by
        ext s
        ring
      have hval : 1 * (t * t) + t * (1 * t + t * 1) = 3 * t ^ 2 := by ring
      rwa [hfun, ← hval]
    have hmul : HasDerivAt (fun s : ℝ ↦ p₀ x * s ^ 3) (p₀ x * (3 * t ^ 2)) t :=
      hd'.const_mul (p₀ x)
    have hval2 : p₀ x * (3 * t ^ 2) = 3 * p₀ x * t ^ 2 := by ring
    rwa [hval2] at hmul
  refine ⟨c, q, p₀, f, f_t, zero_lt_one, fun _ ↦ zero_lt_one, hf_deriv, ?_, ?_⟩
  · intro x
    simp [patSourceAdjointPointwise, f_t]
  · have hpt_zero :
        (∫ x in (-1 : ℝ)..1,
          patSourceAdjointPointwise c q f_t (pt x) * p₀ (pt x)) = 0 := by
      simp [patSourceAdjointPointwise, f_t]
    rw [hpt_zero]
    have hexact_val : ∀ x : ℝ,
        patSourceAdjoint c q f_t (pt x) = -p₀ (pt x) := by
      intro x
      have hint : IntervalIntegrable (f_t (pt x)) MeasureTheory.volume (-1) 1 := by
        have hcont : Continuous (f_t (pt x)) := by
          dsimp [f_t]
          fun_prop
        exact hcont.intervalIntegrable (-1) 1
      rw [patSourceAdjoint_eq_sub_div c zero_lt_one (pt x)
        (fun t _ ↦ hf_deriv (pt x) t) hint]
      simp only [c, f, one_pow, div_one]
      ring
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ patSourceAdjoint c q f_t (pt x) * p₀ (pt x))
        (fun x : ℝ ↦ -(p₀ (pt x)) ^ 2)
        (Set.uIcc (-1) 1) := by
      intro x _
      dsimp only
      rw [hexact_val x]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    have hp₀_eval : ∀ x : ℝ, p₀ (pt x) = max (0 : ℝ) (1 - x ^ 2) ^ 2 := by
      intro x
      rfl
    have hpos_int : 0 < ∫ x in (-1 : ℝ)..1, (p₀ (pt x)) ^ 2 := by
      refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨0, by simp, ?_⟩
      · have hcont : Continuous (fun x : ℝ ↦ (p₀ (pt x)) ^ 2) := by
          have heq : (fun x : ℝ ↦ (p₀ (pt x)) ^ 2) =
              (fun x : ℝ ↦ (max (0 : ℝ) (1 - x ^ 2) ^ 2) ^ 2) := by
            ext x
            rw [hp₀_eval]
          rw [heq]
          fun_prop
        exact hcont.continuousOn
      · intro x _
        exact sq_nonneg _
      · rw [hp₀_eval]
        norm_num
    linarith

end Papers.arxiv_2604_04022
