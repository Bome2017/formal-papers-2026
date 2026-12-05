module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import Papers.arxiv_2607_28279.Basic
public import Papers.arxiv_2607_28279.PohozaevFunctional
public import Papers.arxiv_2607_28279.RadialAsymptotics
public import Papers.arxiv_2607_28279.SynchronizedState
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2607_28279.RatioAnalysis
import Papers.arxiv_2607_28279.Regularity

/-!
# Equal-Frequency Weak-Coupling Uniqueness and Variational Characterization

Assembles the common-potential normalisation (`Papers.«arxiv-2607.28279».Basic`), weighted system
Pohozaev positivity (`Papers.«arxiv-2607.28279».RadialAsymptotics`), component-ratio
synchronization (`Papers.«arxiv-2607.28279».RatioAnalysis`), Kwong scalar ground-state uniqueness,
and Busca--Sirakov moving-planes radial symmetry (`Papers.«arxiv-2607.28279».SynchronizedState`) to
prove the classification of all positive $H^1_{\mathrm{rad}}(\mathbb{R}^N)$ and $H^1(\mathbb{R}^N)$
solutions of the equal-frequency two-component cubic nonlinear Schrödinger system in dimensions
$N \in \{2, 3\}$ throughout the weak-coupling regime, together with the Euler--Lagrange variational
characterization of `energyFunctional` and concrete intended-domain joint-satisfiability witnesses.

## Main declarations

* `isWeakCubicSystemSol_iff_eulerLagrange`: for $N \in \{2, 3\}$, $(u, v)$ is a weak solution of
  `IsWeakCubicSystemSol μ₁ μ₂ β u v` if and only if every directional derivative of
  `energyFunctional μ₁ μ₂ β` at $(u, v)$ vanishes.
* `isWeakCubicNLS_of_synchronized_commonPot`: a synchronized solution $(y, y)$ of
  `IsWeakCommonPotSol δ ε θ₁ θ₂ y y` with $\theta_1 + \theta_2 = 1$ and $\delta + \varepsilon = 1$
  solves the scalar cubic equation `IsWeakCubicNLS y`.
* `weakCoupling_pos_radial_eq_syncSol`, `theorem1_1`: every positive radial weak solution $(u, v)$
  in dimensions $N \in \{2, 3\}$ and weak coupling ($0 < \beta < \min\{\mu_1, \mu_2\}$, or ordered
  $0 < \beta < \mu_1 \le \mu_2$) coincides with the synchronised state
  $(\sqrt{(\mu_2 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w,
  \sqrt{(\mu_1 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w)$.
* `existsUnique_pos_radial_cubicSystemSol`, `pos_radial_cubicSystemSol_smooth_classical`: existence
  and uniqueness of the positive radial solution in $H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$
  together with $C^\infty$ classical regularity of its precise representatives.
* `weakCoupling_pos_classification_mod_translation`, `cor1_3`, `cor1_3_existsUnique`: every
  positive $H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ weak solution in dimensions $N \in \{2, 3\}$
  and weak coupling is a simultaneous spatial translate of the synchronised state by a unique
  center $x_0 \in \mathbb{R}^N$.
* `asymmetric_weakCoupling_witness_joint_spec`, `symmetric_weakCoupling_witness_joint_spec`:
  concrete non-degenerate $H^1(\mathbb{R}^N)$ intended-domain witnesses at $(\mu_1, \mu_2, \beta) =
  (2, 3, 1)$ (with $u \ne v$) and $(\mu_1, \mu_2, \beta) = (2, 2, 1)$ jointly satisfying all
  hypotheses and conclusions of the main and intermediate theorems in both $N = 2$ and $N = 3$.

## Source correspondence

From `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`):

* Variational formulation of `\label{1-1}` (lines 94–105) —
  `isWeakCubicSystemSol_iff_eulerLagrange`.
* `\label{theorem1-1}`, `\label{1-4}`, `\label{1-5}` (lines 147–162) and proof in `\label{section6}`
  (lines 1411–1485) — `isWeakCubicNLS_of_synchronized_commonPot`,
  `weakCoupling_pos_radial_eq_syncSol`, `theorem1_1`.
* Remark after `\label{theorem1-1}` (lines 164–168) — `existsUnique_pos_radial_cubicSystemSol`,
  `pos_radial_cubicSystemSol_smooth_classical`.
* `\label{cor1-3}`, `\label{1-6}` (lines 172–186) and proof in `\label{section6}` (lines
  1487–1489) — `weakCoupling_pos_classification_mod_translation`, `cor1_3`,
  `cor1_3_existsUnique`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Euler--Lagrange characterization of the energy functional -/

section EulerLagrange

private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma norm_add_smul_sq_w1p {N : ℕ} (u φ : H¹(⊤Ω[N])) (t : ℝ) :
    ‖u + t • φ‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * t * (⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ) +
        t ^ 2 * ‖φ‖ ^ 2 := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq φ,
    W1p.value_add, W1p.value_smul, W1p.gradient_add, W1p.gradient_smul,
    norm_add_sq_real, norm_add_sq_real,
    real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

private lemma value_add_smul_ae_vol {N : ℕ} (u φ : H¹(⊤Ω[N])) (t : ℝ) :
    (W1p.value (u + t • φ) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value u x + t * W1p.value φ x := by
  have hadd : (W1p.value (u + t • φ) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value u x + W1p.value (t • φ) x := by
    filter_upwards [(W1p.value_add_ae u (t • φ)).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
    exact hx
  have hsmul : (W1p.value (t • φ) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ t * W1p.value φ x := by
    filter_upwards [(W1p.value_smul_ae t φ).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [hadd, hsmul] with x hx1 hx2
  rw [hx1, hx2]

private lemma w1p_branch_zero_fst {N : ℕ} (μ₁ β : ℝ) (u v : H¹(⊤Ω[N])) :
    ⟪W1p.gradient u, W1p.gradient (0 : H¹(⊤Ω[N]))⟫_ℝ +
      ⟪W1p.value u, W1p.value (0 : H¹(⊤Ω[N]))⟫_ℝ -
      (∫ x : ℝ^[N], (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
        W1p.value (0 : H¹(⊤Ω[N])) x) = 0 := by
  have hz_val : (W1p.value (0 : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
    rw [W1p.value_zero]
    exact (Lp.coeFn_zero ℝ 2 _).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hint : (∫ x : ℝ^[N], (μ₁ * W1p.value u x ^ 3 +
        β * W1p.value u x * W1p.value v x ^ 2) * W1p.value (0 : H¹(⊤Ω[N])) x) = 0 := by
    calc (∫ x : ℝ^[N], (μ₁ * W1p.value u x ^ 3 +
            β * W1p.value u x * W1p.value v x ^ 2) * W1p.value (0 : H¹(⊤Ω[N])) x)
        = ∫ _ : ℝ^[N], (0 : ℝ) := integral_congr_ae (hz_val.mono fun _ hx ↦ by
            change _ * W1p.value (0 : H¹(⊤Ω[N])) _ = 0; rw [hx]; exact mul_zero _)
      _ = 0 := integral_zero _ _
  have hinn : ⟪W1p.gradient u, W1p.gradient (0 : H¹(⊤Ω[N]))⟫_ℝ +
      ⟪W1p.value u, W1p.value (0 : H¹(⊤Ω[N]))⟫_ℝ = 0 := by
    rw [W1p.gradient_zero, W1p.value_zero, inner_zero_right, inner_zero_right, add_zero]
  rw [hinn, hint, sub_zero]

private lemma w1p_branch_zero_snd {N : ℕ} (μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) :
    ⟪W1p.gradient v, W1p.gradient (0 : H¹(⊤Ω[N]))⟫_ℝ +
      ⟪W1p.value v, W1p.value (0 : H¹(⊤Ω[N]))⟫_ℝ -
      (∫ x : ℝ^[N], (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
        W1p.value (0 : H¹(⊤Ω[N])) x) = 0 := by
  have h := w1p_branch_zero_fst μ₂ β v u
  have heq : (∫ x : ℝ^[N], (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
        W1p.value (0 : H¹(⊤Ω[N])) x) =
      ∫ x : ℝ^[N], (μ₂ * W1p.value v x ^ 3 + β * W1p.value v x * W1p.value u x ^ 2) *
        W1p.value (0 : H¹(⊤Ω[N])) x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [heq]
  exact h

private lemma integral_quartic_add_smul {N : ℕ} (hN : N = 2 ∨ N = 3)
    (μ₁ μ₂ β : ℝ) (u v φ ψ : H¹(⊤Ω[N])) (t : ℝ) :
    (∫ x : ℝ^[N], (μ₁ * W1p.value (u + t • φ) x ^ 4 +
        2 * β * W1p.value (u + t • φ) x ^ 2 * W1p.value (v + t • ψ) x ^ 2 +
        μ₂ * W1p.value (v + t • ψ) x ^ 4)) =
      (∫ x : ℝ^[N], (μ₁ * W1p.value u x ^ 4 +
          2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 + μ₂ * W1p.value v x ^ 4)) +
      4 * t * ((∫ x : ℝ^[N], (μ₁ * W1p.value u x ^ 3 +
            β * W1p.value u x * W1p.value v x ^ 2) * W1p.value φ x) +
          (∫ x : ℝ^[N], (μ₂ * W1p.value v x ^ 3 +
            β * W1p.value u x ^ 2 * W1p.value v x) * W1p.value ψ x)) +
      t ^ 2 * (∫ x : ℝ^[N], (6 * μ₁ * W1p.value u x ^ 2 * W1p.value φ x ^ 2 +
          2 * β * (W1p.value φ x ^ 2 * W1p.value v x ^ 2 +
            4 * W1p.value u x * W1p.value φ x * W1p.value v x * W1p.value ψ x +
            W1p.value u x ^ 2 * W1p.value ψ x ^ 2) +
          6 * μ₂ * W1p.value v x ^ 2 * W1p.value ψ x ^ 2)) +
      t ^ 3 * (∫ x : ℝ^[N], (4 * μ₁ * W1p.value u x * W1p.value φ x ^ 3 +
          4 * β * (W1p.value φ x ^ 2 * W1p.value v x * W1p.value ψ x +
            W1p.value u x * W1p.value φ x * W1p.value ψ x ^ 2) +
          4 * μ₂ * W1p.value v x * W1p.value ψ x ^ 3)) +
      t ^ 4 * (∫ x : ℝ^[N], (μ₁ * W1p.value φ x ^ 4 +
          2 * β * W1p.value φ x ^ 2 * W1p.value ψ x ^ 2 + μ₂ * W1p.value ψ x ^ 4)) := by
  have q := integrable_quad_mul_of_mem_H1 hN
  let f₀ : ℝ^[N] → ℝ := fun x ↦ μ₁ * W1p.value u x ^ 4 +
    2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 + μ₂ * W1p.value v x ^ 4
  let f₁a : ℝ^[N] → ℝ := fun x ↦
    (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) * W1p.value φ x
  let f₁b : ℝ^[N] → ℝ := fun x ↦
    (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) * W1p.value ψ x
  let f₂ : ℝ^[N] → ℝ := fun x ↦
    6 * μ₁ * W1p.value u x ^ 2 * W1p.value φ x ^ 2 +
      2 * β * (W1p.value φ x ^ 2 * W1p.value v x ^ 2 +
        4 * W1p.value u x * W1p.value φ x * W1p.value v x * W1p.value ψ x +
        W1p.value u x ^ 2 * W1p.value ψ x ^ 2) +
      6 * μ₂ * W1p.value v x ^ 2 * W1p.value ψ x ^ 2
  let f₃ : ℝ^[N] → ℝ := fun x ↦
    4 * μ₁ * W1p.value u x * W1p.value φ x ^ 3 +
      4 * β * (W1p.value φ x ^ 2 * W1p.value v x * W1p.value ψ x +
        W1p.value u x * W1p.value φ x * W1p.value ψ x ^ 2) +
      4 * μ₂ * W1p.value v x * W1p.value ψ x ^ 3
  let f₄ : ℝ^[N] → ℝ := fun x ↦ μ₁ * W1p.value φ x ^ 4 +
    2 * β * W1p.value φ x ^ 2 * W1p.value ψ x ^ 2 + μ₂ * W1p.value ψ x ^ 4
  have hI₀ : Integrable f₀ volume :=
    (((q u u u u).const_mul μ₁).add ((q u u v v).const_mul (2 * β)) |>.add
      ((q v v v v).const_mul μ₂)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [f₀, Pi.add_apply]; ring)
  have hI₁a : Integrable f₁a volume :=
    (((q u u u φ).const_mul μ₁).add ((q u v v φ).const_mul β)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [f₁a, Pi.add_apply]; ring)
  have hI₁b : Integrable f₁b volume :=
    (((q v v v ψ).const_mul μ₂).add ((q u u v ψ).const_mul β)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [f₁b, Pi.add_apply]; ring)
  have hI₂ : Integrable f₂ volume :=
    (((((q u u φ φ).const_mul (6 * μ₁)).add ((q φ φ v v).const_mul (2 * β))).add
      ((q u φ v ψ).const_mul (8 * β))).add (((q u u ψ ψ).const_mul (2 * β)).add
      ((q v v ψ ψ).const_mul (6 * μ₂)))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [f₂, Pi.add_apply]; ring)
  have hI₃ : Integrable f₃ volume :=
    ((((q u φ φ φ).const_mul (4 * μ₁)).add ((q φ φ v ψ).const_mul (4 * β))).add
      (((q u φ ψ ψ).const_mul (4 * β)).add ((q v ψ ψ ψ).const_mul (4 * μ₂)))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [f₃, Pi.add_apply]; ring)
  have hI₄ : Integrable f₄ volume :=
    (((q φ φ φ φ).const_mul μ₁).add ((q φ φ ψ ψ).const_mul (2 * β)) |>.add
      ((q ψ ψ ψ ψ).const_mul μ₂)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [f₄, Pi.add_apply]; ring)
  let g₁ : ℝ^[N] → ℝ := fun x ↦ 4 * t * (f₁a x + f₁b x)
  let g₂ : ℝ^[N] → ℝ := fun x ↦ t ^ 2 * f₂ x
  let g₃ : ℝ^[N] → ℝ := fun x ↦ t ^ 3 * f₃ x
  let g₄ : ℝ^[N] → ℝ := fun x ↦ t ^ 4 * f₄ x
  have hg₁ : Integrable g₁ volume := (hI₁a.add hI₁b).const_mul (4 * t)
  have hg₂ : Integrable g₂ volume := hI₂.const_mul (t ^ 2)
  have hg₃ : Integrable g₃ volume := hI₃.const_mul (t ^ 3)
  have hg₄ : Integrable g₄ volume := hI₄.const_mul (t ^ 4)
  have hs₁ : Integrable (fun x ↦ f₀ x + g₁ x) volume := hI₀.add hg₁
  have hs₂ : Integrable (fun x ↦ (f₀ x + g₁ x) + g₂ x) volume := hs₁.add hg₂
  have hs₃ : Integrable (fun x ↦ ((f₀ x + g₁ x) + g₂ x) + g₃ x) volume := hs₂.add hg₃
  have hae : (fun x : ℝ^[N] ↦ μ₁ * W1p.value (u + t • φ) x ^ 4 +
        2 * β * W1p.value (u + t • φ) x ^ 2 * W1p.value (v + t • ψ) x ^ 2 +
        μ₂ * W1p.value (v + t • ψ) x ^ 4) =ᵐ[volume]
      fun x ↦ (((f₀ x + g₁ x) + g₂ x) + g₃ x) + g₄ x := by
    filter_upwards [value_add_smul_ae_vol u φ t, value_add_smul_ae_vol v ψ t] with x hxu hxv
    dsimp only [f₀, g₁, f₁a, f₁b, g₂, f₂, g₃, f₃, g₄, f₄]
    rw [hxu, hxv]
    ring
  rw [integral_congr_ae hae, integral_add hs₃ hg₄, integral_add hs₂ hg₃,
    integral_add hs₁ hg₂, integral_add hI₀ hg₁]
  have h1 : (∫ x, g₁ x) = 4 * t * ((∫ x, f₁a x) + ∫ x, f₁b x) := by
    dsimp only [g₁]
    rw [integral_const_mul]
    congr 1
    exact integral_add hI₁a hI₁b
  have h2 : (∫ x, g₂ x) = t ^ 2 * ∫ x, f₂ x := integral_const_mul (t ^ 2) f₂
  have h3 : (∫ x, g₃ x) = t ^ 3 * ∫ x, f₃ x := integral_const_mul (t ^ 3) f₃
  have h4 : (∫ x, g₄ x) = t ^ 4 * ∫ x, f₄ x := integral_const_mul (t ^ 4) f₄
  rw [h1, h2, h3, h4]

/-- **Euler--Lagrange variational characterization**: in dimensions $N \in \{2, 3\}$, a pair
$(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ is a weak solution of the coupled cubic
system `IsWeakCubicSystemSol μ₁ μ₂ β u v` if and only if $(u, v)$ is a critical point of
`energyFunctional μ₁ μ₂ β` along every perturbation $(\varphi, \psi) \in H^1(\mathbb{R}^N) \times
H^1(\mathbb{R}^N)$. -/
theorem isWeakCubicSystemSol_iff_eulerLagrange {N : ℕ} (hN : N = 2 ∨ N = 3)
    (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) :
    IsWeakCubicSystemSol μ₁ μ₂ β u v ↔
      ∀ φ ψ : H¹(⊤Ω[N]),
        HasDerivAt (fun t : ℝ ↦ energyFunctional μ₁ μ₂ β (u + t • φ) (v + t • ψ)) 0 0 := by
  have hderiv : ∀ φ ψ : H¹(⊤Ω[N]),
      HasDerivAt (fun t : ℝ ↦ energyFunctional μ₁ μ₂ β (u + t • φ) (v + t • ψ))
        ((⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ -
            ∫ x, (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
              W1p.value φ x) +
          (⟪W1p.gradient v, W1p.gradient ψ⟫_ℝ + ⟪W1p.value v, W1p.value ψ⟫_ℝ -
            ∫ x, (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
              W1p.value ψ x)) 0 := fun φ ψ ↦ by
    let c₀ : ℝ := (1 / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) -
      (1 / 4) * ∫ x : ℝ^[N], (μ₁ * W1p.value u x ^ 4 +
        2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 + μ₂ * W1p.value v x ^ 4)
    let c₁ : ℝ :=
      (⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ -
          ∫ x, (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
            W1p.value φ x) +
        (⟪W1p.gradient v, W1p.gradient ψ⟫_ℝ + ⟪W1p.value v, W1p.value ψ⟫_ℝ -
          ∫ x, (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
            W1p.value ψ x)
    let c₂ : ℝ := (1 / 2) * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) -
      (1 / 4) * ∫ x : ℝ^[N], (6 * μ₁ * W1p.value u x ^ 2 * W1p.value φ x ^ 2 +
        2 * β * (W1p.value φ x ^ 2 * W1p.value v x ^ 2 +
          4 * W1p.value u x * W1p.value φ x * W1p.value v x * W1p.value ψ x +
          W1p.value u x ^ 2 * W1p.value ψ x ^ 2) +
        6 * μ₂ * W1p.value v x ^ 2 * W1p.value ψ x ^ 2)
    let c₃ : ℝ := -((1 / 4) * ∫ x : ℝ^[N],
      (4 * μ₁ * W1p.value u x * W1p.value φ x ^ 3 +
        4 * β * (W1p.value φ x ^ 2 * W1p.value v x * W1p.value ψ x +
          W1p.value u x * W1p.value φ x * W1p.value ψ x ^ 2) +
        4 * μ₂ * W1p.value v x * W1p.value ψ x ^ 3))
    let c₄ : ℝ := -((1 / 4) * ∫ x : ℝ^[N], (μ₁ * W1p.value φ x ^ 4 +
        2 * β * W1p.value φ x ^ 2 * W1p.value ψ x ^ 2 + μ₂ * W1p.value ψ x ^ 4))
    have hpoly : (fun t : ℝ ↦ energyFunctional μ₁ μ₂ β (u + t • φ) (v + t • ψ)) =
        fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := funext fun t ↦ by
      rw [energyFunctional_def, norm_add_smul_sq_w1p u φ t, norm_add_smul_sq_w1p v ψ t,
        integral_quartic_add_smul hN μ₁ μ₂ β u v φ ψ t]
      dsimp only [c₀, c₁, c₂, c₃, c₄]
      ring
    rw [hpoly]
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₁ * t) (c₁ * 1) 0 := (hasDerivAt_id 0).const_mul c₁
    have hd2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) (c₂ * (2 * (0 : ℝ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂
    have hd3 : HasDerivAt (fun t : ℝ ↦ c₃ * t ^ 3) (c₃ * (3 * (0 : ℝ) ^ 2)) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul c₃
    have hd4 : HasDerivAt (fun t : ℝ ↦ c₄ * t ^ 4) (c₄ * (4 * (0 : ℝ) ^ 3)) 0 :=
      (hasDerivAt_pow 4 (0 : ℝ)).const_mul c₄
    exact (((((hasDerivAt_const (0 : ℝ) c₀).add hd1).add hd2).add hd3).add hd4).congr_deriv
      (by dsimp only [c₁]; ring)
  rw [isWeakCubicSystemSol_iff_of_dim hN]
  constructor
  · intro hsol φ ψ
    obtain ⟨h₁, _⟩ := hsol φ
    obtain ⟨_, h₂⟩ := hsol ψ
    refine (hderiv φ ψ).congr_deriv ?_
    linarith
  · intro hcrit φ
    have h₁ := (hderiv φ 0).unique (hcrit φ 0)
    have h₂ := (hderiv 0 φ).unique (hcrit 0 φ)
    have hz₁ := w1p_branch_zero_snd μ₂ β u v
    have hz₂ := w1p_branch_zero_fst μ₁ β u v
    exact ⟨by linarith, by linarith⟩

end EulerLagrange

/-! ### Proofs of the main weak-coupling uniqueness results -/

section MainResults

/-- Reduction of a synchronized common-potential weak solution $(y, y)$ to the scalar cubic
equation $-\Delta y + y = y^3$ when $\theta_1 + \theta_2 = 1$ and $\delta + \varepsilon = 1$. -/
theorem isWeakCubicNLS_of_synchronized_commonPot {N : ℕ} {δ ε θ₁ θ₂ : ℝ}
    (hθ : θ₁ + θ₂ = 1) (hδε : δ + ε = 1) {y : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol δ ε θ₁ θ₂ y y) :
    IsWeakCubicNLS y := by
  refine isWeakCubicNLS_iff.mpr fun φ ↦ ?_
  obtain ⟨hiV, hiδ, _, _, heq, _⟩ := isWeakCommonPotSol_iff.mp hsol φ
  let fLin : ℝ^[N] → ℝ := fun x ↦ W1p.value y x * W1p.value φ x
  let fPot : ℝ^[N] → ℝ := fun x ↦ commonPotV ε θ₁ θ₂ y y x * W1p.value y x * W1p.value φ x
  let fCub : ℝ^[N] → ℝ := fun x ↦ δ * W1p.value y x ^ 3 * W1p.value φ x
  have hlin : Integrable fLin volume :=
    (((Lp.memLp (W1p.value y)).integrable_mul (Lp.memLp (W1p.value φ))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [fLin, Pi.mul_apply])
  have hcube_eq : (fun x : ℝ^[N] ↦ W1p.value y x ^ 3 * W1p.value φ x) =
      fun x : ℝ^[N] ↦ (fLin x - fPot x) + fCub x := funext fun x ↦ by
    dsimp only [fLin, fPot, fCub]
    rw [commonPotV_apply, commonPotP_apply]
    calc W1p.value y x ^ 3 * W1p.value φ x
        = (δ + ε * (θ₁ + θ₂)) * W1p.value y x ^ 3 * W1p.value φ x := by
          rw [hθ, mul_one, hδε, one_mul]
      _ = W1p.value y x * W1p.value φ x -
            (1 - ε * (θ₁ * W1p.value y x ^ 2 + θ₂ * W1p.value y x ^ 2)) *
              W1p.value y x * W1p.value φ x +
            δ * W1p.value y x ^ 3 * W1p.value φ x := by ring
  have hsub_int : Integrable (fun x : ℝ^[N] ↦ fLin x - fPot x) volume := hlin.sub hiV
  have hint_cube : Integrable (fun x : ℝ^[N] ↦ W1p.value y x ^ 3 * W1p.value φ x) volume := by
    rw [hcube_eq]
    exact hsub_int.add hiδ
  refine ⟨hint_cube, ?_⟩
  have hint_inner : ⟪W1p.value y, W1p.value φ⟫_ℝ = ∫ x : ℝ^[N], fLin x := by
    rw [W1p.inner_value_eq_setIntegral, setIntegral_top_eq]
  have hint_split : (∫ x : ℝ^[N], W1p.value y x ^ 3 * W1p.value φ x) =
      (∫ x : ℝ^[N], fLin x) - (∫ x : ℝ^[N], fPot x) + ∫ x : ℝ^[N], fCub x := by
    rw [hcube_eq, integral_add hsub_int hiδ, integral_sub hlin hiV]
  rw [hint_split, ← hint_inner]
  dsimp only [fPot, fCub]
  linarith

/-- **Unordered radial weak-coupling uniqueness**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, every positive radial weak solution
$(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of `IsWeakCubicSystemSol μ₁ μ₂ β u v`
coincides with `(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β)`. -/
theorem weakCoupling_pos_radial_eq_syncSol {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hβ : 0 < β) (hmin : β < min μ₁ μ₂) {u v : H¹(⊤Ω[N])}
    (hu_rad : IsRadialW1p u) (hv_rad : IsRadialW1p v)
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    u = syncSol₁ hN μ₁ μ₂ β ∧ v = syncSol₂ hN μ₁ μ₂ β := by
  have hlam₁ : 0 < normScale₁ μ₁ μ₂ β := normScale₁_pos hβ hmin
  have hlam₂ : 0 < normScale₂ μ₁ μ₂ β := normScale₂_pos hβ hmin
  obtain ⟨_, _, _, hε_eq, _, _, _, hθ_sum, _⟩ := lemma3_1_params hβ hmin
  let y₁ : H¹(⊤Ω[N]) := (normScale₁ μ₁ μ₂ β)⁻¹ • u
  let y₂ : H¹(⊤Ω[N]) := (normScale₂ μ₁ μ₂ β)⁻¹ • v
  have hy_sol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂ :=
    (lemma3_1 hN hβ hmin).mp hsol
  have hy₁_rad : IsRadialW1p y₁ := hu_rad.smul _
  have hy₂_rad : IsRadialW1p y₂ := hv_rad.smul _
  have hy₁_pos : IsPosW1p y₁ := hu_pos.smul_pos (inv_pos.mpr hlam₁)
  have hy₂_pos : IsPosW1p y₂ := hv_pos.smul_pos (inv_pos.mpr hlam₂)
  have hy_eq : y₁ = y₂ :=
    (prop5_5 hN hβ hmin hy_sol hy₁_rad hy₂_rad hy₁_pos hy₂_pos).2
  rw [← hy_eq] at hy_sol
  have hy₁_nls : IsWeakCubicNLS y₁ :=
    isWeakCubicNLS_of_synchronized_commonPot hθ_sum (by linarith) hy_sol
  have hy₁_kwong : y₁ = kwongProfile hN :=
    eq_kwongProfile_of_isPosRadialCubicNLS hN hy₁_rad hy₁_pos hy₁_nls
  have hy₂_kwong : y₂ = kwongProfile hN := hy_eq.symm.trans hy₁_kwong
  refine ⟨?_, ?_⟩
  · rw [syncSol₁_def, ← hy₁_kwong]
    dsimp only [y₁]
    rw [smul_smul, mul_inv_cancel₀ hlam₁.ne', one_smul]
  · rw [syncSol₂_def, ← hy₂_kwong]
    dsimp only [y₂]
    rw [smul_smul, mul_inv_cancel₀ hlam₂.ne', one_smul]

/-- **Classification of positive radial solutions in the weak-coupling regime**: let
$N \in \{2, 3\}$, $\mu_1 \le \mu_2$, and $0 < \beta < \mu_1$ (hence $0 < \mu_1 \le \mu_2$). Every
positive radial weak solution $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of
$-\Delta u + u = \mu_1 u^3 + \beta u v^2$, $-\Delta v + v = \mu_2 v^3 + \beta u^2 v$ necessarily
has the synchronised form
$(u, v) = (\sqrt{(\mu_2 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w,
\sqrt{(\mu_1 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w)$, where $w = \mathrm{kwongProfile}\,hN$ is the
unique positive radial solution of $-\Delta w + w = w^3$ in $\mathbb{R}^N$. -/
theorem theorem1_1 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hμ₁₂ : μ₁ ≤ μ₂) (hβ₀ : 0 < β) (hβ₁ : β < μ₁) {u v : H¹(⊤Ω[N])}
    (hu_rad : IsRadialW1p u) (hv_rad : IsRadialW1p v)
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    u = Real.sqrt ((μ₂ - β) / (μ₁ * μ₂ - β ^ 2)) • kwongProfile hN ∧
      v = Real.sqrt ((μ₁ - β) / (μ₁ * μ₂ - β ^ 2)) • kwongProfile hN := by
  have hmin : β < min μ₁ μ₂ := lt_min hβ₁ (lt_of_lt_of_le hβ₁ hμ₁₂)
  obtain ⟨hu_eq, hv_eq⟩ :=
    weakCoupling_pos_radial_eq_syncSol hN hβ₀ hmin hu_rad hv_rad hu_pos hv_pos hsol
  rw [syncSol₁_def, normScale₁_def, normDet_def] at hu_eq
  rw [syncSol₂_def, normScale₂_def, normDet_def] at hv_eq
  exact ⟨hu_eq, hv_eq⟩

/-- **Existence and uniqueness of the positive radial solution in the weak-coupling regime**: for
$N \in \{2, 3\}$ and $0 < \beta < \min\{\mu_1, \mu_2\}$, the coupled cubic Schrödinger system
admits a unique positive radial weak solution pair in $H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$,
namely `(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β)`. -/
theorem existsUnique_pos_radial_cubicSystemSol {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hβ : 0 < β) (hmin : β < min μ₁ μ₂) :
    ∃! p : H¹(⊤Ω[N]) × H¹(⊤Ω[N]),
      IsRadialW1p p.1 ∧ IsRadialW1p p.2 ∧ IsPosW1p p.1 ∧ IsPosW1p p.2 ∧
      IsWeakCubicSystemSol μ₁ μ₂ β p.1 p.2 := by
  refine ⟨(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β),
    syncSol_weakCoupling_spec hN hβ hmin, ?_⟩
  rintro ⟨u, v⟩ ⟨hu_rad, hv_rad, hu_pos, hv_pos, hsol⟩
  obtain ⟨hu_eq, hv_eq⟩ :=
    weakCoupling_pos_radial_eq_syncSol hN hβ hmin hu_rad hv_rad hu_pos hv_pos hsol
  exact Prod.ext hu_eq hv_eq

/-- Smooth ($C^\infty$) classical-solution regularity of the precise representatives of any
positive weak solution $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ ($N \in \{2, 3\}$)
of `IsWeakCubicSystemSol μ₁ μ₂ β u v`. -/
theorem pos_radial_cubicSystemSol_smooth_classical {N : ℕ} (hN : N = 2 ∨ N = 3)
    (μ₁ μ₂ β : ℝ) {u v : H¹(⊤Ω[N])}
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
    let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)
    ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧
      ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] g₁) ∧
      ((W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume] g₂) ∧
      (∀ x : ℝ^[N], 0 < g₁ x ∧ 0 < g₂ x) ∧
      (∀ x : ℝ^[N], -Δ g₁ x + g₁ x = μ₁ * g₁ x ^ 3 + β * g₁ x * g₂ x ^ 2) ∧
      (∀ x : ℝ^[N], -Δ g₂ x + g₂ x = μ₂ * g₂ x ^ 3 + β * g₁ x ^ 2 * g₂ x) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩ :=
    exists_classical_pos_smooth_of_isWeakCubicSystemSol hN μ₁ μ₂ β hsol
      hu_pos.ne_zero hv_pos.ne_zero hu_pos.ae_nonneg hv_pos.ae_nonneg
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

private lemma inv_smul_smul_w1p {N : ℕ} {c : ℝ} (hc : c ≠ 0) (z : H¹(⊤Ω[N])) :
    c⁻¹ • (c • z) = z := by
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma inv_smul_translateH1_smul {N : ℕ} (x : ℝ^[N]) {c : ℝ} (hc : c ≠ 0)
    (z : H¹(⊤Ω[N])) :
    c⁻¹ • translateH1 x (c • z) = translateH1 x z := by
  rw [← translateH1_smul, inv_smul_smul_w1p hc]

private lemma translateH1_eq_of_smul_eq {N : ℕ} {c : ℝ} (hc : c ≠ 0) {w : H¹(⊤Ω[N])}
    {y₁ y₂ : ℝ^[N]} (heq : translateH1 y₁ (c • w) = translateH1 y₂ (c • w)) :
    translateH1 y₁ w = translateH1 y₂ w := by
  have h : c⁻¹ • translateH1 y₁ (c • w) = c⁻¹ • translateH1 y₂ (c • w) :=
    congrArg (fun z : H¹(⊤Ω[N]) ↦ c⁻¹ • z) heq
  rwa [inv_smul_translateH1_smul y₁ hc, inv_smul_translateH1_smul y₂ hc] at h

/-- **Unordered classification modulo simultaneous translation**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, every positive weak solution
$(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of `IsWeakCubicSystemSol μ₁ μ₂ β u v` is a
simultaneous spatial translate of `(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β)` by a unique vector
$x_0 \in \mathbb{R}^N$. -/
theorem weakCoupling_pos_classification_mod_translation {N : ℕ} (hN : N = 2 ∨ N = 3)
    {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂) {u v : H¹(⊤Ω[N])}
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    ∃! x₀ : ℝ^[N],
      u = translateH1 x₀ (syncSol₁ hN μ₁ μ₂ β) ∧
      v = translateH1 x₀ (syncSol₂ hN μ₁ μ₂ β) := by
  have hμ₁ : 0 < μ₁ := hβ.trans (lt_of_lt_of_le hmin (min_le_left _ _))
  have hμ₂ : 0 < μ₂ := hβ.trans (lt_of_lt_of_le hmin (min_le_right _ _))
  have hlam₁ : 0 < normScale₁ μ₁ μ₂ β := normScale₁_pos hβ hmin
  obtain ⟨x₀, u₀, v₀, hu₀_rad, hv₀_rad, hu₀_pos, hv₀_pos, hsol₀, hu_tr, hv_tr⟩ :=
    exists_translateH1_pos_radial_of_isWeakCubicSystemSol hN hμ₁ hμ₂ hβ hu_pos hv_pos hsol
  obtain ⟨hu₀_eq, hv₀_eq⟩ :=
    weakCoupling_pos_radial_eq_syncSol hN hβ hmin hu₀_rad hv₀_rad hu₀_pos hv₀_pos hsol₀
  have hu_eq : u = translateH1 x₀ (syncSol₁ hN μ₁ μ₂ β) := by rw [hu_tr, hu₀_eq]
  have hv_eq : v = translateH1 x₀ (syncSol₂ hN μ₁ μ₂ β) := by rw [hv_tr, hv₀_eq]
  refine ⟨x₀, ⟨hu_eq, hv_eq⟩, fun y ⟨hy₁, _⟩ ↦ ?_⟩
  have htr : translateH1 y (normScale₁ μ₁ μ₂ β • kwongProfile hN) =
      translateH1 x₀ (normScale₁ μ₁ μ₂ β • kwongProfile hN) := by
    rw [← syncSol₁_def]
    exact hy₁.symm.trans hu_eq
  exact translateH1_kwongProfile_injective hN (translateH1_eq_of_smul_eq hlam₁.ne' htr)

/-- **Sirakov's equal-frequency uniqueness conjecture in the weak-coupling range**: let
$N \in \{2, 3\}$, $\mu_1 \le \mu_2$, and $0 < \beta < \mu_1$ (so $0 < \mu_1 \le \mu_2$). Every
positive weak solution $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of
$-\Delta u + u = \mu_1 u^3 + \beta u v^2$, $-\Delta v + v = \mu_2 v^3 + \beta u^2 v$ has, for some
$x_0 \in \mathbb{R}^N$, the simultaneous-translate synchronised form
$u = T_{x_0}(\sqrt{(\mu_2 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w)$ and
$v = T_{x_0}(\sqrt{(\mu_1 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w)$, with almost-everywhere
pointwise evaluation $u(x) = \sqrt{(\mu_2 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w(x - x_0)$ and
$v(x) = \sqrt{(\mu_1 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w(x - x_0)$. -/
theorem cor1_3 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hμ₁₂ : μ₁ ≤ μ₂) (hβ₀ : 0 < β) (hβ₁ : β < μ₁) {u v : H¹(⊤Ω[N])}
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    ∃ x₀ : ℝ^[N],
      u = translateH1 x₀ (Real.sqrt ((μ₂ - β) / (μ₁ * μ₂ - β ^ 2)) • kwongProfile hN) ∧
      v = translateH1 x₀ (Real.sqrt ((μ₁ - β) / (μ₁ * μ₂ - β ^ 2)) • kwongProfile hN) ∧
      ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦
        Real.sqrt ((μ₂ - β) / (μ₁ * μ₂ - β ^ 2)) * W1p.value (kwongProfile hN) (x - x₀)) ∧
      ((W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦
        Real.sqrt ((μ₁ - β) / (μ₁ * μ₂ - β ^ 2)) * W1p.value (kwongProfile hN) (x - x₀)) := by
  have hmin : β < min μ₁ μ₂ := lt_min hβ₁ (lt_of_lt_of_le hβ₁ hμ₁₂)
  obtain ⟨x₀, ⟨hu_eq, hv_eq⟩, _⟩ :=
    weakCoupling_pos_classification_mod_translation hN hβ₀ hmin hu_pos hv_pos hsol
  rw [syncSol₁_def, normScale₁_def, normDet_def] at hu_eq
  rw [syncSol₂_def, normScale₂_def, normDet_def] at hv_eq
  let c₁ : ℝ := Real.sqrt ((μ₂ - β) / (μ₁ * μ₂ - β ^ 2))
  let c₂ : ℝ := Real.sqrt ((μ₁ - β) / (μ₁ * μ₂ - β ^ 2))
  have hae_smul : ∀ c : ℝ, (W1p.value (translateH1 x₀ (c • kwongProfile hN)) : ℝ^[N] → ℝ)
      =ᵐ[volume] fun x ↦ c * W1p.value (kwongProfile hN) (x - x₀) := fun c ↦ by
    have hsm : (W1p.value (c • kwongProfile hN) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ c * W1p.value (kwongProfile hN) x := by
      filter_upwards [(W1p.value_smul_ae c (kwongProfile hN)).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    have htr := (measurePreserving_sub_right (volume : Measure ℝ^[N]) x₀
      ).quasiMeasurePreserving.ae_eq_comp hsm
    filter_upwards [value_translateH1_ae x₀ (c • kwongProfile hN), htr] with x hx1 hx2
    exact hx1.trans hx2
  refine ⟨x₀, hu_eq, hv_eq, ?_, ?_⟩
  · rw [hu_eq]; exact hae_smul c₁
  · rw [hv_eq]; exact hae_smul c₂

/-- Unique-translation form of `cor1_3`: the translation center $x_0 \in \mathbb{R}^N$ in the
weak-coupling classification is uniquely determined by $(u, v)$. -/
theorem cor1_3_existsUnique {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hμ₁₂ : μ₁ ≤ μ₂) (hβ₀ : 0 < β) (hβ₁ : β < μ₁) {u v : H¹(⊤Ω[N])}
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    ∃! x₀ : ℝ^[N],
      u = translateH1 x₀ (Real.sqrt ((μ₂ - β) / (μ₁ * μ₂ - β ^ 2)) • kwongProfile hN) ∧
      v = translateH1 x₀ (Real.sqrt ((μ₁ - β) / (μ₁ * μ₂ - β ^ 2)) • kwongProfile hN) := by
  have hmin : β < min μ₁ μ₂ := lt_min hβ₁ (lt_of_lt_of_le hβ₁ hμ₁₂)
  simpa only [syncSol₁_def, syncSol₂_def, normScale₁_def, normScale₂_def, normDet_def] using
    weakCoupling_pos_classification_mod_translation hN hβ₀ hmin hu_pos hv_pos hsol

end MainResults

/-! ### Concrete intended-domain non-vacuity benchmarks -/

section NonVacuityBenchmarks

/-- **Asymmetric weak-coupling intended-domain benchmark** at $(\mu_1, \mu_2, \beta) = (2, 3, 1)$
in both dimensions $N = 2$ and $N = 3$: exhibits a genuine non-degenerate positive radial weak
solution pair $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ with distinct nonzero
components $u \ne v$, strict Pohozaev positivity $\mathscr{K}(1) > 0$ and $\mathscr{J}(1) > 0$,
and verified variational stationarity. -/
theorem asymmetric_weakCoupling_witness_joint_spec {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃ u v : H¹(⊤Ω[N]),
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      IsRadialW1p u ∧ IsRadialW1p v ∧ IsPosW1p u ∧ IsPosW1p v ∧
      IsWeakCubicSystemSol 2 3 1 u v ∧
      (∀ φ ψ : H¹(⊤Ω[N]),
        HasDerivAt (fun t : ℝ ↦ energyFunctional 2 3 1 (u + t • φ) (v + t • ψ)) 0 0) ∧
      0 < pohCorrK (N - 1) (normDelta 2 3 1) (normEps 2 3 1)
        (normTheta₁ 2 3 1) (normTheta₂ 2 3 1)
        (radialProfile (by omega) ((normScale₁ 2 3 1)⁻¹ • u))
        (radialProfile (by omega) ((normScale₂ 2 3 1)⁻¹ • v)) 1 ∧
      0 < pohSumJ (N - 1) (normDelta 2 3 1) (normTheta₁ 2 3 1) (normTheta₂ 2 3 1)
        (fun s ↦ 1 - normEps 2 3 1 * pohPotP (normTheta₁ 2 3 1) (normTheta₂ 2 3 1)
          (radialProfile (by omega) ((normScale₁ 2 3 1)⁻¹ • u))
          (radialProfile (by omega) ((normScale₂ 2 3 1)⁻¹ • v)) s)
        (radialProfile (by omega) ((normScale₁ 2 3 1)⁻¹ • u))
        (radialProfile (by omega) ((normScale₂ 2 3 1)⁻¹ • v)) 1 := by
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hmin : (1 : ℝ) < min 2 3 := by norm_num
  let u : H¹(⊤Ω[N]) := syncSol₁ hN 2 3 1
  let v : H¹(⊤Ω[N]) := syncSol₂ hN 2 3 1
  obtain ⟨hu_rad, hv_rad, hu_pos, hv_pos, hsol⟩ := syncSol_weakCoupling_spec hN hβ hmin
  have hne : u ≠ v := by
    intro heq
    have hsub : (normScale₁ 2 3 1 - normScale₂ 2 3 1) • kwongProfile hN = 0 := by
      rw [sub_smul, ← syncSol₁_def, ← syncSol₂_def]; exact sub_eq_zero.mpr heq
    have hsc : normScale₁ 2 3 1 = normScale₂ 2 3 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (kwongProfile_ne_zero hN))
    have hsq := congrArg (· ^ 2) hsc
    rw [normScale₁_def, normScale₂_def, normDet_def,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hy_sol : IsWeakCommonPotSol (normDelta 2 3 1) (normEps 2 3 1)
      (normTheta₁ 2 3 1) (normTheta₂ 2 3 1)
      ((normScale₁ 2 3 1)⁻¹ • u) ((normScale₂ 2 3 1)⁻¹ • v) :=
    (lemma3_1 hN hβ hmin).mp hsol
  have hy₁_pos : IsPosW1p ((normScale₁ 2 3 1)⁻¹ • u) :=
    hu_pos.smul_pos (inv_pos.mpr (normScale₁_pos hβ hmin))
  have hy₂_pos : IsPosW1p ((normScale₂ 2 3 1)⁻¹ • v) :=
    hv_pos.smul_pos (inv_pos.mpr (normScale₂_pos hβ hmin))
  have hpoh := prop4_4 hN hβ hmin hy_sol (hu_rad.smul _) (hv_rad.smul _) hy₁_pos hy₂_pos 1
    zero_lt_one
  exact ⟨u, v, hu_pos.ne_zero, hv_pos.ne_zero, hne, hu_rad, hv_rad, hu_pos, hv_pos, hsol,
    (isWeakCubicSystemSol_iff_eulerLagrange hN 2 3 1 u v).mp hsol, hpoh.1, hpoh.2.2⟩

/-- **Symmetric weak-coupling intended-domain benchmark** at $(\mu_1, \mu_2, \beta) = (2, 2, 1)$
(the equal-self-interaction boundary $\mu_1 = \mu_2$ of $\mu_1 \le \mu_2$) in both dimensions
$N = 2$ and $N = 3$: exhibits the unique positive radial weak solution $(u, v)$ with $u = v \ne 0$.
-/
theorem symmetric_weakCoupling_witness_joint_spec {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃ u v : H¹(⊤Ω[N]),
      u ≠ 0 ∧ u = v ∧
      IsRadialW1p u ∧ IsRadialW1p v ∧ IsPosW1p u ∧ IsPosW1p v ∧
      IsWeakCubicSystemSol 2 2 1 u v ∧
      u = Real.sqrt ((2 - 1) / (2 * 2 - 1 ^ 2)) • kwongProfile hN := by
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hmin : (1 : ℝ) < min 2 2 := by norm_num
  let u : H¹(⊤Ω[N]) := syncSol₁ hN 2 2 1
  let v : H¹(⊤Ω[N]) := syncSol₂ hN 2 2 1
  obtain ⟨hu_rad, hv_rad, hu_pos, hv_pos, hsol⟩ := syncSol_weakCoupling_spec hN hβ hmin
  have heq : u = v := by
    dsimp only [u, v]
    rw [syncSol₁_def, syncSol₂_def, normScale₁_def, normScale₂_def]
  have hth := theorem1_1 hN le_rfl hβ (by norm_num) hu_rad hv_rad hu_pos hv_pos hsol
  exact ⟨u, v, hu_pos.ne_zero, heq, hu_rad, hv_rad, hu_pos, hv_pos, hsol, hth.1⟩

end NonVacuityBenchmarks

end Papers.arxiv_2607_28279
