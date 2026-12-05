module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.GStability
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete Temporal Operators, Matrix Norms, and Energy Stability Infrastructure

Formalizes the three-level $\theta$-BDF temporal discretization operators, curvature-regularized
interpolation and extrapolation operators, discrete $F$- and $G$-norms, Lemma `lm:G-form`,
the discrete inner-product telescoping identity, and the inductive energy-stability recursion from
`arXiv:2608.26046` (`CHNS_final.tex`).

## Main declarations

- **Temporal operators & second-order consistency**: `interpOp`, `extrapOp`, `bdfDiff`,
  `interpOpSeq`, `extrapOpSeq`, `bdfDiffSeq` (`*_def`, `*_const`, `*_add`, `*_sub`, `*_smul`,
  `map_*`), `interpOp_linear`, `interpOp_quadratic_sub`, `extrapOp_linear`,
  `extrapOp_quadratic_sub`, `bdfDiff_quadratic`, `bdfDiff_div_dt_quadratic`,
  `norm_interpOp_sub_le`, `norm_extrapOp_sub_le`, `norm_bdfDiff_sub_smul_deriv_le`,
  `norm_bdfDiff_div_dt_sub_deriv_le`.
- **Matrices $F, G$, discrete norms & Lemma `lm:G-form`**: `coeffF`, `matF`, `matG2`, `matG`,
  `fNormSq`, `gNormSq`, `isSymm_matF`, `isPosDef_matF`, `isSymm_matG2`, `det_matG2`,
  `isPosDef_matG2`, `isSymm_matG`, `isPosDef_matG`, `gNormSq_nonneg`, `gNormSq_matG2_nonneg`,
  `not_exists_neg_gNormSq`, `lm_G_form_eq`, `lm_G_form_eq_and_ge`, `lm_G_form_le`,
  `gNormSq_lm_G_form_eq_and_ge`, `gNormSq_lm_G_form_le`.
- **Telescoping & induction**: `inner_bdfDiff_interpOp_eq`,
  `inner_bdfDiff_interpOp_euclidean_eq`, `inner_bdfDiffSeq_interpOpSeq_eq`,
  `sum_Ico_inner_bdfDiffSeq_interpOpSeq_eq`, `energy_stability_induction`.

## Source correspondence

- `CHNS_final.tex`:
  - Interpolation, extrapolation, and $\theta$-BDF operators (`\eqref{CHNS1}`, `\eqref{CHNS2a}`,
    `\eqref{CHNS3}`): `interpOp`, `extrapOp`, `bdfDiff`, `*Seq`, and second-order temporal
    consistency estimates.
  - Matrices $F$ and $G$ and discrete norms: `coeffF`, `matF`, `matG2`,
    `matG`, `fNormSq`, `gNormSq`, `isSymm_*`, `isPosDef_*`.
  - `\label{lm:G-form}` (`\eqref{G1}`, `\eqref{G2}`): `lm_G_form_eq`, `lm_G_form_eq_and_ge`,
    `lm_G_form_le`, `gNormSq_lm_G_form_eq_and_ge`, `gNormSq_lm_G_form_le`.
  - `\eqref{cpf2}`–`\eqref{cpf8}` & Theorem `\label{main-th}`: `inner_bdfDiff_interpOp_eq`,
    `inner_bdfDiff_interpOp_euclidean_eq`, `inner_bdfDiffSeq_interpOpSeq_eq`,
    `sum_Ico_inner_bdfDiffSeq_interpOpSeq_eq`, `energy_stability_induction`.

## Formalization Notes

- `CHNS_final.tex` remarks parenthetically
  that $\|[u, v]\|_G^2 = ([u, v], G[u, v])$ is an expression `"whose value could be negative"`.
  Under the standing assumptions $\theta \in (1/2, 1]$, $\varepsilon \ge 0$, $\nu > 0$ (and all
  $\theta > 1/2$, $\varepsilon \ge 0$, $\nu > 0$), `matG2` and `matG` are symmetric positive
  definite (`isPosDef_matG2`, `isPosDef_matG`, since `matG2 0 0 > 0` and
  `det (matG2 θ ν ε) = (2 * θ - 1) / 16 + θ * ε / (4 * ν) > 0`), so `gNormSq θ ν ε u v ≥ 0`
  everywhere (`gNormSq_nonneg`) and negative values cannot occur (`not_exists_neg_gNormSq`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_26046

/-! ### 1. Temporal Operators and Second-Order Consistency -/

section TemporalOperators

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Curvature-regularized temporal interpolation operator at $t_{n+\theta}$:
$\mathcal{J}_{n+\theta}^\epsilon(a) = \theta\frac{\nu+\epsilon}{\nu} a_{n+1} +
(1 - \theta\frac{\nu+2\epsilon}{\nu}) a_n + \theta\frac{\epsilon}{\nu} a_{n-1}$. -/
noncomputable def interpOp (θ ν ε : ℝ) (aPrev aCurr aNext : V) : V :=
  (θ * ((ν + ε) / ν)) • aNext + (1 - θ * ((ν + 2 * ε) / ν)) • aCurr + (θ * (ε / ν)) • aPrev
lemma interpOp_def (θ ν ε : ℝ) (aPrev aCurr aNext : V) :
    interpOp θ ν ε aPrev aCurr aNext =
      (θ * ((ν + ε) / ν)) • aNext + (1 - θ * ((ν + 2 * ε) / ν)) • aCurr +
        (θ * (ε / ν)) • aPrev := by rfl

/-- Second-order temporal extrapolation operator at $t_{n+\theta}$:
$\mathcal{H}_{n+\theta}(a) = (\theta + 1) a_n - \theta a_{n-1}$. -/
noncomputable def extrapOp (θ : ℝ) (aPrev aCurr : V) : V := (θ + 1) • aCurr - θ • aPrev
lemma extrapOp_def (θ : ℝ) (aPrev aCurr : V) :
    extrapOp θ aPrev aCurr = (θ + 1) • aCurr - θ • aPrev := by rfl

/-- Three-level $\theta$-BDF time-difference numerator:
$(\theta + \frac{1}{2}) a_{n+1} - 2\theta a_n + (\theta - \frac{1}{2}) a_{n-1}$. -/
noncomputable def bdfDiff (θ : ℝ) (aPrev aCurr aNext : V) : V :=
  (θ + 1 / 2) • aNext - (2 * θ) • aCurr + (θ - 1 / 2) • aPrev
lemma bdfDiff_def (θ : ℝ) (aPrev aCurr aNext : V) :
    bdfDiff θ aPrev aCurr aNext =
      (θ + 1 / 2) • aNext - (2 * θ) • aCurr + (θ - 1 / 2) • aPrev := by rfl

@[simp, grind =] lemma interpOp_const (θ ν ε : ℝ) (a : V) : interpOp θ ν ε a a a = a := by
  by_cases hν : ν = 0
  · simp [interpOp_def, hν]
  · rw [interpOp_def, add_assoc, ← add_smul, ← add_smul,
      show θ * ((ν + ε) / ν) + (1 - θ * ((ν + 2 * ε) / ν) + θ * (ε / ν)) = 1 by
        field_simp [hν]; ring, one_smul]
@[simp, grind =] lemma interpOp_add (θ ν ε : ℝ) (p₁ c₁ n₁ p₂ c₂ n₂ : V) :
    interpOp θ ν ε (p₁ + p₂) (c₁ + c₂) (n₁ + n₂) =
      interpOp θ ν ε p₁ c₁ n₁ + interpOp θ ν ε p₂ c₂ n₂ := by
  simp only [interpOp_def, smul_add]; abel
@[simp, grind =] lemma interpOp_sub (θ ν ε : ℝ) (p₁ c₁ n₁ p₂ c₂ n₂ : V) :
    interpOp θ ν ε (p₁ - p₂) (c₁ - c₂) (n₁ - n₂) =
      interpOp θ ν ε p₁ c₁ n₁ - interpOp θ ν ε p₂ c₂ n₂ := by
  simp only [interpOp_def, smul_sub]; abel
@[simp, grind =] lemma interpOp_smul (θ ν ε r : ℝ) (aPrev aCurr aNext : V) :
    interpOp θ ν ε (r • aPrev) (r • aCurr) (r • aNext) =
      r • interpOp θ ν ε aPrev aCurr aNext := by simp only [interpOp_def, smul_add, smul_comm _ r]
/-- Any `ℝ`-linear map commutes with `interpOp`. -/
@[simp, grind =] lemma map_interpOp {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (θ ν ε : ℝ) (aPrev aCurr aNext : V) :
    f (interpOp θ ν ε aPrev aCurr aNext) = interpOp θ ν ε (f aPrev) (f aCurr) (f aNext) := by
  simp only [interpOp_def, map_add, map_smul]

@[simp, grind =] lemma extrapOp_const (θ : ℝ) (a : V) : extrapOp θ a a = a := by
  rw [extrapOp_def, add_smul, one_smul]; abel
@[simp, grind =] lemma extrapOp_add (θ : ℝ) (p₁ c₁ p₂ c₂ : V) :
    extrapOp θ (p₁ + p₂) (c₁ + c₂) = extrapOp θ p₁ c₁ + extrapOp θ p₂ c₂ := by
  simp only [extrapOp_def, smul_add]; abel
@[simp, grind =] lemma extrapOp_sub (θ : ℝ) (p₁ c₁ p₂ c₂ : V) :
    extrapOp θ (p₁ - p₂) (c₁ - c₂) = extrapOp θ p₁ c₁ - extrapOp θ p₂ c₂ := by
  simp only [extrapOp_def, smul_sub]; abel
@[simp, grind =] lemma extrapOp_smul (θ r : ℝ) (aPrev aCurr : V) :
    extrapOp θ (r • aPrev) (r • aCurr) = r • extrapOp θ aPrev aCurr := by
  simp only [extrapOp_def, smul_sub, smul_comm _ r]
/-- Any `ℝ`-linear map commutes with `extrapOp`. -/
@[simp, grind =] lemma map_extrapOp {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (θ : ℝ) (aPrev aCurr : V) :
    f (extrapOp θ aPrev aCurr) = extrapOp θ (f aPrev) (f aCurr) := by
  simp only [extrapOp_def, map_sub, map_smul]

@[simp, grind =] lemma bdfDiff_const (θ : ℝ) (a : V) : bdfDiff θ a a a = 0 := by
  rw [bdfDiff_def, show (θ + 1 / 2) • a - (2 * θ) • a + (θ - 1 / 2) • a =
      ((θ + 1 / 2) - 2 * θ + (θ - 1 / 2)) • a by simp only [add_smul, sub_smul],
    show (θ + 1 / 2) - 2 * θ + (θ - 1 / 2) = 0 by ring, zero_smul]
@[simp, grind =] lemma bdfDiff_add (θ : ℝ) (p₁ c₁ n₁ p₂ c₂ n₂ : V) :
    bdfDiff θ (p₁ + p₂) (c₁ + c₂) (n₁ + n₂) =
      bdfDiff θ p₁ c₁ n₁ + bdfDiff θ p₂ c₂ n₂ := by
  simp only [bdfDiff_def, smul_add]; abel
@[simp, grind =] lemma bdfDiff_sub (θ : ℝ) (p₁ c₁ n₁ p₂ c₂ n₂ : V) :
    bdfDiff θ (p₁ - p₂) (c₁ - c₂) (n₁ - n₂) =
      bdfDiff θ p₁ c₁ n₁ - bdfDiff θ p₂ c₂ n₂ := by
  simp only [bdfDiff_def, smul_sub]; abel
@[simp, grind =] lemma bdfDiff_smul (θ r : ℝ) (aPrev aCurr aNext : V) :
    bdfDiff θ (r • aPrev) (r • aCurr) (r • aNext) = r • bdfDiff θ aPrev aCurr aNext := by
  simp only [bdfDiff_def, smul_add, smul_sub, smul_comm _ r]
/-- Any `ℝ`-linear map commutes with `bdfDiff`. -/
@[simp, grind =] lemma map_bdfDiff {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (θ : ℝ) (aPrev aCurr aNext : V) :
    f (bdfDiff θ aPrev aCurr aNext) = bdfDiff θ (f aPrev) (f aCurr) (f aNext) := by
  simp only [bdfDiff_def, map_add, map_sub, map_smul]

/-- Sequence wrapper for `interpOp` at step `n` (`n ≥ 1`). -/
noncomputable def interpOpSeq (θ ν ε : ℝ) (a : ℕ → V) (n : ℕ) : V :=
  interpOp θ ν ε (a (n - 1)) (a n) (a (n + 1))
lemma interpOpSeq_def (θ ν ε : ℝ) (a : ℕ → V) (n : ℕ) :
    interpOpSeq θ ν ε a n = interpOp θ ν ε (a (n - 1)) (a n) (a (n + 1)) := by rfl
@[simp, grind =] lemma interpOpSeq_apply (θ ν ε : ℝ) (a : ℕ → V) (n : ℕ) :
    interpOpSeq θ ν ε a n = interpOp θ ν ε (a (n - 1)) (a n) (a (n + 1)) := by rfl
lemma interpOpSeq_succ (θ ν ε : ℝ) (a : ℕ → V) (n : ℕ) :
    interpOpSeq θ ν ε a (n + 1) = interpOp θ ν ε (a n) (a (n + 1)) (a (n + 2)) := by simp
lemma interpOpSeq_add (θ ν ε : ℝ) (a b : ℕ → V) (n : ℕ) :
    interpOpSeq θ ν ε (a + b) n = interpOpSeq θ ν ε a n + interpOpSeq θ ν ε b n := by simp
lemma interpOpSeq_sub (θ ν ε : ℝ) (a b : ℕ → V) (n : ℕ) :
    interpOpSeq θ ν ε (a - b) n = interpOpSeq θ ν ε a n - interpOpSeq θ ν ε b n := by simp
lemma interpOpSeq_smul (θ ν ε r : ℝ) (a : ℕ → V) (n : ℕ) :
    interpOpSeq θ ν ε (r • a) n = r • interpOpSeq θ ν ε a n := by simp
/-- Any `ℝ`-linear map commutes with `interpOpSeq`. -/
lemma map_interpOpSeq {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (θ ν ε : ℝ) (a : ℕ → V) (n : ℕ) :
    f (interpOpSeq θ ν ε a n) = interpOpSeq θ ν ε (f ∘ a) n := by simp

/-- Sequence wrapper for `extrapOp` at step `n` (`n ≥ 1`). -/
noncomputable def extrapOpSeq (θ : ℝ) (a : ℕ → V) (n : ℕ) : V := extrapOp θ (a (n - 1)) (a n)
lemma extrapOpSeq_def (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    extrapOpSeq θ a n = extrapOp θ (a (n - 1)) (a n) := by rfl
@[simp, grind =] lemma extrapOpSeq_apply (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    extrapOpSeq θ a n = extrapOp θ (a (n - 1)) (a n) := by rfl
lemma extrapOpSeq_succ (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    extrapOpSeq θ a (n + 1) = extrapOp θ (a n) (a (n + 1)) := by simp
lemma extrapOpSeq_add (θ : ℝ) (a b : ℕ → V) (n : ℕ) :
    extrapOpSeq θ (a + b) n = extrapOpSeq θ a n + extrapOpSeq θ b n := by simp
lemma extrapOpSeq_sub (θ : ℝ) (a b : ℕ → V) (n : ℕ) :
    extrapOpSeq θ (a - b) n = extrapOpSeq θ a n - extrapOpSeq θ b n := by simp
lemma extrapOpSeq_smul (θ r : ℝ) (a : ℕ → V) (n : ℕ) :
    extrapOpSeq θ (r • a) n = r • extrapOpSeq θ a n := by simp
/-- Any `ℝ`-linear map commutes with `extrapOpSeq`. -/
lemma map_extrapOpSeq {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    f (extrapOpSeq θ a n) = extrapOpSeq θ (f ∘ a) n := by simp

/-- Sequence wrapper for `bdfDiff` at step `n` (`n ≥ 1`). -/
noncomputable def bdfDiffSeq (θ : ℝ) (a : ℕ → V) (n : ℕ) : V :=
  bdfDiff θ (a (n - 1)) (a n) (a (n + 1))
lemma bdfDiffSeq_def (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    bdfDiffSeq θ a n = bdfDiff θ (a (n - 1)) (a n) (a (n + 1)) := by rfl
@[simp, grind =] lemma bdfDiffSeq_apply (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    bdfDiffSeq θ a n = bdfDiff θ (a (n - 1)) (a n) (a (n + 1)) := by rfl
lemma bdfDiffSeq_succ (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    bdfDiffSeq θ a (n + 1) = bdfDiff θ (a n) (a (n + 1)) (a (n + 2)) := by simp
lemma bdfDiffSeq_add (θ : ℝ) (a b : ℕ → V) (n : ℕ) :
    bdfDiffSeq θ (a + b) n = bdfDiffSeq θ a n + bdfDiffSeq θ b n := by simp
lemma bdfDiffSeq_sub (θ : ℝ) (a b : ℕ → V) (n : ℕ) :
    bdfDiffSeq θ (a - b) n = bdfDiffSeq θ a n - bdfDiffSeq θ b n := by simp
lemma bdfDiffSeq_smul (θ r : ℝ) (a : ℕ → V) (n : ℕ) :
    bdfDiffSeq θ (r • a) n = r • bdfDiffSeq θ a n := by simp
/-- Any `ℝ`-linear map commutes with `bdfDiffSeq`. -/
lemma map_bdfDiffSeq {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (θ : ℝ) (a : ℕ → V) (n : ℕ) :
    f (bdfDiffSeq θ a n) = bdfDiffSeq θ (f ∘ a) n := by simp

end TemporalOperators

section TemporalConsistency

/-- `interpOp` is exact on all affine curves $s \mapsto a_0 + s \cdot a_1$ at
$t + \theta \Delta t$ whenever $\nu \ne 0$. -/
theorem interpOp_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (a₀ a₁ : V) (t dt : ℝ) :
    interpOp θ ν ε (a₀ + (t - dt) • a₁) (a₀ + t • a₁) (a₀ + (t + dt) • a₁) =
      a₀ + (t + θ * dt) • a₁ := by
  have h0 : θ * ((ν + ε) / ν) + (1 - θ * ((ν + 2 * ε) / ν)) + θ * (ε / ν) = 1 := by
    field_simp [hν]; ring
  have h1 : θ * ((ν + ε) / ν) * (t + dt) + (1 - θ * ((ν + 2 * ε) / ν)) * t +
      θ * (ε / ν) * (t - dt) = t + θ * dt := by field_simp [hν]; ring
  rw [interpOp_def, show (θ * ((ν + ε) / ν)) • (a₀ + (t + dt) • a₁) +
      (1 - θ * ((ν + 2 * ε) / ν)) • (a₀ + t • a₁) +
      (θ * (ε / ν)) • (a₀ + (t - dt) • a₁) =
      (θ * ((ν + ε) / ν) + (1 - θ * ((ν + 2 * ε) / ν)) + θ * (ε / ν)) • a₀ +
      (θ * ((ν + ε) / ν) * (t + dt) + (1 - θ * ((ν + 2 * ε) / ν)) * t +
        θ * (ε / ν) * (t - dt)) • a₁ by module, h0, h1, one_smul]

/-- Exact $O(\Delta t^2)$ interpolation residual of `interpOp` on any quadratic curve
$q(s) = a_0 + s \cdot a_1 + s^2 \cdot a_2$ at $t + \theta \Delta t$ whenever $\nu \ne 0$. -/
theorem interpOp_quadratic_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (a₀ a₁ a₂ : V) (t dt : ℝ) :
    let q : ℝ → V := fun s ↦ a₀ + s • a₁ + s ^ 2 • a₂
    interpOp θ ν ε (q (t - dt)) (q t) (q (t + dt)) - q (t + θ * dt) =
      ((θ * ((ν + 2 * ε) / ν) - θ ^ 2) * dt ^ 2) • a₂ := by
  intro q; have hlin := interpOp_linear θ hν ε a₀ a₁ t dt
  have hsplit : interpOp θ ν ε (q (t - dt)) (q t) (q (t + dt)) =
      (a₀ + (t + θ * dt) • a₁) +
        interpOp θ ν ε ((t - dt) ^ 2 • a₂) (t ^ 2 • a₂) ((t + dt) ^ 2 • a₂) := by
    simp only [q, interpOp_add, hlin]
  rw [hsplit]; dsimp only [q]
  rw [show (a₀ + (t + θ * dt) • a₁) +
      interpOp θ ν ε ((t - dt) ^ 2 • a₂) (t ^ 2 • a₂) ((t + dt) ^ 2 • a₂) -
      (a₀ + (t + θ * dt) • a₁ + (t + θ * dt) ^ 2 • a₂) =
      (θ * ((ν + ε) / ν) * (t + dt) ^ 2 + (1 - θ * ((ν + 2 * ε) / ν)) * t ^ 2 +
        θ * (ε / ν) * (t - dt) ^ 2 - (t + θ * dt) ^ 2) • a₂ by rw [interpOp_def]; module,
    show θ * ((ν + ε) / ν) * (t + dt) ^ 2 + (1 - θ * ((ν + 2 * ε) / ν)) * t ^ 2 +
      θ * (ε / ν) * (t - dt) ^ 2 - (t + θ * dt) ^ 2 =
      (θ * ((ν + 2 * ε) / ν) - θ ^ 2) * dt ^ 2 by field_simp [hν]; ring]

/-- `extrapOp` is exact on all affine curves $s \mapsto a_0 + s \cdot a_1$ at
$t + \theta \Delta t$. -/
theorem extrapOp_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) (a₀ a₁ : V) (t dt : ℝ) :
    extrapOp θ (a₀ + (t - dt) • a₁) (a₀ + t • a₁) = a₀ + (t + θ * dt) • a₁ := by
  rw [extrapOp_def, show (θ + 1) • (a₀ + t • a₁) - θ • (a₀ + (t - dt) • a₁) =
      ((θ + 1) - θ) • a₀ + ((θ + 1) * t - θ * (t - dt)) • a₁ by module,
    show (θ + 1 : ℝ) - θ = 1 by ring, show (θ + 1) * t - θ * (t - dt) = t + θ * dt by ring,
    one_smul]

/-- Exact $O(\Delta t^2)$ extrapolation residual of `extrapOp` on any quadratic curve
$q(s) = a_0 + s \cdot a_1 + s^2 \cdot a_2$ at $t + \theta \Delta t$. -/
theorem extrapOp_quadratic_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) (a₀ a₁ a₂ : V) (t dt : ℝ) :
    let q : ℝ → V := fun s ↦ a₀ + s • a₁ + s ^ 2 • a₂
    extrapOp θ (q (t - dt)) (q t) - q (t + θ * dt) = (-(θ * (θ + 1)) * dt ^ 2) • a₂ := by
  intro q; have hlin := extrapOp_linear θ a₀ a₁ t dt
  have hsplit : extrapOp θ (q (t - dt)) (q t) =
      (a₀ + (t + θ * dt) • a₁) + extrapOp θ ((t - dt) ^ 2 • a₂) (t ^ 2 • a₂) := by
    simp only [q, extrapOp_add, hlin]
  rw [hsplit]; dsimp only [q]
  rw [show (a₀ + (t + θ * dt) • a₁) + extrapOp θ ((t - dt) ^ 2 • a₂) (t ^ 2 • a₂) -
      (a₀ + (t + θ * dt) • a₁ + (t + θ * dt) ^ 2 • a₂) =
      ((θ + 1) * t ^ 2 - θ * (t - dt) ^ 2 - (t + θ * dt) ^ 2) • a₂ by
    rw [extrapOp_def]; module,
    show (θ + 1) * t ^ 2 - θ * (t - dt) ^ 2 - (t + θ * dt) ^ 2 = -(θ * (θ + 1)) * dt ^ 2 by
      ring]

/-- `bdfDiff` is exact on all quadratic curves $s \mapsto a_0 + s \cdot a_1 + s^2 \cdot a_2$:
it reproduces $\Delta t (a_1 + 2(t + \theta \Delta t) a_2)$ identically. -/
theorem bdfDiff_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) (a₀ a₁ a₂ : V) (t dt : ℝ) :
    let q : ℝ → V := fun s ↦ a₀ + s • a₁ + s ^ 2 • a₂
    bdfDiff θ (q (t - dt)) (q t) (q (t + dt)) = dt • (a₁ + (2 * (t + θ * dt)) • a₂) := by
  intro q; dsimp only [q]
  rw [bdfDiff_def, show (θ + 1 / 2) • (a₀ + (t + dt) • a₁ + (t + dt) ^ 2 • a₂) -
      (2 * θ) • (a₀ + t • a₁ + t ^ 2 • a₂) +
      (θ - 1 / 2) • (a₀ + (t - dt) • a₁ + (t - dt) ^ 2 • a₂) =
      ((θ + 1 / 2) - 2 * θ + (θ - 1 / 2)) • a₀ +
      ((θ + 1 / 2) * (t + dt) - (2 * θ) * t + (θ - 1 / 2) * (t - dt)) • a₁ +
      ((θ + 1 / 2) * (t + dt) ^ 2 - (2 * θ) * t ^ 2 + (θ - 1 / 2) * (t - dt) ^ 2) • a₂ by
    module,
    show (θ + 1 / 2) - 2 * θ + (θ - 1 / 2) = 0 by ring,
    show (θ + 1 / 2) * (t + dt) - (2 * θ) * t + (θ - 1 / 2) * (t - dt) = dt by ring,
    show (θ + 1 / 2) * (t + dt) ^ 2 - (2 * θ) * t ^ 2 + (θ - 1 / 2) * (t - dt) ^ 2 =
      dt * (2 * (t + θ * dt)) by ring, zero_smul, zero_add, ← smul_smul, ← smul_add]

/-- Divided three-level $\theta$-BDF difference quotient is exact at $t + \theta \Delta t$
on every quadratic curve $q(s) = a_0 + s \cdot a_1 + s^2 \cdot a_2$ in a real normed space
for $\Delta t \ne 0$. -/
theorem bdfDiff_div_dt_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (a₀ a₁ a₂ : E) (t : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    let q : ℝ → E := fun s ↦ a₀ + s • a₁ + s ^ 2 • a₂
    (1 / dt) • bdfDiff θ (q (t - dt)) (q t) (q (t + dt)) = deriv q (t + θ * dt) := by
  intro q; have hquad := bdfDiff_quadratic θ a₀ a₁ a₂ t dt; dsimp only [q] at hquad ⊢
  rw [hquad, smul_smul, one_div_mul_cancel hdt, one_smul]
  have h1 : HasDerivAt (fun s : ℝ ↦ a₀ + s • a₁) ((0 : E) + (1 : ℝ) • a₁) (t + θ * dt) :=
    (hasDerivAt_const (t + θ * dt) a₀).fun_add ((hasDerivAt_id (t + θ * dt)).smul_const a₁)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 • a₂) ((2 * (t + θ * dt)) • a₂) (t + θ * dt) := by
    simpa [mul_one] using ((hasDerivAt_pow 2 (t + θ * dt)).smul_const a₂)
  exact (show HasDerivAt (fun s : ℝ ↦ a₀ + s • a₁ + s ^ 2 • a₂)
    (a₁ + (2 * (t + θ * dt)) • a₂) (t + θ * dt) by
    simpa only [zero_add, one_smul] using h1.fun_add h2).deriv.symm

private lemma taylor_order1_remainder_real {f : ℝ → ℝ} {a b t x M₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (ht : t ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hM₂ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 2 f s| ≤ M₂) :
    |f x - f t - (x - t) * deriv f t| ≤ (1 / 2 : ℝ) * M₂ * (x - t) ^ 2 := by
  rcases eq_or_ne t x with rfl | htx
  · simp
  have hsub := Set.uIcc_subset_Icc ht hx
  obtain ⟨ξ, hξ, hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) htx (hf.contDiffOn.mono hsub)
  have h1 : derivWithin f (Set.uIcc t x) t = deriv f t :=
    (hf.differentiable (by norm_num) t).derivWithin (uniqueDiffOn_uIcc htx t Set.left_mem_uIcc)
  have htay : taylorWithinEval f 1 (Set.uIcc t x) t x = f t + (x - t) * deriv f t := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_one, h1]
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [htay] at hlag; simp only [Nat.reduceAdd, hfact] at hlag
  rw [show f x - f t - (x - t) * deriv f t = iteratedDeriv 2 f ξ * (x - t) ^ 2 / 2 by linarith,
    abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (x - t))]
  nlinarith [hM₂ ξ (hsub (Set.Ioo_subset_Icc_self hξ)), sq_nonneg (x - t)]

private lemma taylor_order2_remainder_real {f : ℝ → ℝ} {a b t x M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (ht : t ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hM₃ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 3 f s| ≤ M₃) :
    |f x - f t - (x - t) * deriv f t - ((x - t) ^ 2 / 2) * iteratedDeriv 2 f t| ≤
      (1 / 6 : ℝ) * M₃ * |x - t| ^ 3 := by
  rcases eq_or_ne t x with rfl | htx
  · simp
  have hsub := Set.uIcc_subset_Icc ht hx
  obtain ⟨ξ, hξ, hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) htx (hf.contDiffOn.mono hsub)
  have hu := uniqueDiffOn_uIcc htx
  have h1 : derivWithin f (Set.uIcc t x) t = deriv f t :=
    (hf.differentiable (by norm_num) t).derivWithin (hu t Set.left_mem_uIcc)
  have h2 : iteratedDerivWithin 2 f (Set.uIcc t x) t = iteratedDeriv 2 f t :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by norm_num)) Set.left_mem_uIcc
  have htay1 : taylorWithinEval f 1 (Set.uIcc t x) t x = f t + (x - t) * deriv f t := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_one, h1]
  have htay : taylorWithinEval f 2 (Set.uIcc t x) t x =
      f t + (x - t) * deriv f t + ((x - t) ^ 2 / 2) * iteratedDeriv 2 f t := by
    rw [taylorWithinEval_succ, htay1, h2]
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, smul_eq_mul]; ring
  have hfact : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  rw [htay] at hlag; simp only [Nat.reduceAdd, hfact] at hlag
  have hdiff : f x - f t - (x - t) * deriv f t - ((x - t) ^ 2 / 2) * iteratedDeriv 2 f t =
      iteratedDeriv 3 f ξ * (x - t) ^ 3 / 6 := by linarith
  rw [hdiff, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  nlinarith [hM₃ ξ (hsub (Set.Ioo_subset_Icc_self hξ)), pow_nonneg (abs_nonneg (x - t)) 3]

private lemma iteratedDeriv_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) {n : ℕ} {a : ℝ → E} (ha : ContDiff ℝ n a) :
    ∀ k ≤ n, ∀ s : ℝ, iteratedDeriv k (fun u ↦ φ (a u)) s = φ (iteratedDeriv k a s) := by
  have ha_cd := contDiff_nat_iff_iteratedDeriv.mp ha
  intro k; induction k with
  | zero => intro _ s; simp
  | succ k ih =>
    intro hkn s
    have hfun : iteratedDeriv k (fun u ↦ φ (a u)) = fun u ↦ φ (iteratedDeriv k a u) :=
      funext (ih (Nat.le_of_succ_le hkn))
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    exact (φ.hasFDerivAt.comp_hasDerivAt s (ha_cd.2 k (Nat.lt_of_succ_le hkn) s).hasDerivAt).deriv

private lemma abs_iteratedDeriv_clm_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) {n k : ℕ} (hkn : k ≤ n)
    {a : ℝ → E} (ha : ContDiff ℝ n a) {I : Set ℝ} {M : ℝ}
    (hM : ∀ s ∈ I, ‖iteratedDeriv k a s‖ ≤ M) :
    ∀ s ∈ I, |iteratedDeriv k (fun u ↦ φ (a u)) s| ≤ M := fun s hs ↦ by
  rw [iteratedDeriv_clm_comp φ ha k hkn s, ← Real.norm_eq_abs]
  exact (φ.le_opNorm _).trans
    ((mul_le_mul hφ (hM s hs) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))

private lemma norm_eq_abs_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ‖v‖ = |φ v| := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ v
  exact ⟨φ, hφ_norm, by rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]⟩
private lemma abs_combo3_le (a x b y z : ℝ) :
    |a * x + b * y - z| ≤ |a| * |x| + |b| * |y| + |z| := by
  rw [← abs_mul a x, ← abs_mul b y]
  linarith [abs_sub (a * x + b * y) z, abs_add_le (a * x) (b * y)]
private lemma mem_Icc_symm_of_abs_le {t R x : ℝ} (h : |x - t| ≤ R) :
    x ∈ Set.Icc (t - R) (t + R) := by
  rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
private lemma points_mem_window (t dt θ : ℝ) :
    let a := t - max 1 |θ| * |dt|; let b := t + max 1 |θ| * |dt|
    t ∈ Set.Icc a b ∧ t - dt ∈ Set.Icc a b ∧ t + dt ∈ Set.Icc a b ∧
      t + θ * dt ∈ Set.Icc a b := by
  have h1 : |dt| ≤ max 1 |θ| * |dt| := le_mul_of_one_le_left (abs_nonneg dt) (le_max_left 1 |θ|)
  have hθ : |θ * dt| ≤ max 1 |θ| * |dt| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right 1 |θ|) (abs_nonneg dt)
  exact ⟨mem_Icc_symm_of_abs_le (by simp [mul_nonneg (by positivity : (0 : ℝ) ≤ max 1 |θ|)
      (abs_nonneg dt)]), mem_Icc_symm_of_abs_le (by simpa [abs_neg] using h1),
    mem_Icc_symm_of_abs_le (by simpa using h1), mem_Icc_symm_of_abs_le (by simpa using hθ)⟩
private lemma taylor1_window_bounds {f : ℝ → ℝ} {t dt θ M₂ : ℝ} (hf : ContDiff ℝ 2 f)
    (hf_M₂ : ∀ s ∈ Set.Icc (t - max 1 |θ| * |dt|) (t + max 1 |θ| * |dt|),
      |iteratedDeriv 2 f s| ≤ M₂) :
    |f (t + dt) - f t - dt * deriv f t| ≤ (1 / 2 : ℝ) * M₂ * dt ^ 2 ∧
      |f (t - dt) - f t - (-dt) * deriv f t| ≤ (1 / 2 : ℝ) * M₂ * dt ^ 2 ∧
      |f (t + θ * dt) - f t - (θ * dt) * deriv f t| ≤ (1 / 2 : ℝ) * M₂ * (θ * dt) ^ 2 := by
  obtain ⟨ht, hsub, hadd, hth⟩ := points_mem_window t dt θ
  exact ⟨by simpa [add_sub_cancel_left] using taylor_order1_remainder_real hf ht hadd hf_M₂,
    by simpa [sub_sub_cancel_left, neg_sq] using taylor_order1_remainder_real hf ht hsub hf_M₂,
    by simpa [add_sub_cancel_left] using taylor_order1_remainder_real hf ht hth hf_M₂⟩

/-- Second-order temporal consistency ($O(\Delta t^2)$ Taylor bound) for `interpOp` on any
$C^2$ (and in particular $C^3$) curve `a : ℝ → E` in a real normed space when `ν ≠ 0`. -/
theorem norm_interpOp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) {a : ℝ → E} (ha : ContDiff ℝ 2 a) {t dt M₂ : ℝ}
    (hM₂ : ∀ s ∈ Set.Icc (t - max 1 |θ| * |dt|) (t + max 1 |θ| * |dt|),
      ‖iteratedDeriv 2 a s‖ ≤ M₂) :
    ‖interpOp θ ν ε (a (t - dt)) (a t) (a (t + dt)) - a (t + θ * dt)‖ ≤
      (1 / 2 : ℝ) * (|θ * ((ν + ε) / ν)| + |θ * (ε / ν)| + θ ^ 2) * M₂ * dt ^ 2 := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
    norm_eq_abs_dual (interpOp θ ν ε (a (t - dt)) (a t) (a (t + dt)) - a (t + θ * dt))
  let f : ℝ → ℝ := fun s ↦ φ (a s); have hf : ContDiff ℝ 2 f := φ.contDiff.comp ha
  obtain ⟨hrP, hrM, hrθ⟩ :=
    taylor1_window_bounds hf (abs_iteratedDeriv_clm_comp_le φ hφ_norm (le_refl 2) ha hM₂)
  let cP := θ * ((ν + ε) / ν); let cM := θ * (ε / ν)
  let rP := f (t + dt) - f t - dt * deriv f t
  let rM := f (t - dt) - f t - (-dt) * deriv f t
  let rθ := f (t + θ * dt) - f t - (θ * dt) * deriv f t
  have hcomb : φ (interpOp θ ν ε (a (t - dt)) (a t) (a (t + dt)) - a (t + θ * dt)) =
      cP * rP + cM * rM - rθ := by
    rw [map_sub, map_interpOp]; change interpOp θ ν ε (f (t - dt)) (f t) (f (t + dt)) - _ = _
    rw [interpOp_def]; dsimp [cP, cM, rP, rM, rθ]; field_simp [hν]; ring
  calc ‖interpOp θ ν ε (a (t - dt)) (a t) (a (t + dt)) - a (t + θ * dt)‖
      = |cP * rP + cM * rM - rθ| := by rw [hφ_eq, hcomb]
    _ ≤ |cP| * |rP| + |cM| * |rM| + |rθ| := abs_combo3_le cP rP cM rM rθ
    _ ≤ |cP| * ((1 / 2 : ℝ) * M₂ * dt ^ 2) + |cM| * ((1 / 2 : ℝ) * M₂ * dt ^ 2) +
          (1 / 2 : ℝ) * M₂ * (θ * dt) ^ 2 := by gcongr
    _ = (1 / 2 : ℝ) * (|cP| + |cM| + θ ^ 2) * M₂ * dt ^ 2 := by ring

/-- Second-order temporal consistency ($O(\Delta t^2)$ Taylor bound) for `extrapOp` on any
$C^2$ (and in particular $C^3$) curve `a : ℝ → E` in a real normed space. -/
theorem norm_extrapOp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {a : ℝ → E} (ha : ContDiff ℝ 2 a) {t dt M₂ : ℝ}
    (hM₂ : ∀ s ∈ Set.Icc (t - max 1 |θ| * |dt|) (t + max 1 |θ| * |dt|),
      ‖iteratedDeriv 2 a s‖ ≤ M₂) :
    ‖extrapOp θ (a (t - dt)) (a t) - a (t + θ * dt)‖ ≤
      (1 / 2 : ℝ) * (|θ| + θ ^ 2) * M₂ * dt ^ 2 := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := norm_eq_abs_dual (extrapOp θ (a (t - dt)) (a t) - a (t + θ * dt))
  let f : ℝ → ℝ := fun s ↦ φ (a s); have hf : ContDiff ℝ 2 f := φ.contDiff.comp ha
  obtain ⟨_, hrM, hrθ⟩ :=
    taylor1_window_bounds hf (abs_iteratedDeriv_clm_comp_le φ hφ_norm (le_refl 2) ha hM₂)
  let rM := f (t - dt) - f t - (-dt) * deriv f t
  let rθ := f (t + θ * dt) - f t - (θ * dt) * deriv f t
  have hcomb : φ (extrapOp θ (a (t - dt)) (a t) - a (t + θ * dt)) = -θ * rM - rθ := by
    rw [map_sub, map_extrapOp]; change extrapOp θ (f (t - dt)) (f t) - f (t + θ * dt) = _
    rw [extrapOp_def]; dsimp [rM, rθ]; ring
  calc ‖extrapOp θ (a (t - dt)) (a t) - a (t + θ * dt)‖
      = |-θ * rM - rθ| := by rw [hφ_eq, hcomb]
    _ ≤ |θ| * |rM| + |rθ| := by rw [← abs_neg θ, ← abs_mul (-θ) rM]; exact abs_sub _ _
    _ ≤ |θ| * ((1 / 2 : ℝ) * M₂ * dt ^ 2) + (1 / 2 : ℝ) * M₂ * (θ * dt) ^ 2 := by gcongr
    _ = (1 / 2 : ℝ) * (|θ| + θ ^ 2) * M₂ * dt ^ 2 := by ring

/-- Third-order step residual ($O(|\Delta t|^3)$ Taylor bound) for `bdfDiff` against
$\Delta t \cdot a'(t + \theta \Delta t)$ on any $C^3$ curve `a : ℝ → E` in a real normed
space. -/
theorem norm_bdfDiff_sub_smul_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {a : ℝ → E} (ha : ContDiff ℝ 3 a) {t dt M₃ : ℝ}
    (hM₃ : ∀ s ∈ Set.Icc (t - max 1 |θ| * |dt|) (t + max 1 |θ| * |dt|),
      ‖iteratedDeriv 3 a s‖ ≤ M₃) :
    ‖bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - dt • deriv a (t + θ * dt)‖ ≤
      ((|θ + 1 / 2| + |θ - 1 / 2|) / 6 + θ ^ 2 / 2) * M₃ * |dt| ^ 3 := by
  obtain ⟨ht, hsub, hadd, hth⟩ := points_mem_window t dt θ
  obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
    norm_eq_abs_dual (bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - dt • deriv a (t + θ * dt))
  let f : ℝ → ℝ := fun s ↦ φ (a s); have hf : ContDiff ℝ 3 f := φ.contDiff.comp ha
  have hf_M₃ := abs_iteratedDeriv_clm_comp_le φ hφ_norm (le_refl 3) ha hM₃
  have hderiv_comp : φ (deriv a (t + θ * dt)) = deriv f (t + θ * dt) := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_one]
    exact (iteratedDeriv_clm_comp φ ha 1 (by norm_num) (t + θ * dt)).symm
  let rP := f (t + dt) - f t - dt * deriv f t - (dt ^ 2 / 2) * iteratedDeriv 2 f t
  let rM := f (t - dt) - f t - (-dt) * deriv f t - ((-dt) ^ 2 / 2) * iteratedDeriv 2 f t
  have hrP : |rP| ≤ (1 / 6 : ℝ) * M₃ * |dt| ^ 3 := by
    simpa [rP, add_sub_cancel_left] using taylor_order2_remainder_real hf ht hadd hf_M₃
  have hrM : |rM| ≤ (1 / 6 : ℝ) * M₃ * |dt| ^ 3 := by
    simpa [rM, sub_sub_cancel_left, abs_neg] using taylor_order2_remainder_real hf ht hsub hf_M₃
  have hf' : ContDiff ℝ 2 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((2 : ℕ) + 1) f)).2.2
  let rD := deriv f (t + θ * dt) - deriv f t - (θ * dt) * deriv (deriv f) t
  have hrD : |rD| ≤ (1 / 2 : ℝ) * M₃ * (θ * dt) ^ 2 := by
    simpa [rD, add_sub_cancel_left] using taylor_order1_remainder_real hf' ht hth
      fun s hs ↦ by rw [← iteratedDeriv_succ']; exact hf_M₃ s hs
  have hdd : deriv (deriv f) t = iteratedDeriv 2 f t := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hcomb : φ (bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - dt • deriv a (t + θ * dt)) =
      (θ + 1 / 2) * rP + (θ - 1 / 2) * rM - dt * rD := by
    rw [map_sub, map_bdfDiff, map_smul, smul_eq_mul, hderiv_comp]
    change bdfDiff θ (f (t - dt)) (f t) (f (t + dt)) - dt * deriv f (t + θ * dt) = _
    rw [bdfDiff_def]; dsimp [rP, rM, rD]; rw [hdd]; ring
  calc ‖bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - dt • deriv a (t + θ * dt)‖
      = |(θ + 1 / 2) * rP + (θ - 1 / 2) * rM - dt * rD| := by rw [hφ_eq, hcomb]
    _ ≤ |θ + 1 / 2| * |rP| + |θ - 1 / 2| * |rM| + |dt| * |rD| :=
        (abs_combo3_le (θ + 1 / 2) rP (θ - 1 / 2) rM (dt * rD)).trans_eq (by rw [abs_mul])
    _ ≤ |θ + 1 / 2| * ((1 / 6 : ℝ) * M₃ * |dt| ^ 3) +
          |θ - 1 / 2| * ((1 / 6 : ℝ) * M₃ * |dt| ^ 3) +
          |dt| * ((1 / 2 : ℝ) * M₃ * (θ * dt) ^ 2) := by gcongr
    _ = ((|θ + 1 / 2| + |θ - 1 / 2|) / 6 + θ ^ 2 / 2) * M₃ * |dt| ^ 3 := by
        rw [mul_pow, ← sq_abs dt]; ring

/-- Second-order temporal consistency ($O(\Delta t^2)$ Taylor bound) for the three-level
$\theta$-BDF divided difference quotient `(1 / dt) • bdfDiff θ (a (t - dt)) (a t) (a (t + dt))`
against `deriv a (t + θ * dt)` on any $C^3$ curve `a : ℝ → E` in a real normed space for
`dt ≠ 0`. -/
theorem norm_bdfDiff_div_dt_sub_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {a : ℝ → E} (ha : ContDiff ℝ 3 a) {t dt M₃ : ℝ} (hdt : dt ≠ 0)
    (hM₃ : ∀ s ∈ Set.Icc (t - max 1 |θ| * |dt|) (t + max 1 |θ| * |dt|),
      ‖iteratedDeriv 3 a s‖ ≤ M₃) :
    ‖(1 / dt) • bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - deriv a (t + θ * dt)‖ ≤
      ((|θ + 1 / 2| + |θ - 1 / 2|) / 6 + θ ^ 2 / 2) * M₃ * dt ^ 2 := by
  rw [show (1 / dt) • bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - deriv a (t + θ * dt) =
      (1 / dt) • (bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - dt • deriv a (t + θ * dt)) by
      rw [smul_sub, smul_smul, one_div_mul_cancel hdt, one_smul],
    norm_smul, Real.norm_eq_abs, abs_one_div]
  have hbound := norm_bdfDiff_sub_smul_deriv_le θ ha hM₃; have hdt_pos : 0 < |dt| := abs_pos.mpr hdt
  calc 1 / |dt| * ‖bdfDiff θ (a (t - dt)) (a t) (a (t + dt)) - dt • deriv a (t + θ * dt)‖
      ≤ 1 / |dt| * (((|θ + 1 / 2| + |θ - 1 / 2|) / 6 + θ ^ 2 / 2) * M₃ * |dt| ^ 3) := by gcongr
    _ = ((|θ + 1 / 2| + |θ - 1 / 2|) / 6 + θ ^ 2 / 2) * M₃ * dt ^ 2 := by
        rw [← sq_abs dt]; field_simp [hdt_pos.ne']

end TemporalConsistency

/-! ### 2. Matrices $F$ and $G$, Discrete Norms, and Lemma `lm:G-form` -/

section MatricesAndNorms

/-- Scalar coefficient $\theta(2\theta - 1) + \frac{4\theta^2 \varepsilon}{\nu}$ defining the
diagonal matrix $F = \mathrm{coeffF}(\theta, \nu, \varepsilon) I$. -/
noncomputable def coeffF (θ ν ε : ℝ) : ℝ := θ * (2 * θ - 1) + 4 * θ ^ 2 * ε / ν
lemma coeffF_def (θ ν ε : ℝ) : coeffF θ ν ε = θ * (2 * θ - 1) + 4 * θ ^ 2 * ε / ν := by rfl
lemma coeffF_pos {θ ν ε : ℝ} (hθ : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν) :
    0 < coeffF θ ν ε := by
  rw [coeffF_def]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (by positivity)
lemma coeffF_nonneg {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν) :
    0 ≤ coeffF θ ν ε := by
  rw [coeffF_def]; exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

/-- Diagonal matrix $F = \theta(2\theta - 1) I + \frac{4\theta^2 \varepsilon}{\nu} I \in
\mathbb{R}^{n \times n}$. -/
noncomputable def matF (n : ℕ) (θ ν ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  coeffF θ ν ε • (1 : Matrix (Fin n) (Fin n) ℝ)
lemma matF_def (n : ℕ) (θ ν ε : ℝ) :
    matF n θ ν ε = coeffF θ ν ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl
@[simp, grind =] lemma matF_apply (n : ℕ) (θ ν ε : ℝ) (i j : Fin n) :
    matF n θ ν ε i j = if i = j then coeffF θ ν ε else 0 := by simp [matF_def, Matrix.one_apply]
/-- Symmetry of `matF`. -/
theorem isSymm_matF (n : ℕ) (θ ν ε : ℝ) : (matF n θ ν ε).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, eq_comm]
/-- Positive definiteness of `matF` for $\theta > \frac{1}{2}$, $\varepsilon \ge 0$,
$\nu > 0$. -/
theorem isPosDef_matF (n : ℕ) {θ ν ε : ℝ} (hθ : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν) :
    (matF n θ ν ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_matF n θ ν ε), fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ (matF n θ ν ε *ᵥ x) = coeffF θ ν ε * ∑ i : Fin n, x i ^ 2 by
    simp only [matF_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, star_trivial,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rcases Function.ne_iff.mp hx with ⟨i, hi⟩
  exact mul_pos (coeffF_pos hθ hε hν)
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)

/-- Reduced $2 \times 2$ scalar $G$-matrix `matG2 θ ν ε` governing the temporal quadratic form
in `LinearMultistep.gNormSq (matG2 θ ν ε)`. -/
noncomputable def matG2 (θ ν ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => θ * (2 * θ + 3) / 4 * ((ν + ε) / ν) - θ * (2 * θ + 1) / 4 * (ε / ν)
    | 0, 1 => -((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν))
    | 1, 0 => -((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν))
    | 1, 1 => θ * (2 * θ - 1) / 4 * ((ν + ε) / ν) + θ * (-2 * θ + 3) / 4 * (ε / ν)
lemma matG2_def (θ ν ε : ℝ) :
    matG2 θ ν ε = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => θ * (2 * θ + 3) / 4 * ((ν + ε) / ν) - θ * (2 * θ + 1) / 4 * (ε / ν)
      | 0, 1 => -((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν))
      | 1, 0 => -((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν))
      | 1, 1 => θ * (2 * θ - 1) / 4 * ((ν + ε) / ν) + θ * (-2 * θ + 3) / 4 * (ε / ν) := by rfl
lemma matG2_00_eq (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) :
    matG2 θ ν ε 0 0 = θ * (2 * θ + 3) / 4 + θ * ε / (2 * ν) := by
  dsimp [matG2]; field_simp [hν]; ring
lemma matG2_01_eq (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) :
    matG2 θ ν ε 0 1 = -((θ + 1) * (2 * θ - 1) / 4 + θ * ε / (2 * ν)) := by
  dsimp [matG2]; field_simp [hν]; ring
lemma matG2_10_eq (θ ν ε : ℝ) : matG2 θ ν ε 1 0 = matG2 θ ν ε 0 1 := by rfl
lemma matG2_11_eq (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) :
    matG2 θ ν ε 1 1 = θ * (2 * θ - 1) / 4 + θ * ε / (2 * ν) := by
  dsimp [matG2]; field_simp [hν]; ring
/-- Symmetry of `matG2`. -/
theorem isSymm_matG2 (θ ν ε : ℝ) : (matG2 θ ν ε).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Exact determinant formula $\det(\mathrm{matG2}(\theta, \nu, \varepsilon)) =
\frac{2\theta - 1}{16} + \frac{\theta\varepsilon}{4\nu}$ for $\nu \ne 0$. -/
theorem det_matG2 (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) :
    (matG2 θ ν ε).det = (2 * θ - 1) / 16 + θ * ε / (4 * ν) := by
  rw [Matrix.det_fin_two, matG2_00_eq θ hν ε, matG2_11_eq θ hν ε, matG2_10_eq, matG2_01_eq θ hν ε]
  field_simp [hν]; ring

/-- Positive definiteness of `matG2` for $\theta > \frac{1}{2}$, $\varepsilon \ge 0$,
$\nu > 0$ (via `matG2 0 0 > 0` and `det (matG2) > 0`). -/
theorem isPosDef_matG2 {θ ν ε : ℝ} (hθ : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν) :
    (matG2 θ ν ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_matG2 θ ν ε), fun x hx ↦ ?_⟩
  set g00 := matG2 θ ν ε 0 0; set g01 := matG2 θ ν ε 0 1; set g11 := matG2 θ ν ε 1 1
  have hg00_pos : 0 < g00 := by
    rw [show g00 = θ * (2 * θ + 3) / 4 + θ * ε / (2 * ν) from matG2_00_eq θ hν.ne' ε]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hdet_pos : 0 < g00 * g11 - g01 ^ 2 := by
    have hd := det_matG2 θ hν.ne' ε; rw [Matrix.det_fin_two] at hd
    rw [show g00 * g11 - g01 ^ 2 = (2 * θ - 1) / 16 + θ * ε / (4 * ν) by
      simpa [g00, g01, g11, matG2_10_eq, sq] using hd]
    exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have hquad : star x ⬝ᵥ (matG2 θ ν ε *ᵥ x) =
      g00 * (x 0 + (g01 / g00) * x 1) ^ 2 + ((g00 * g11 - g01 ^ 2) / g00) * (x 1) ^ 2 := by
    rw [show star x ⬝ᵥ (matG2 θ ν ε *ᵥ x) =
        g00 * (x 0) ^ 2 + 2 * g01 * (x 0 * x 1) + g11 * (x 1) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, g00, g01, g11]
      rw [matG2_10_eq]; ring]
    field_simp [hg00_pos.ne']; ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    linarith [mul_pos hg00_pos (sq_pos_of_ne_zero hx0),
      mul_nonneg (div_nonneg hdet_pos.le hg00_pos.le) (sq_nonneg (x 1)),
      show g00 * (x 0 + (g01 / g00) * x 1) ^ 2 = g00 * (x 0) ^ 2 by simp [hx1]]
  · linarith [mul_nonneg hg00_pos.le (sq_nonneg (x 0 + (g01 / g00) * x 1)),
      mul_pos (div_pos hdet_pos hg00_pos) (sq_pos_of_ne_zero hx1)]

/-- Symmetric $2n \times 2n$ block matrix $G \in \mathbb{R}^{2n \times 2n}$ associated with the
two-step temporal quadratic form `gNormSq`. -/
noncomputable def matG (n : ℕ) (θ ν ε : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    ((θ * (2 * θ + 3) / 4 * ((ν + ε) / ν) - θ * (2 * θ + 1) / 4 * (ε / ν)) • (1 : Matrix _ _ ℝ))
    (-((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν)) • 1)
    (-((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν)) • 1)
    ((θ * (2 * θ - 1) / 4 * ((ν + ε) / ν) + θ * (-2 * θ + 3) / 4 * (ε / ν)) • 1)
lemma matG_def (n : ℕ) (θ ν ε : ℝ) :
    matG n θ ν ε = Matrix.fromBlocks
      ((θ * (2 * θ + 3) / 4 * ((ν + ε) / ν) - θ * (2 * θ + 1) / 4 * (ε / ν)) •
        (1 : Matrix (Fin n) (Fin n) ℝ))
      (-((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν)) • 1)
      (-((θ + 1) * (2 * θ - 1) / 4 * ((ν + ε) / ν) + (1 - θ) * (2 * θ + 1) / 4 * (ε / ν)) • 1)
      ((θ * (2 * θ - 1) / 4 * ((ν + ε) / ν) + θ * (-2 * θ + 3) / 4 * (ε / ν)) • 1) := by rfl
lemma matG_eq_fromBlocks_matG2 (n : ℕ) (θ ν ε : ℝ) :
    matG n θ ν ε = Matrix.fromBlocks (matG2 θ ν ε 0 0 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (matG2 θ ν ε 0 1 • 1) (matG2 θ ν ε 1 0 • 1) (matG2 θ ν ε 1 1 • 1) := by rfl
/-- Symmetry of `matG`. -/
theorem isSymm_matG (n : ℕ) (θ ν ε : ℝ) : (matG n θ ν ε).IsSymm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [matG_def, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

private lemma dotProduct_matG_mulVec_eq_sum {n : ℕ} (θ ν ε : ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    z ⬝ᵥ (matG n θ ν ε *ᵥ z) =
      ∑ i : Fin n, ![z (Sum.inl i), z (Sum.inr i)] ⬝ᵥ
        (matG2 θ ν ε *ᵥ ![z (Sum.inl i), z (Sum.inr i)]) := by
  have hmul : ∀ i : Fin n,
      (matG n θ ν ε *ᵥ z) (Sum.inl i) =
        matG2 θ ν ε 0 0 * z (Sum.inl i) + matG2 θ ν ε 0 1 * z (Sum.inr i) ∧
      (matG n θ ν ε *ᵥ z) (Sum.inr i) =
        matG2 θ ν ε 1 0 * z (Sum.inl i) + matG2 θ ν ε 1 1 * z (Sum.inr i) := fun i ↦ by
    simp [matG_eq_fromBlocks_matG2, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fintype.sum_sum_type]
  simp only [dotProduct, Fintype.sum_sum_type]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hl, hr⟩ := hmul i; rw [hl, hr]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive definiteness of `matG` for $\theta > \frac{1}{2}$, $\varepsilon \ge 0$,
$\nu > 0$. -/
theorem isPosDef_matG (n : ℕ) {θ ν ε : ℝ} (hθ : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν) :
    (matG n θ ν ε).PosDef := by
  have hG2 := isPosDef_matG2 hθ hε hν
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_matG n θ ν ε), fun z hz ↦ ?_⟩
  rw [star_trivial, dotProduct_matG_mulVec_eq_sum]
  have hnn : ∀ i : Fin n, 0 ≤ ![z (Sum.inl i), z (Sum.inr i)] ⬝ᵥ
      (matG2 θ ν ε *ᵥ ![z (Sum.inl i), z (Sum.inr i)]) := fun i ↦ by
    simpa only [star_trivial] using hG2.posSemidef.dotProduct_mulVec_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, ![z (Sum.inl i), z (Sum.inr i)] ≠ 0 := by
    by_contra! hall; apply hz; ext x; rcases x with i | i
    · exact congr_fun (hall i) 0
    · exact congr_fun (hall i) 1
  exact Finset.sum_pos' (fun i _ ↦ hnn i)
    ⟨i₀, Finset.mem_univ i₀, by simpa only [star_trivial] using hG2.dotProduct_mulVec_pos hi₀⟩

/-- Squared $F$-norm $\|u\|_F^2 = (u, F u)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fNormSq {n : ℕ} (θ ν ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u, (matF n θ ν ε).toEuclideanLin u⟫_ℝ
lemma fNormSq_def {n : ℕ} (θ ν ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    fNormSq θ ν ε u = ⟪u, (matF n θ ν ε).toEuclideanLin u⟫_ℝ := by rfl
@[simp, grind =] lemma fNormSq_eq_coeffF_mul_norm_sq {n : ℕ} (θ ν ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : fNormSq θ ν ε u = coeffF θ ν ε * ‖u‖ ^ 2 := by
  rw [fNormSq_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM,
    EuclideanSpace.norm_sq_eq]
  simp only [matF_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq, mul_comm, mul_assoc]
lemma fNormSq_nonneg {n : ℕ} {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν)
    (u : EuclideanSpace ℝ (Fin n)) : 0 ≤ fNormSq θ ν ε u := by
  rw [fNormSq_eq_coeffF_mul_norm_sq]; exact mul_nonneg (coeffF_nonneg hθ hε hν) (sq_nonneg _)
@[grind =] lemma fNormSq_eq_zero_iff {n : ℕ} {θ ν ε : ℝ} (hθ : 1 / 2 < θ)
    (hε : 0 ≤ ε) (hν : 0 < ν) (u : EuclideanSpace ℝ (Fin n)) :
    fNormSq θ ν ε u = 0 ↔ u = 0 := by
  rw [fNormSq_eq_coeffF_mul_norm_sq, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  simp [(coeffF_pos hθ hε hν).ne']

/-- Squared $G$-norm $\|[u, v]\|_G^2 = ([u, v], G [u, v])$ on `EuclideanSpace ℝ (Fin n)` via
block concatenation in `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def gNormSq {n : ℕ} (θ ν ε : ℝ) (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp),
    (matG n θ ν ε).toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp))⟫_ℝ
lemma gNormSq_def {n : ℕ} (θ ν ε : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε u v = ⟪WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp),
      (matG n θ ν ε).toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp))⟫_ℝ := by rfl

/-- Bridge equating `gNormSq θ ν ε u v` on `EuclideanSpace ℝ (Fin n)` with
`LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v]`. -/
theorem gNormSq_eq_linearMultistep_gNormSq {n : ℕ} (θ ν ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε u v = LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v] := by
  rw [gNormSq_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM,
    dotProduct_matG_mulVec_eq_sum, LinearMultistep.gNormSq_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma gNormSq_zero {n : ℕ} (θ ν ε : ℝ) :
    gNormSq θ ν ε (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  rw [gNormSq_eq_linearMultistep_gNormSq, show (![0, 0] : Fin 2 → EuclideanSpace ℝ (Fin n)) = 0
    by ext i; fin_cases i <;> rfl, LinearMultistep.gNormSq_zero]
@[simp, grind =] lemma gNormSq_neg {n : ℕ} (θ ν ε : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε (-u) (-v) = gNormSq θ ν ε u v := by
  rw [gNormSq_eq_linearMultistep_gNormSq, gNormSq_eq_linearMultistep_gNormSq,
    show (![-u, -v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = -![u, v] by
      ext i; fin_cases i <;> rfl, LinearMultistep.gNormSq_neg]
@[simp, grind =] lemma gNormSq_smul {n : ℕ} (θ ν ε c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε (c • u) (c • v) = c ^ 2 * gNormSq θ ν ε u v := by
  rw [gNormSq_eq_linearMultistep_gNormSq, gNormSq_eq_linearMultistep_gNormSq,
    show (![c • u, c • v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = c • ![u, v] by
      ext i; fin_cases i <;> rfl, LinearMultistep.gNormSq_smul]
/-- Non-negativity of `LinearMultistep.gNormSq (matG2 θ ν ε)` on any real inner product space $H$
for $\theta > \frac{1}{2}$, $\varepsilon \ge 0$, $\nu > 0$. -/
theorem gNormSq_matG2_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ ν ε : ℝ} (hθ : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν) (v : Fin 2 → H) :
    0 ≤ LinearMultistep.gNormSq (matG2 θ ν ε) v :=
  LinearMultistep.gNormSq_nonneg_of_posDef (isPosDef_matG2 hθ hε hν) v
/-- Non-negativity of `gNormSq` on `EuclideanSpace ℝ (Fin n)` for $\theta > \frac{1}{2}$,
$\varepsilon \ge 0$, $\nu > 0$. -/
theorem gNormSq_nonneg {n : ℕ} {θ ν ε : ℝ} (hθ : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ gNormSq θ ν ε u v := by
  rw [gNormSq_eq_linearMultistep_gNormSq]; exact gNormSq_matG2_nonneg hθ hε hν ![u, v]
/-- Positive-definiteness characterization of `gNormSq` for $\theta > \frac{1}{2}$,
$\varepsilon \ge 0$, $\nu > 0$. -/
@[grind =] theorem gNormSq_eq_zero_iff {n : ℕ} {θ ν ε : ℝ} (hθ : 1 / 2 < θ)
    (hε : 0 ≤ ε) (hν : 0 < ν) (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [gNormSq_eq_linearMultistep_gNormSq,
    LinearMultistep.gNormSq_eq_zero_iff_of_posDef (isPosDef_matG2 hθ hε hν)]
  exact ⟨fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
    fun ⟨hu, hv⟩ ↦ by ext i; fin_cases i <;> simp [hu, hv]⟩
/-- Non-negativity refutation of negative $G$-norm values: under $\theta \in (1/2, 1]$,
$\varepsilon \ge 0$, and $\nu > 0$, `gNormSq` never takes negative values. -/
theorem not_exists_neg_gNormSq :
    ¬ ∃ (n : ℕ) (θ : ℝ) (_ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) (ν : ℝ) (_ : 0 < ν)
      (ε : ℝ) (_ : 0 ≤ ε) (u v : EuclideanSpace ℝ (Fin n)), gNormSq θ ν ε u v < 0 := by
  push Not; exact fun _ _ hθ _ hν _ hε u v ↦ gNormSq_nonneg hθ.1 hε hν u v

/-- Exact algebraic decomposition of `LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v]` on any real
inner product space $H$ whenever $\nu \ne 0$. -/
theorem lm_G_form_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (u v : H) :
    LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v] =
      (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (-2 * θ + 1) / 4 * ‖v‖ ^ 2 +
        (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 + θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 := by
  rw [LinearMultistep.gNormSq_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, matG2_00_eq θ hν ε,
    matG2_01_eq θ hν ε, matG2_10_eq, matG2_11_eq θ hν ε, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm v u]
  ring

private lemma coeffG_nonneg {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν) :
    0 ≤ (θ + 1) * (2 * θ - 1) / 4 + θ / 2 * (ε / ν) :=
  add_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
    (mul_nonneg (by linarith) (div_nonneg hε hν.le))

/-- Exact decomposition and lower bound
$\frac{2\theta+1}{4}\|u\|^2 - \frac{2\theta-1}{4}\|v\|^2 \le \|[u, v]\|_G^2$ on any real inner
product space $H$. -/
theorem lm_G_form_eq_and_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν) (u v : H) :
    LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v] =
        (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (-2 * θ + 1) / 4 * ‖v‖ ^ 2 +
          (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 + θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 ∧
      (2 * θ + 1) / 4 * ‖u‖ ^ 2 - (2 * θ - 1) / 4 * ‖v‖ ^ 2 ≤
        LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v] := by
  have heq := lm_G_form_eq θ hν.ne' ε u v; refine ⟨heq, ?_⟩; rw [heq]
  linarith [mul_nonneg (coeffG_nonneg hθ hε hν) (sq_nonneg ‖u - v‖)]

/-- Two-step upper bound on `LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v]` on any real inner
product space $H$. -/
theorem lm_G_form_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν) (u v : H) :
    LinearMultistep.gNormSq (matG2 θ ν ε) ![u, v] ≤
        (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 +
          θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 ∧
      (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 +
          θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 ≤
        ((2 * θ + 1) / 4 + (θ + 1) * (2 * θ - 1) / 2 + θ * ε / ν) * ‖u‖ ^ 2 +
          ((θ + 1) * (2 * θ - 1) / 2 + θ * ε / ν) * ‖v‖ ^ 2 := by
  have heq := lm_G_form_eq θ hν.ne' ε u v
  have hv_nonpos : (-2 * θ + 1) / 4 * ‖v‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have huv_le : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hsum : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hsum; rw [norm_sub_sq_real]; linarith
  have hc_nn := coeffG_nonneg hθ hε hν
  refine ⟨by linarith, ?_⟩
  calc (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 +
        θ / 2 * (ε / ν) * ‖u - v‖ ^ 2
      = (2 * θ + 1) / 4 * ‖u‖ ^ 2 +
          ((θ + 1) * (2 * θ - 1) / 4 + θ / 2 * (ε / ν)) * ‖u - v‖ ^ 2 := by ring
    _ ≤ (2 * θ + 1) / 4 * ‖u‖ ^ 2 +
          ((θ + 1) * (2 * θ - 1) / 4 + θ / 2 * (ε / ν)) * (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by gcongr
    _ = ((2 * θ + 1) / 4 + (θ + 1) * (2 * θ - 1) / 2 + θ * ε / ν) * ‖u‖ ^ 2 +
          ((θ + 1) * (2 * θ - 1) / 2 + θ * ε / ν) * ‖v‖ ^ 2 := by ring

/-- Euclidean specialization of `lm_G_form_eq_and_ge` in terms of `gNormSq`. -/
theorem gNormSq_lm_G_form_eq_and_ge {n : ℕ} {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε)
    (hν : 0 < ν) (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε u v =
        (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (-2 * θ + 1) / 4 * ‖v‖ ^ 2 +
          (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 + θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 ∧
      (2 * θ + 1) / 4 * ‖u‖ ^ 2 - (2 * θ - 1) / 4 * ‖v‖ ^ 2 ≤ gNormSq θ ν ε u v := by
  simpa only [gNormSq_eq_linearMultistep_gNormSq] using lm_G_form_eq_and_ge hθ hε hν u v

/-- Euclidean specialization of `lm_G_form_le` in terms of `gNormSq`. -/
theorem gNormSq_lm_G_form_le {n : ℕ} {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε)
    (hν : 0 < ν) (u v : EuclideanSpace ℝ (Fin n)) :
    gNormSq θ ν ε u v ≤
        (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 +
          θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 ∧
      (2 * θ + 1) / 4 * ‖u‖ ^ 2 + (θ + 1) * (2 * θ - 1) / 4 * ‖u - v‖ ^ 2 +
          θ / 2 * (ε / ν) * ‖u - v‖ ^ 2 ≤
        ((2 * θ + 1) / 4 + (θ + 1) * (2 * θ - 1) / 2 + θ * ε / ν) * ‖u‖ ^ 2 +
          ((θ + 1) * (2 * θ - 1) / 2 + θ * ε / ν) * ‖v‖ ^ 2 := by
  simpa only [gNormSq_eq_linearMultistep_gNormSq] using lm_G_form_le hθ hε hν u v

end MatricesAndNorms

/-! ### 3. Telescoping Identity and Discrete Energy Induction -/

section TelescopingAndInduction

/-- Exact Hilbert-space inner-product telescoping identity: for any real inner product space $H$
and $\nu \ne 0$,
$$\langle \mathrm{bdfDiff}\,\theta\,a_{n-1}\,a_n\,a_{n+1},
  \mathcal{J}_{n+\theta}^\epsilon(a)\rangle_H =
  \|(a_{n+1}, a_n)\|_G^2 - \|(a_n, a_{n-1})\|_G^2 +
  \frac{1}{4}\mathrm{coeffF}(\theta,\nu,\varepsilon)\|a_{n+1} - 2 a_n + a_{n-1}\|_H^2.$$ -/
theorem inner_bdfDiff_interpOp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (aPrev aCurr aNext : H) :
    ⟪bdfDiff θ aPrev aCurr aNext, interpOp θ ν ε aPrev aCurr aNext⟫_ℝ =
      LinearMultistep.gNormSq (matG2 θ ν ε) ![aNext, aCurr] -
        LinearMultistep.gNormSq (matG2 θ ν ε) ![aCurr, aPrev] +
        (1 / 4 : ℝ) * (coeffF θ ν ε * ‖aNext - (2 : ℝ) • aCurr + aPrev‖ ^ 2) := by
  rw [bdfDiff_def, interpOp_def, LinearMultistep.gNormSq_def, LinearMultistep.gNormSq_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, matG2_00_eq θ hν ε,
    matG2_01_eq θ hν ε, matG2_10_eq, matG2_11_eq θ hν ε, coeffF_def]
  have hnorm2 : ‖aNext - (2 : ℝ) • aCurr + aPrev‖ ^ 2 =
      ‖aNext‖ ^ 2 + 4 * ‖aCurr‖ ^ 2 + ‖aPrev‖ ^ 2 -
        4 * ⟪aNext, aCurr⟫_ℝ + 2 * ⟪aNext, aPrev⟫_ℝ - 4 * ⟪aCurr, aPrev⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_smul_left, inner_smul_right,
      norm_smul, Real.norm_of_nonneg zero_le_two, RCLike.conj_to_real,
      real_inner_comm aCurr aNext]; ring
  rw [hnorm2]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm aCurr aNext,
    real_inner_comm aPrev aNext, real_inner_comm aPrev aCurr]
  rw [show θ * ((ν + ε) / ν) = θ + θ * ε / ν by field_simp [hν],
    show 1 - θ * ((ν + 2 * ε) / ν) = 1 - θ - 2 * (θ * ε / ν) by field_simp [hν]; ring]
  ring

/-- Euclidean specialization of `inner_bdfDiff_interpOp_eq` in terms of `gNormSq` and
`fNormSq`. -/
theorem inner_bdfDiff_interpOp_euclidean_eq {n : ℕ} (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ)
    (aPrev aCurr aNext : EuclideanSpace ℝ (Fin n)) :
    ⟪bdfDiff θ aPrev aCurr aNext, interpOp θ ν ε aPrev aCurr aNext⟫_ℝ =
      gNormSq θ ν ε aNext aCurr - gNormSq θ ν ε aCurr aPrev +
        (1 / 4 : ℝ) * fNormSq θ ν ε (aNext - (2 : ℝ) • aCurr + aPrev) := by
  rw [inner_bdfDiff_interpOp_eq θ hν ε, gNormSq_eq_linearMultistep_gNormSq,
    gNormSq_eq_linearMultistep_gNormSq, fNormSq_eq_coeffF_mul_norm_sq]
/-- Sequence-indexed form of `inner_bdfDiff_interpOp_eq` at step `n ≥ 1`. -/
theorem inner_bdfDiffSeq_interpOpSeq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (a : ℕ → H) (n : ℕ) :
    ⟪bdfDiffSeq θ a n, interpOpSeq θ ν ε a n⟫_ℝ =
      LinearMultistep.gNormSq (matG2 θ ν ε) ![a (n + 1), a n] -
        LinearMultistep.gNormSq (matG2 θ ν ε) ![a n, a (n - 1)] +
        (1 / 4 : ℝ) * (coeffF θ ν ε * ‖a (n + 1) - (2 : ℝ) • a n + a (n - 1)‖ ^ 2) :=
  inner_bdfDiff_interpOp_eq θ hν ε (a (n - 1)) (a n) (a (n + 1))
/-- Telescoping sum over `n ∈ Finset.Ico 1 N` (`N ≥ 1`) of
`⟪bdfDiffSeq θ a n, interpOpSeq θ ν ε a n⟫_ℝ`. -/
theorem sum_Ico_inner_bdfDiffSeq_interpOpSeq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) (a : ℕ → H)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, ⟪bdfDiffSeq θ a n, interpOpSeq θ ν ε a n⟫_ℝ =
      LinearMultistep.gNormSq (matG2 θ ν ε) ![a N, a (N - 1)] -
        LinearMultistep.gNormSq (matG2 θ ν ε) ![a 1, a 0] +
        (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∑ n ∈ Finset.Ico 1 N, ‖a (n + 1) - (2 : ℝ) • a n + a (n - 1)‖ ^ 2) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, ih,
      inner_bdfDiffSeq_interpOpSeq_eq θ hν ε a m, Nat.add_sub_cancel]; ring

/-- Inductive discrete energy-stability estimate:
given sequences $E, D, G : \mathbb{N} \to \mathbb{R}$ and $\theta > \frac{1}{2}$ with
$D_n \ge 0$ for $n \ge 1$, $\frac{2\theta+1}{4} E_n - \frac{2\theta-1}{4} E_{n-1} \le G_n$
for $n \ge 1$, and $G_{n+1} - G_n + D_n = 0$ for $n \ge 1$, every $N \ge 1$ (in particular all
$N \ge 2$) satisfies
$$E_N + \frac{4}{2\theta+1} \sum_{n=1}^{N-1} D_n \le
  \left(\frac{2\theta-1}{2\theta+1}\right)^N E_0 +
  2\left(1 - \left(\frac{2\theta-1}{2\theta+1}\right)^N\right) G_1.$$ -/
theorem energy_stability_induction {E D G : ℕ → ℝ} {θ : ℝ} (hθ : 1 / 2 < θ)
    (hD : ∀ n ≥ 1, 0 ≤ D n)
    (hEG : ∀ n ≥ 1, (2 * θ + 1) / 4 * E n - (2 * θ - 1) / 4 * E (n - 1) ≤ G n)
    (hGD : ∀ n ≥ 1, G (n + 1) - G n + D n = 0) {N : ℕ} (hN : 1 ≤ N) :
    E N + (4 / (2 * θ + 1)) * ∑ n ∈ Finset.Ico 1 N, D n ≤
      ((2 * θ - 1) / (2 * θ + 1)) ^ N * E 0 +
        2 * (1 - ((2 * θ - 1) / (2 * θ + 1)) ^ N) * G 1 := by
  have hden_pos : 0 < 2 * θ + 1 := by linarith
  have hnum_pos : 0 < 2 * θ - 1 := by linarith
  set r := (2 * θ - 1) / (2 * θ + 1); have hr_nonneg : 0 ≤ r := div_nonneg hnum_pos.le hden_pos.le
  have h2_sub_r : 2 * (1 - r) = 4 / (2 * θ + 1) := by dsimp [r]; field_simp [hden_pos.ne']; ring
  have hG_tel : ∀ k ≥ 1, G k + ∑ n ∈ Finset.Ico 1 k, D n = G 1 := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Ico_succ_top hm]; linarith [hGD m hm]
  have hG_le : ∀ k ≥ 1, G k ≤ G 1 := fun k hk ↦ by
    have hnn : 0 ≤ ∑ n ∈ Finset.Ico 1 k, D n :=
      Finset.sum_nonneg fun n hn ↦ hD n (Finset.mem_Ico.mp hn).1
    linarith [hG_tel k hk]
  have hrescale : ∀ x y s : ℝ, (2 * θ + 1) / 4 * x + s ≤ (2 * θ - 1) / 4 * y + G 1 →
      x + (4 / (2 * θ + 1)) * s ≤ r * y + 2 * (1 - r) * G 1 := fun x y s hxy ↦ by
    have hmul := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 4 / (2 * θ + 1))
    rw [show 4 / (2 * θ + 1) * ((2 * θ + 1) / 4 * x + s) = x + 4 / (2 * θ + 1) * s by
        field_simp [hden_pos.ne'],
      show 4 / (2 * θ + 1) * ((2 * θ - 1) / 4 * y + G 1) = r * y + 2 * (1 - r) * G 1 by
        rw [h2_sub_r]; dsimp [r]; field_simp [hden_pos.ne']] at hmul
    exact hmul
  have hE_le : ∀ k : ℕ, E k ≤ r ^ k * E 0 + 2 * (1 - r ^ k) * G 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep_raw := hEG (m + 1) (by omega); rw [Nat.add_sub_cancel] at hstep_raw
      have hstep := hrescale (E (m + 1)) (E m) 0 (by linarith [hG_le (m + 1) (by omega)])
      rw [mul_zero, add_zero] at hstep
      calc E (m + 1) ≤ r * E m + 2 * (1 - r) * G 1 := hstep
        _ ≤ r * (r ^ m * E 0 + 2 * (1 - r ^ m) * G 1) + 2 * (1 - r) * G 1 := by gcongr
        _ = r ^ (m + 1) * E 0 + 2 * (1 - r ^ (m + 1)) * G 1 := by rw [pow_succ']; ring
  have hfinal_raw := hEG N hN; have hGN := hG_tel N hN
  have hfinal := hrescale (E N) (E (N - 1)) (∑ n ∈ Finset.Ico 1 N, D n) (by linarith)
  have hE_prev := hE_le (N - 1)
  have hpow : r * r ^ (N - 1) = r ^ N := by
    conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  calc E N + (4 / (2 * θ + 1)) * ∑ n ∈ Finset.Ico 1 N, D n
      ≤ r * E (N - 1) + 2 * (1 - r) * G 1 := hfinal
    _ ≤ r * (r ^ (N - 1) * E 0 + 2 * (1 - r ^ (N - 1)) * G 1) + 2 * (1 - r) * G 1 := by gcongr
    _ = r ^ N * E 0 + 2 * (1 - r ^ N) * G 1 := by linear_combination (E 0 - 2 * G 1) * hpow

end TelescopingAndInduction

end Papers.arxiv_2608_26046

end
