module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2602_21138.SoftThreshold
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Cold-Start FISTA Convergence Rate and Iterate Bounds

Formalization under standard Lean axioms of cold-start constant-momentum FISTA for composite
strongly convex optimization `F(x) = f(x) + ψ(x)` on a real Hilbert space `H`, together with
distance bounds for the primal and extrapolated iterates and explicit numerical constants for
$\ell_1$-regularized PageRank.

## Main declarations

* `Papers.arxiv_2602_21138.fistaMomentum`, `Papers.arxiv_2602_21138.fistaStep`,
  `Papers.arxiv_2602_21138.fistaState`, `Papers.arxiv_2602_21138.fistaX`,
  `Papers.arxiv_2602_21138.fistaPrevX`, `Papers.arxiv_2602_21138.fistaY`,
  `Papers.arxiv_2602_21138.fistaDistConst`.
* `Papers.arxiv_2602_21138.fista_rate`,
  `Papers.arxiv_2602_21138.fista_rate_literal_counterexample`.
* `Papers.arxiv_2602_21138.norm_fistaX_sub_sq_le`,
  `Papers.arxiv_2602_21138.norm_fistaY_zero_sub_sq_le`,
  `Papers.arxiv_2602_21138.norm_fistaY_sub_sq_le`,
  `Papers.arxiv_2602_21138.norm_fistaY_sub_sq_le_literal_counterexample`.
* `Papers.arxiv_2602_21138.fista_rate_real`,
  `Papers.arxiv_2602_21138.norm_fistaY_zero_sub_sq_le_real`,
  `Papers.arxiv_2602_21138.norm_fistaY_sub_sq_le_real`,
  `Papers.arxiv_2602_21138.fistaDistConst_le_twenty`,
  `Papers.arxiv_2602_21138.norm_fistaY_sub_le_sqrt_twenty_real`.

## Source correspondence

Read against `main.tex`:
*  (lines 333–336): `fistaMomentum`, `fistaX`, `fistaPrevX`, `fistaY`.
*  (lines 838–849): `fista_rate`, `fista_rate_literal_counterexample`.
*  and lines 866–868 (lines 855–868): `fistaDistConst`,
  `norm_fistaX_sub_sq_le`, `norm_fistaY_zero_sub_sq_le`, `norm_fistaY_sub_sq_le`,
  `norm_fistaY_sub_sq_le_literal_counterexample`, `fistaDistConst_le_twenty`,
  `norm_fistaY_sub_le_sqrt_twenty_real`.

## Formalization notes

In `main.tex` (`arXiv:2602.21138v2`),
states that FISTA achieves $F(x_k) - F(x^\star) \le 2(F(x_0) - F(x^\star))(1 - \sqrt{\mu/L})^k$
under the assumption that $f$ is $L$-smooth and the composite objective $F = f + g$ is
$\mu$-strongly convex, citing Beck (2017, Section 10.7.7), and  deduces
the extrapolated iterate distance bound $\|y_k - x^\star\|_2^2 \le M(1 - \sqrt{\mu/L})^{k-1}$. In
Beck (2017, Section 10.7.7, Theorem 10.29), $\mu$-strong convexity is assumed on the smooth part
$f$ (with $g$ proper, closed/lower semicontinuous, and convex). On `EuclideanSpace ℝ (Fin 1)`
with $L = 1$, $\mu = 81/100$, $f = 0$, and $g(x) = \frac{\mu}{2}\|x - e_0\|_2^2$,
`fista_rate_literal_counterexample` shows that the objective rate fails at $k = 1$, and
`norm_fistaY_sub_sq_le_literal_counterexample` shows that the extrapolated distance bound fails at
$k = 2$, when strong convexity resides solely in $g$. Theorems `fista_rate`,
`norm_fistaX_sub_sq_le`, `norm_fistaY_zero_sub_sq_le`, and `norm_fistaY_sub_sq_le` formalize the
repaired statements assuming `StrongConvexOn Set.univ μ f`, which holds in the paper's RPPR
setting where $f$ is $\alpha$-strongly convex and $1$-smooth.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_21138

/-! ### Momentum parameter and cold-start FISTA recursion -/

section MomentumAndRecursion

/-- Classical FISTA constant momentum `(√(L / μ) - 1) / (√(L / μ) + 1)`. -/
def fistaMomentum (L μ : ℝ) : ℝ :=
  (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)

/-- Defining formula for `fistaMomentum`. -/
theorem fistaMomentum_def (L μ : ℝ) :
    fistaMomentum L μ = (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1) := rfl

/-- Membership `fistaMomentum L μ ∈ Set.Ico 0 1` whenever `0 < μ` and `μ ≤ L`. -/
theorem fistaMomentum_mem_Ico {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    fistaMomentum L μ ∈ Set.Ico 0 1 := by
  have hs : 1 ≤ Real.sqrt (L / μ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hμ).2 hμL)
  rw [fistaMomentum_def]
  exact ⟨div_nonneg (sub_nonneg.2 hs) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma fistaMomentum_eq_div_sqrt_div {L μ : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    fistaMomentum L μ = (1 - Real.sqrt (μ / L)) / (1 + Real.sqrt (μ / L)) := by
  have hμs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hLs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  rw [fistaMomentum_def, Real.sqrt_div hL.le, Real.sqrt_div hμ.le]
  field_simp

/-- Specialization `fistaMomentum 1 α = (1 - √α) / (1 + √α)` for `0 < α`. -/
theorem fistaMomentum_one_left {α : ℝ} (hα : 0 < α) :
    fistaMomentum 1 α = (1 - Real.sqrt α) / (1 + Real.sqrt α) := by
  have hαs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  rw [fistaMomentum_def, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp

section Iterates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single cold-start FISTA state transition `(x_k, x_{k-1}) ↦ (x_{k+1}, x_k)`. -/
def fistaStep (grad : H → H) (ψ : H → EReal) (η β : ℝ) (p : H × H) : H × H :=
  let y := p.1 + β • (p.1 - p.2)
  (TauCeti.proxGradStep grad ψ (Real.toNNReal η) y, p.1)

/-- Defining formula for `fistaStep`. -/
theorem fistaStep_def (grad : H → H) (ψ : H → EReal) (η β : ℝ) (p : H × H) :
    fistaStep grad ψ η β p =
      (TauCeti.proxGradStep grad ψ (Real.toNNReal η) (p.1 + β • (p.1 - p.2)), p.1) := rfl

/-- Cold-start FISTA state sequence `(x_k, x_{k-1})` initialized at `(xInit, xInit)`. -/
def fistaState (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) : ℕ → H × H
  | 0 => (xInit, xInit)
  | k + 1 => fistaStep grad ψ η β (fistaState grad ψ η β xInit k)

/-- Initial state `fistaState grad ψ η β xInit 0 = (xInit, xInit)`. -/
@[simp, grind =]
theorem fistaState_zero (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) :
    fistaState grad ψ η β xInit 0 = (xInit, xInit) := rfl

/-- Successor state `fistaState ... (k + 1) = fistaStep ... (fistaState ... k)`. -/
@[simp, grind =]
theorem fistaState_succ (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaState grad ψ η β xInit (k + 1) =
      fistaStep grad ψ η β (fistaState grad ψ η β xInit k) := rfl

/-- Recursive characterization of `fistaState`. -/
theorem fistaState_def (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaState grad ψ η β xInit k = Nat.casesOn k (xInit, xInit)
      (fun m ↦ fistaStep grad ψ η β (fistaState grad ψ η β xInit m)) := by
  cases k <;> rfl

/-- Primal iterate sequence `x_k` of cold-start FISTA. -/
def fistaX (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) : H :=
  (fistaState grad ψ η β xInit k).1

/-- Defining formula for `fistaX`. -/
theorem fistaX_def (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaX grad ψ η β xInit k = (fistaState grad ψ η β xInit k).1 := rfl

/-- Lagged primal sequence (`0 ↦ xInit`, `k + 1 ↦ x_k`) of cold-start FISTA. -/
def fistaPrevX (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) : H :=
  (fistaState grad ψ η β xInit k).2

/-- Defining formula for `fistaPrevX`. -/
theorem fistaPrevX_def (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaPrevX grad ψ η β xInit k = (fistaState grad ψ η β xInit k).2 := rfl

/-- Extrapolated sequence `y_k = x_k + β • (x_k - x_{k-1})` of cold-start FISTA. -/
def fistaY (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) : H :=
  fistaX grad ψ η β xInit k +
    β • (fistaX grad ψ η β xInit k - fistaPrevX grad ψ η β xInit k)

/-- Defining formula for `fistaY`. -/
theorem fistaY_def (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaY grad ψ η β xInit k = fistaX grad ψ η β xInit k +
      β • (fistaX grad ψ η β xInit k - fistaPrevX grad ψ η β xInit k) := rfl

/-- Cold-start initialization `fistaX grad ψ η β xInit 0 = xInit`. -/
@[simp, grind =]
theorem fistaX_zero (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) :
    fistaX grad ψ η β xInit 0 = xInit := rfl

/-- Cold-start initialization `fistaPrevX grad ψ η β xInit 0 = xInit`. -/
@[simp, grind =]
theorem fistaPrevX_zero (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) :
    fistaPrevX grad ψ η β xInit 0 = xInit := rfl

/-- Lagged step identity `fistaPrevX grad ψ η β xInit (k + 1) = fistaX ... k`. -/
@[simp, grind =]
theorem fistaPrevX_succ (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaPrevX grad ψ η β xInit (k + 1) = fistaX grad ψ η β xInit k := rfl

/-- Cold-start extrapolated initialization `fistaY grad ψ η β xInit 0 = xInit`. -/
@[simp, grind =]
theorem fistaY_zero (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) :
    fistaY grad ψ η β xInit 0 = xInit := by
  simp [fistaY_def]

/-- Extrapolated step formula `fistaY ... (k + 1) = x_{k+1} + β • (x_{k+1} - x_k)`. -/
@[simp, grind =]
theorem fistaY_succ (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaY grad ψ η β xInit (k + 1) = fistaX grad ψ η β xInit (k + 1) +
      β • (fistaX grad ψ η β xInit (k + 1) - fistaX grad ψ η β xInit k) := by
  rw [fistaY_def, fistaPrevX_succ]

/-- Proximal-gradient primal update `fistaX ... (k + 1) = proxGradStep ... (fistaY ... k)`. -/
@[simp, grind =]
theorem fistaX_succ (grad : H → H) (ψ : H → EReal) (η β : ℝ) (xInit : H) (k : ℕ) :
    fistaX grad ψ η β xInit (k + 1) =
      TauCeti.proxGradStep grad ψ (Real.toNNReal η) (fistaY grad ψ η β xInit k) := rfl

end Iterates

end MomentumAndRecursion

/-! ### Cold-start Lyapunov convergence rate and literal-hypothesis counterexample -/

section RateAndCounterexample

private lemma norm_affine_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (hab : a + b = 1) (x y : H) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have ha2 : a ^ 2 = a - a * b := by rw [show b = 1 - a by linarith]; ring
  have hb2 : b ^ 2 = b - a * b := by rw [show a = 1 - b by linarith]; ring
  nlinarith [norm_sub_sq_real x y]

private lemma strongConvexOn_compositeObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ} {ψ : H → EReal} {μ : ℝ} (hf_sc : StrongConvexOn Set.univ μ f)
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) :
    StrongConvexOn {x | ψ x ≠ ⊤} μ (TauCeti.compositeObj f ψ) := by
  refine ⟨TauCeti.convex_setOf_ne_top hψ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf_sc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := (TauCeti.convexOn_toReal hψ_conv hψ_prop.ne_bot).2 hx hy ha hb hab
  simp only [TauCeti.compositeObj_def, smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma fistaX_mem_dom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (grad : H → H) {ψ : H → EReal} {L : ℝ} (β : ℝ)
    (hψ_prop : TauCeti.IsProper ψ) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L)
    {xInit : H} (hx0 : ψ xInit ≠ ⊤) (k : ℕ) :
    ψ (fistaX grad ψ (1 / L) β xInit k) ≠ ⊤ := by
  cases k with
  | zero => exact hx0
  | succ m =>
    rw [fistaX_succ]
    exact TauCeti.apply_proxGradStep_ne_top grad hψ_prop hψ_lsc hψ_conv
      (Real.toNNReal_pos.2 (one_div_pos.2 hL)) _

private def fistaAnchor {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L μ : ℝ) (xPrev xCurr : H) : H :=
  xCurr + ((1 - Real.sqrt (μ / L)) / Real.sqrt (μ / L)) • (xCurr - xPrev)

private lemma fistaAnchor_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L μ : ℝ) (x : H) : fistaAnchor L μ x x = x := by
  simp [fistaAnchor]

private def fistaLyapunov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ψ : H → EReal) (L μ : ℝ) (xStar xPrev xCurr : H) : ℝ :=
  (TauCeti.compositeObj f ψ xCurr - TauCeti.compositeObj f ψ xStar) +
    μ / 2 * ‖fistaAnchor L μ xPrev xCurr - xStar‖ ^ 2

private lemma fistaLyapunov_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ψ : H → EReal) (L μ : ℝ) (xStar x : H) :
    fistaLyapunov f ψ L μ xStar x x =
      (TauCeti.compositeObj f ψ x - TauCeti.compositeObj f ψ xStar) + μ / 2 * ‖x - xStar‖ ^ 2 := by
  simp [fistaLyapunov, fistaAnchor_self]

private lemma compositeObj_proxGradStep_sub_le_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {grad : H → H} {ψ : H → EReal}
    {L μ : ℝ} (hψ_prop : TauCeti.IsProper ψ) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hf_sc : StrongConvexOn Set.univ μ f)
    (hL : 0 < L) (yt : H) {z : H} (hz : ψ z ≠ ⊤) :
    TauCeti.compositeObj f ψ (TauCeti.proxGradStep grad ψ (Real.toNNReal (1 / L)) yt) -
        TauCeti.compositeObj f ψ z ≤
      L * ⟪TauCeti.proxGradStep grad ψ (Real.toNNReal (1 / L)) yt - yt, z - yt⟫ -
        L / 2 * ‖TauCeti.proxGradStep grad ψ (Real.toNNReal (1 / L)) yt - yt‖ ^ 2 -
        μ / 2 * ‖z - yt‖ ^ 2 := by
  set xNext := TauCeti.proxGradStep grad ψ (Real.toNNReal (1 / L)) yt
  have hγ : 0 < Real.toNNReal (1 / L) := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  have hγ_coe : (Real.toNNReal (1 / L) : ℝ) = 1 / L :=
    Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le)
  have hbase := TauCeti.compositeObj_proxGradStep_sub_le hψ_prop hψ_lsc hψ_conv hγ
    hf_smooth.apply_le_add_inner_add_div_norm_sq
    (fun x w ↦ hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_smooth.hasFDerivAt x) w) yt hz
  have hnorm : ‖xNext - z‖ ^ 2 =
      ‖xNext - yt‖ ^ 2 - 2 * ⟪xNext - yt, z - yt⟫ + ‖z - yt‖ ^ 2 := by
    rw [show xNext - z = (xNext - yt) - (z - yt) by abel, norm_sub_sq_real]
  rw [hγ_coe, norm_sub_rev yt z, hnorm] at hbase
  have hL_ne : L ≠ 0 := hL.ne'
  refine hbase.trans_eq ?_
  field_simp
  ring

private lemma fistaY_anchor_relation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (grad : H → H) (ψ : H → EReal) {L μ : ℝ} (hμ : 0 < μ) (hL : 0 < L) (xInit : H) (k : ℕ) :
    (1 + Real.sqrt (μ / L)) • fistaY grad ψ (1 / L) (fistaMomentum L μ) xInit k =
      fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k + Real.sqrt (μ / L) •
        fistaAnchor L μ (fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) xInit k)
          (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k) := by
  cases k with
  | zero => simp only [fistaY_zero, fistaX_zero, fistaPrevX_zero, fistaAnchor_self]; module
  | succ m =>
    have hq_ne : Real.sqrt (μ / L) ≠ 0 := (Real.sqrt_pos.2 (div_pos hμ hL)).ne'
    have hden : 1 + Real.sqrt (μ / L) ≠ 0 := by positivity
    rw [fistaY_succ, fistaPrevX_succ, fistaAnchor, fistaMomentum_eq_div_sqrt_div hμ hL,
      smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hq_ne]
    module

private lemma fistaLyapunov_succ_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {grad : H → H} {ψ : H → EReal} {L μ : ℝ}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hf_sc : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) (hμL : μ ≤ L) {xInit z : H} (hx0 : ψ xInit ≠ ⊤) (hz : ψ z ≠ ⊤) (k : ℕ) :
    fistaLyapunov f ψ L μ z
        (fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) xInit (k + 1))
        (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit (k + 1)) ≤
      (1 - Real.sqrt (μ / L)) * fistaLyapunov f ψ L μ z
        (fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) xInit k)
        (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k) := by
  have hL : 0 < L := hμ.trans_le hμL
  set q := Real.sqrt (μ / L)
  have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hLq2 : L * q ^ 2 = μ := by rw [Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  set β := fistaMomentum L μ
  set xt := fistaX grad ψ (1 / L) β xInit k
  set yt := fistaY grad ψ (1 / L) β xInit k
  set xNext := TauCeti.proxGradStep grad ψ (Real.toNNReal (1 / L)) yt
  set vt := fistaAnchor L μ (fistaPrevX grad ψ (1 / L) β xInit k) xt
  set vNext := fistaAnchor L μ xt xNext
  set pt := (1 - q) • vt + q • yt
  have hrel : (1 + q) • yt = xt + q • vt := fistaY_anchor_relation grad ψ hμ hL xInit k
  have hxt_yt : xt - yt = (-q) • (vt - yt) := by
    have heq : xt - yt = (1 + q) • yt - q • vt - yt := by rw [hrel]; abel
    rw [heq]; module
  have hinner : (1 - q) * (L * ⟪xNext - yt, xt - yt⟫) + q * (L * ⟪xNext - yt, z - yt⟫) =
      -(L * q) * ⟪xNext - yt, pt - z⟫ := by
    have h1 : (1 - q) * (L * ⟪xNext - yt, xt - yt⟫) + q * (L * ⟪xNext - yt, z - yt⟫) =
        L * ⟪xNext - yt, (1 - q) • (xt - yt) + q • (z - yt)⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    have h2 : (1 - q) • (xt - yt) + q • (z - yt) = (-q) • (pt - z) := by
      rw [hxt_yt]; dsimp only [pt]; module
    rw [h1, h2, real_inner_smul_right]; ring
  have hv_sq : μ / 2 * ‖vNext - z‖ ^ 2 =
      μ / 2 * ‖pt - z‖ ^ 2 + (L * q) * ⟪xNext - yt, pt - z⟫ + L / 2 * ‖xNext - yt‖ ^ 2 := by
    have hv_eq : vNext - z = (pt - z) + q⁻¹ • (xNext - yt) := smul_right_injective H hq_ne (by
      have hqv : q • vNext = xNext - (1 - q) • xt := by
        dsimp only [vNext]
        rw [fistaAnchor, smul_add, smul_smul, mul_div_cancel₀ _ hq_ne]; module
      have hxt_eq : xt = (1 + q) • yt - q • vt := by rw [hrel]; abel
      dsimp only
      rw [smul_add, smul_inv_smul₀ hq_ne, smul_sub, hqv, hxt_eq]
      dsimp only [pt]; module)
    rw [hv_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), mul_pow,
      real_inner_smul_right, real_inner_comm (xNext - yt) (pt - z), ← hLq2]
    field_simp
  have hpt_sq : ‖pt - z‖ ^ 2 ≤ (1 - q) * ‖vt - z‖ ^ 2 + q * ‖z - yt‖ ^ 2 := by
    have hpt_eq : pt - z = (1 - q) • (vt - z) + q • (yt - z) := by dsimp only [pt]; module
    rw [hpt_eq, norm_affine_sq_eq (1 - q) q (sub_add_cancel 1 q), norm_sub_rev yt z]
    nlinarith [mul_nonneg h1q hq_pos.le, sq_nonneg ‖(vt - z) - (yt - z)‖]
  have h3_xt : TauCeti.compositeObj f ψ xNext - TauCeti.compositeObj f ψ xt ≤
      L * ⟪xNext - yt, xt - yt⟫ - L / 2 * ‖xNext - yt‖ ^ 2 - μ / 2 * ‖xt - yt‖ ^ 2 :=
    compositeObj_proxGradStep_sub_le_inner hψ_prop hψ_lsc hψ_conv hf_smooth hf_sc hL yt
      (fistaX_mem_dom grad β hψ_prop hψ_lsc hψ_conv hL hx0 k)
  have h3_z : TauCeti.compositeObj f ψ xNext - TauCeti.compositeObj f ψ z ≤
      L * ⟪xNext - yt, z - yt⟫ - L / 2 * ‖xNext - yt‖ ^ 2 - μ / 2 * ‖z - yt‖ ^ 2 :=
    compositeObj_proxGradStep_sub_le_inner hψ_prop hψ_lsc hψ_conv hf_smooth hf_sc hL yt hz
  simp only [fistaLyapunov, fistaPrevX_succ, fistaX_succ]
  change (TauCeti.compositeObj f ψ xNext - TauCeti.compositeObj f ψ z) +
      μ / 2 * ‖vNext - z‖ ^ 2 ≤
    (1 - q) * ((TauCeti.compositeObj f ψ xt - TauCeti.compositeObj f ψ z) +
      μ / 2 * ‖vt - z‖ ^ 2)
  linarith [mul_le_mul_of_nonneg_left h3_xt h1q, mul_le_mul_of_nonneg_left h3_z hq_pos.le,
    show 0 ≤ (1 - q) * (μ / 2 * ‖xt - yt‖ ^ 2) by positivity,
    mul_le_mul_of_nonneg_left hpt_sq (by positivity : 0 ≤ μ / 2)]

private lemma fistaLyapunov_le_pow_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {grad : H → H} {ψ : H → EReal} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    {xInit xStar : H} (hx0 : ψ xInit ≠ ⊤) (hxStar_dom : ψ xStar ≠ ⊤) (k : ℕ) :
    fistaLyapunov f ψ L μ xStar
        (fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) xInit k)
        (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k) ≤
      (1 - Real.sqrt (μ / L)) ^ k *
        fistaLyapunov f ψ L μ xStar xInit xInit := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1q : 0 ≤ 1 - Real.sqrt (μ / L) :=
    sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  induction k with
  | zero => simp
  | succ m ih =>
    exact ((fistaLyapunov_succ_le hψ_prop hψ_lsc hψ_conv hf_smooth hf_sc hμ hμL hx0
      hxStar_dom m).trans (mul_le_mul_of_nonneg_left ih h1q)).trans_eq (by ring)

/-- **Cold-start FISTA objective convergence rate** when the smooth term `f` is `L`-smooth and
`μ`-strongly convex (`0 < μ ≤ L`) and `ψ` is proper, lower semicontinuous, and convex. -/
theorem fista_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {grad : H → H} {ψ : H → EReal} {L μ : ℝ} {xInit xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hx0 : ψ xInit ≠ ⊤) (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f ψ) {x | ψ x ≠ ⊤} xStar) (k : ℕ) :
    TauCeti.compositeObj f ψ (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k) -
        TauCeti.compositeObj f ψ xStar ≤
      2 * (TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar) *
        (1 - Real.sqrt (μ / L)) ^ k := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1q_pow : 0 ≤ (1 - Real.sqrt (μ / L)) ^ k :=
    pow_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))) k
  have hlyap := fistaLyapunov_le_pow_mul hμ hμL hf_smooth hf_sc hψ_prop hψ_lsc hψ_conv
    hx0 hxStar_dom k
  rw [fistaLyapunov_self] at hlyap
  dsimp only [fistaLyapunov] at hlyap
  have hqg := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_compositeObj hf_sc hψ_prop hψ_conv) hxStar_dom hxStar_min hx0
  have hinit : TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar +
      μ / 2 * ‖xInit - xStar‖ ^ 2 ≤
      2 * (TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar) := by linarith
  have hanc_nonneg : 0 ≤ μ / 2 * ‖fistaAnchor L μ
      (fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) xInit k)
      (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k) - xStar‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hinit h1q_pow]

private lemma convex_epigraph_coe {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ p.2} := by
  have hset : {p : H × ℝ | (g p.1 : EReal) ≤ p.2} =
      {p : H × ℝ | p.1 ∈ Set.univ ∧ g p.1 ≤ p.2} := by
    ext p; simp
  rw [hset]
  exact convexOn_iff_convex_epigraph.1 hg_conv

private lemma quad_strongConvexOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (xStar : H) :
    StrongConvexOn Set.univ μ (fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff : (a • x + b • y) - xStar = a • (x - xStar) + b • (y - xStar) := by
    have h1 : (a + b) • xStar = xStar := by rw [hab, one_smul]
    calc (a • x + b • y) - xStar
        = (a • x + b • y) - (a + b) • xStar := by rw [h1]
      _ = a • (x - xStar) + b • (y - xStar) := by rw [add_smul]; module
  have hsub : (x - xStar) - (y - xStar) = x - y := by abel
  have hnorm := norm_affine_sq_eq a b hab (x - xStar) (y - xStar)
  rw [← hdiff, hsub] at hnorm
  dsimp only [smul_eq_mul]
  rw [hnorm]
  ring_nf
  exact le_rfl

private lemma quad_proximalMap_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {μ : ℝ} (hμ : 0 < μ) (xStar w : H) :
    TauCeti.proximalMap (fun x : H ↦ ((μ / 2 * ‖x - xStar‖ ^ 2 : ℝ) : EReal)) (1 : ℝ≥0) w =
      (1 / (1 + μ)) • w + (μ / (1 + μ)) • xStar := by
  let g : H → ℝ := fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2
  let ψ : H → EReal := fun x ↦ (g x : EReal)
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hg_conv : ConvexOn ℝ Set.univ g :=
    strongConvexOn_zero.1 ((quad_strongConvexOn μ xStar).mono hμ.le)
  have hψ_prop : TauCeti.IsProper ψ := TauCeti.isProper_coe g
  have hψ_lsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hψ_conv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2} := convex_epigraph_coe hg_conv
  let p : H := (1 / (1 + μ)) • w + (μ / (1 + μ)) • xStar
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ_prop hψ_conv zero_lt_one,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      hψ_prop.ne_bot (EReal.coe_ne_top _)]
  intro z _
  rw [innerₗ_apply_apply, NNReal.coe_one, inv_one, one_smul]
  simp only [ψ, EReal.toReal_coe, g]
  have hden : 1 + μ ≠ 0 := by linarith
  have hw_p : w - p = μ • (p - xStar) := by
    have ha : 1 - 1 / (1 + μ) = μ * (1 / (1 + μ)) := by field_simp; ring
    have hb : -(μ / (1 + μ)) = μ * (μ / (1 + μ) - 1) := by field_simp; ring
    dsimp only [p]
    calc w - ((1 / (1 + μ)) • w + (μ / (1 + μ)) • xStar)
        = (1 - 1 / (1 + μ)) • w + (-(μ / (1 + μ))) • xStar := by module
      _ = (μ * (1 / (1 + μ))) • w + (μ * (μ / (1 + μ) - 1)) • xStar := by rw [ha, hb]
      _ = μ • (((1 / (1 + μ)) • w + (μ / (1 + μ)) • xStar) - xStar) := by module
  have hinner : ⟪z - p, w - p⟫ = μ * ⟪z - p, p - xStar⟫ := by
    rw [hw_p, real_inner_smul_right]
  have hnorm_z : ‖z - xStar‖ ^ 2 =
      ‖z - p‖ ^ 2 + 2 * ⟪z - p, p - xStar⟫ + ‖p - xStar‖ ^ 2 := by
    have hz_eq : z - xStar = (z - p) + (p - xStar) := by abel
    rw [hz_eq, norm_add_sq_real]
  rw [hinner, hnorm_z]
  nlinarith [sq_nonneg ‖z - p‖]

private lemma quad_isMinOn_unique {H : Type*} [NormedAddCommGroup H]
    {μ : ℝ} (hμ : 0 < μ) (xStar : H) :
    IsMinOn (fun x ↦ (0 : H → ℝ) x + μ / 2 * ‖x - xStar‖ ^ 2) Set.univ xStar ∧
      ∀ y, IsMinOn (fun x ↦ (0 : H → ℝ) x + μ / 2 * ‖x - xStar‖ ^ 2) Set.univ y → y = xStar := by
  refine ⟨isMinOn_iff.2 fun y _ ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [Pi.zero_apply, zero_add, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have hle := isMinOn_iff.1 hy xStar (Set.mem_univ xStar)
    simp only [Pi.zero_apply, zero_add, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hle
    have hsq : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      (by nlinarith [norm_nonneg (y - xStar)]) (norm_nonneg _)))

/-- **Literal-hypothesis counterexample** showing that strong convexity of `F = f + g` alone
(without strong convexity of the smooth term `f`) does not imply the `2 * Δ₀ * (1 - √(μ / L)) ^ k`
rate at `k = 1`, even with cold start `x_{-1} = x_0 = 0`, `0 < μ < L`, `L = 1`, `μ = 81 / 100`,
`f = 0`, and smooth convex `g(x) = (μ / 2) * ‖x - e_0‖ ^ 2`. -/
theorem fista_rate_literal_counterexample :
    ∃ (f g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1)) (L μ : ℝ),
      let ψ : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (g x : EReal)
      let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ f x + g x
      0 < μ ∧ μ < L ∧
        ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f grad ∧
        Continuous g ∧ ConvexOn ℝ Set.univ g ∧
        TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | ψ p.1 ≤ p.2} ∧
        StrongConvexOn Set.univ μ F ∧
        (IsMinOn F Set.univ xStar ∧ ∀ y, IsMinOn F Set.univ y → y = xStar) ∧
        fistaMomentum L μ ∈ Set.Ico 0 1 ∧
        fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) 0 0 = 0 ∧
        fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 0 = 0 ∧
        2 * (F 0 - F xStar) * (1 - Real.sqrt (μ / L)) ^ 1 <
          F (fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 1) - F xStar := by
  let H := EuclideanSpace ℝ (Fin 1)
  let L : ℝ := 1
  let μ : ℝ := 81 / 100
  let xStar : H := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let f : H → ℝ := 0
  let grad : H → H := 0
  let g : H → ℝ := fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2
  let ψ : H → EReal := fun x ↦ (g x : EReal)
  let F : H → ℝ := fun x ↦ f x + g x
  have hμ_pos : 0 < μ := by dsimp [μ]; norm_num
  have hμ_lt_L : μ < L := by dsimp [μ, L]; norm_num
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [xStar]
  have hf_smooth : TauCeti.HasLipschitzGrad L f grad := by
    refine ⟨by dsimp [L]; norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_tendsto]; simp [f, grad]
    · simp only [grad, Pi.zero_apply, sub_self, norm_zero, L, one_mul, norm_nonneg]
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hg_sc : StrongConvexOn Set.univ μ g := quad_strongConvexOn μ xStar
  have hg_conv : ConvexOn ℝ Set.univ g := strongConvexOn_zero.1 (hg_sc.mono hμ_pos.le)
  have hψ_prop : TauCeti.IsProper ψ := TauCeti.isProper_coe g
  have hψ_lsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := convex_epigraph_coe hg_conv
  have hF_eq : F = g := by ext x; simp [F, f]
  have hF_sc : StrongConvexOn Set.univ μ F := by simpa only [hF_eq] using hg_sc
  let p : H := (μ / (1 + μ)) • xStar
  have hx1_eq : fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 1 = p := by
    rw [fistaX_succ, fistaY_zero, show (1 / L) = 1 by dsimp [L]; norm_num,
      Real.toNNReal_one, show grad = 0 from rfl, TauCeti.proxGradStep_zero_grad]
    change TauCeti.proximalMap (fun x : H ↦ ((μ / 2 * ‖x - xStar‖ ^ 2 : ℝ) : EReal))
      (1 : ℝ≥0) 0 = p
    rw [quad_proximalMap_one hμ_pos, smul_zero, zero_add]
  have hx1_sub_sq : ‖p - xStar‖ ^ 2 = (100 / 181 : ℝ) ^ 2 := by
    have h1 : p - xStar = (-(100 / 181 : ℝ)) • xStar := by
      dsimp only [p]
      rw [show (μ / (1 + μ)) • xStar - xStar = (μ / (1 + μ) - 1) • xStar by module]
      congr 1; dsimp [μ]; norm_num
    rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), mul_pow,
      hxStar_norm_sq, mul_one]
  have hsqrt : Real.sqrt (μ / L) = 9 / 10 := by
    rw [show μ / L = (9 / 10 : ℝ) ^ 2 by dsimp [μ, L]; norm_num, Real.sqrt_sq (by norm_num)]
  have hLHS : 2 * (F 0 - F xStar) * (1 - Real.sqrt (μ / L)) ^ 1 = 81 / 1000 := by
    simp only [F, f, Pi.zero_apply, zero_add, g, zero_sub, norm_neg, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, pow_one]
    rw [hxStar_norm_sq, hsqrt]
    dsimp [μ]; norm_num
  have hRHS : F (fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 1) - F xStar = 4050 / 32761 := by
    rw [hx1_eq]
    simp only [F, f, Pi.zero_apply, zero_add, g, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    rw [hx1_sub_sq]
    dsimp [μ]; norm_num
  refine ⟨f, g, grad, xStar, L, μ, hμ_pos, hμ_lt_L, convexOn_const 0 convex_univ, hf_smooth,
    hg_cont, hg_conv, hψ_prop, hψ_lsc, hψ_conv, hF_sc, quad_isMinOn_unique hμ_pos xStar,
    fistaMomentum_mem_Ico hμ_pos hμ_lt_L.le, fistaPrevX_zero grad ψ (1 / L) (fistaMomentum L μ) 0,
    fistaX_zero grad ψ (1 / L) (fistaMomentum L μ) 0, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end RateAndCounterexample

/-! ### Iterate distance bounds and RPPR numerical specializations -/

section DistanceBounds

/-- Distance-bound constant `M = (8 * Δ₀ / μ) * ((1 + β) ^ 2 * (1 - √(μ / L)) + β ^ 2)` for
extrapolated FISTA iterates. -/
def fistaDistConst (L μ Δ₀ : ℝ) : ℝ :=
  (8 * Δ₀ / μ) *
    ((1 + fistaMomentum L μ) ^ 2 * (1 - Real.sqrt (μ / L)) + (fistaMomentum L μ) ^ 2)

/-- Defining formula for `fistaDistConst`. -/
theorem fistaDistConst_def (L μ Δ₀ : ℝ) :
    fistaDistConst L μ Δ₀ = (8 * Δ₀ / μ) *
      ((1 + fistaMomentum L μ) ^ 2 * (1 - Real.sqrt (μ / L)) + (fistaMomentum L μ) ^ 2) := rfl

/-- Squared distance bound `‖x_k - xStar‖ ^ 2 ≤ (4 * Δ₀ / μ) * (1 - √(μ / L)) ^ k` for all
cold-start primal FISTA iterates `k : ℕ`. -/
theorem norm_fistaX_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {grad : H → H} {ψ : H → EReal} {L μ : ℝ} {xInit xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hx0 : ψ xInit ≠ ⊤) (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f ψ) {x | ψ x ≠ ⊤} xStar) (k : ℕ) :
    ‖fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k - xStar‖ ^ 2 ≤
      (4 * (TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar) / μ) *
        (1 - Real.sqrt (μ / L)) ^ k := by
  have hL : 0 < L := hμ.trans_le hμL
  have hdom : ψ (fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k) ≠ ⊤ :=
    fistaX_mem_dom grad (fistaMomentum L μ) hψ_prop hψ_lsc hψ_conv hL hx0 k
  have hqg := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_compositeObj hf_sc hψ_prop hψ_conv) hxStar_dom hxStar_min hdom
  have hrate := fista_rate hμ hμL hf_smooth hf_sc hψ_prop hψ_lsc hψ_conv
    hx0 hxStar_dom hxStar_min k
  have hle : μ / 2 * ‖fistaX grad ψ (1 / L) (fistaMomentum L μ) xInit k - xStar‖ ^ 2 ≤
      2 * (TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar) *
        (1 - Real.sqrt (μ / L)) ^ k := hqg.trans hrate
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / μ)
  have hμ_ne : μ ≠ 0 := hμ.ne'
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · field_simp
  · field_simp; ring

/-- Initial extrapolated squared distance bound `‖y_0 - xStar‖ ^ 2 ≤ 4 * Δ₀ / μ`. -/
theorem norm_fistaY_zero_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {grad : H → H} {ψ : H → EReal} {L μ : ℝ} {xInit xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hx0 : ψ xInit ≠ ⊤) (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f ψ) {x | ψ x ≠ ⊤} xStar) :
    ‖fistaY grad ψ (1 / L) (fistaMomentum L μ) xInit 0 - xStar‖ ^ 2 ≤
      4 * (TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar) / μ := by
  have h0 := norm_fistaX_sub_sq_le hμ hμL hf_smooth hf_sc hψ_prop hψ_lsc hψ_conv
    hx0 hxStar_dom hxStar_min 0
  simpa using h0

/-- Extrapolated squared distance bound `‖y_k - xStar‖ ^ 2 ≤ M * (1 - √(μ / L)) ^ (k - 1)` for
all `k ≥ 1`. -/
theorem norm_fistaY_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {grad : H → H} {ψ : H → EReal} {L μ : ℝ} {xInit xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hx0 : ψ xInit ≠ ⊤) (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f ψ) {x | ψ x ≠ ⊤} xStar)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖fistaY grad ψ (1 / L) (fistaMomentum L μ) xInit k - xStar‖ ^ 2 ≤
      fistaDistConst L μ (TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar) *
        (1 - Real.sqrt (μ / L)) ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    set β := fistaMomentum L μ
    set Δ₀ := TauCeti.compositeObj f ψ xInit - TauCeti.compositeObj f ψ xStar
    set q := 1 - Real.sqrt (μ / L)
    set xCurr := fistaX grad ψ (1 / L) β xInit (m + 1)
    set xPrev := fistaX grad ψ (1 / L) β xInit m
    have hy_eq : fistaY grad ψ (1 / L) β xInit (m + 1) - xStar =
        (1 + β) • (xCurr - xStar) - β • (xPrev - xStar) := by
      rw [fistaY_succ]; module
    have htri : ‖fistaY grad ψ (1 / L) β xInit (m + 1) - xStar‖ ^ 2 ≤
        2 * (1 + β) ^ 2 * ‖xCurr - xStar‖ ^ 2 + 2 * β ^ 2 * ‖xPrev - xStar‖ ^ 2 := by
      rw [hy_eq]
      have hsub := norm_sub_sq_real ((1 + β) • (xCurr - xStar)) (β • (xPrev - xStar))
      have hadd := norm_add_sq_real ((1 + β) • (xCurr - xStar)) (β • (xPrev - xStar))
      have hns1 : ‖(1 + β) • (xCurr - xStar)‖ ^ 2 = (1 + β) ^ 2 * ‖xCurr - xStar‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hns2 : ‖β • (xPrev - xStar)‖ ^ 2 = β ^ 2 * ‖xPrev - xStar‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith [sq_nonneg ‖(1 + β) • (xCurr - xStar) + β • (xPrev - xStar)‖]
    have hx1 := norm_fistaX_sub_sq_le hμ hμL hf_smooth hf_sc hψ_prop hψ_lsc hψ_conv
      hx0 hxStar_dom hxStar_min (m + 1)
    have hx0' := norm_fistaX_sub_sq_le hμ hμL hf_smooth hf_sc hψ_prop hψ_lsc hψ_conv
      hx0 hxStar_dom hxStar_min m
    have h1 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 2 * (1 + β) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hx0' (by positivity : 0 ≤ 2 * β ^ 2)
    rw [fistaDistConst_def]
    refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
    rw [pow_succ']
    ring

/-- **Literal-hypothesis counterexample** showing that strong convexity of `F = f + g` alone
(without strong convexity of the smooth term `f`) does not imply the extrapolated iterate distance
bound `‖y_k - xStar‖ ^ 2 ≤ M * (1 - √(μ / L)) ^ (k - 1)` at `k = 2`, even with cold start
`x_{-1} = x_0 = 0`, `0 < μ < L`, `L = 1`, `μ = 81 / 100`, `f = 0`, and smooth convex
`g(x) = (μ / 2) * ‖x - e_0‖ ^ 2`. -/
theorem norm_fistaY_sub_sq_le_literal_counterexample :
    ∃ (f g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1)) (L μ : ℝ),
      let ψ : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (g x : EReal)
      let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ f x + g x
      0 < μ ∧ μ < L ∧
        ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f grad ∧
        Continuous g ∧ ConvexOn ℝ Set.univ g ∧
        TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | ψ p.1 ≤ p.2} ∧
        StrongConvexOn Set.univ μ F ∧
        (IsMinOn F Set.univ xStar ∧ ∀ y, IsMinOn F Set.univ y → y = xStar) ∧
        fistaMomentum L μ ∈ Set.Ico 0 1 ∧
        fistaPrevX grad ψ (1 / L) (fistaMomentum L μ) 0 0 = 0 ∧
        fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 0 = 0 ∧
        fistaDistConst L μ (F 0 - F xStar) * (1 - Real.sqrt (μ / L)) ^ (2 - 1) <
          ‖fistaY grad ψ (1 / L) (fistaMomentum L μ) 0 2 - xStar‖ ^ 2 := by
  let H := EuclideanSpace ℝ (Fin 1)
  let L : ℝ := 1
  let μ : ℝ := 81 / 100
  let xStar : H := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let f : H → ℝ := 0
  let grad : H → H := 0
  let g : H → ℝ := fun x ↦ μ / 2 * ‖x - xStar‖ ^ 2
  let ψ : H → EReal := fun x ↦ (g x : EReal)
  let F : H → ℝ := fun x ↦ f x + g x
  have hμ_pos : 0 < μ := by dsimp [μ]; norm_num
  have hμ_lt_L : μ < L := by dsimp [μ, L]; norm_num
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [xStar]
  have hf_smooth : TauCeti.HasLipschitzGrad L f grad := by
    refine ⟨by dsimp [L]; norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_tendsto]; simp [f, grad]
    · simp only [grad, Pi.zero_apply, sub_self, norm_zero, L, one_mul, norm_nonneg]
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hg_sc : StrongConvexOn Set.univ μ g := quad_strongConvexOn μ xStar
  have hg_conv : ConvexOn ℝ Set.univ g := strongConvexOn_zero.1 (hg_sc.mono hμ_pos.le)
  have hψ_prop : TauCeti.IsProper ψ := TauCeti.isProper_coe g
  have hψ_lsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := convex_epigraph_coe hg_conv
  have hF_eq : F = g := by ext x; simp [F, f]
  have hF_sc : StrongConvexOn Set.univ μ F := by simpa only [hF_eq] using hg_sc
  have hsqrt_muL : Real.sqrt (μ / L) = 9 / 10 := by
    rw [show μ / L = (9 / 10 : ℝ) ^ 2 by dsimp [μ, L]; norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_Lmu : Real.sqrt (L / μ) = 10 / 9 := by
    rw [show L / μ = (10 / 9 : ℝ) ^ 2 by dsimp [μ, L]; norm_num, Real.sqrt_sq (by norm_num)]
  have hβ : fistaMomentum L μ = 1 / 19 := by
    rw [fistaMomentum_def, hsqrt_Lmu]; norm_num
  have hx1_eq : fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 1 = (81 / 181 : ℝ) • xStar := by
    rw [fistaX_succ, fistaY_zero, show (1 / L) = 1 by dsimp [L]; norm_num,
      Real.toNNReal_one, show grad = 0 from rfl, TauCeti.proxGradStep_zero_grad]
    change TauCeti.proximalMap (fun x : H ↦ ((μ / 2 * ‖x - xStar‖ ^ 2 : ℝ) : EReal))
      (1 : ℝ≥0) 0 = (81 / 181 : ℝ) • xStar
    rw [quad_proximalMap_one hμ_pos, smul_zero, zero_add]
    congr 1; dsimp [μ]; norm_num
  have hy1_eq : fistaY grad ψ (1 / L) (fistaMomentum L μ) 0 1 = (1620 / 3439 : ℝ) • xStar := by
    rw [fistaY_succ, hx1_eq, fistaX_zero, sub_zero, hβ, smul_smul, ← add_smul]
    congr 1; norm_num
  have hx2_eq : fistaX grad ψ (1 / L) (fistaMomentum L μ) 0 2 =
      (440559 / 622459 : ℝ) • xStar := by
    rw [fistaX_succ, hy1_eq, show (1 / L) = 1 by dsimp [L]; norm_num,
      Real.toNNReal_one, show grad = 0 from rfl, TauCeti.proxGradStep_zero_grad]
    change TauCeti.proximalMap (fun x : H ↦ ((μ / 2 * ‖x - xStar‖ ^ 2 : ℝ) : EReal))
      (1 : ℝ≥0) ((1620 / 3439 : ℝ) • xStar) = (440559 / 622459 : ℝ) • xStar
    rw [quad_proximalMap_one hμ_pos, smul_smul, ← add_smul]
    congr 1; dsimp [μ]; norm_num
  have hy2_sub_eq : fistaY grad ψ (1 / L) (fistaMomentum L μ) 0 2 - xStar =
      (-(3294100 / 11826721 : ℝ)) • xStar := by
    rw [fistaY_succ, hx2_eq, hx1_eq, hβ]
    calc (440559 / 622459 : ℝ) • xStar +
          (1 / 19 : ℝ) • ((440559 / 622459 : ℝ) • xStar - (81 / 181 : ℝ) • xStar) - xStar
        = ((440559 / 622459 : ℝ) + (1 / 19 : ℝ) * ((440559 / 622459 : ℝ) - 81 / 181) - 1) •
            xStar := by module
      _ = (-(3294100 / 11826721 : ℝ)) • xStar := by congr 1; norm_num
  have hLHS : fistaDistConst L μ (F 0 - F xStar) * (1 - Real.sqrt (μ / L)) ^ (2 - 1) =
      82 / 1805 := by
    rw [fistaDistConst_def, hβ, hsqrt_muL]
    simp only [F, f, Pi.zero_apply, zero_add, g, zero_sub, norm_neg, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    rw [hxStar_norm_sq]
    dsimp [μ]; norm_num
  have hRHS : ‖fistaY grad ψ (1 / L) (fistaMomentum L μ) 0 2 - xStar‖ ^ 2 =
      (3294100 / 11826721 : ℝ) ^ 2 := by
    rw [hy2_sub_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), mul_pow,
      hxStar_norm_sq, mul_one]
  refine ⟨f, g, grad, xStar, L, μ, hμ_pos, hμ_lt_L, convexOn_const 0 convex_univ, hf_smooth,
    hg_cont, hg_conv, hψ_prop, hψ_lsc, hψ_conv, hF_sc, quad_isMinOn_unique hμ_pos xStar,
    fistaMomentum_mem_Ico hμ_pos hμ_lt_L.le, fistaPrevX_zero grad ψ (1 / L) (fistaMomentum L μ) 0,
    fistaX_zero grad ψ (1 / L) (fistaMomentum L μ) 0, ?_⟩
  rw [hLHS, hRHS]
  norm_num

section RealRegularizer

private lemma isMinOn_compositeObj_coe {H : Type*} {f g : H → ℝ} {xStar : H}
    (hxStar_min : IsMinOn (fun x ↦ f x + g x) Set.univ xStar) :
    IsMinOn (TauCeti.compositeObj f (fun x ↦ (g x : EReal)))
      {x | (g x : EReal) ≠ ⊤} xStar := by
  refine isMinOn_iff.2 fun x _ ↦ ?_
  simpa only [TauCeti.compositeObj_coe] using isMinOn_iff.1 hxStar_min x (Set.mem_univ x)

/-- Specialization of `fista_rate` to a continuous convex real-valued regularizer `g : H → ℝ`. -/
theorem fista_rate_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f g : H → ℝ} {grad : H → H} {L μ : ℝ} {xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hg_cont : Continuous g)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hxStar_min : IsMinOn (fun x ↦ f x + g x) Set.univ xStar) (xInit : H) (k : ℕ) :
    (f (fistaX grad (fun x ↦ (g x : EReal)) (1 / L) (fistaMomentum L μ) xInit k) +
        g (fistaX grad (fun x ↦ (g x : EReal)) (1 / L) (fistaMomentum L μ) xInit k)) -
        (f xStar + g xStar) ≤
      2 * ((f xInit + g xInit) - (f xStar + g xStar)) * (1 - Real.sqrt (μ / L)) ^ k := by
  have h := fista_rate hμ hμL hf_smooth hf_sc (TauCeti.isProper_coe g)
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
    (convex_epigraph_coe hg_conv) (EReal.coe_ne_top (g xInit)) (EReal.coe_ne_top (g xStar))
    (isMinOn_compositeObj_coe hxStar_min) k
  simpa only [TauCeti.compositeObj_coe] using h

/-- Specialization of `norm_fistaY_zero_sub_sq_le` to a continuous convex real-valued regularizer
`g : H → ℝ`. -/
theorem norm_fistaY_zero_sub_sq_le_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {grad : H → H} {L μ : ℝ} {xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hg_cont : Continuous g)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hxStar_min : IsMinOn (fun x ↦ f x + g x) Set.univ xStar) (xInit : H) :
    ‖fistaY grad (fun x ↦ (g x : EReal)) (1 / L) (fistaMomentum L μ) xInit 0 - xStar‖ ^ 2 ≤
      4 * ((f xInit + g xInit) - (f xStar + g xStar)) / μ := by
  have h := norm_fistaY_zero_sub_sq_le hμ hμL hf_smooth hf_sc (TauCeti.isProper_coe g)
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
    (convex_epigraph_coe hg_conv) (EReal.coe_ne_top (g xInit)) (EReal.coe_ne_top (g xStar))
    (isMinOn_compositeObj_coe hxStar_min)
  simpa only [TauCeti.compositeObj_coe] using h

/-- Specialization of `norm_fistaY_sub_sq_le` to a continuous convex real-valued regularizer
`g : H → ℝ`. -/
theorem norm_fistaY_sub_sq_le_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {grad : H → H} {L μ : ℝ} {xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hf_sc : StrongConvexOn Set.univ μ f) (hg_cont : Continuous g)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hxStar_min : IsMinOn (fun x ↦ f x + g x) Set.univ xStar)
    (xInit : H) (k : ℕ) (hk : 1 ≤ k) :
    ‖fistaY grad (fun x ↦ (g x : EReal)) (1 / L) (fistaMomentum L μ) xInit k - xStar‖ ^ 2 ≤
      fistaDistConst L μ ((f xInit + g xInit) - (f xStar + g xStar)) *
        (1 - Real.sqrt (μ / L)) ^ (k - 1) := by
  have h := norm_fistaY_sub_sq_le hμ hμL hf_smooth hf_sc (TauCeti.isProper_coe g)
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
    (convex_epigraph_coe hg_conv) (EReal.coe_ne_top (g xInit)) (EReal.coe_ne_top (g xStar))
    (isMinOn_compositeObj_coe hxStar_min) k hk
  simpa only [TauCeti.compositeObj_coe] using h

/-- Numerical RPPR bound: `fistaDistConst 1 α Δ₀ ≤ 20` whenever `0 < α ≤ 1` and `0 ≤ Δ₀ ≤ α / 2`. -/
theorem fistaDistConst_le_twenty {α Δ₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hΔ₀_nonneg : 0 ≤ Δ₀) (hΔ₀ : Δ₀ ≤ α / 2) :
    fistaDistConst 1 α Δ₀ ≤ 20 := by
  have hβ : fistaMomentum 1 α ∈ Set.Ico 0 1 := fistaMomentum_mem_Ico hα hα1
  have hq0 : 0 ≤ 1 - Real.sqrt (α / 1) :=
    sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one zero_lt_one).2 hα1))
  have hq1 : 1 - Real.sqrt (α / 1) ≤ 1 := by
    have hs : 0 ≤ Real.sqrt (α / 1) := Real.sqrt_nonneg _
    linarith
  have hfac1 : (1 + fistaMomentum 1 α) ^ 2 ≤ 4 := by nlinarith [hβ.1, hβ.2]
  have hfac2 : (fistaMomentum 1 α) ^ 2 ≤ 1 := by nlinarith [hβ.1, hβ.2]
  have hinner : (1 + fistaMomentum 1 α) ^ 2 * (1 - Real.sqrt (α / 1)) +
      (fistaMomentum 1 α) ^ 2 ≤ 5 := by
    nlinarith [mul_le_mul_of_nonneg_right hfac1 hq0, mul_le_mul_of_nonneg_left hq1 (by positivity)]
  have hpref_nonneg : 0 ≤ 8 * Δ₀ / α := by positivity
  have hpref : 8 * Δ₀ / α ≤ 4 := by
    rw [div_le_iff₀ hα]
    linarith
  rw [fistaDistConst_def]
  nlinarith

/-- Uniform RPPR iterate distance bound `‖y_k - xStar‖ ≤ √20` for all `k : ℕ` when `L = 1`,
`μ = α ∈ (0, 1]`, and the initial suboptimality gap satisfies `Δ₀ ≤ α / 2`. -/
theorem norm_fistaY_sub_le_sqrt_twenty_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} {grad : H → H} {α : ℝ} {xStar : H}
    (hα : 0 < α) (hα1 : α ≤ 1) (hf_smooth : TauCeti.HasLipschitzGrad 1 f grad)
    (hf_sc : StrongConvexOn Set.univ α f) (hg_cont : Continuous g)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hxStar_min : IsMinOn (fun x ↦ f x + g x) Set.univ xStar)
    {xInit : H} (hgap : (f xInit + g xInit) - (f xStar + g xStar) ≤ α / 2) (k : ℕ) :
    ‖fistaY grad (fun x ↦ (g x : EReal)) 1 (fistaMomentum 1 α) xInit k - xStar‖ ≤
      Real.sqrt 20 := by
  set Δ₀ := (f xInit + g xInit) - (f xStar + g xStar)
  have hΔ₀_nonneg : 0 ≤ Δ₀ := sub_nonneg.2 (isMinOn_iff.1 hxStar_min xInit (Set.mem_univ xInit))
  refine Real.le_sqrt_of_sq_le ?_
  cases k with
  | zero =>
    have h0 := norm_fistaY_zero_sub_sq_le_real hα hα1 hf_smooth hf_sc hg_cont hg_conv
      hxStar_min xInit
    rw [one_div_one] at h0
    have h4 : 4 * Δ₀ / α ≤ 2 := by
      rw [div_le_iff₀ hα]
      linarith
    exact h0.trans (by linarith)
  | succ m =>
    have hm := norm_fistaY_sub_sq_le_real hα hα1 hf_smooth hf_sc hg_cont hg_conv
      hxStar_min xInit (m + 1) (Nat.succ_pos m)
    rw [one_div_one, Nat.add_sub_cancel] at hm
    have hq0 : 0 ≤ 1 - Real.sqrt (α / 1) :=
      sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one zero_lt_one).2 hα1))
    have hq1 : 1 - Real.sqrt (α / 1) ≤ 1 := by
      have hs : 0 ≤ Real.sqrt (α / 1) := Real.sqrt_nonneg _
      linarith
    have hpow : (1 - Real.sqrt (α / 1)) ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    have hM0 : 0 ≤ fistaDistConst 1 α Δ₀ := by
      rw [fistaDistConst_def]
      positivity
    have hM20 : fistaDistConst 1 α Δ₀ ≤ 20 := fistaDistConst_le_twenty hα hα1 hΔ₀_nonneg hgap
    exact hm.trans (by nlinarith)

end RealRegularizer

end DistanceBounds

end Papers.arxiv_2602_21138

end
