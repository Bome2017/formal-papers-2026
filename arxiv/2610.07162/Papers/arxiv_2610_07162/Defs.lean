module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Core Trajectory, Deep-Hedging, and Drift-Aware Ambiguity Definitions

This module defines the shared trajectory-space, market/risk, and drift-aware Wasserstein
structures of `arXiv:2610.07162v1` under standard Lean axioms:

1. **Anisotropic trajectory geometry (`WeightedTrajectory`)**: discrete-time market paths
   $X = (X_t)_{t=0}^T \in \mathbb{R}^{d(T+1)}$ equipped with the time- and component-weighted
   mixed $\ell_p(\ell_\infty)$ norm $\|\cdot\|_{\kappa,\lambda,p}$, induced metric
   $d_{\kappa,\lambda}$, Euclidean pairing $\langle \cdot, \cdot \rangle$, dual norm
   $\|\cdot\|_{\kappa,\lambda,p}^\ast$, and explicit dual maximizer map $h$.
2. **Deep-hedging market and OCE risk functionals**: non-anticipative trading architectures,
   self-financing profit and loss (`pnl`), proportional transaction costs (`transactionCost`,
   `pnlWithCost`), turnover, normalized Optimized Certainty Equivalent losses (`IsOCELoss`,
   `oceRisk`, `dhLoss`), CVaR / entropic / Mean--CVaR losses, and European / Asian call payoffs.
3. **Drift-aware Wasserstein coverage**: admissible Polish bounded trajectory sets (`IsPathSpace`),
   Wasserstein ambiguity balls (`wassersteinBall`), effective sample size (`effSampleSize`),
   cumulative drift index (`driftIndex`), nonstationary bounded-$W_\infty$-drift sampling
   (`NonstationarySamplingDrift`), and the calibrated radius (`calibratedRadius`).

## Main declarations

* `Papers.arxiv_2610_07162.WeightedTrajectory`
* `Papers.arxiv_2610_07162.pathNorm`, `Papers.arxiv_2610_07162.pathDist`,
  `Papers.arxiv_2610_07162.pathDualNorm`, `Papers.arxiv_2610_07162.pathDualMaximizer`
* `Papers.arxiv_2610_07162.pnl`, `Papers.arxiv_2610_07162.IsOCELoss`,
  `Papers.arxiv_2610_07162.oceRisk`, `Papers.arxiv_2610_07162.dhLoss`
* `Papers.arxiv_2610_07162.IsPathSpace`, `Papers.arxiv_2610_07162.wassersteinBall`,
  `Papers.arxiv_2610_07162.NonstationarySamplingDrift`,
  `Papers.arxiv_2610_07162.calibratedRadius`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  - Equations `\label{eq:pnl}`, `\label{eq:pnl-transaction-cost}`.
  - Assumptions `\label{ass:path-space}`, `\label{ass:nonstationary-drift}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Anisotropic Weighted Trajectory Space and Dual Geometry -/

/-- Hölder conjugate exponent $q = p / (p - 1)$ associated with $p \in (1, \infty)$. -/
def conjugateExp (p : ℝ) : ℝ := p / (p - 1)

theorem conjugateExp_def (p : ℝ) : conjugateExp p = p / (p - 1) := rfl

/-- Time-weighted $\ell_\infty$ component seminorm
$\max_{t=0,\dots,T} \kappa_t |x_t|$ on $\mathbb{R}^{T+1}$. -/
def compSupNorm {T : ℕ} (κ : Fin (T + 1) → ℝ) (x : Fin (T + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t ↦ κ t * |x t|)

theorem compSupNorm_def {T : ℕ} (κ : Fin (T + 1) → ℝ) (x : Fin (T + 1) → ℝ) :
    compSupNorm κ x = Finset.univ.sup' Finset.univ_nonempty (fun t ↦ κ t * |x t|) := rfl

/-- Anisotropic mixed $\ell_p(\ell_\infty)$ path norm
$\|\Delta X\|_{\kappa,\lambda,p} = (\sum_i (\lambda_i \max_t \kappa_t |\Delta X_t^i|)^p)^{1/p}$
on $\mathbb{R}^{d(T+1)}$. -/
def pathNorm {d T : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (Δ : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  (∑ i : Fin d, (lam i * compSupNorm κ (Δ i)) ^ p) ^ (1 / p)

theorem pathNorm_def {d T : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (Δ : Fin d → Fin (T + 1) → ℝ) :
    pathNorm κ lam p Δ = (∑ i : Fin d, (lam i * compSupNorm κ (Δ i)) ^ p) ^ (1 / p) := rfl

/-- Anisotropic path distance
$d_{\kappa,\lambda}(X, \widehat X) = \|X - \widehat X\|_{\kappa,\lambda,p}$ on
$\mathbb{R}^{d(T+1)}$. -/
def pathDist {d T : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (X Y : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  pathNorm κ lam p (X - Y)

theorem pathDist_def {d T : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (X Y : Fin d → Fin (T + 1) → ℝ) :
    pathDist κ lam p X Y = pathNorm κ lam p (X - Y) := rfl

/-- Market trajectory carrier $\mathbb{R}^{d(T+1)}$ equipped with the anisotropic path metric
induced by $(\kappa, \lambda, p)$ when $p \ge 1$ and $\kappa_t, \lambda_i > 0$ (falling back to
unit positive weights and exponent $\max(p, 1)$ outside that parameter domain so all metric,
normed-space, Polish, and Borel instances synthesize unconditionally). -/
@[ext]
structure WeightedTrajectory {d T : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) where
  /-- Underlying coordinate array $(X_t^i)_{i \in \mathrm{Fin}\,d,\, t \in \mathrm{Fin}\,(T+1)}$. -/
  ofRaw ::
  /-- Extract the coordinate array $(X_t^i)$ of a trajectory. -/
  toRaw : Fin d → Fin (T + 1) → ℝ

section WeightedTrajectoryInstances

variable {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

/-- Coordinate evaluation $X_t^i$ of a `WeightedTrajectory`. -/
instance instCoeFunWeightedTrajectory :
    CoeFun (WeightedTrajectory κ lam p) (fun _ ↦ Fin d → Fin (T + 1) → ℝ) where
  coe := WeightedTrajectory.toRaw

@[simp]
theorem coe_ofRaw (x : Fin d → Fin (T + 1) → ℝ) :
    (WeightedTrajectory.ofRaw x : WeightedTrajectory κ lam p).toRaw = x := rfl

@[simp]
theorem ofRaw_toRaw (X : WeightedTrajectory κ lam p) :
    WeightedTrajectory.ofRaw X.toRaw = X := rfl

instance instZeroWeightedTrajectory : Zero (WeightedTrajectory κ lam p) := ⟨⟨0⟩⟩
instance instAddWeightedTrajectory : Add (WeightedTrajectory κ lam p) :=
  ⟨fun X Y ↦ ⟨X.toRaw + Y.toRaw⟩⟩
instance instNegWeightedTrajectory : Neg (WeightedTrajectory κ lam p) := ⟨fun X ↦ ⟨-X.toRaw⟩⟩
instance instSubWeightedTrajectory : Sub (WeightedTrajectory κ lam p) :=
  ⟨fun X Y ↦ ⟨X.toRaw - Y.toRaw⟩⟩
instance instSMulNatWeightedTrajectory : SMul ℕ (WeightedTrajectory κ lam p) :=
  ⟨fun n X ↦ ⟨n • X.toRaw⟩⟩
instance instSMulIntWeightedTrajectory : SMul ℤ (WeightedTrajectory κ lam p) :=
  ⟨fun n X ↦ ⟨n • X.toRaw⟩⟩
instance instSMulRealWeightedTrajectory : SMul ℝ (WeightedTrajectory κ lam p) :=
  ⟨fun c X ↦ ⟨c • X.toRaw⟩⟩

@[simp] theorem toRaw_zero : (0 : WeightedTrajectory κ lam p).toRaw = 0 := rfl
@[simp] theorem toRaw_add (X Y : WeightedTrajectory κ lam p) :
    (X + Y).toRaw = X.toRaw + Y.toRaw := rfl
@[simp] theorem toRaw_neg (X : WeightedTrajectory κ lam p) :
    (-X).toRaw = -X.toRaw := rfl
@[simp] theorem toRaw_sub (X Y : WeightedTrajectory κ lam p) :
    (X - Y).toRaw = X.toRaw - Y.toRaw := rfl
@[simp] theorem toRaw_smul (c : ℝ) (X : WeightedTrajectory κ lam p) :
    (c • X).toRaw = c • X.toRaw := rfl

instance instAddCommGroupWeightedTrajectory : AddCommGroup (WeightedTrajectory κ lam p) :=
  Function.Injective.addCommGroup WeightedTrajectory.toRaw
    (fun _ _ h ↦ WeightedTrajectory.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealWeightedTrajectory : Module ℝ (WeightedTrajectory κ lam p) :=
  Function.Injective.module ℝ
    { toFun := WeightedTrajectory.toRaw, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedTrajectory.ext h) (fun _ _ ↦ rfl)

/-- Linear isomorphism between `WeightedTrajectory κ lam p` and `Fin d → Fin (T + 1) → ℝ`. -/
def toRawLinearEquiv : WeightedTrajectory κ lam p ≃ₗ[ℝ] (Fin d → Fin (T + 1) → ℝ) where
  toFun := WeightedTrajectory.toRaw
  invFun := WeightedTrajectory.ofRaw
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toRawLinearEquiv_apply (X : WeightedTrajectory κ lam p) :
    toRawLinearEquiv X = X.toRaw := rfl

@[simp]
theorem toRawLinearEquiv_symm_apply (x : Fin d → Fin (T + 1) → ℝ) :
    (toRawLinearEquiv.symm x : WeightedTrajectory κ lam p) = WeightedTrajectory.ofRaw x := rfl

/-- Positive fallback time weight coinciding with $\kappa_t$ whenever $\kappa_t > 0$. -/
def effKappa (κ : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  if 0 < κ t then κ t else 1

/-- Positive fallback component scale coinciding with $\lambda_i$ whenever $\lambda_i > 0$. -/
def effLam (lam : Fin d → ℝ) (i : Fin d) : ℝ :=
  if 0 < lam i then lam i else 1

theorem effKappa_pos (κ : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : 0 < effKappa κ t := by
  unfold effKappa; split_ifs with h; exacts [h, zero_lt_one]

theorem effLam_pos (lam : Fin d → ℝ) (i : Fin d) : 0 < effLam lam i := by
  unfold effLam; split_ifs with h; exacts [h, zero_lt_one]

local instance instFactOneLeMax (p : ℝ) : Fact (1 ≤ ENNReal.ofReal (max p 1)) :=
  ⟨ENNReal.one_le_ofReal.mpr (le_max_right p 1)⟩

/-- Scaling linear isomorphism onto the nested `PiLp` model space inducing the anisotropic norm. -/
def scaleToModel (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) :
    WeightedTrajectory κ lam p ≃ₗ[ℝ]
      PiLp (ENNReal.ofReal (max p 1)) (fun _ : Fin d ↦ PiLp ⊤ (fun _ : Fin (T + 1) ↦ ℝ)) where
  toFun X := WithLp.toLp (ENNReal.ofReal (max p 1)) fun i ↦
    WithLp.toLp ⊤ fun t ↦ effLam lam i * effKappa κ t * X.toRaw i t
  invFun Y := WeightedTrajectory.ofRaw fun i t ↦
    (WithLp.ofLp (WithLp.ofLp Y i) t) / (effLam lam i * effKappa κ t)
  left_inv X := by
    ext i t
    have hpos : effLam lam i * effKappa κ t ≠ 0 :=
      (mul_pos (effLam_pos lam i) (effKappa_pos κ t)).ne'
    simp [mul_div_cancel_left₀ _ hpos]
  right_inv Y := by
    ext i t
    have hpos : effLam lam i * effKappa κ t ≠ 0 :=
      (mul_pos (effLam_pos lam i) (effKappa_pos κ t)).ne'
    simp [mul_div_cancel₀ _ hpos]
  map_add' X Y := by
    ext i t; simp [mul_add]
  map_smul' c X := by
    ext i t; simp [smul_eq_mul]; ring

/-- Normed additive commutative group structure on `WeightedTrajectory κ lam p` induced by the
anisotropic mixed $\ell_p(\ell_\infty)$ norm. -/
instance instNormedAddCommGroupWeightedTrajectory :
    NormedAddCommGroup (WeightedTrajectory κ lam p) :=
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := instFactOneLeMax p
  NormedAddCommGroup.induced (WeightedTrajectory κ lam p)
    (PiLp (ENNReal.ofReal (max p 1)) (fun _ : Fin d ↦ PiLp ⊤ (fun _ : Fin (T + 1) ↦ ℝ)))
    (scaleToModel κ lam p).toAddMonoidHom (scaleToModel κ lam p).injective

/-- Real normed-space structure on `WeightedTrajectory κ lam p`. -/
instance instNormedSpaceWeightedTrajectory :
    NormedSpace ℝ (WeightedTrajectory κ lam p) :=
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := instFactOneLeMax p
  NormedSpace.induced ℝ (WeightedTrajectory κ lam p)
    (PiLp (ENNReal.ofReal (max p 1)) (fun _ : Fin d ↦ PiLp ⊤ (fun _ : Fin (T + 1) ↦ ℝ)))
    (scaleToModel κ lam p).toLinearMap

/-- Finite-dimensional real vector-space instance on `WeightedTrajectory κ lam p` (which supplies
`ProperSpace`, `CompleteSpace`, `SecondCountableTopology`, and `PolishSpace` automatically). -/
instance instFiniteDimensionalWeightedTrajectory :
    FiniteDimensional ℝ (WeightedTrajectory κ lam p) :=
  LinearEquiv.finiteDimensional (toRawLinearEquiv (κ := κ) (lam := lam) (p := p)).symm

/-- Borel $\sigma$-algebra on `WeightedTrajectory κ lam p`. -/
instance instMeasurableSpaceWeightedTrajectory : MeasurableSpace (WeightedTrajectory κ lam p) :=
  borel (WeightedTrajectory κ lam p)

/-- `WeightedTrajectory κ lam p` is a Borel measurable space. -/
instance instBorelSpaceWeightedTrajectory : BorelSpace (WeightedTrajectory κ lam p) := ⟨rfl⟩

/-- When $p \ge 1$ and all weights $\kappa_t, \lambda_i$ are strictly positive, the norm on
`WeightedTrajectory κ lam p` equals `pathNorm κ lam p`. -/
theorem norm_eq_pathNorm (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (Δ : WeightedTrajectory κ lam p) :
    ‖Δ‖ = pathNorm κ lam p Δ.toRaw := by
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := instFactOneLeMax p
  have hp0 : 0 < (ENNReal.ofReal (max p 1)).toReal := by
    rw [ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_right p 1))]
    exact lt_of_lt_of_le zero_lt_one (le_max_right p 1)
  change ‖scaleToModel κ lam p Δ‖ = pathNorm κ lam p Δ.toRaw
  rw [PiLp.norm_eq_sum hp0,
    ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_right p 1)), pathNorm_def]
  have hmax : max p 1 = p := max_eq_left hp
  have h1 : 1 / max p 1 = 1 / p := by rw [hmax]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ‖((scaleToModel κ lam p) Δ).ofLp i‖ = lam i * compSupNorm κ (Δ.toRaw i) := by
    rw [PiLp.norm_eq_ciSup]
    have hcomp : ∀ t : Fin (T + 1),
        ‖WithLp.ofLp (WithLp.ofLp (scaleToModel κ lam p Δ) i) t‖ =
          lam i * (κ t * |Δ.toRaw i t|) := fun t ↦ by
      change |effLam lam i * effKappa κ t * Δ.toRaw i t| = lam i * (κ t * |Δ.toRaw i t|)
      have heκ : effKappa κ t = κ t := ite_eq_left_iff.mpr fun h ↦ absurd (hκ t) h
      have hel : effLam lam i = lam i := ite_eq_left_iff.mpr fun h ↦ absurd (hlam i) h
      rw [heκ, hel, abs_mul, abs_mul, abs_of_pos (hlam i), abs_of_pos (hκ t), mul_assoc]
    simp_rw [hcomp]
    rw [← Finset.sup'_univ_eq_ciSup, compSupNorm_def]
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun s ↦ κ s * |Δ.toRaw i s|) (Finset.mem_univ t)) (hlam i).le) ?_
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s ↦ κ s * |Δ.toRaw i s|)
    rw [ht]
    exact Finset.le_sup' (fun s ↦ lam i * (κ s * |Δ.toRaw i s|)) (Finset.mem_univ t)
  rw [hi, hmax]

/-- When $p \ge 1$ and all weights $\kappa_t, \lambda_i$ are strictly positive, the metric on
`WeightedTrajectory κ lam p` equals `pathDist κ lam p`. -/
theorem dist_eq_pathDist (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (X Y : WeightedTrajectory κ lam p) :
    dist X Y = pathDist κ lam p X.toRaw Y.toRaw := by
  rw [dist_eq_norm, norm_eq_pathNorm hp hκ hlam, pathDist_def]
  rfl

/-- Standard coordinate basis trajectory $e_{i,t} \in \mathbb{R}^{d(T+1)}$. -/
def basisTrajectory (i : Fin d) (t : Fin (T + 1)) : WeightedTrajectory κ lam p :=
  WeightedTrajectory.ofRaw fun i' t' ↦ if i' = i ∧ t' = t then 1 else 0

/-- Euclidean pairing $\langle G, \Delta X \rangle = \sum_{i=1}^d \sum_{t=0}^T G_t^i \Delta X_t^i$
on $\mathbb{R}^{d(T+1)}$. -/
def pathInner (G Δ : WeightedTrajectory κ lam p) : ℝ :=
  ∑ i : Fin d, ∑ t : Fin (T + 1), G.toRaw i t * Δ.toRaw i t

theorem pathInner_def (G Δ : WeightedTrajectory κ lam p) :
    pathInner G Δ = ∑ i : Fin d, ∑ t : Fin (T + 1), G.toRaw i t * Δ.toRaw i t := rfl

/-- Dual norm
$\|G\|_{\kappa,\lambda,p}^\ast = (\sum_i (\sum_t |G_t^i| / (\lambda_i \kappa_t))^q)^{1/q}$
on $\mathbb{R}^{d(T+1)}$ for conjugate exponent $q = p / (p - 1)$. -/
def pathDualNorm (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) : ℝ :=
  let q := conjugateExp p
  (∑ i : Fin d, (∑ t : Fin (T + 1), |G.toRaw i t| / (lam i * κ t)) ^ q) ^ (1 / q)

theorem pathDualNorm_def (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) :
    pathDualNorm κ lam p G =
      (∑ i : Fin d, (∑ t : Fin (T + 1), |G.toRaw i t| / (lam i * κ t)) ^ conjugateExp p) ^
        (1 / conjugateExp p) := rfl

/-- Explicit dual-norm maximizer map $h : \mathbb{R}^{d(T+1)} \to \mathbb{R}^{d(T+1)}$ for the
anisotropic path norm. -/
def pathDualMaximizer (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) : WeightedTrajectory κ lam p :=
  have := Classical.decEq (WeightedTrajectory κ lam p)
  if G = 0 then 0
  else
    let q := conjugateExp p
    let A := pathDualNorm κ lam p G
    WeightedTrajectory.ofRaw fun i t ↦
      let a_i := ∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)
      let r_i := a_i ^ (q - 1) / A ^ (q - 1)
      (r_i / (lam i * κ t)) * Real.sign (G.toRaw i t)

theorem pathDualMaximizer_zero (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) :
    pathDualMaximizer κ lam p (0 : WeightedTrajectory κ lam p) = 0 := by
  classical
  simp [pathDualMaximizer]

/-- Euclidean coordinate gradient $\nabla_X f(X) \in \mathbb{R}^{d(T+1)}$ of a real-valued
functional on `WeightedTrajectory κ lam p`, representing `fderiv ℝ f X` under `pathInner`. -/
def pathGrad (f : WeightedTrajectory κ lam p → ℝ) (X : WeightedTrajectory κ lam p) :
    WeightedTrajectory κ lam p :=
  WeightedTrajectory.ofRaw fun i t ↦ fderiv ℝ f X (basisTrajectory i t)

theorem pathGrad_def (f : WeightedTrajectory κ lam p → ℝ) (X : WeightedTrajectory κ lam p) :
    pathGrad f X = WeightedTrajectory.ofRaw fun i t ↦ fderiv ℝ f X (basisTrajectory i t) := rfl

end WeightedTrajectoryInstances

/-! ### 2. Deep-Hedging Market, Profit and Loss, and OCE Risk Measures -/

/-- Extract the $r$ tradable asset prices $S_t \in \mathbb{R}^r$ as the first $r$ components of
$X_t \in \mathbb{R}^d$ when $r \le d$. -/
def assetPrices {r d T : ℕ} (hr : r ≤ d) (X : Fin d → Fin (T + 1) → ℝ)
    (t : Fin (T + 1)) : Fin r → ℝ :=
  fun j ↦ X (Fin.castLE hr j) t

@[simp, grind =]
theorem assetPrices_apply {r d T : ℕ} (hr : r ≤ d) (X : Fin d → Fin (T + 1) → ℝ)
    (t : Fin (T + 1)) (j : Fin r) :
    assetPrices hr X t j = X (Fin.castLE hr j) t := rfl

/-- Observed trajectory prefix $X_{0:t} = (X_0, \dots, X_t)$ up to trading date $t$. -/
def pathPrefix {d T : ℕ} (X : Fin d → Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    Fin d → Fin (t.val + 1) → ℝ :=
  fun i s ↦ X i ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩

@[simp, grind =]
theorem pathPrefix_apply {d T : ℕ} (X : Fin d → Fin (T + 1) → ℝ) (t : Fin (T + 1))
    (i : Fin d) (s : Fin (t.val + 1)) :
    pathPrefix X t i s = X i ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩ := rfl

/-- Non-anticipative deep-hedging policy architecture: at trading date $t \in \{0,\dots,T-1\}$,
parameter $\theta_t \in \mathbb{R}^k$ maps the observed history $X_{0:t}$ to asset holdings
$\delta_t^{\theta_t}(X_{0:t}) \in \mathbb{R}^r$. -/
abbrev HedgingArchitecture (r d T k : ℕ) : Type :=
  (t : Fin T) → (Fin k → ℝ) → (Fin d → Fin (t.val + 1) → ℝ) → Fin r → ℝ

/-- Holdings $\delta_t^\theta(X_{0:t}) \in \mathbb{R}^r$ at trading date $t \in \{0,\dots,T-1\}$. -/
def holdingsAt {r d T k : ℕ} (δ : HedgingArchitecture r d T k)
    (θ : Fin T → Fin k → ℝ) (X : Fin d → Fin (T + 1) → ℝ) (t : Fin T) : Fin r → ℝ :=
  δ t (θ t) (pathPrefix X t.castSucc)

@[simp, grind =]
theorem holdingsAt_apply {r d T k : ℕ} (δ : HedgingArchitecture r d T k)
    (θ : Fin T → Fin k → ℝ) (X : Fin d → Fin (T + 1) → ℝ) (t : Fin T) (j : Fin r) :
    holdingsAt δ θ X t j = δ t (θ t) (pathPrefix X t.castSucc) j := rfl

/-- Self-financing terminal profit and loss
$\mathrm{PnL}(\theta, X) = p_0 + \sum_{t=0}^{T-1} \delta_t^\theta(X_{0:t})^\top (S_{t+1} - S_t)
- \Phi(X)$. -/
def pnl {r d T k : ℕ} (hr : r ≤ d) (p₀ : ℝ) (δ : HedgingArchitecture r d T k)
    (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (θ : Fin T → Fin k → ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  p₀ + (∑ t : Fin T, ∑ j : Fin r,
    holdingsAt δ θ X t j *
      (assetPrices hr X t.succ j - assetPrices hr X t.castSucc j)) - Φ X

theorem pnl_def {r d T k : ℕ} (hr : r ≤ d) (p₀ : ℝ) (δ : HedgingArchitecture r d T k)
    (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (θ : Fin T → Fin k → ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) :
    pnl hr p₀ δ Φ θ X = p₀ + (∑ t : Fin T, ∑ j : Fin r,
      holdingsAt δ θ X t j *
        (assetPrices hr X t.succ j - assetPrices hr X t.castSucc j)) - Φ X := rfl

/-- Previous-date holdings $\delta_{t-1}^\theta(X_{0:t-1})$ with opening convention
$\delta_{-1}^\theta = 0$. -/
def prevHoldingsAt {r d T k : ℕ} (δ : HedgingArchitecture r d T k)
    (θ : Fin T → Fin k → ℝ) (X : Fin d → Fin (T + 1) → ℝ) (t : Fin T) : Fin r → ℝ :=
  if t.val = 0 then 0
  else holdingsAt δ θ X ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) t.isLt⟩

/-- Cumulative proportional transaction cost
$\mathrm{TC}_c(\theta, X) = c \sum_{t=0}^{T-1} |S_t|^\top
|\delta_t^\theta(X_{0:t}) - \delta_{t-1}^\theta(X_{0:t-1})|$. -/
def transactionCost {r d T k : ℕ} (hr : r ≤ d) (c : ℝ) (δ : HedgingArchitecture r d T k)
    (θ : Fin T → Fin k → ℝ) (X : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  c * ∑ t : Fin T, ∑ j : Fin r,
    |assetPrices hr X t.castSucc j| * |holdingsAt δ θ X t j - prevHoldingsAt δ θ X t j|

theorem transactionCost_def {r d T k : ℕ} (hr : r ≤ d) (c : ℝ) (δ : HedgingArchitecture r d T k)
    (θ : Fin T → Fin k → ℝ) (X : Fin d → Fin (T + 1) → ℝ) :
    transactionCost hr c δ θ X = c * ∑ t : Fin T, ∑ j : Fin r,
      |assetPrices hr X t.castSucc j| * |holdingsAt δ θ X t j - prevHoldingsAt δ θ X t j| := rfl

/-- Terminal profit and loss net of proportional transaction costs
$\mathrm{PnL}_c(\theta, X) = \mathrm{PnL}(\theta, X) - \mathrm{TC}_c(\theta, X)$. -/
def pnlWithCost {r d T k : ℕ} (hr : r ≤ d) (p₀ c : ℝ) (δ : HedgingArchitecture r d T k)
    (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (θ : Fin T → Fin k → ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  pnl hr p₀ δ Φ θ X - transactionCost hr c δ θ X

theorem pnlWithCost_def {r d T k : ℕ} (hr : r ≤ d) (p₀ c : ℝ) (δ : HedgingArchitecture r d T k)
    (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (θ : Fin T → Fin k → ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) :
    pnlWithCost hr p₀ c δ Φ θ X = pnl hr p₀ δ Φ θ X - transactionCost hr c δ θ X := rfl

/-- Sample mean absolute rebalancing turnover across $M$ paths, $T$ dates, and $r$ assets. -/
def turnover {M r d T k : ℕ} (δ : HedgingArchitecture r d T k) (θ : Fin T → Fin k → ℝ)
    (X : Fin M → Fin d → Fin (T + 1) → ℝ) : ℝ :=
  ((M : ℝ) * (T : ℝ) * (r : ℝ))⁻¹ *
    ∑ i : Fin M, ∑ t : Fin T, ∑ j : Fin r,
      |holdingsAt δ θ (X i) t j - prevHoldingsAt δ θ (X i) t j|

/-- A normalized Optimized Certainty Equivalent (OCE) loss $\ell : \mathbb{R} \to \mathbb{R}$ is
convex, nondecreasing, vanishes at $0$, and dominates the identity $\ell(u) \ge u$. -/
structure IsOCELoss (ℓ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ ℓ
  monotone : Monotone ℓ
  map_zero : ℓ 0 = 0
  ge_id : ∀ u : ℝ, u ≤ ℓ u

@[simp, grind =]
theorem isOCELoss_iff {ℓ : ℝ → ℝ} :
    IsOCELoss ℓ ↔ ConvexOn ℝ Set.univ ℓ ∧ Monotone ℓ ∧ ℓ 0 = 0 ∧ ∀ u : ℝ, u ≤ ℓ u :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Optimized Certainty Equivalent (OCE) risk measure
$\rho_\ell(Z) = \inf_{m \in \mathbb{R}} \{m + \mathbb{E}[\ell(-Z - m)]\}$. -/
def oceRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ℓ : ℝ → ℝ) (Z : Ω → ℝ) : ℝ :=
  ⨅ m : ℝ, (m + ∫ ω, ℓ (-Z ω - m) ∂μ)

theorem oceRisk_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ℓ : ℝ → ℝ) (Z : Ω → ℝ) :
    oceRisk μ ℓ Z = ⨅ m : ℝ, (m + ∫ ω, ℓ (-Z ω - m) ∂μ) := rfl

/-- Pathwise deep-hedging loss
$\ell_{\mathrm{DH}}(\vartheta; X) = m + \ell(-\mathrm{PnL}(\theta, X) - m)$
for joint parameter $\vartheta = (\theta, m) \in \Theta \times \mathbb{R}$. -/
def dhLoss {r d T k : ℕ} (hr : r ≤ d) (p₀ : ℝ) (δ : HedgingArchitecture r d T k)
    (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (ℓ : ℝ → ℝ)
    (ϑ : (Fin T → Fin k → ℝ) × ℝ) (X : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  ϑ.2 + ℓ (-pnl hr p₀ δ Φ ϑ.1 X - ϑ.2)

@[simp, grind =]
theorem dhLoss_apply {r d T k : ℕ} (hr : r ≤ d) (p₀ : ℝ) (δ : HedgingArchitecture r d T k)
    (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (ℓ : ℝ → ℝ)
    (ϑ : (Fin T → Fin k → ℝ) × ℝ) (X : Fin d → Fin (T + 1) → ℝ) :
    dhLoss hr p₀ δ Φ ℓ ϑ X = ϑ.2 + ℓ (-pnl hr p₀ δ Φ ϑ.1 X - ϑ.2) := rfl

/-- Conditional Value-at-Risk OCE loss $\ell_\alpha(u) = \max(u, 0) / (1 - \alpha)$. -/
def cvarOCELoss (α : ℝ) (u : ℝ) : ℝ := max u 0 / (1 - α)

@[simp, grind =]
theorem cvarOCELoss_apply (α u : ℝ) : cvarOCELoss α u = max u 0 / (1 - α) := rfl

/-- Exponential / entropic OCE loss $\ell_\lambda(u) = (\exp(\lambda u) - 1) / \lambda$. -/
def entropicOCELoss (lam : ℝ) (u : ℝ) : ℝ := (Real.exp (lam * u) - 1) / lam

@[simp, grind =]
theorem entropicOCELoss_apply (lam u : ℝ) :
    entropicOCELoss lam u = (Real.exp (lam * u) - 1) / lam := rfl

/-- Convex combination OCE loss $\ell_\omega(u) = (1 - \omega) u + \omega \ell(u)$ combining
expected loss with $\rho_\ell$. -/
def mixedOCELoss (ω : ℝ) (ℓ : ℝ → ℝ) (u : ℝ) : ℝ := (1 - ω) * u + ω * ℓ u

@[simp, grind =]
theorem mixedOCELoss_apply (ω : ℝ) (ℓ : ℝ → ℝ) (u : ℝ) :
    mixedOCELoss ω ℓ u = (1 - ω) * u + ω * ℓ u := rfl

/-- European call payoff $\Phi^{\mathrm{European}}(X) = (S_T^i - K)_+$ on asset $i$ with strike
$K$. -/
def europeanCallPayoff {d T : ℕ} (assetIdx : Fin d) (K : ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  max (X assetIdx (Fin.last T) - K) 0

@[simp, grind =]
theorem europeanCallPayoff_apply {d T : ℕ} (assetIdx : Fin d) (K : ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) :
    europeanCallPayoff assetIdx K X = max (X assetIdx (Fin.last T) - K) 0 := rfl

/-- Arithmetic Asian call payoff
$\Phi^{\mathrm{Asian}}(X) = (\frac{1}{T+1} \sum_{t=0}^T S_t^i - K)_+$ on asset $i$ with strike
$K$. -/
def asianCallPayoff {d T : ℕ} (assetIdx : Fin d) (K : ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) : ℝ :=
  max (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), X assetIdx t) - K) 0

@[simp, grind =]
theorem asianCallPayoff_apply {d T : ℕ} (assetIdx : Fin d) (K : ℝ)
    (X : Fin d → Fin (T + 1) → ℝ) :
    asianCallPayoff assetIdx K X =
      max (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), X assetIdx t) - K) 0 := rfl

/-! ### 3. Path Space, Wasserstein Ambiguity Balls, and Drift-Aware Coverage -/

/-- Predicate expressing $\mu \in \mathcal{P}(\Xi)$: $\mu$ is a Borel probability measure whose
complement mass outside $\Xi$ vanishes. -/
def IsProbOn {E : Type*} [MeasurableSpace E] (Ξ : Set E) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ μ Ξᶜ = 0

@[simp, grind =]
theorem isProbOn_iff {E : Type*} [MeasurableSpace E] {Ξ : Set E} {μ : Measure E} :
    IsProbOn Ξ μ ↔ IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 := Iff.rfl

/-- Path-space assumption: $(\Xi, d_{\kappa,\lambda})$ is a Polish metric space with finite
diameter ($\mathrm{EMetric.diam}\,\Xi < \infty$). -/
structure IsPathSpace {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (Ξ : Set (WeightedTrajectory κ lam p)) : Prop where
  polish : PolishSpace ↥Ξ
  bounded : Bornology.IsBounded Ξ

@[simp, grind =]
theorem isPathSpace_iff {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    {Ξ : Set (WeightedTrajectory κ lam p)} :
    IsPathSpace Ξ ↔ PolishSpace ↥Ξ ∧ Bornology.IsBounded Ξ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- $p$-Wasserstein ambiguity ball
$\mathcal{B}_\varepsilon(\mu) = \{\eta \in \mathcal{P}(\Xi) : W_p(\eta, \mu) \le \varepsilon\}$. -/
def wassersteinBall {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (μ : Measure (WeightedTrajectory κ lam p))
    (ε : ℝ) : Set (Measure (WeightedTrajectory κ lam p)) :=
  {η | IsProbOn Ξ η ∧ TauCeti.wassersteinEDist (ENNReal.ofReal p) η μ ≤ ENNReal.ofReal ε}

@[simp, grind =]
theorem mem_wassersteinBall_iff {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    {Ξ : Set (WeightedTrajectory κ lam p)} {μ η : Measure (WeightedTrajectory κ lam p)}
    {ε : ℝ} :
    η ∈ wassersteinBall p Ξ μ ε ↔
      IsProbOn Ξ η ∧ TauCeti.wassersteinEDist (ENNReal.ofReal p) η μ ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Extended-real Wasserstein robust value
$V_\vartheta(\varepsilon) = \sup_{\eta \in \mathcal{B}_\varepsilon(\mu)}
\mathbb{E}_{X \sim \eta}[\ell(X)] \in [-\infty, +\infty]$, avoiding artificial real-supremum
truncation when expectations are unbounded above. -/
def wassersteinRobustValue {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (μ : Measure (WeightedTrajectory κ lam p))
    (L : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) : EReal :=
  ⨆ η ∈ wassersteinBall p Ξ μ ε, ((∫ x, L x ∂η : ℝ) : EReal)

theorem wassersteinRobustValue_def {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (μ : Measure (WeightedTrajectory κ lam p))
    (L : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) :
    wassersteinRobustValue p Ξ μ L ε =
      ⨆ η ∈ wassersteinBall p Ξ μ ε, ((∫ x, L x ∂η : ℝ) : EReal) := rfl

/-- Real-valued Wasserstein robust value for bounded losses on $\Xi$. -/
def wassersteinRobustValueReal {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (μ : Measure (WeightedTrajectory κ lam p))
    (L : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun η : Measure (WeightedTrajectory κ lam p) ↦ ∫ x, L x ∂η) ''
    wassersteinBall p Ξ μ ε)

theorem wassersteinRobustValueReal_def {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ}
    (p : ℝ) (Ξ : Set (WeightedTrajectory κ lam p)) (μ : Measure (WeightedTrajectory κ lam p))
    (L : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) :
    wassersteinRobustValueReal p Ξ μ L ε =
      sSup ((fun η : Measure (WeightedTrajectory κ lam p) ↦ ∫ x, L x ∂η) ''
        wassersteinBall p Ξ μ ε) := rfl

/-- Effective sample size $N_{\mathrm{eff}}(w) = 1 / \sum_{n=1}^N w_n^2$ of baseline weights
$w \in \Delta_N$. -/
def effSampleSize {N : ℕ} (w : Fin N → ℝ) : ℝ := (∑ n : Fin N, w n ^ 2)⁻¹

theorem effSampleSize_def {N : ℕ} (w : Fin N → ℝ) :
    effSampleSize w = (∑ n : Fin N, w n ^ 2)⁻¹ := rfl

/-- Weighted cumulative drift index $D_p(w) = (\sum_{n=1}^N w_n (N - n + 1)^p)^{1/p}$
(where index `n : Fin N` represents the $(n.val + 1)$-th trajectory, separated from $P_{N+1}$ by
$N - n.val$ one-step shifts). -/
def driftIndex {N : ℕ} (p : ℝ) (w : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p) ^ (1 / p)

theorem driftIndex_def {N : ℕ} (p : ℝ) (w : Fin N → ℝ) :
    driftIndex p w = (∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p) ^ (1 / p) := rfl

/-- Nonstationary sampling and bounded-$W_\infty$-drift assumption: trajectories $X_1, \dots, X_N$
are independent with $X_n \sim P_n \in \mathcal{P}(\Xi)$, the next-period law satisfies
$P_{N+1} \in \mathcal{P}(\Xi)$, and $W_\infty(P_n, P_{n+1}) \le \varrho$ for every step. -/
structure NonstationarySamplingDrift {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (Ξ : Set (WeightedTrajectory κ lam p))
    (P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p))
    (X : Fin N → Ω → WeightedTrajectory κ lam p) (ϱ : ℝ) : Prop where
  drift_nonneg : 0 ≤ ϱ
  laws_probOn : ∀ n : Fin (N + 1), IsProbOn Ξ (P n)
  measurable_sample : ∀ n : Fin N, Measurable (X n)
  indep_sample : ProbabilityTheory.iIndepFun X P₀
  sample_law : ∀ n : Fin N, Measure.map (X n) P₀ = P n.castSucc
  step_drift : ∀ n : Fin N,
    TauCeti.wassersteinEDist ∞ (P n.castSucc) (P n.succ) ≤ ENNReal.ofReal ϱ

/-- Calibrated drift-aware Wasserstein radius
$\varepsilon_\varrho(w, \beta) = D_p(w)\varrho
+ (c_2 N_{\mathrm{eff}}(w)^{-\nu} + \sqrt{\log(1/\beta)/(c_1 N_{\mathrm{eff}}(w))})^{1/p}$. -/
def calibratedRadius {N : ℕ} (p c₁ c₂ ν ϱ : ℝ) (w : Fin N → ℝ) (β : ℝ) : ℝ :=
  driftIndex p w * ϱ +
    (c₂ * effSampleSize w ^ (-ν) +
      Real.sqrt (Real.log (1 / β) / (c₁ * effSampleSize w))) ^ (1 / p)

theorem calibratedRadius_def {N : ℕ} (p c₁ c₂ ν ϱ : ℝ) (w : Fin N → ℝ) (β : ℝ) :
    calibratedRadius p c₁ c₂ ν ϱ w β =
      driftIndex p w * ϱ +
        (c₂ * effSampleSize w ^ (-ν) +
          Real.sqrt (Real.log (1 / β) / (c₁ * effSampleSize w))) ^ (1 / p) := rfl

end Papers.arxiv_2610_07162
