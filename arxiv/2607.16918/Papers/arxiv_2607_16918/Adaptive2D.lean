module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Pingyao Feng, Vadim A.
   Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko, "Novel Adaptive Methods for Hyperbolic
   Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes",
   arXiv:2607.16918, https://arxiv.org/abs/2607.16918v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Papers.arxiv_2607_16918.EulerEquations
public import Papers.arxiv_2607_16918.QuasiLinear1DAccuracy

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Quasi-Linear Schemes and Adaptive Hybrid Methods for Compressible Euler

This module formalizes under standard Lean axioms the dimension-by-dimension two-dimensional
quasi-linear (QL) odd-order schemes, Euler contact-wave and 2-D viscosity-flux counterexamples to
the unamended general viscosity formulas, the Löhner smoothness indicator, the three-region Euler
cell classification, and the 1-D / 2-D adaptive hybrid schemes.

## Main declarations

* `cellCenter2D`, `qlNumFluxX2D`, `qlNumFluxY2D`, `qlViscosityFluxX2D`, `qlViscosityFluxY2D`,
  `qlStageI2D`, `qlStageII2D`, `qlStep2D`, `qlStep2D_sliceX`, `qlStep2D_sliceY`, `qlStep2D_const`,
  `qlStep2D_swap`, `qlStep2D_euler2D_implosion_swap`, `qlStep2D_euler2D_riemannConfig3_swap`,
  `sum_Icc_Icc_qlStep2D_eq_boundary`, `sum_Ico_Ico_qlStep2D_periodic`, $\ell = 4, 5$ fluxes.
* `eulerContactGrid`, `qlFluxStep1DPaperLiteral_eulerContactGrid_zero`,
  `euler1DDensity_qlStep1D_eulerContactGrid_zero`, `qlViscosityFluxX2DPaperLiteral_four_euler2D_ne`.
* `loehnerIndicator1D`, `loehnerIndicator1D_mem_Icc`, `loehnerIndicator1D_affine`,
  `loehnerIndicator1D_scale`, `AdaptiveCellKind`, `classifyEulerCell1D`,
  `classifyEulerCell1D_affine_smooth`, `classifyEulerCell1D_isolatedContact`,
  `classifyEulerCell1D_isolatedShock`.
* `minmod2_tvd_and_overcompressive_witness`, `charCuInterfaceFlux1D`, `adaptiveStep1D`,
  `adaptiveEulerStep1D`, `adaptiveStep2D`, `adaptiveEulerStep2D`, conservation, smooth reductions,
  `euler1D_adaptive_intended_domain_nonvacuous`, `euler2D_adaptive_intended_domain_nonvacuous`.

## Source correspondence

`Chu_Feng_Kolotilov_Kurganov_Ostapenko.tex`:
`\S 1` (lines 237–258), `\S 2.5` (lines 519–523), `\S 3` & `\S 3.1` eqs. `(3.1)`–`(3.2)` (lines
524–571), `\S 3.3` (lines 616–647), and `\S 4` (lines 649–658).

## Formalization Notes

1. **1-D Euler contact-wave failure of line-327 literal viscosity flux (`arXiv:2607.16918v1`)**:
   At $\ell = 5$ ($r = 9$, $(-1)^{i+\ell} = (-1)^{i+1}$), evaluating $\mF$ inside $\bm\omega^n$
   leaves $(\rho_j, u_j, p_j) = (2 + \tfrac{1}{2}(-1)^j, 0, 1)$ undamped, whereas `qlStep1D` and
   `qlFluxStep1D` damp $\rho_0$ from $5/2$ to $2$.
2. **Lines 565 and 567 general 2-D viscosity-flux formulas (`arXiv:2607.16918v1`, `\S 3.1`)**:
   Print $(-1)^{i+\ell}$ and physical fluxes $\mF, \mG$, disagreeing with `\S 3.3` on admissible
   2-D Euler states (`qlViscosityFluxX2DPaperLiteral_four_euler2D_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2607_16918

/-! ### 1. Uniform 2-D Cartesian Cells and 2-D Quasi-Linear Odd-Order Schemes -/

section QuasiLinear2D

/-- Cell-center coordinates $(x_j, y_k) = (x_0 + j\Delta x, y_0 + k\Delta y)$ of cell $I_{j,k}$. -/
def cellCenter2D (x₀ y₀ dx dy : ℝ) (j k : ℤ) : ℝ × ℝ := (cellCenter1D x₀ dx j, cellCenter1D y₀ dy k)
lemma cellCenter2D_def (x₀ y₀ dx dy : ℝ) (j k : ℤ) :
    cellCenter2D x₀ y₀ dx dy j k = (cellCenter1D x₀ dx j, cellCenter1D y₀ dy k) := rfl
@[simp, grind =] theorem cellCenter2D_fst (x₀ y₀ dx dy : ℝ) (j k : ℤ) :
    (cellCenter2D x₀ y₀ dx dy j k).1 = cellCenter1D x₀ dx j := rfl
@[simp, grind =] theorem cellCenter2D_snd (x₀ y₀ dx dy : ℝ) (j k : ℤ) :
    (cellCenter2D x₀ y₀ dx dy j k).2 = cellCenter1D y₀ dy k := rfl

/-- Cell-center midpoint identity for uniform 2-D Cartesian cells. -/
theorem cellCenter2D_eq_edge_midpoints (x₀ y₀ dx dy : ℝ) (j k : ℤ) :
    ((cellLeftEdge1D x₀ dx j + cellRightEdge1D x₀ dx j) / 2,
      (cellLeftEdge1D y₀ dy k + cellRightEdge1D y₀ dy k) / 2) = cellCenter2D x₀ y₀ dx dy j k := by
  rw [cellLeftEdge1D_add_cellRightEdge1D_div_two, cellLeftEdge1D_add_cellRightEdge1D_div_two,
    cellCenter2D_def]

section Polymorphic2D

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Conservative central numerical flux $\mathcal{L}^x$ in the $x$-direction. -/
noncomputable def qlNumFluxX2D (ℓ : ℕ) (F : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  qlNumFluxL1D ℓ F (fun m ↦ U m k) j
/-- Conservative central numerical flux $\mathcal{L}^y$ in the $y$-direction. -/
noncomputable def qlNumFluxY2D (ℓ : ℕ) (G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  qlNumFluxL1D ℓ G (fun m ↦ U j m) k
/-- Artificial-viscosity numerical flux $\omega^x$ in the $x$-direction. -/
noncomputable def qlViscosityFluxX2D (ℓ : ℕ) (B lam : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  qlViscosityFlux1D ℓ B lam (fun m ↦ U m k) j
/-- Artificial-viscosity numerical flux $\omega^y$ in the $y$-direction. -/
noncomputable def qlViscosityFluxY2D (ℓ : ℕ) (B mu : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  qlViscosityFlux1D ℓ B mu (fun m ↦ U j m) k

/-- Stage I of the two-dimensional quasi-linear odd-order scheme in conservative flux form. -/
noncomputable def qlStageI2D (ℓ : ℕ) (lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  U j k - lam • (qlNumFluxX2D ℓ F U j k - qlNumFluxX2D ℓ F U (j - 1) k) -
    mu • (qlNumFluxY2D ℓ G U j k - qlNumFluxY2D ℓ G U j (k - 1))

/-- Stage II of the two-dimensional quasi-linear odd-order scheme in conservative flux form. -/
noncomputable def qlStageII2D (ℓ : ℕ) (lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  (3 / 4 : ℝ) • U j k + (1 / 4 : ℝ) • qlStageI2D ℓ lam mu F G (qlStageI2D ℓ lam mu F G U) j k

/-- Full one-step update $U_{j,k}^{n+1}$ of the two-dimensional quasi-linear scheme of order
$r = 2\ell - 1$ with viscosity parameter $B$ and mesh ratios $\lambda, \mu$. -/
noncomputable def qlStep2D (ℓ : ℕ) (B lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  let UII := qlStageII2D ℓ lam mu F G U
  let FII : ℤ → ℤ → V := fun m n ↦ qlNumFluxX2D ℓ F UII m n - qlViscosityFluxX2D ℓ B lam U m n
  let GII : ℤ → ℤ → V := fun m n ↦ qlNumFluxY2D ℓ G UII m n - qlViscosityFluxY2D ℓ B mu U m n
  (1 / 3 : ℝ) • U j k + (2 / 3 : ℝ) •
    (UII j k - lam • (FII j k - FII (j - 1) k) - mu • (GII j k - GII j (k - 1)))

lemma qlNumFluxX2D_def (ℓ : ℕ) (F : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlNumFluxX2D ℓ F U j k = qlNumFluxL1D ℓ F (fun m ↦ U m k) j := rfl
lemma qlNumFluxY2D_def (ℓ : ℕ) (G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlNumFluxY2D ℓ G U j k = qlNumFluxL1D ℓ G (fun m ↦ U j m) k := rfl
lemma qlViscosityFluxX2D_def (ℓ : ℕ) (B lam : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlViscosityFluxX2D ℓ B lam U j k = qlViscosityFlux1D ℓ B lam (fun m ↦ U m k) j := rfl
lemma qlViscosityFluxY2D_def (ℓ : ℕ) (B mu : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlViscosityFluxY2D ℓ B mu U j k = qlViscosityFlux1D ℓ B mu (fun m ↦ U j m) k := rfl
lemma qlStageI2D_def (ℓ : ℕ) (lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlStageI2D ℓ lam mu F G U j k =
      U j k - lam • (qlNumFluxX2D ℓ F U j k - qlNumFluxX2D ℓ F U (j - 1) k) -
        mu • (qlNumFluxY2D ℓ G U j k - qlNumFluxY2D ℓ G U j (k - 1)) := rfl
lemma qlStageII2D_def (ℓ : ℕ) (lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlStageII2D ℓ lam mu F G U j k =
      (3 / 4 : ℝ) • U j k + (1 / 4 : ℝ) •
        qlStageI2D ℓ lam mu F G (qlStageI2D ℓ lam mu F G U) j k := rfl
lemma qlStep2D_def (ℓ : ℕ) (B lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlStep2D ℓ B lam mu F G U j k =
      (1 / 3 : ℝ) • U j k + (2 / 3 : ℝ) •
        (qlStageII2D ℓ lam mu F G U j k -
          lam • ((qlNumFluxX2D ℓ F (qlStageII2D ℓ lam mu F G U) j k -
              qlViscosityFluxX2D ℓ B lam U j k) -
            (qlNumFluxX2D ℓ F (qlStageII2D ℓ lam mu F G U) (j - 1) k -
              qlViscosityFluxX2D ℓ B lam U (j - 1) k)) -
          mu • ((qlNumFluxY2D ℓ G (qlStageII2D ℓ lam mu F G U) j k -
              qlViscosityFluxY2D ℓ B mu U j k) -
            (qlNumFluxY2D ℓ G (qlStageII2D ℓ lam mu F G U) j (k - 1) -
              qlViscosityFluxY2D ℓ B mu U j (k - 1)))) := rfl

private lemma qlNumFluxL1D_const_val {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (H : V → V) (c : V) (m : ℤ) :
    qlNumFluxL1D ℓ H (fun _ ↦ c) m = H c := by
  rw [qlNumFluxL1D_def, ← Finset.sum_smul, sum_qlFluxWeight_eq_one hℓ, one_smul]

private lemma qlStep2D_transpose (ℓ : ℕ) (B lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlStep2D ℓ B lam mu F G (fun a b ↦ U b a) j k = qlStep2D ℓ B mu lam G F U k j := by
  have hI : ∀ W : ℤ → ℤ → V, qlStageI2D ℓ lam mu F G (fun a b ↦ W b a) =
      fun a b ↦ qlStageI2D ℓ mu lam G F W b a := fun W ↦ by
    ext a b; simp only [qlStageI2D_def, qlNumFluxX2D_def, qlNumFluxY2D_def]; abel
  have hII : qlStageII2D ℓ lam mu F G (fun a b ↦ U b a) =
      fun a b ↦ qlStageII2D ℓ mu lam G F U b a := by
    ext a b; simp only [qlStageII2D_def, hI]
  simp only [qlStep2D_def, hII, qlNumFluxX2D_def, qlNumFluxY2D_def, qlViscosityFluxX2D_def,
    qlViscosityFluxY2D_def]; module

/-- Dimension-by-dimension $x$-slice reduction: on any $y$-independent state $U_{j,k} = u_X(j)$,
`qlStep2D` reduces identically to the 1-D conservative scheme `qlFluxStep1D` along $x$. -/
theorem qlStep2D_sliceX {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B lam mu : ℝ) (F G : V → V)
    (uX : ℤ → V) (j k : ℤ) :
    qlStep2D ℓ B lam mu F G (fun m _ ↦ uX m) j k = qlFluxStep1D ℓ B lam F uX j := by
  have hY0 : ∀ (w : ℤ → V) (m n : ℤ),
      qlNumFluxY2D ℓ G (fun a _ ↦ w a) m n - qlNumFluxY2D ℓ G (fun a _ ↦ w a) m (n - 1) = 0 :=
    fun w m n ↦ by rw [qlNumFluxY2D_def, qlNumFluxY2D_def, qlNumFluxL1D_const_val hℓ,
      qlNumFluxL1D_const_val hℓ, sub_self]
  have hI : ∀ w : ℤ → V, qlStageI2D ℓ lam mu F G (fun m _ ↦ w m) =
      fun m _ ↦ qlFluxStageI1D ℓ lam F w m := fun w ↦ by
    ext m n; rw [qlStageI2D_def, hY0 w m n, smul_zero, sub_zero, qlNumFluxX2D_def,
      qlNumFluxX2D_def, qlFluxStageI1D_def]
  have hII : qlStageII2D ℓ lam mu F G (fun m _ ↦ uX m) =
      fun m _ ↦ qlFluxStageII1D ℓ lam F uX m := by
    ext m n; rw [qlStageII2D_def, hI, hI]; dsimp only; rw [qlFluxStageI1D_def, qlFluxStageII1D_def]
  have hGY : (qlNumFluxY2D ℓ G (fun m _ ↦ qlFluxStageII1D ℓ lam F uX m) j k -
        qlViscosityFluxY2D ℓ B mu (fun m _ ↦ uX m) j k) -
      (qlNumFluxY2D ℓ G (fun m _ ↦ qlFluxStageII1D ℓ lam F uX m) j (k - 1) -
        qlViscosityFluxY2D ℓ B mu (fun m _ ↦ uX m) j (k - 1)) = 0 := by
    rw [qlViscosityFluxY2D_def, qlViscosityFluxY2D_def, qlViscosityFlux1D_def,
      qlViscosityFlux1D_def]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hY0 (qlFluxStageII1D ℓ lam F uX) j k
  rw [qlStep2D_def, hII, hGY, smul_zero, sub_zero, qlNumFluxX2D_def, qlNumFluxX2D_def,
    qlViscosityFluxX2D_def, qlViscosityFluxX2D_def, qlFluxStep1D_def]

/-- Dimension-by-dimension $y$-slice reduction: on any $x$-independent state $U_{j,k} = u_Y(k)$,
`qlStep2D` reduces identically to the 1-D conservative scheme `qlFluxStep1D` along $y$. -/
theorem qlStep2D_sliceY {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B lam mu : ℝ) (F G : V → V)
    (uY : ℤ → V) (j k : ℤ) :
    qlStep2D ℓ B lam mu F G (fun _ n ↦ uY n) j k = qlFluxStep1D ℓ B mu G uY k := by
  rw [show (fun _ n ↦ uY n) = fun a b ↦ (fun m _ ↦ uY m) b a from rfl, qlStep2D_transpose,
    qlStep2D_sliceX hℓ]

/-- Constant-state preservation for `qlStep2D` for every $\ell \ge 1$. -/
@[simp] theorem qlStep2D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B lam mu : ℝ) (F G : V → V)
    (c : V) (j k : ℤ) :
    qlStep2D ℓ B lam mu F G (fun _ _ ↦ c) j k = c := by
  rw [qlStep2D_sliceX hℓ B lam mu F G (fun _ ↦ c) j k, qlFluxStep1D_const hℓ]

/-- Diagonal / transpose symmetry covariance of `qlStep2D` for any $\mathbb{R}$-linear map $S$
intertwining $F$ and $G$ ($F \circ S = S \circ G$, $G \circ S = S \circ F$) when $\lambda = \mu$. -/
theorem qlStep2D_swap (ℓ : ℕ) (B lam : ℝ) {F G : V → V} (S : V →ₗ[ℝ] V)
    (hFS : ∀ v, F (S v) = S (G v)) (hGS : ∀ v, G (S v) = S (F v))
    {U : ℤ → ℤ → V} (hU : ∀ j k, U k j = S (U j k)) (j k : ℤ) :
    qlStep2D ℓ B lam lam F G U k j = S (qlStep2D ℓ B lam lam F G U j k) := by
  have hLX : ∀ (W : ℤ → ℤ → V), (∀ a b, W b a = S (W a b)) →
      ∀ a b, qlNumFluxX2D ℓ F W b a = S (qlNumFluxY2D ℓ G W a b) := fun W hW a b ↦ by
    rw [qlNumFluxX2D_def, qlNumFluxY2D_def, qlNumFluxL1D_def, qlNumFluxL1D_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hW a (b + i), map_smul, hFS]
  have hLY : ∀ (W : ℤ → ℤ → V), (∀ a b, W b a = S (W a b)) →
      ∀ a b, qlNumFluxY2D ℓ G W b a = S (qlNumFluxX2D ℓ F W a b) := fun W hW a b ↦ by
    rw [qlNumFluxY2D_def, qlNumFluxX2D_def, qlNumFluxL1D_def, qlNumFluxL1D_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hW (a + i) b, map_smul, hGS]
  have hωX : ∀ a b, qlViscosityFluxX2D ℓ B lam U b a = S (qlViscosityFluxY2D ℓ B lam U a b) :=
    fun a b ↦ by
      rw [qlViscosityFluxX2D_def, qlViscosityFluxY2D_def, qlViscosityFlux1D_def,
        qlViscosityFlux1D_def, map_smul, map_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hU, map_smul]
  have hωY : ∀ a b, qlViscosityFluxY2D ℓ B lam U b a = S (qlViscosityFluxX2D ℓ B lam U a b) :=
    fun a b ↦ by
      rw [qlViscosityFluxY2D_def, qlViscosityFluxX2D_def, qlViscosityFlux1D_def,
        qlViscosityFlux1D_def, map_smul, map_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hU, map_smul]
  have hI : ∀ W : ℤ → ℤ → V, (∀ a b, W b a = S (W a b)) →
      ∀ a b, qlStageI2D ℓ lam lam F G W b a = S (qlStageI2D ℓ lam lam F G W a b) :=
    fun W hW a b ↦ by
      rw [qlStageI2D_def, qlStageI2D_def, hW a b, hLX W hW a b, hLX W hW a (b - 1),
        hLY W hW a b, hLY W hW (a - 1) b]; simp only [map_sub, map_smul]; abel
  have hII : ∀ a b, qlStageII2D ℓ lam lam F G U b a = S (qlStageII2D ℓ lam lam F G U a b) :=
    fun a b ↦ by rw [qlStageII2D_def, qlStageII2D_def, hU a b, hI _ (hI U hU) a b, map_add,
      map_smul, map_smul]
  rw [qlStep2D_def, qlStep2D_def, hU j k, hII j k, hLX _ hII j k, hLX _ hII j (k - 1),
    hLY _ hII j k, hLY _ hII (j - 1) k, hωX j k, hωX j (k - 1), hωY j k, hωY (j - 1) k]
  simp only [map_add, map_sub, map_smul]; module

omit [Module ℝ V] in
private lemma sum_Icc_sub_prev_2D {a b : ℤ} (hab : a ≤ b) (Φ : ℤ → V) :
    ∑ m ∈ Finset.Icc a b, (Φ m - Φ (m - 1)) = Φ b - Φ (a - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + (n : ℤ) := ⟨(b - a).natAbs, by omega⟩
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (n : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show a + ((n + 1 : ℕ) : ℤ) - 1 = a + (n : ℤ) by push_cast; ring]; abel

private lemma sum_Icc_Icc_flux_step {j₁ j₂ k₁ k₂ : ℤ} (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂)
    (lam mu : ℝ) (U W Fx Gy : ℤ → ℤ → V)
    (hpt : ∀ j k, W j k = U j k - lam • (Fx j k - Fx (j - 1) k) - mu • (Gy j k - Gy j (k - 1))) :
    (∑ j ∈ Finset.Icc j₁ j₂, ∑ k ∈ Finset.Icc k₁ k₂, W j k) =
      (∑ j ∈ Finset.Icc j₁ j₂, ∑ k ∈ Finset.Icc k₁ k₂, U j k) -
        lam • (∑ k ∈ Finset.Icc k₁ k₂, (Fx j₂ k - Fx (j₁ - 1) k)) -
        mu • (∑ j ∈ Finset.Icc j₁ j₂, (Gy j k₂ - Gy j (k₁ - 1))) := by
  simp_rw [hpt]
  have hinner : ∀ j : ℤ,
      (∑ k ∈ Finset.Icc k₁ k₂,
        (U j k - lam • (Fx j k - Fx (j - 1) k) - mu • (Gy j k - Gy j (k - 1)))) =
      (∑ k ∈ Finset.Icc k₁ k₂, U j k) - lam • (∑ k ∈ Finset.Icc k₁ k₂, (Fx j k - Fx (j - 1) k)) -
        mu • (Gy j k₂ - Gy j (k₁ - 1)) := fun j ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      sum_Icc_sub_prev_2D hk (fun k ↦ Gy j k)]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  congr 2; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ sum_Icc_sub_prev_2D hj (fun j ↦ Fx j k)

private lemma sum_Ico_Ico_flux_step_periodic {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (lam mu : ℝ) (U W Fx Gy : ℤ → ℤ → V)
    (hpt : ∀ j k, W j k = U j k - lam • (Fx j k - Fx (j - 1) k) - mu • (Gy j k - Gy j (k - 1)))
    (hFx : ∀ k, Fx ((Nx : ℤ) - 1) k = Fx (0 - 1) k)
    (hGy : ∀ j, Gy j ((Ny : ℤ) - 1) = Gy j (0 - 1)) :
    (∑ j ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ k ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), W j k) =
      ∑ j ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ k ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), U j k := by
  have hX : Finset.Ico (0 : ℤ) (Nx : ℤ) = Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hY : Finset.Ico (0 : ℤ) (Ny : ℤ) = Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hF0 : ∑ k ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), (Fx ((Nx : ℤ) - 1) k - Fx (0 - 1) k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hFx k, sub_self]
  have hG0 : ∑ j ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), (Gy j ((Ny : ℤ) - 1) - Gy j (0 - 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hGy j, sub_self]
  rw [hX, hY, sum_Icc_Icc_flux_step (by omega) (by omega) lam mu U W Fx Gy hpt, hF0, hG0,
    smul_zero, sub_zero, smul_zero, sub_zero]

/-- Exact discrete conservation of `qlStep2D` over any Cartesian cell rectangle
$[j_1, j_2] \times [k_1, k_2]$ ($j_1 \le j_2$, $k_1 \le k_2$). -/
theorem sum_Icc_Icc_qlStep2D_eq_boundary {j₁ j₂ k₁ k₂ : ℤ} (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂)
    (ℓ : ℕ) (B lam mu : ℝ) (F G : V → V) (U : ℤ → ℤ → V) :
    let UI := qlStageI2D ℓ lam mu F G U; let UII := qlStageII2D ℓ lam mu F G U
    let Fx_net : ℤ → ℤ → V := fun j k ↦ (1 / 6 : ℝ) • qlNumFluxX2D ℓ F U j k +
      (1 / 6 : ℝ) • qlNumFluxX2D ℓ F UI j k +
      (2 / 3 : ℝ) • (qlNumFluxX2D ℓ F UII j k - qlViscosityFluxX2D ℓ B lam U j k)
    let Gy_net : ℤ → ℤ → V := fun j k ↦ (1 / 6 : ℝ) • qlNumFluxY2D ℓ G U j k +
      (1 / 6 : ℝ) • qlNumFluxY2D ℓ G UI j k +
      (2 / 3 : ℝ) • (qlNumFluxY2D ℓ G UII j k - qlViscosityFluxY2D ℓ B mu U j k)
    (∑ j ∈ Finset.Icc j₁ j₂, ∑ k ∈ Finset.Icc k₁ k₂, qlStep2D ℓ B lam mu F G U j k) =
      (∑ j ∈ Finset.Icc j₁ j₂, ∑ k ∈ Finset.Icc k₁ k₂, U j k) -
        lam • (∑ k ∈ Finset.Icc k₁ k₂, (Fx_net j₂ k - Fx_net (j₁ - 1) k)) -
        mu • (∑ j ∈ Finset.Icc j₁ j₂, (Gy_net j k₂ - Gy_net j (k₁ - 1))) := by
  intro UI UII Fx_net Gy_net
  exact sum_Icc_Icc_flux_step hj hk lam mu U _ Fx_net Gy_net fun j k ↦ by
    simp only [qlStep2D_def, qlStageII2D_def, qlStageI2D_def, UI, UII, Fx_net, Gy_net]; module

/-- Zero conservation defect of `qlStep2D` over $[0, N_x) \times [0, N_y)$ for any doubly periodic
grid state ($N_x \ge 1$, $N_y \ge 1$). -/
theorem sum_Ico_Ico_qlStep2D_periodic {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (ℓ : ℕ) (B lam mu : ℝ) (F G : V → V) {U : ℤ → ℤ → V}
    (hperX : ∀ j k : ℤ, U (j + (Nx : ℤ)) k = U j k)
    (hperY : ∀ j k : ℤ, U j (k + (Ny : ℤ)) = U j k) :
    (∑ j ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ k ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
      qlStep2D ℓ B lam mu F G U j k) =
      ∑ j ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ k ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), U j k := by
  have hL_per : ∀ (P : ℕ) (H : V → V) (w : ℤ → V), (∀ m, w (m + (P : ℤ)) = w m) →
      ∀ m, qlNumFluxL1D ℓ H w (m + (P : ℤ)) = qlNumFluxL1D ℓ H w m := fun P H w hw m ↦ by
    simp only [qlNumFluxL1D_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show m + (P : ℤ) + i = (m + i) + (P : ℤ) by ring, hw]
  have hI_per : ∀ W : ℤ → ℤ → V,
      (∀ j k, W (j + (Nx : ℤ)) k = W j k) → (∀ j k, W j (k + (Ny : ℤ)) = W j k) →
      (∀ j k, qlStageI2D ℓ lam mu F G W (j + (Nx : ℤ)) k = qlStageI2D ℓ lam mu F G W j k) ∧
        (∀ j k, qlStageI2D ℓ lam mu F G W j (k + (Ny : ℤ)) = qlStageI2D ℓ lam mu F G W j k) :=
    fun W hWX hWY ↦ ⟨fun j k ↦ by
        have hYeq : (fun m ↦ W (j + (Nx : ℤ)) m) = fun m ↦ W j m := funext fun m ↦ hWX j m
        rw [qlStageI2D_def, qlNumFluxX2D_def, qlNumFluxX2D_def, qlNumFluxY2D_def, qlNumFluxY2D_def,
          hWX, hYeq, hL_per Nx F (fun m ↦ W m k) (fun a ↦ hWX a k),
          show j + (Nx : ℤ) - 1 = (j - 1) + (Nx : ℤ) by ring,
          hL_per Nx F (fun m ↦ W m k) (fun a ↦ hWX a k), ← qlNumFluxX2D_def, ← qlNumFluxX2D_def,
          ← qlNumFluxY2D_def, ← qlNumFluxY2D_def, ← qlStageI2D_def],
      fun j k ↦ by
        have hXeq : (fun m ↦ W m (k + (Ny : ℤ))) = fun m ↦ W m k := funext fun m ↦ hWY m k
        rw [qlStageI2D_def, qlNumFluxX2D_def, qlNumFluxX2D_def, qlNumFluxY2D_def, qlNumFluxY2D_def,
          hWY, hXeq, hL_per Ny G (fun m ↦ W j m) (fun b ↦ hWY j b),
          show k + (Ny : ℤ) - 1 = (k - 1) + (Ny : ℤ) by ring,
          hL_per Ny G (fun m ↦ W j m) (fun b ↦ hWY j b), ← qlNumFluxX2D_def, ← qlNumFluxX2D_def,
          ← qlNumFluxY2D_def, ← qlNumFluxY2D_def, ← qlStageI2D_def]⟩
  have hUI := hI_per U hperX hperY
  have hUII_X : ∀ j k,
      qlStageII2D ℓ lam mu F G U (j + (Nx : ℤ)) k = qlStageII2D ℓ lam mu F G U j k := fun j k ↦ by
    rw [qlStageII2D_def, hperX, (hI_per _ hUI.1 hUI.2).1, ← qlStageII2D_def]
  have hUII_Y : ∀ j k,
      qlStageII2D ℓ lam mu F G U j (k + (Ny : ℤ)) = qlStageII2D ℓ lam mu F G U j k := fun j k ↦ by
    rw [qlStageII2D_def, hperY, (hI_per _ hUI.1 hUI.2).2, ← qlStageII2D_def]
  have hω_per : ∀ (P : ℕ) (r : ℝ) (w : ℤ → V), (∀ m, w (m + (P : ℤ)) = w m) →
      ∀ m, qlViscosityFlux1D ℓ B r w (m + (P : ℤ)) = qlViscosityFlux1D ℓ B r w m :=
    fun P r w hw m ↦ by
      simp only [qlViscosityFlux1D_def]; congr 1; exact Finset.sum_congr rfl fun q _ ↦ by
        rw [show m + (P : ℤ) + (q : ℤ) + 1 - (ℓ : ℤ) = (m + (q : ℤ) + 1 - (ℓ : ℤ)) + (P : ℤ) by
          ring, hw]
  refine sum_Ico_Ico_flux_step_periodic hNx hNy lam mu U _
    (fun j k ↦ (1 / 6 : ℝ) • qlNumFluxX2D ℓ F U j k +
      (1 / 6 : ℝ) • qlNumFluxX2D ℓ F (qlStageI2D ℓ lam mu F G U) j k +
      (2 / 3 : ℝ) • (qlNumFluxX2D ℓ F (qlStageII2D ℓ lam mu F G U) j k -
        qlViscosityFluxX2D ℓ B lam U j k))
    (fun j k ↦ (1 / 6 : ℝ) • qlNumFluxY2D ℓ G U j k +
      (1 / 6 : ℝ) • qlNumFluxY2D ℓ G (qlStageI2D ℓ lam mu F G U) j k +
      (2 / 3 : ℝ) • (qlNumFluxY2D ℓ G (qlStageII2D ℓ lam mu F G U) j k -
        qlViscosityFluxY2D ℓ B mu U j k))
    (fun j k ↦ by simp only [qlStep2D_def, qlStageII2D_def, qlStageI2D_def]; module)
    (fun k ↦ by
      simp only [qlNumFluxX2D_def, qlViscosityFluxX2D_def,
        show (Nx : ℤ) - 1 = (-1 : ℤ) + (Nx : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring]
      rw [hL_per Nx F (fun m ↦ U m k) (fun a ↦ hperX a k),
        hL_per Nx F (fun m ↦ qlStageI2D ℓ lam mu F G U m k) (fun a ↦ hUI.1 a k),
        hL_per Nx F (fun m ↦ qlStageII2D ℓ lam mu F G U m k) (fun a ↦ hUII_X a k),
        hω_per Nx lam (fun m ↦ U m k) (fun a ↦ hperX a k)])
    (fun j ↦ by
      simp only [qlNumFluxY2D_def, qlViscosityFluxY2D_def,
        show (Ny : ℤ) - 1 = (-1 : ℤ) + (Ny : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring]
      rw [hL_per Ny G (fun m ↦ U j m) (fun b ↦ hperY j b),
        hL_per Ny G (fun m ↦ qlStageI2D ℓ lam mu F G U j m) (fun b ↦ hUI.2 j b),
        hL_per Ny G (fun m ↦ qlStageII2D ℓ lam mu F G U j m) (fun b ↦ hUII_Y j b),
        hω_per Ny mu (fun m ↦ U j m) (fun b ↦ hperY j b)])

/-- Exact seventh-order ($\ell = 4$, $B_* = 1/256$) 8-point 2-D numerical and viscosity fluxes. -/
theorem qlNumFluxX2D_four_eq (F : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlNumFluxX2D 4 F U j k = (1 / 840 : ℝ) •
      ((-3 : ℝ) • F (U (j + 4) k) + (29 : ℝ) • F (U (j + 3) k) - (139 : ℝ) • F (U (j + 2) k) +
        (533 : ℝ) • F (U (j + 1) k) + (533 : ℝ) • F (U j k) - (139 : ℝ) • F (U (j - 1) k) +
        (29 : ℝ) • F (U (j - 2) k) - (3 : ℝ) • F (U (j - 3) k)) :=
  qlNumFluxL1D_four_eq F (fun m ↦ U m k) j
theorem qlViscosityFluxX2D_four_eq (lam : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlViscosityFluxX2D 4 (1 / 256) lam U j k = (3 / (512 * lam)) •
      (-U (j + 4) k + (7 : ℝ) • U (j + 3) k - (21 : ℝ) • U (j + 2) k + (35 : ℝ) • U (j + 1) k -
        (35 : ℝ) • U j k + (21 : ℝ) • U (j - 1) k - (7 : ℝ) • U (j - 2) k + U (j - 3) k) :=
  qlViscosityFlux1D_four_eq lam (fun m ↦ U m k) j
theorem qlNumFluxY2D_four_eq (G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlNumFluxY2D 4 G U j k = (1 / 840 : ℝ) •
      ((-3 : ℝ) • G (U j (k + 4)) + (29 : ℝ) • G (U j (k + 3)) - (139 : ℝ) • G (U j (k + 2)) +
        (533 : ℝ) • G (U j (k + 1)) + (533 : ℝ) • G (U j k) - (139 : ℝ) • G (U j (k - 1)) +
        (29 : ℝ) • G (U j (k - 2)) - (3 : ℝ) • G (U j (k - 3))) :=
  qlNumFluxL1D_four_eq G (fun m ↦ U j m) k
theorem qlViscosityFluxY2D_four_eq (mu : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlViscosityFluxY2D 4 (1 / 256) mu U j k = (3 / (512 * mu)) •
      (-U j (k + 4) + (7 : ℝ) • U j (k + 3) - (21 : ℝ) • U j (k + 2) + (35 : ℝ) • U j (k + 1) -
        (35 : ℝ) • U j k + (21 : ℝ) • U j (k - 1) - (7 : ℝ) • U j (k - 2) + U j (k - 3)) :=
  qlViscosityFlux1D_four_eq mu (fun m ↦ U j m) k

/-- Exact ninth-order ($\ell = 5$, $B_* = 1/1024$) 10-point 2-D numerical and viscosity fluxes. -/
theorem qlNumFluxX2D_five_eq (F : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlNumFluxX2D 5 F U j k = (1 / 2520 : ℝ) •
      ((2 : ℝ) • F (U (j + 5) k) - (23 : ℝ) • F (U (j + 4) k) + (127 : ℝ) • F (U (j + 3) k) -
        (473 : ℝ) • F (U (j + 2) k) + (1627 : ℝ) • F (U (j + 1) k) + (1627 : ℝ) • F (U j k) -
        (473 : ℝ) • F (U (j - 1) k) + (127 : ℝ) • F (U (j - 2) k) - (23 : ℝ) • F (U (j - 3) k) +
        (2 : ℝ) • F (U (j - 4) k)) :=
  qlNumFluxL1D_five_eq F (fun m ↦ U m k) j
theorem qlViscosityFluxX2D_five_eq (lam : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlViscosityFluxX2D 5 (1 / 1024) lam U j k = (3 / (2048 * lam)) •
      (U (j + 5) k - (9 : ℝ) • U (j + 4) k + (36 : ℝ) • U (j + 3) k - (84 : ℝ) • U (j + 2) k +
        (126 : ℝ) • U (j + 1) k - (126 : ℝ) • U j k + (84 : ℝ) • U (j - 1) k -
        (36 : ℝ) • U (j - 2) k + (9 : ℝ) • U (j - 3) k - U (j - 4) k) :=
  qlViscosityFlux1D_five_eq lam (fun m ↦ U m k) j
theorem qlNumFluxY2D_five_eq (G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlNumFluxY2D 5 G U j k = (1 / 2520 : ℝ) •
      ((2 : ℝ) • G (U j (k + 5)) - (23 : ℝ) • G (U j (k + 4)) + (127 : ℝ) • G (U j (k + 3)) -
        (473 : ℝ) • G (U j (k + 2)) + (1627 : ℝ) • G (U j (k + 1)) + (1627 : ℝ) • G (U j k) -
        (473 : ℝ) • G (U j (k - 1)) + (127 : ℝ) • G (U j (k - 2)) - (23 : ℝ) • G (U j (k - 3)) +
        (2 : ℝ) • G (U j (k - 4))) :=
  qlNumFluxL1D_five_eq G (fun m ↦ U j m) k
theorem qlViscosityFluxY2D_five_eq (mu : ℝ) (U : ℤ → ℤ → V) (j k : ℤ) :
    qlViscosityFluxY2D 5 (1 / 1024) mu U j k = (3 / (2048 * mu)) •
      (U j (k + 5) - (9 : ℝ) • U j (k + 4) + (36 : ℝ) • U j (k + 3) - (84 : ℝ) • U j (k + 2) +
        (126 : ℝ) • U j (k + 1) - (126 : ℝ) • U j k + (84 : ℝ) • U j (k - 1) -
        (36 : ℝ) • U j (k - 2) + (9 : ℝ) • U j (k - 3) - U j (k - 4)) :=
  qlViscosityFlux1D_five_eq mu (fun m ↦ U j m) k

end Polymorphic2D

/-- Linear-map packaging of the 2-D Euler momentum-swap involution `euler2DSwapXY`. -/
def euler2DSwapXYLinear : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := euler2DSwapXY
  map_add' U W := by
    rw [euler2DSwapXY_def, euler2DSwapXY_def, euler2DSwapXY_def]; ext i; fin_cases i <;> rfl
  map_smul' c U := by rw [euler2DSwapXY_def, euler2DSwapXY_def]; ext i; fin_cases i <;> rfl
@[simp, grind =] theorem euler2DSwapXYLinear_apply (U : Fin 4 → ℝ) :
    euler2DSwapXYLinear U = euler2DSwapXY U := rfl

/-- Diagonal $y = x$ symmetry preservation of `qlStep2D` on 2-D Euler, `implosion2DInitial`, and
`riemann2DConfig3Initial` when $\lambda = \mu$. -/
theorem qlStep2D_euler2D_swap (ℓ : ℕ) (B lam γ : ℝ) {U : ℤ → ℤ → (Fin 4 → ℝ)}
    (hU : ∀ j k, U k j = euler2DSwapXY (U j k)) (j k : ℤ) :
    qlStep2D ℓ B lam lam (euler2DFluxX γ) (euler2DFluxY γ) U k j =
      euler2DSwapXY (qlStep2D ℓ B lam lam (euler2DFluxX γ) (euler2DFluxY γ) U j k) :=
  qlStep2D_swap ℓ B lam euler2DSwapXYLinear (euler2DFluxX_swapXY γ) (euler2DFluxY_swapXY γ) hU j k
theorem qlStep2D_euler2D_implosion_swap (ℓ : ℕ) (B lam x₀ dx : ℝ) (j k : ℤ) :
    let U₀ : ℤ → ℤ → (Fin 4 → ℝ) := fun m n ↦
      implosion2DInitial (cellCenter1D x₀ dx m) (cellCenter1D x₀ dx n)
    qlStep2D ℓ B lam lam (euler2DFluxX (7 / 5)) (euler2DFluxY (7 / 5)) U₀ k j =
      euler2DSwapXY (qlStep2D ℓ B lam lam (euler2DFluxX (7 / 5)) (euler2DFluxY (7 / 5)) U₀ j k) :=
  qlStep2D_euler2D_swap ℓ B lam (7 / 5) (fun _ _ ↦ implosion2DInitial_swap _ _) j k
theorem qlStep2D_euler2D_riemannConfig3_swap (ℓ : ℕ) (B lam x₀ dx : ℝ) (j k : ℤ) :
    let U₀ : ℤ → ℤ → (Fin 4 → ℝ) := fun m n ↦
      riemann2DConfig3Initial (cellCenter1D x₀ dx m) (cellCenter1D x₀ dx n)
    qlStep2D ℓ B lam lam (euler2DFluxX (7 / 5)) (euler2DFluxY (7 / 5)) U₀ k j =
      euler2DSwapXY (qlStep2D ℓ B lam lam (euler2DFluxX (7 / 5)) (euler2DFluxY (7 / 5)) U₀ j k) :=
  qlStep2D_euler2D_swap ℓ B lam (7 / 5) (fun _ _ ↦ riemann2DConfig3Initial_swap _ _) j k

end QuasiLinear2D

/-! ### 2. Euler Contact-Wave and 2-D Literal Viscosity-Flux Counterexamples -/

section ViscosityErrataEuler

private lemma qlViscosityFlux1DPaperLiteral_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlViscosityFlux1DPaperLiteral ℓ B lam F U j =
      ((3 * B) / (2 * lam)) • ∑ q ∈ Finset.range (2 * ℓ),
        ((-1 : ℝ) ^ (q + 1) * (Nat.choose (2 * ℓ - 1) q : ℝ)) •
          F (U (j + (q : ℤ) + 1 - (ℓ : ℤ))) := rfl

private lemma qlFluxStep1DPaperLiteral_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlFluxStep1DPaperLiteral ℓ B lam F U j = (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) •
      (qlFluxStageII1D ℓ lam F U j - lam •
        ((qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) j -
            qlViscosityFlux1DPaperLiteral ℓ B lam F U j) -
          (qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) (j - 1) -
            qlViscosityFlux1DPaperLiteral ℓ B lam F U (j - 1)))) := rfl

/-- Oscillatory stationary 1-D Euler contact-wave grid state ($\rho_j = 2 + \tfrac{1}{2}(-1)^j$). -/
noncomputable def eulerContactGrid (j : ℤ) : Fin 3 → ℝ :=
  euler1DOfPrim (7 / 5) (2 + (1 / 2 : ℝ) * (-1 : ℝ) ^ j) 0 1
lemma eulerContactGrid_def (j : ℤ) :
    eulerContactGrid j = euler1DOfPrim (7 / 5) (2 + (1 / 2 : ℝ) * (-1 : ℝ) ^ j) 0 1 := rfl

private lemma neg_one_zpow_ge_neg_one (j : ℤ) : -1 ≤ (-1 : ℝ) ^ j := by
  have habs : |(-1 : ℝ) ^ j| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  linarith [neg_abs_le ((-1 : ℝ) ^ j)]

theorem isAdmissibleEuler1D_eulerContactGrid (j : ℤ) :
    IsAdmissibleEuler1D (7 / 5) (eulerContactGrid j) := by
  rw [eulerContactGrid_def, isAdmissibleEuler1D_ofPrim_iff]
  exact ⟨by norm_num, by linarith [neg_one_zpow_ge_neg_one j], by norm_num⟩

theorem euler1DFlux_eulerContactGrid (j : ℤ) :
    euler1DFlux (7 / 5) (eulerContactGrid j) = ![0, 1, 0] := by
  rw [eulerContactGrid_def]
  exact euler1DFlux_stationary_contact (by norm_num) (by linarith [neg_one_zpow_ge_neg_one j]) 1

@[simp] theorem euler1DDensity_eulerContactGrid_zero :
    euler1DDensity (eulerContactGrid 0) = 5 / 2 := by
  rw [eulerContactGrid_def, euler1DDensity_ofPrim]; norm_num

private lemma qlNumFluxL1D_eulerContactGrid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℤ) :
    qlNumFluxL1D ℓ (euler1DFlux (7 / 5)) eulerContactGrid m = ![0, 1, 0] := by
  rw [qlNumFluxL1D_def]; simp_rw [euler1DFlux_eulerContactGrid]
  rw [← Finset.sum_smul, sum_qlFluxWeight_eq_one hℓ, one_smul]

private lemma qlFluxStageII1D_eulerContactGrid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (lam : ℝ) :
    qlFluxStageII1D ℓ lam (euler1DFlux (7 / 5)) eulerContactGrid = eulerContactGrid := by
  have hI : qlFluxStageI1D ℓ lam (euler1DFlux (7 / 5)) eulerContactGrid = eulerContactGrid := by
    ext m i; rw [qlFluxStageI1D_def, qlNumFluxL1D_eulerContactGrid hℓ m,
      qlNumFluxL1D_eulerContactGrid hℓ (m - 1), sub_self, smul_zero, sub_zero]
  ext m i; rw [qlFluxStageII1D_def, hI, qlNumFluxL1D_eulerContactGrid hℓ m,
    qlNumFluxL1D_eulerContactGrid hℓ (m - 1), sub_self, smul_zero, sub_zero]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- At $\ell = 5$ ($r = 9$, where $(-1)^{i + \ell} = (-1)^{i + 1}$ has no sign discrepancy), the
unamended literal flux scheme `qlFluxStep1DPaperLiteral` leaves `eulerContactGrid` undamped. -/
theorem qlFluxStep1DPaperLiteral_eulerContactGrid_zero :
    qlFluxStep1DPaperLiteral 5 (1 / 1024) (2 / 5) (euler1DFlux (7 / 5)) eulerContactGrid 0 =
      eulerContactGrid 0 := by
  have hω : ∀ m : ℤ,
      qlViscosityFlux1DPaperLiteral 5 (1 / 1024) (2 / 5) (euler1DFlux (7 / 5)) eulerContactGrid m =
        ((3 * (1 / 1024 : ℝ)) / (2 * (2 / 5 : ℝ))) • ∑ q ∈ Finset.range (2 * 5),
          ((-1 : ℝ) ^ (q + 1) * (Nat.choose (2 * 5 - 1) q : ℝ)) • (![0, 1, 0] : Fin 3 → ℝ) :=
    fun m ↦ by rw [qlViscosityFlux1DPaperLiteral_apply]; simp_rw [euler1DFlux_eulerContactGrid]
  rw [qlFluxStep1DPaperLiteral_apply, qlFluxStageII1D_eulerContactGrid (by omega),
    qlNumFluxL1D_eulerContactGrid (by omega) 0, qlNumFluxL1D_eulerContactGrid (by omega) (0 - 1),
    hω 0, hω (0 - 1), sub_self, smul_zero, sub_zero]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- On `eulerContactGrid` at $\ell = 5$, $B_* = 1/1024$, $\lambda = 2/5$, `qlFluxStep1D` and
`qlStep1D` damp $\rho_0$ from $5/2$ to $2$, disagreeing with `qlFluxStep1DPaperLiteral`. -/
theorem euler1DDensity_qlFluxStep1D_eulerContactGrid_zero :
    euler1DDensity (qlFluxStep1D 5 (1 / 1024) (2 / 5) (euler1DFlux (7 / 5)) eulerContactGrid 0) =
      2 ∧
    euler1DDensity (qlFluxStep1D 5 (1 / 1024) (2 / 5) (euler1DFlux (7 / 5)) eulerContactGrid 0) ≠
      euler1DDensity (eulerContactGrid 0) := by
  have hval : euler1DDensity
      (qlFluxStep1D 5 (1 / 1024) (2 / 5) (euler1DFlux (7 / 5)) eulerContactGrid 0) = 2 := by
    rw [qlFluxStep1D_def, qlFluxStageII1D_eulerContactGrid (by omega),
      qlNumFluxL1D_eulerContactGrid (by omega) 0, qlNumFluxL1D_eulerContactGrid (by omega) (0 - 1),
      sub_sub_sub_cancel_left,
      ← neg_sub (qlViscosityFlux1D 5 (1 / 1024) (2 / 5) eulerContactGrid 0),
      qlViscosityFlux1D_sub_prev (by omega : 1 ≤ 5)]
    simp only [euler1DDensity_def, eulerContactGrid_def, euler1DOfPrim_def,
      show 2 * 5 + 1 = 11 by norm_num, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul]; norm_num [Nat.choose]
  exact ⟨hval, by rw [hval, euler1DDensity_eulerContactGrid_zero]; norm_num⟩
theorem euler1DDensity_qlStep1D_eulerContactGrid_zero :
    euler1DDensity (qlStep1D 5 (2 / 5) 1 (1 / 1024) (euler1DFlux (7 / 5)) eulerContactGrid 0) = 2 ∧
    qlStep1D 5 (2 / 5) 1 (1 / 1024) (euler1DFlux (7 / 5)) eulerContactGrid 0 ≠
      qlFluxStep1DPaperLiteral 5 (1 / 1024) (2 / 5) (euler1DFlux (7 / 5)) eulerContactGrid 0 := by
  have heq := congrFun (qlFluxStep1D_eq_qlStep1D (ℓ := 5) (dt := 2 / 5) (dx := 1) (by omega)
    (by norm_num) one_ne_zero (1 / 1024) (euler1DFlux (7 / 5)) eulerContactGrid) 0
  rw [div_one] at heq
  refine ⟨by rw [← heq]; exact euler1DDensity_qlFluxStep1D_eulerContactGrid_zero.1,
    fun hcontr ↦ euler1DDensity_qlFluxStep1D_eulerContactGrid_zero.2 ?_⟩
  rw [heq, hcontr, qlFluxStep1DPaperLiteral_eulerContactGrid_zero]

/-- Unamended literal $x$-directional 2-D viscosity flux printed in the general formula. -/
noncomputable def qlViscosityFluxX2DPaperLiteral {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  qlViscosityFlux1DPaperLiteral ℓ B lam F (fun m ↦ U m k) j
/-- Unamended literal $y$-directional 2-D viscosity flux printed in the general formula. -/
noncomputable def qlViscosityFluxY2DPaperLiteral {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ : ℕ) (B mu : ℝ) (G : V → V) (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  qlViscosityFlux1DPaperLiteral ℓ B mu G (fun m ↦ U j m) k

/-- Planar 2-D oscillatory contact-wave grid state lifted from `eulerContactGrid`. -/
noncomputable def euler2DContactGrid (j _k : ℤ) : Fin 4 → ℝ := euler2DOf1D (eulerContactGrid j)
theorem isAdmissibleEuler2D_euler2DContactGrid (j k : ℤ) :
    IsAdmissibleEuler2D (7 / 5) (euler2DContactGrid j k) :=
  (isAdmissibleEuler2D_of1D_iff (7 / 5) (eulerContactGrid j)).mpr
    (isAdmissibleEuler1D_eulerContactGrid j)

/-- Disproof of the unamended 2-D general viscosity-flux formula at $\ell = 4$, $B_* = 1/256$,
$\lambda = 2/5$: on `euler2DContactGrid`, `qlViscosityFluxX2DPaperLiteral` vanishes whereas
`qlViscosityFluxX2D` has density component $-15/16 \neq 0$. -/
theorem qlViscosityFluxX2DPaperLiteral_four_euler2D_ne :
    (∀ j k : ℤ, IsAdmissibleEuler2D (7 / 5) (euler2DContactGrid j k)) ∧
    qlViscosityFluxX2DPaperLiteral 4 (1 / 256) (2 / 5) (euler2DFluxX (7 / 5))
      euler2DContactGrid 0 0 = 0 ∧
    euler2DDensity (qlViscosityFluxX2D 4 (1 / 256) (2 / 5) euler2DContactGrid 0 0) = -15 / 16 ∧
    qlViscosityFluxX2DPaperLiteral 4 (1 / 256) (2 / 5) (euler2DFluxX (7 / 5))
      euler2DContactGrid 0 0 ≠
      qlViscosityFluxX2D 4 (1 / 256) (2 / 5) euler2DContactGrid 0 0 := by
  have hflux : ∀ m : ℤ, euler2DFluxX (7 / 5) (euler2DContactGrid m 0) = ![0, 1, 0, 0] := fun m ↦ by
    dsimp [euler2DContactGrid]; rw [euler2DFluxX_of1D, euler1DFlux_eulerContactGrid]
    ext i; fin_cases i <;> rfl
  have hlit : qlViscosityFluxX2DPaperLiteral 4 (1 / 256) (2 / 5) (euler2DFluxX (7 / 5))
      euler2DContactGrid 0 0 = 0 := by
    change qlViscosityFlux1DPaperLiteral 4 (1 / 256) (2 / 5) (euler2DFluxX (7 / 5))
      (fun m ↦ euler2DContactGrid m 0) 0 = 0
    rw [qlViscosityFlux1DPaperLiteral_apply]; simp_rw [hflux]; rw [← Finset.sum_smul]
    have hsum0 : ∑ q ∈ Finset.range (2 * 4),
        (-1 : ℝ) ^ (q + 1) * (Nat.choose (2 * 4 - 1) q : ℝ) = 0 := by
      simp only [show 2 * 4 = 8 by norm_num, show 8 - 1 = 7 by norm_num, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [Nat.choose]
    rw [hsum0, zero_smul, smul_zero]
  have hrep : euler2DDensity (qlViscosityFluxX2D 4 (1 / 256) (2 / 5) euler2DContactGrid 0 0) =
      -15 / 16 := by
    rw [qlViscosityFluxX2D_four_eq]
    simp only [euler2DDensity_def, euler2DContactGrid, euler2DOf1D_def, eulerContactGrid_def,
      euler1DOfPrim_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul]; norm_num
  refine ⟨isAdmissibleEuler2D_euler2DContactGrid, hlit, hrep, fun hcontr ↦ ?_⟩
  have h0 : euler2DDensity (0 : Fin 4 → ℝ) = 0 := rfl
  rw [← hlit, hcontr, hrep] at h0; norm_num at h0

end ViscosityErrataEuler

/-! ### 3. Löhner Smoothness Indicator and Three-Region Euler Domain Classification -/

section SmoothnessIndicatorAndClassification

/-- Löhner second-difference smoothness indicator with regularization parameter $\varepsilon \ge 0$.
-/
noncomputable def loehnerIndicator1D (ε : ℝ) (q : ℤ → ℝ) (j : ℤ) : ℝ :=
  |q (j + 1) - 2 * q j + q (j - 1)| /
    (|q (j + 1) - q j| + |q j - q (j - 1)| + ε * (|q (j + 1)| + 2 * |q j| + |q (j - 1)|))
lemma loehnerIndicator1D_def (ε : ℝ) (q : ℤ → ℝ) (j : ℤ) :
    loehnerIndicator1D ε q j = |q (j + 1) - 2 * q j + q (j - 1)| /
      (|q (j + 1) - q j| + |q j - q (j - 1)| + ε * (|q (j + 1)| + 2 * |q j| + |q (j - 1)|)) := rfl

theorem loehnerIndicator1D_nonneg {ε : ℝ} (hε : 0 ≤ ε) (q : ℤ → ℝ) (j : ℤ) :
    0 ≤ loehnerIndicator1D ε q j := by
  rw [loehnerIndicator1D_def]; exact div_nonneg (abs_nonneg _) (by positivity)

theorem loehnerIndicator1D_le_one {ε : ℝ} (hε : 0 ≤ ε) (q : ℤ → ℝ) (j : ℤ) :
    loehnerIndicator1D ε q j ≤ 1 := by
  rw [loehnerIndicator1D_def]
  set D := |q (j + 1) - q j| + |q j - q (j - 1)| + ε * (|q (j + 1)| + 2 * |q j| + |q (j - 1)|)
  rcases (by positivity : 0 ≤ D).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    have htri := abs_sub (q (j + 1) - q j) (q j - q (j - 1))
    rw [show (q (j + 1) - q j) - (q j - q (j - 1)) = q (j + 1) - 2 * q j + q (j - 1) by
      ring] at htri
    have hreg : 0 ≤ ε * (|q (j + 1)| + 2 * |q j| + |q (j - 1)|) := by positivity
    linarith

/-- Normalized range $[0, 1]$, affine vanishing, and scale invariance of `loehnerIndicator1D`. -/
theorem loehnerIndicator1D_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (q : ℤ → ℝ) (j : ℤ) :
    loehnerIndicator1D ε q j ∈ Set.Icc 0 1 :=
  ⟨loehnerIndicator1D_nonneg hε q j, loehnerIndicator1D_le_one hε q j⟩
@[simp] theorem loehnerIndicator1D_const (ε c : ℝ) (j : ℤ) :
    loehnerIndicator1D ε (fun _ ↦ c) j = 0 := by
  rw [loehnerIndicator1D_def, show c - 2 * c + c = 0 by ring, abs_zero, zero_div]
theorem loehnerIndicator1D_affine (ε a s : ℝ) (j : ℤ) :
    loehnerIndicator1D ε (fun m ↦ a + s * (m : ℝ)) j = 0 := by
  rw [loehnerIndicator1D_def, show (a + s * ((j + 1 : ℤ) : ℝ)) - 2 * (a + s * (j : ℝ)) +
    (a + s * ((j - 1 : ℤ) : ℝ)) = 0 by push_cast; ring, abs_zero, zero_div]
theorem loehnerIndicator1D_scale (ε : ℝ) {c : ℝ} (hc : c ≠ 0) (q : ℤ → ℝ) (j : ℤ) :
    loehnerIndicator1D ε (fun m ↦ c * q m) j = loehnerIndicator1D ε q j := by
  rw [loehnerIndicator1D_def, loehnerIndicator1D_def,
    show c * q (j + 1) - 2 * (c * q j) + c * q (j - 1) =
      c * (q (j + 1) - 2 * q j + q (j - 1)) by ring,
    show c * q (j + 1) - c * q j = c * (q (j + 1) - q j) by ring,
    show c * q j - c * q (j - 1) = c * (q j - q (j - 1)) by ring,
    abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    show |c| * |q (j + 1) - q j| + |c| * |q j - q (j - 1)| +
        ε * (|c| * |q (j + 1)| + 2 * (|c| * |q j|) + |c| * |q (j - 1)|) =
      |c| * (|q (j + 1) - q j| + |q j - q (j - 1)| +
        ε * (|q (j + 1)| + 2 * |q j| + |q (j - 1)|)) by ring,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Three-region adaptive domain partition for compressible Euler equations. -/
inductive AdaptiveCellKind : Type | smooth | contact | roughShock deriving DecidableEq, Repr

/-- Worst-case roughness lattice join on `AdaptiveCellKind` for classifying cell interfaces. -/
def mergeAdaptiveKind : AdaptiveCellKind → AdaptiveCellKind → AdaptiveCellKind
  | .roughShock, _ | _, .roughShock => .roughShock
  | .contact, _ | _, .contact => .contact
  | .smooth, .smooth => .smooth
@[simp, grind =] theorem mergeAdaptiveKind_smooth_smooth :
    mergeAdaptiveKind .smooth .smooth = .smooth := rfl
theorem mergeAdaptiveKind_eq_smooth_iff (a b : AdaptiveCellKind) :
    mergeAdaptiveKind a b = .smooth ↔ a = .smooth ∧ b = .smooth := by cases a <;> cases b <;> decide

/-- Density-and-pressure Löhner domain classifier for 1-D compressible Euler cells. -/
noncomputable def classifyEulerCell1D (ε C₁ C₂ γ : ℝ) (U : ℤ → (Fin 3 → ℝ))
    (j : ℤ) : AdaptiveCellKind :=
  if loehnerIndicator1D ε (fun m ↦ euler1DDensity (U m)) j < C₁ then .smooth
  else if loehnerIndicator1D ε (fun m ↦ euler1DPressure γ (U m)) j < C₂ then .contact
  else .roughShock
lemma classifyEulerCell1D_def (ε C₁ C₂ γ : ℝ) (U : ℤ → (Fin 3 → ℝ)) (j : ℤ) :
    classifyEulerCell1D ε C₁ C₂ γ U j =
      if loehnerIndicator1D ε (fun m ↦ euler1DDensity (U m)) j < C₁ then .smooth
      else if loehnerIndicator1D ε (fun m ↦ euler1DPressure γ (U m)) j < C₂ then .contact
      else .roughShock := rfl
@[simp] theorem classifyEulerCell1D_const (ε : ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ γ : ℝ)
    (u₀ : Fin 3 → ℝ) (j : ℤ) :
    classifyEulerCell1D ε C₁ C₂ γ (fun _ ↦ u₀) j = .smooth := by
  rw [classifyEulerCell1D_def, loehnerIndicator1D_const, ite_eq_left hC₁]

/-- Globally admissible non-constant clamped-affine 1-D Euler grid ($\gamma = 7/5$). -/
noncomputable def eulerClampedAffineGrid (m : ℤ) : Fin 3 → ℝ :=
  let s := max (-10 : ℝ) (min 10 (m : ℝ))
  euler1DOfPrim (7 / 5) (3 + (1 / 10 : ℝ) * s) (1 / 2) (3 + (1 / 5 : ℝ) * s)

/-- On every interior cell $j \in [-9, 9]$ where the 3-point stencil of `eulerClampedAffineGrid` is
affine, `classifyEulerCell1D` returns `.smooth`. -/
theorem classifyEulerCell1D_affine_smooth (ε : ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) :
    (∀ m : ℤ, IsAdmissibleEuler1D (7 / 5) (eulerClampedAffineGrid m)) ∧
    eulerClampedAffineGrid 0 ≠ eulerClampedAffineGrid 1 ∧
    ∀ j : ℤ, -9 ≤ j → j ≤ 9 →
      classifyEulerCell1D ε C₁ C₂ (7 / 5) eulerClampedAffineGrid j = .smooth := by
  refine ⟨fun m ↦ ?_, fun hcontr ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
  · dsimp only [eulerClampedAffineGrid]; rw [isAdmissibleEuler1D_ofPrim_iff]
    have hlo : (-10 : ℝ) ≤ max (-10 : ℝ) (min 10 (m : ℝ)) := le_max_left _ _
    exact ⟨by norm_num, by linarith, by linarith⟩
  · have h0 := congrFun hcontr 0
    simp only [eulerClampedAffineGrid, euler1DOfPrim_def, Matrix.cons_val_zero] at h0
    norm_num at h0
  · have hclamp : ∀ k : ℤ, -10 ≤ k → k ≤ 10 →
        euler1DDensity (eulerClampedAffineGrid k) = 3 + (1 / 10 : ℝ) * (k : ℝ) := fun k hk1 hk2 ↦ by
      dsimp only [eulerClampedAffineGrid]
      rw [euler1DDensity_ofPrim, min_eq_right (by exact_mod_cast hk2),
        max_eq_right (by exact_mod_cast hk1)]
    rw [classifyEulerCell1D_def, loehnerIndicator1D_def, hclamp (j + 1) (by omega) (by omega),
      hclamp j (by omega) (by omega), hclamp (j - 1) (by omega) (by omega),
      show (3 + (1 / 10 : ℝ) * ((j + 1 : ℤ) : ℝ)) - 2 * (3 + (1 / 10 : ℝ) * (j : ℝ)) +
        (3 + (1 / 10 : ℝ) * ((j - 1 : ℤ) : ℝ)) = 0 by push_cast; ring, abs_zero, zero_div,
      ite_eq_left hC₁]

/-- Isolated 1-D Euler contact discontinuity with density jump $(\rho_L, \rho_R)$, uniform velocity
$u_0$, and uniform pressure $p_0$. -/
noncomputable def eulerIsolatedContactGrid (γ ρL ρR u₀ p₀ : ℝ) (m : ℤ) : Fin 3 → ℝ :=
  if m ≤ 0 then euler1DOfPrim γ ρL u₀ p₀ else euler1DOfPrim γ ρR u₀ p₀

/-- Intended-domain contact classification theorem: on an isolated admissible Euler contact jump,
the pressure indicator vanishes while a strong density jump triggers `.contact` at $j = 0$. -/
theorem classifyEulerCell1D_isolatedContact {γ ρL ρR u₀ p₀ ε C₁ C₂ : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hρR : 0 < ρR) (hp₀ : 0 < p₀) (hC₂ : 0 < C₂)
    (hjump : C₁ * (|ρR - ρL| + ε * (ρR + 3 * ρL)) ≤ |ρR - ρL|) (hne : ρL ≠ ρR) (hε : 0 ≤ ε) :
    (∀ m : ℤ, IsAdmissibleEuler1D γ (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ m)) ∧
    loehnerIndicator1D ε
      (fun m ↦ euler1DPressure γ (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ m)) 0 = 0 ∧
    classifyEulerCell1D ε C₁ C₂ γ (eulerIsolatedContactGrid γ ρL ρR u₀ p₀) 0 = .contact := by
  have hadm : ∀ m : ℤ, IsAdmissibleEuler1D γ (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ m) :=
    fun m ↦ by dsimp only [eulerIsolatedContactGrid]; split_ifs <;>
      exact (isAdmissibleEuler1D_ofPrim_iff _ _ _ _).mpr ⟨hγ, by assumption, hp₀⟩
  have hp_const : (fun m : ℤ ↦ euler1DPressure γ (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ m)) =
      fun _ ↦ p₀ := by
    ext m; dsimp only [eulerIsolatedContactGrid]
    split_ifs <;> exact euler1DPressure_ofPrim hγ.ne' _ _ _
  have hσp : loehnerIndicator1D ε
      (fun m ↦ euler1DPressure γ (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ m)) 0 = 0 := by
    rw [hp_const, loehnerIndicator1D_const]
  have hσρ : C₁ ≤ loehnerIndicator1D ε
      (fun m ↦ euler1DDensity (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ m)) 0 := by
    rw [loehnerIndicator1D_def]
    have hd : euler1DDensity (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ (0 + 1)) = ρR ∧
        euler1DDensity (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ 0) = ρL ∧
        euler1DDensity (eulerIsolatedContactGrid γ ρL ρR u₀ p₀ (0 - 1)) = ρL := by
      simp [eulerIsolatedContactGrid]
    rw [hd.1, hd.2.1, hd.2.2, show ρR - 2 * ρL + ρL = ρR - ρL by ring, sub_self, abs_zero,
      add_zero, abs_of_pos hρR, abs_of_pos hρL, show ρR + 2 * ρL + ρL = ρR + 3 * ρL by ring]
    exact (le_div_iff₀ (add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
      (by positivity))).mpr hjump
  exact ⟨hadm, hσp, by rw [classifyEulerCell1D_def, ite_eq_right (not_lt_of_ge hσρ), hσp,
    ite_eq_left hC₂]⟩

theorem classifyEulerCell1D_isolatedContact_example :
    classifyEulerCell1D (1 / 100) (2 / 100) (3 / 10) (7 / 5)
      (eulerIsolatedContactGrid (7 / 5) 1 2 0 1) 0 = .contact :=
  (classifyEulerCell1D_isolatedContact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

/-- Isolated 1-D Euler shock profile with simultaneous jumps in density and pressure. -/
noncomputable def eulerIsolatedShockGrid (γ ρL uL pL ρR uR pR : ℝ) (m : ℤ) : Fin 3 → ℝ :=
  if m ≤ 0 then euler1DOfPrim γ ρL uL pL else euler1DOfPrim γ ρR uR pR

/-- Intended-domain shock classification theorem: on an admissible isolated Euler shock profile,
both smoothness indicators exceed their thresholds, classifying $j = 0$ as `.roughShock`. -/
theorem classifyEulerCell1D_isolatedShock :
    let U := eulerIsolatedShockGrid (7 / 5) 2 1 3 1 0 1
    (∀ m : ℤ, IsAdmissibleEuler1D (7 / 5) (U m)) ∧
    (2 / 100 : ℝ) ≤ loehnerIndicator1D (1 / 100) (fun m ↦ euler1DDensity (U m)) 0 ∧
    (3 / 10 : ℝ) ≤ loehnerIndicator1D (1 / 100) (fun m ↦ euler1DPressure (7 / 5) (U m)) 0 ∧
    classifyEulerCell1D (1 / 100) (2 / 100) (3 / 10) (7 / 5) U 0 = .roughShock := by
  intro U
  have hadm : ∀ m : ℤ, IsAdmissibleEuler1D (7 / 5) (U m) := fun m ↦ by
    dsimp only [U, eulerIsolatedShockGrid]
    split_ifs <;> rw [isAdmissibleEuler1D_ofPrim_iff] <;> norm_num
  have hσρ : (2 / 100 : ℝ) ≤ loehnerIndicator1D (1 / 100) (fun m ↦ euler1DDensity (U m)) 0 := by
    rw [loehnerIndicator1D_def]; simp only [U, eulerIsolatedShockGrid]; norm_num
  have hp : ∀ k : ℤ, euler1DPressure (7 / 5) (U k) = if k ≤ 0 then 3 else 1 := fun k ↦ by
    dsimp only [U, eulerIsolatedShockGrid]
    split_ifs <;> exact euler1DPressure_ofPrim (by norm_num) _ _ _
  have hσp : (3 / 10 : ℝ) ≤
      loehnerIndicator1D (1 / 100) (fun m ↦ euler1DPressure (7 / 5) (U m)) 0 := by
    rw [loehnerIndicator1D_def, hp, hp, hp]; norm_num
  exact ⟨hadm, hσρ, hσp, by rw [classifyEulerCell1D_def, ite_eq_right (not_lt_of_ge hσρ),
    ite_eq_right (not_lt_of_ge hσp)]⟩

end SmoothnessIndicatorAndClassification

/-! ### 4. Adaptive Hybrid 1-D / 2-D Schemes and Intended-Domain Non-Vacuity -/

section AdaptiveHybridSchemes

open NumericalAnalysis.FiniteVolume

/-- Contrast between the dissipative `Minmod2` limiter ($\theta = 2$, used in `.roughShock` areas)
and overcompressive limiters ($\theta > 2$, used near `.contact` discontinuities): `Minmod2`
confines reconstructed cell-edge values to the adjacent cell-average intervals, whereas every
$\theta > 2$ admits steeper-than-TVD interface compression exceeding $\max(u_L, u_C, u_R)$. -/
theorem minmod2_tvd_and_overcompressive_witness {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ)
    {θ : ℝ} (hθ : 2 < θ) :
    dx * genMinmodSlope 2 dx uL uC uR = minmod3 (2 * (uC - uL)) ((uR - uL) / 2) (2 * (uR - uC)) ∧
    genMusclLeftPlus 2 uL uC uR ∈ Set.Icc (min uL uC) (max uL uC) ∧
    genMusclRightMinus 2 uL uC uR ∈ Set.Icc (min uC uR) (max uC uR) ∧
    ∃ vL vC vR : ℝ, max vL (max vC vR) < genMusclRightMinus θ vL vC vR :=
  ⟨dx_mul_genMinmodSlope hdx 2 uL uC uR,
    genMusclLeftPlus_mem_Icc (by norm_num) le_rfl uL uC uR,
    genMusclRightMinus_mem_Icc (by norm_num) le_rfl uL uC uR,
    exists_genMusclRightMinus_gt_max_of_two_lt hθ⟩

/-- Characteristic-wise MUSCL central-upwind numerical flux at cell interface $j + 1/2$. -/
noncomputable def charCuInterfaceFlux1D {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (R Rinv : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (aMinus aPlus : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (θ : ℝ) (U : ℤ → (Fin m → ℝ)) (j : ℤ) :
    Fin m → ℝ :=
  let Rm := R (U j) (U (j + 1)); let Rminv := Rinv (U j) (U (j + 1))
  let uM := charMusclRightMinus Rm Rminv θ (U (j - 1)) (U j) (U (j + 1))
  let uP := charMusclLeftPlus Rm Rminv θ (U j) (U (j + 1)) (U (j + 2))
  cuFlux (aMinus uM uP) (aPlus uM uP) uM uP (F uM) (F uP)
lemma charCuInterfaceFlux1D_def {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (R Rinv : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (aMinus aPlus : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (θ : ℝ) (U : ℤ → (Fin m → ℝ)) (j : ℤ) :
    charCuInterfaceFlux1D F R Rinv aMinus aPlus θ U j =
      let Rm := R (U j) (U (j + 1)); let Rminv := Rinv (U j) (U (j + 1))
      let uM := charMusclRightMinus Rm Rminv θ (U (j - 1)) (U j) (U (j + 1))
      let uP := charMusclLeftPlus Rm Rminv θ (U j) (U (j + 1)) (U (j + 2))
      cuFlux (aMinus uM uP) (aPlus uM uP) uM uP (F uM) (F uP) := rfl

/-- Constant-state consistency of `charCuInterfaceFlux1D`. -/
theorem charCuInterfaceFlux1D_const {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    {R Rinv : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {aMinus aPlus : (Fin m → ℝ) → (Fin m → ℝ) → ℝ} (θ : ℝ) {c : Fin m → ℝ}
    (hR : R c c * Rinv c c = 1) (ha : aMinus c c ≠ aPlus c c) (j : ℤ) :
    charCuInterfaceFlux1D F R Rinv aMinus aPlus θ (fun _ ↦ c) j = F c := by
  rw [charCuInterfaceFlux1D_def]; dsimp only
  rw [(charMuscl_const hR θ c).2, (charMuscl_const hR θ c).1, cuFlux_self ha c (F c)]

private lemma charCuInterfaceFlux1D_periodic {m N : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (R Rinv : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (aMinus aPlus : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (θ : ℝ)
    {U : ℤ → (Fin m → ℝ)} (hper : ∀ j : ℤ, U (j + (N : ℤ)) = U j) (j : ℤ) :
    charCuInterfaceFlux1D F R Rinv aMinus aPlus θ U (j + (N : ℤ)) =
      charCuInterfaceFlux1D F R Rinv aMinus aPlus θ U j := by
  simp only [charCuInterfaceFlux1D_def, hper, show j + (N : ℤ) + 1 = (j + 1) + (N : ℤ) by ring,
    show j + (N : ℤ) - 1 = (j - 1) + (N : ℤ) by ring,
    show j + (N : ℤ) + 2 = (j + 2) + (N : ℤ) by ring]

private lemma acoustic_lt {u a : ℝ} (ha : 0 < a) :
    min (min (u - a) (u - a)) 0 < max (max (u + a) (u + a)) 0 :=
  lt_of_le_of_lt (min_le_left _ _)
    (lt_of_lt_of_le (by simp only [min_self, max_self]; linarith) (le_max_left _ _))

/-- Left-going acoustic wave-speed bound $a^-$ for 1-D compressible Euler interfaces. -/
noncomputable def euler1DWaveSpeedMinus (γ : ℝ) (uM uP : Fin 3 → ℝ) : ℝ :=
  min (min (euler1DVelocity uM - euler1DSoundSpeed γ uM)
    (euler1DVelocity uP - euler1DSoundSpeed γ uP)) 0
/-- Right-going acoustic wave-speed bound $a^+$ for 1-D compressible Euler interfaces. -/
noncomputable def euler1DWaveSpeedPlus (γ : ℝ) (uM uP : Fin 3 → ℝ) : ℝ :=
  max (max (euler1DVelocity uM + euler1DSoundSpeed γ uM)
    (euler1DVelocity uP + euler1DSoundSpeed γ uP)) 0
/-- Left-going $x$-directional acoustic wave-speed bound $a^-$ for 2-D Euler interfaces. -/
noncomputable def euler2DWaveSpeedXMinus (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  min (min (euler2DVelX uM - euler2DSoundSpeed γ uM) (euler2DVelX uP - euler2DSoundSpeed γ uP)) 0
/-- Right-going $x$-directional acoustic wave-speed bound $a^+$ for 2-D Euler interfaces. -/
noncomputable def euler2DWaveSpeedXPlus (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  max (max (euler2DVelX uM + euler2DSoundSpeed γ uM) (euler2DVelX uP + euler2DSoundSpeed γ uP)) 0
/-- Downward-going $y$-directional acoustic wave-speed bound $b^-$ for 2-D Euler interfaces. -/
noncomputable def euler2DWaveSpeedYMinus (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  min (min (euler2DVelY uM - euler2DSoundSpeed γ uM) (euler2DVelY uP - euler2DSoundSpeed γ uP)) 0
/-- Upward-going $y$-directional acoustic wave-speed bound $b^+$ for 2-D Euler interfaces. -/
noncomputable def euler2DWaveSpeedYPlus (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  max (max (euler2DVelY uM + euler2DSoundSpeed γ uM) (euler2DVelY uP + euler2DSoundSpeed γ uP)) 0
theorem euler1DWaveSpeed_lt_self {γ : ℝ} {c : Fin 3 → ℝ} (hc : IsAdmissibleEuler1D γ c) :
    euler1DWaveSpeedMinus γ c c < euler1DWaveSpeedPlus γ c c :=
  acoustic_lt (euler1DSoundSpeed_pos hc)
theorem euler2DWaveSpeedX_lt_self {γ : ℝ} {c : Fin 4 → ℝ} (hc : IsAdmissibleEuler2D γ c) :
    euler2DWaveSpeedXMinus γ c c < euler2DWaveSpeedXPlus γ c c :=
  acoustic_lt (euler2DSoundSpeed_pos hc)
theorem euler2DWaveSpeedY_lt_self {γ : ℝ} {c : Fin 4 → ℝ} (hc : IsAdmissibleEuler2D γ c) :
    euler2DWaveSpeedYMinus γ c c < euler2DWaveSpeedYPlus γ c c :=
  acoustic_lt (euler2DSoundSpeed_pos hc)

section PolymorphicAdaptive

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Adaptive hybrid numerical flux at interface $j + 1/2$ for Stages I and II. -/
noncomputable def adaptiveInterfaceFlux1D (ℓ : ℕ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (kind : AdaptiveCellKind) (U : ℤ → V) (j : ℤ) : V :=
  match kind with
  | .smooth => qlNumFluxL1D ℓ F U j | .contact => F_contact U j | .roughShock => F_shock U j

/-- Adaptive hybrid numerical flux at interface $j + 1/2$ for the final RK3 stage, subtracting the
optimal artificial-viscosity flux `qlViscosityFlux1D ℓ (1 / 2 ^ (2 * ℓ)) lam U₀` in `.smooth`. -/
noncomputable def adaptiveStageIIFlux1D (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (kind : AdaptiveCellKind) (U₀ UII : ℤ → V) (j : ℤ) : V :=
  adaptiveInterfaceFlux1D ℓ F F_contact F_shock kind UII j -
    if kind = .smooth then qlViscosityFlux1D ℓ (1 / (2 : ℝ) ^ (2 * ℓ)) lam U₀ j else 0

/-- Stage I of the 1-D adaptive hybrid scheme. -/
noncomputable def adaptiveStageI1D (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (reg : ℤ → AdaptiveCellKind) (U : ℤ → V) (j : ℤ) : V :=
  U j - lam • (adaptiveInterfaceFlux1D ℓ F F_contact F_shock (reg j) U j -
    adaptiveInterfaceFlux1D ℓ F F_contact F_shock (reg (j - 1)) U (j - 1))
/-- Stage II of the 1-D adaptive hybrid scheme. -/
noncomputable def adaptiveStageII1D (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (reg : ℤ → AdaptiveCellKind) (U : ℤ → V) (j : ℤ) : V :=
  (3 / 4 : ℝ) • U j + (1 / 4 : ℝ) • adaptiveStageI1D ℓ lam F F_contact F_shock reg
    (adaptiveStageI1D ℓ lam F F_contact F_shock reg U) j
/-- Full three-stage one-step update of the 1-D adaptive hybrid scheme. -/
noncomputable def adaptiveStep1D (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (reg : ℤ → AdaptiveCellKind) (U : ℤ → V) (j : ℤ) : V :=
  let UII := adaptiveStageII1D ℓ lam F F_contact F_shock reg U
  let FII : ℤ → V := fun m ↦ adaptiveStageIIFlux1D ℓ lam F F_contact F_shock (reg m) U UII m
  (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) • (UII j - lam • (FII j - FII (j - 1)))
lemma adaptiveStep1D_def (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (reg : ℤ → AdaptiveCellKind) (U : ℤ → V) (j : ℤ) :
    adaptiveStep1D ℓ lam F F_contact F_shock reg U j =
      let UII := adaptiveStageII1D ℓ lam F F_contact F_shock reg U
      let FII : ℤ → V := fun m ↦ adaptiveStageIIFlux1D ℓ lam F F_contact F_shock (reg m) U UII m
      (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) • (UII j - lam • (FII j - FII (j - 1))) := rfl

/-- Exact discrete conservation of `adaptiveStep1D` on $[a, b] \cap \mathbb{Z}$ ($a \le b$) for
**any** interface regime assignment `reg`. -/
theorem sum_Icc_adaptiveStep1D_eq_boundary {a b : ℤ} (hab : a ≤ b) (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) (reg : ℤ → AdaptiveCellKind) (U : ℤ → V) :
    let UI := adaptiveStageI1D ℓ lam F F_contact F_shock reg U
    let UII := adaptiveStageII1D ℓ lam F F_contact F_shock reg U
    let F_net : ℤ → V := fun m ↦
      (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ F F_contact F_shock (reg m) U m +
        (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ F F_contact F_shock (reg m) UI m +
        (2 / 3 : ℝ) • adaptiveStageIIFlux1D ℓ lam F F_contact F_shock (reg m) U UII m
    ∑ j ∈ Finset.Icc a b, adaptiveStep1D ℓ lam F F_contact F_shock reg U j =
      (∑ j ∈ Finset.Icc a b, U j) - lam • (F_net b - F_net (a - 1)) := by
  intro UI UII F_net
  have hpt : ∀ j : ℤ, adaptiveStep1D ℓ lam F F_contact F_shock reg U j =
      U j - lam • (F_net j - F_net (j - 1)) := fun j ↦ by
    simp only [adaptiveStep1D, adaptiveStageII1D, adaptiveStageI1D, UI, UII, F_net]; module
  simp_rw [hpt]; rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_Icc_sub_prev_2D hab]

private lemma adaptiveInterfaceFlux1D_per {N : ℕ} (ℓ : ℕ) (F : V → V)
    {Fc Fs : (ℤ → V) → ℤ → V} {k1 k2 : AdaptiveCellKind} (hk : k1 = k2)
    {w : ℤ → V} (hw : ∀ m, w (m + (N : ℤ)) = w m)
    (hc : ∀ v : ℤ → V, (∀ m, v (m + (N : ℤ)) = v m) → ∀ m, Fc v (m + (N : ℤ)) = Fc v m)
    (hs : ∀ v : ℤ → V, (∀ m, v (m + (N : ℤ)) = v m) → ∀ m, Fs v (m + (N : ℤ)) = Fs v m) (m : ℤ) :
    adaptiveInterfaceFlux1D ℓ F Fc Fs k1 w (m + (N : ℤ)) =
      adaptiveInterfaceFlux1D ℓ F Fc Fs k2 w m := by
  subst hk; cases k1 with
  | smooth =>
    simp only [adaptiveInterfaceFlux1D, qlNumFluxL1D_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show m + (N : ℤ) + i = (m + i) + (N : ℤ) by ring, hw]
  | contact => exact hc w hw m
  | roughShock => exact hs w hw m

private lemma adaptiveStageIIFlux1D_per {N : ℕ} (ℓ : ℕ) (lam : ℝ) (F : V → V)
    {Fc Fs : (ℤ → V) → ℤ → V} {k1 k2 : AdaptiveCellKind} (hk : k1 = k2)
    {u0 u2 : ℤ → V} (hu0 : ∀ m, u0 (m + (N : ℤ)) = u0 m) (hu2 : ∀ m, u2 (m + (N : ℤ)) = u2 m)
    (hc : ∀ v : ℤ → V, (∀ m, v (m + (N : ℤ)) = v m) → ∀ m, Fc v (m + (N : ℤ)) = Fc v m)
    (hs : ∀ v : ℤ → V, (∀ m, v (m + (N : ℤ)) = v m) → ∀ m, Fs v (m + (N : ℤ)) = Fs v m) (m : ℤ) :
    adaptiveStageIIFlux1D ℓ lam F Fc Fs k1 u0 u2 (m + (N : ℤ)) =
      adaptiveStageIIFlux1D ℓ lam F Fc Fs k2 u0 u2 m := by
  subst hk; dsimp only [adaptiveStageIIFlux1D]
  rw [adaptiveInterfaceFlux1D_per ℓ F rfl hu2 hc hs m]; congr 1; split_ifs <;> [skip; rfl]
  rw [qlViscosityFlux1D_def, qlViscosityFlux1D_def]; congr 1
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [show m + (N : ℤ) + (q : ℤ) + 1 - (ℓ : ℤ) = (m + (q : ℤ) + 1 - (ℓ : ℤ)) + (N : ℤ) by
      ring, hu0]

/-- Exact periodic conservation of `adaptiveStep1D` over $[0, N)$ ($N \ge 1$). -/
theorem sum_Ico_adaptiveStep1D_periodic {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) (lam : ℝ) (F : V → V)
    {F_contact F_shock : (ℤ → V) → ℤ → V} {reg : ℤ → AdaptiveCellKind} {U : ℤ → V}
    (hper : ∀ j : ℤ, U (j + (N : ℤ)) = U j) (hreg : ∀ j : ℤ, reg (j + (N : ℤ)) = reg j)
    (hFc : ∀ W : ℤ → V, (∀ j, W (j + (N : ℤ)) = W j) →
      ∀ j, F_contact W (j + (N : ℤ)) = F_contact W j)
    (hFs : ∀ W : ℤ → V, (∀ j, W (j + (N : ℤ)) = W j) →
      ∀ j, F_shock W (j + (N : ℤ)) = F_shock W j) :
    ∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), adaptiveStep1D ℓ lam F F_contact F_shock reg U j =
      ∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), U j := by
  have hI_per : ∀ W : ℤ → V, (∀ j, W (j + (N : ℤ)) = W j) → ∀ j,
      adaptiveStageI1D ℓ lam F F_contact F_shock reg W (j + (N : ℤ)) =
        adaptiveStageI1D ℓ lam F F_contact F_shock reg W j := fun W hW j ↦ by
    rw [adaptiveStageI1D, hW, adaptiveInterfaceFlux1D_per ℓ F (hreg j) hW hFc hFs j,
      show j + (N : ℤ) - 1 = (j - 1) + (N : ℤ) by ring,
      adaptiveInterfaceFlux1D_per ℓ F (hreg (j - 1)) hW hFc hFs (j - 1), ← adaptiveStageI1D]
  have hUI_per := hI_per U hper
  have hUII_per : ∀ j, adaptiveStageII1D ℓ lam F F_contact F_shock reg U (j + (N : ℤ)) =
      adaptiveStageII1D ℓ lam F F_contact F_shock reg U j := fun j ↦ by
    rw [adaptiveStageII1D, hper j, hI_per _ hUI_per j, ← adaptiveStageII1D]
  have hIco : Finset.Ico (0 : ℤ) (N : ℤ) = Finset.Icc (0 : ℤ) ((N : ℤ) - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco, sum_Icc_adaptiveStep1D_eq_boundary (by omega : (0 : ℤ) ≤ (N : ℤ) - 1)]; dsimp only
  rw [show (N : ℤ) - 1 = (-1 : ℤ) + (N : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring,
    adaptiveInterfaceFlux1D_per ℓ F (hreg (-1)) hper hFc hFs (-1),
    adaptiveInterfaceFlux1D_per ℓ F (hreg (-1)) hUI_per hFc hFs (-1),
    adaptiveStageIIFlux1D_per ℓ lam F (hreg (-1)) hper hUII_per hFc hFs (-1), sub_self, smul_zero,
    sub_zero]

/-- Smooth-region reduction of `adaptiveStep1D` to `qlFluxStep1D ℓ (1 / 2 ^ (2 * ℓ)) lam F U`. -/
theorem adaptiveStep1D_eq_qlFluxStep1D_of_smooth (ℓ : ℕ) (lam : ℝ) (F : V → V)
    (F_contact F_shock : (ℤ → V) → ℤ → V) {reg : ℤ → AdaptiveCellKind}
    (hsmooth : ∀ m : ℤ, reg m = .smooth) (U : ℤ → V) :
    adaptiveStep1D ℓ lam F F_contact F_shock reg U =
      qlFluxStep1D ℓ (1 / (2 : ℝ) ^ (2 * ℓ)) lam F U := by
  have hI : ∀ W, adaptiveStageI1D ℓ lam F F_contact F_shock reg W = qlFluxStageI1D ℓ lam F W :=
    fun W ↦ by ext j; simp [adaptiveStageI1D, adaptiveInterfaceFlux1D, hsmooth, qlFluxStageI1D_def]
  have hII : adaptiveStageII1D ℓ lam F F_contact F_shock reg U = qlFluxStageII1D ℓ lam F U := by
    ext j; simp [adaptiveStageII1D, hI, qlFluxStageII1D_def, qlFluxStageI1D_def]
  ext j; simp [adaptiveStep1D, hII, adaptiveStageIIFlux1D, adaptiveInterfaceFlux1D, hsmooth,
    qlFluxStep1D_def]

/-- Smooth-regime reductions for $\ell = 3, 4, 5$ and equivalence with `qlStep1D`. -/
theorem adaptiveStep1D_three_four_five_eq_of_smooth (lam : ℝ) (F : V → V)
    (Fc Fs : (ℤ → V) → ℤ → V) {reg : ℤ → AdaptiveCellKind} (hs : ∀ m, reg m = .smooth)
    (U : ℤ → V) :
    adaptiveStep1D 3 lam F Fc Fs reg U = qlFluxStep1D 3 (1 / 64) lam F U ∧
    adaptiveStep1D 4 lam F Fc Fs reg U = qlFluxStep1D 4 (1 / 256) lam F U ∧
    adaptiveStep1D 5 lam F Fc Fs reg U = qlFluxStep1D 5 (1 / 1024) lam F U := by
  refine ⟨?_, ?_, ?_⟩ <;> { rw [adaptiveStep1D_eq_qlFluxStep1D_of_smooth _ _ _ _ _ hs]; norm_num }
theorem adaptiveStep1D_eq_qlStep1D_of_smooth {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {dt dx : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (F : V → V) (F_contact F_shock : (ℤ → V) → ℤ → V)
    {reg : ℤ → AdaptiveCellKind} (hsmooth : ∀ m : ℤ, reg m = .smooth) (U : ℤ → V) :
    adaptiveStep1D ℓ (dt / dx) F F_contact F_shock reg U =
      qlStep1D ℓ dt dx (1 / (2 : ℝ) ^ (2 * ℓ)) F U :=
  (adaptiveStep1D_eq_qlFluxStep1D_of_smooth ℓ (dt / dx) F F_contact F_shock hsmooth U).trans
    (qlFluxStep1D_eq_qlStep1D hℓ hdt hdx (1 / (2 : ℝ) ^ (2 * ℓ)) F U)

private lemma adaptiveInterfaceFlux1D_const_val {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : V → V)
    {Fc Fs : (ℤ → V) → ℤ → V} (kind : AdaptiveCellKind) {c : V}
    (hc : ∀ m, Fc (fun _ ↦ c) m = F c) (hs : ∀ m, Fs (fun _ ↦ c) m = F c) (m : ℤ) :
    adaptiveInterfaceFlux1D ℓ F Fc Fs kind (fun _ ↦ c) m = F c := by
  cases kind <;> [exact qlNumFluxL1D_const_val hℓ F c m; exact hc m; exact hs m]
private lemma adaptiveStageIIFlux1D_const_val {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (lam : ℝ) (F : V → V)
    {Fc Fs : (ℤ → V) → ℤ → V} (kind : AdaptiveCellKind) {c : V}
    (hc : ∀ m, Fc (fun _ ↦ c) m = F c) (hs : ∀ m, Fs (fun _ ↦ c) m = F c) (m : ℤ) :
    adaptiveStageIIFlux1D ℓ lam F Fc Fs kind (fun _ ↦ c) (fun _ ↦ c) m = F c := by
  dsimp only [adaptiveStageIIFlux1D]; rw [adaptiveInterfaceFlux1D_const_val hℓ F kind hc hs m]
  split_ifs; swap; · exact sub_zero _
  rw [qlViscosityFlux1D_def, ← Finset.sum_smul]
  simp_rw [show ∀ q, (-1 : ℝ) ^ (q + ℓ) * (Nat.choose (2 * ℓ - 1) q : ℝ) =
      (-1 : ℝ) ^ ℓ * ((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ - 1) q : ℝ)) from fun q ↦ by
    rw [pow_add]; ring, ← Finset.mul_sum,
    show Finset.range (2 * ℓ) = Finset.range ((2 * ℓ - 1) + 1) by congr 1; omega]
  have halt : ∑ q ∈ Finset.range ((2 * ℓ - 1) + 1),
      (-1 : ℝ) ^ q * (Nat.choose (2 * ℓ - 1) q : ℝ) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (by omega : 2 * ℓ - 1 ≠ 0)
  rw [halt, mul_zero, zero_smul, smul_zero, sub_zero]

/-- Constant-state preservation of `adaptiveStep1D` for every interface regime map `reg`. -/
theorem adaptiveStep1D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (lam : ℝ) (F : V → V)
    {F_contact F_shock : (ℤ → V) → ℤ → V} (reg : ℤ → AdaptiveCellKind) {c : V}
    (hc_con : ∀ m, F_contact (fun _ ↦ c) m = F c) (hc_shk : ∀ m, F_shock (fun _ ↦ c) m = F c)
    (j : ℤ) : adaptiveStep1D ℓ lam F F_contact F_shock reg (fun _ ↦ c) j = c := by
  have hI : adaptiveStageI1D ℓ lam F F_contact F_shock reg (fun _ ↦ c) = fun _ ↦ c := by
    ext m; rw [adaptiveStageI1D, adaptiveInterfaceFlux1D_const_val hℓ F _ hc_con hc_shk m,
      adaptiveInterfaceFlux1D_const_val hℓ F _ hc_con hc_shk (m - 1), sub_self, smul_zero, sub_zero]
  have hII : adaptiveStageII1D ℓ lam F F_contact F_shock reg (fun _ ↦ c) = fun _ ↦ c := by
    ext m; rw [adaptiveStageII1D, hI, hI]; module
  rw [adaptiveStep1D_def]; dsimp only
  rw [hII, adaptiveStageIIFlux1D_const_val hℓ lam F _ hc_con hc_shk j,
    adaptiveStageIIFlux1D_const_val hℓ lam F _ hc_con hc_shk (j - 1), sub_self, smul_zero,
    sub_zero]; module

/-- Stage I of the 2-D adaptive hybrid scheme. -/
noncomputable def adaptiveStageI2D (ℓ : ℕ) (lam mu : ℝ) (F G : V → V)
    (Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V) (regX regY : ℤ → ℤ → AdaptiveCellKind)
    (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  U j k -
    lam • (adaptiveInterfaceFlux1D ℓ F Fx_c Fx_s (regX j k) (fun a ↦ U a k) j -
      adaptiveInterfaceFlux1D ℓ F Fx_c Fx_s (regX (j - 1) k) (fun a ↦ U a k) (j - 1)) -
    mu • (adaptiveInterfaceFlux1D ℓ G Gy_c Gy_s (regY j k) (fun b ↦ U j b) k -
      adaptiveInterfaceFlux1D ℓ G Gy_c Gy_s (regY j (k - 1)) (fun b ↦ U j b) (k - 1))
/-- Stage II of the 2-D adaptive hybrid scheme. -/
noncomputable def adaptiveStageII2D (ℓ : ℕ) (lam mu : ℝ) (F G : V → V)
    (Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V) (regX regY : ℤ → ℤ → AdaptiveCellKind)
    (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  (3 / 4 : ℝ) • U j k + (1 / 4 : ℝ) • adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY
    (adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U) j k
/-- Full three-stage one-step update of the 2-D adaptive hybrid scheme. -/
noncomputable def adaptiveStep2D (ℓ : ℕ) (lam mu : ℝ) (F G : V → V)
    (Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V) (regX regY : ℤ → ℤ → AdaptiveCellKind)
    (U : ℤ → ℤ → V) (j k : ℤ) : V :=
  let UII := adaptiveStageII2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U
  (1 / 3 : ℝ) • U j k + (2 / 3 : ℝ) • (UII j k -
    lam • (adaptiveStageIIFlux1D ℓ lam F Fx_c Fx_s (regX j k) (fun a ↦ U a k) (fun a ↦ UII a k) j -
      adaptiveStageIIFlux1D ℓ lam F Fx_c Fx_s (regX (j - 1) k) (fun a ↦ U a k)
        (fun a ↦ UII a k) (j - 1)) -
    mu • (adaptiveStageIIFlux1D ℓ mu G Gy_c Gy_s (regY j k) (fun b ↦ U j b) (fun b ↦ UII j b) k -
      adaptiveStageIIFlux1D ℓ mu G Gy_c Gy_s (regY j (k - 1)) (fun b ↦ U j b)
        (fun b ↦ UII j b) (k - 1)))

/-- Smooth-region reduction of `adaptiveStep2D` to `qlStep2D ℓ (1 / 2 ^ (2 * ℓ)) lam mu F G U`. -/
theorem adaptiveStep2D_eq_qlStep2D_of_smooth (ℓ : ℕ) (lam mu : ℝ) (F G : V → V)
    (Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V) {regX regY : ℤ → ℤ → AdaptiveCellKind}
    (hX : ∀ m n, regX m n = .smooth) (hY : ∀ m n, regY m n = .smooth) (U : ℤ → ℤ → V) :
    adaptiveStep2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U =
      qlStep2D ℓ (1 / (2 : ℝ) ^ (2 * ℓ)) lam mu F G U := by
  have hI : ∀ W, adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY W =
      qlStageI2D ℓ lam mu F G W := fun W ↦ by
    ext j k; simp [adaptiveStageI2D, adaptiveInterfaceFlux1D, hX, hY, qlStageI2D_def,
      qlNumFluxX2D_def, qlNumFluxY2D_def]
  have hII : adaptiveStageII2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U =
      qlStageII2D ℓ lam mu F G U := by
    ext j k; simp [adaptiveStageII2D, hI, qlStageII2D_def, qlStageI2D_def]
  ext j k; simp [adaptiveStep2D, hII, adaptiveStageIIFlux1D, adaptiveInterfaceFlux1D, hX, hY,
    qlStep2D_def, qlNumFluxX2D_def, qlNumFluxY2D_def, qlViscosityFluxX2D_def,
    qlViscosityFluxY2D_def]

/-- Exact discrete conservation of `adaptiveStep2D` over any Cartesian cell rectangle
$[j_1, j_2] \times [k_1, k_2]$ ($j_1 \le j_2$, $k_1 \le k_2$). -/
theorem sum_Icc_Icc_adaptiveStep2D_eq_boundary {j₁ j₂ k₁ k₂ : ℤ} (hj : j₁ ≤ j₂) (hk : k₁ ≤ k₂)
    (ℓ : ℕ) (lam mu : ℝ) (F G : V → V) (Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V)
    (regX regY : ℤ → ℤ → AdaptiveCellKind) (U : ℤ → ℤ → V) :
    let UI := adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U
    let UII := adaptiveStageII2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U
    let Fx_net : ℤ → ℤ → V := fun m n ↦
      (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ F Fx_c Fx_s (regX m n) (fun a ↦ U a n) m +
        (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ F Fx_c Fx_s (regX m n) (fun a ↦ UI a n) m +
        (2 / 3 : ℝ) • adaptiveStageIIFlux1D ℓ lam F Fx_c Fx_s (regX m n)
          (fun a ↦ U a n) (fun a ↦ UII a n) m
    let Gy_net : ℤ → ℤ → V := fun m n ↦
      (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ G Gy_c Gy_s (regY m n) (fun b ↦ U m b) n +
        (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ G Gy_c Gy_s (regY m n) (fun b ↦ UI m b) n +
        (2 / 3 : ℝ) • adaptiveStageIIFlux1D ℓ mu G Gy_c Gy_s (regY m n)
          (fun b ↦ U m b) (fun b ↦ UII m b) n
    (∑ j ∈ Finset.Icc j₁ j₂, ∑ k ∈ Finset.Icc k₁ k₂,
        adaptiveStep2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U j k) =
      (∑ j ∈ Finset.Icc j₁ j₂, ∑ k ∈ Finset.Icc k₁ k₂, U j k) -
        lam • (∑ k ∈ Finset.Icc k₁ k₂, (Fx_net j₂ k - Fx_net (j₁ - 1) k)) -
        mu • (∑ j ∈ Finset.Icc j₁ j₂, (Gy_net j k₂ - Gy_net j (k₁ - 1))) := by
  intro UI UII Fx_net Gy_net
  exact sum_Icc_Icc_flux_step hj hk lam mu U _ Fx_net Gy_net fun j k ↦ by
    simp only [adaptiveStep2D, adaptiveStageII2D, adaptiveStageI2D, UI, UII, Fx_net, Gy_net]; module

/-- Exact doubly periodic conservation of `adaptiveStep2D` over $[0, N_x) \times [0, N_y)$. -/
theorem sum_Ico_Ico_adaptiveStep2D_periodic {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (ℓ : ℕ) (lam mu : ℝ) (F G : V → V) {Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V}
    {regX regY : ℤ → ℤ → AdaptiveCellKind} {U : ℤ → ℤ → V}
    (hperX : ∀ j k, U (j + (Nx : ℤ)) k = U j k) (hperY : ∀ j k, U j (k + (Ny : ℤ)) = U j k)
    (hregX : (∀ j k, regX (j + (Nx : ℤ)) k = regX j k) ∧ (∀ j k, regX j (k + (Ny : ℤ)) = regX j k))
    (hregY : (∀ j k, regY (j + (Nx : ℤ)) k = regY j k) ∧ (∀ j k, regY j (k + (Ny : ℤ)) = regY j k))
    (hFxc : ∀ w : ℤ → V, (∀ m, w (m + (Nx : ℤ)) = w m) → ∀ m, Fx_c w (m + (Nx : ℤ)) = Fx_c w m)
    (hFxs : ∀ w : ℤ → V, (∀ m, w (m + (Nx : ℤ)) = w m) → ∀ m, Fx_s w (m + (Nx : ℤ)) = Fx_s w m)
    (hGyc : ∀ w : ℤ → V, (∀ m, w (m + (Ny : ℤ)) = w m) → ∀ m, Gy_c w (m + (Ny : ℤ)) = Gy_c w m)
    (hGys : ∀ w : ℤ → V, (∀ m, w (m + (Ny : ℤ)) = w m) → ∀ m, Gy_s w (m + (Ny : ℤ)) = Gy_s w m) :
    (∑ j ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ k ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
      adaptiveStep2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U j k) =
      ∑ j ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ k ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), U j k := by
  have hI_per : ∀ W : ℤ → ℤ → V,
      (∀ j k, W (j + (Nx : ℤ)) k = W j k) → (∀ j k, W j (k + (Ny : ℤ)) = W j k) →
      (∀ j k, adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY W (j + (Nx : ℤ)) k =
        adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY W j k) ∧
      (∀ j k, adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY W j (k + (Ny : ℤ)) =
        adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY W j k) :=
    fun W hWX hWY ↦ ⟨fun j k ↦ by
        have hYeq : (fun b ↦ W (j + (Nx : ℤ)) b) = fun b ↦ W j b := funext fun b ↦ hWX j b
        rw [adaptiveStageI2D, hWX,
          adaptiveInterfaceFlux1D_per ℓ F (hregX.1 j k) (fun a ↦ hWX a k) hFxc hFxs j,
          show j + (Nx : ℤ) - 1 = (j - 1) + (Nx : ℤ) by ring,
          adaptiveInterfaceFlux1D_per ℓ F (hregX.1 (j - 1) k) (fun a ↦ hWX a k) hFxc hFxs (j - 1),
          hregY.1 j k, hregY.1 j (k - 1), hYeq, ← adaptiveStageI2D],
      fun j k ↦ by
        have hXeq : (fun a ↦ W a (k + (Ny : ℤ))) = fun a ↦ W a k := funext fun a ↦ hWY a k
        rw [adaptiveStageI2D, hWY, hregX.2 j k, hregX.2 (j - 1) k, hXeq,
          adaptiveInterfaceFlux1D_per ℓ G (hregY.2 j k) (fun b ↦ hWY j b) hGyc hGys k,
          show k + (Ny : ℤ) - 1 = (k - 1) + (Ny : ℤ) by ring,
          adaptiveInterfaceFlux1D_per ℓ G (hregY.2 j (k - 1)) (fun b ↦ hWY j b) hGyc hGys (k - 1),
          ← adaptiveStageI2D]⟩
  let UI := adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U
  let UII := adaptiveStageII2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY U
  have hUI := hI_per U hperX hperY
  have hUII_X : ∀ j k, UII (j + (Nx : ℤ)) k = UII j k := fun j k ↦ by
    dsimp only [UII, adaptiveStageII2D]; rw [hperX, (hI_per UI hUI.1 hUI.2).1]
  have hUII_Y : ∀ j k, UII j (k + (Ny : ℤ)) = UII j k := fun j k ↦ by
    dsimp only [UII, adaptiveStageII2D]; rw [hperY, (hI_per UI hUI.1 hUI.2).2]
  refine sum_Ico_Ico_flux_step_periodic hNx hNy lam mu U _
    (fun m n ↦ (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ F Fx_c Fx_s (regX m n) (fun a ↦ U a n) m +
      (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ F Fx_c Fx_s (regX m n) (fun a ↦ UI a n) m +
      (2 / 3 : ℝ) • adaptiveStageIIFlux1D ℓ lam F Fx_c Fx_s (regX m n)
        (fun a ↦ U a n) (fun a ↦ UII a n) m)
    (fun m n ↦ (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ G Gy_c Gy_s (regY m n) (fun b ↦ U m b) n +
      (1 / 6 : ℝ) • adaptiveInterfaceFlux1D ℓ G Gy_c Gy_s (regY m n) (fun b ↦ UI m b) n +
      (2 / 3 : ℝ) • adaptiveStageIIFlux1D ℓ mu G Gy_c Gy_s (regY m n)
        (fun b ↦ U m b) (fun b ↦ UII m b) n)
    (fun j k ↦ by simp only [adaptiveStep2D, adaptiveStageII2D, adaptiveStageI2D, UI, UII]; module)
    (fun k ↦ by
      rw [show (Nx : ℤ) - 1 = (-1 : ℤ) + (Nx : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring,
        adaptiveInterfaceFlux1D_per ℓ F (hregX.1 (-1) k) (fun a ↦ hperX a k) hFxc hFxs (-1),
        adaptiveInterfaceFlux1D_per ℓ F (hregX.1 (-1) k) (fun a ↦ hUI.1 a k) hFxc hFxs (-1),
        adaptiveStageIIFlux1D_per ℓ lam F (hregX.1 (-1) k) (fun a ↦ hperX a k)
          (fun a ↦ hUII_X a k) hFxc hFxs (-1)])
    (fun j ↦ by
      rw [show (Ny : ℤ) - 1 = (-1 : ℤ) + (Ny : ℤ) by ring, show (0 : ℤ) - 1 = -1 by ring,
        adaptiveInterfaceFlux1D_per ℓ G (hregY.2 j (-1)) (fun b ↦ hperY j b) hGyc hGys (-1),
        adaptiveInterfaceFlux1D_per ℓ G (hregY.2 j (-1)) (fun b ↦ hUI.2 j b) hGyc hGys (-1),
        adaptiveStageIIFlux1D_per ℓ mu G (hregY.2 j (-1)) (fun b ↦ hperY j b)
          (fun b ↦ hUII_Y j b) hGyc hGys (-1)])

/-- Constant-state preservation of `adaptiveStep2D`. -/
theorem adaptiveStep2D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (lam mu : ℝ) (F G : V → V)
    {Fx_c Fx_s Gy_c Gy_s : (ℤ → V) → ℤ → V} (regX regY : ℤ → ℤ → AdaptiveCellKind) {c : V}
    (hFxc : ∀ m, Fx_c (fun _ ↦ c) m = F c) (hFxs : ∀ m, Fx_s (fun _ ↦ c) m = F c)
    (hGyc : ∀ m, Gy_c (fun _ ↦ c) m = G c) (hGys : ∀ m, Gy_s (fun _ ↦ c) m = G c) (j k : ℤ) :
    adaptiveStep2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY (fun _ _ ↦ c) j k = c := by
  have hI : adaptiveStageI2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY (fun _ _ ↦ c) =
      fun _ _ ↦ c := by
    ext m n; rw [adaptiveStageI2D, adaptiveInterfaceFlux1D_const_val hℓ F _ hFxc hFxs m,
      adaptiveInterfaceFlux1D_const_val hℓ F _ hFxc hFxs (m - 1),
      adaptiveInterfaceFlux1D_const_val hℓ G _ hGyc hGys n,
      adaptiveInterfaceFlux1D_const_val hℓ G _ hGyc hGys (n - 1)]; simp
  have hII : adaptiveStageII2D ℓ lam mu F G Fx_c Fx_s Gy_c Gy_s regX regY (fun _ _ ↦ c) =
      fun _ _ ↦ c := by
    ext m n; rw [adaptiveStageII2D, hI, hI]; module
  dsimp only [adaptiveStep2D]
  rw [hII, adaptiveStageIIFlux1D_const_val hℓ lam F _ hFxc hFxs j,
    adaptiveStageIIFlux1D_const_val hℓ lam F _ hFxc hFxs (j - 1),
    adaptiveStageIIFlux1D_const_val hℓ mu G _ hGyc hGys k,
    adaptiveStageIIFlux1D_const_val hℓ mu G _ hGyc hGys (k - 1), sub_self, sub_self, smul_zero,
    smul_zero, sub_zero, sub_zero]; module

end PolymorphicAdaptive

/-- Directional density-and-pressure interface regime classifier at $m + 1/2$. -/
noncomputable def classifyDensityPressureSlice (ε C₁ C₂ : ℝ) (ρ p : ℤ → ℝ)
    (m : ℤ) : AdaptiveCellKind :=
  mergeAdaptiveKind
    (if loehnerIndicator1D ε ρ m < C₁ then .smooth
     else if loehnerIndicator1D ε p m < C₂ then .contact else .roughShock)
    (if loehnerIndicator1D ε ρ (m + 1) < C₁ then .smooth
     else if loehnerIndicator1D ε p (m + 1) < C₂ then .contact else .roughShock)

/-- Interface regime classifier at $j + 1/2$ for 1-D compressible Euler states. -/
noncomputable def classifyEulerInterface1D (ε C₁ C₂ γ : ℝ) (U : ℤ → (Fin 3 → ℝ))
    (j : ℤ) : AdaptiveCellKind :=
  classifyDensityPressureSlice ε C₁ C₂ (fun m ↦ euler1DDensity (U m))
    (fun m ↦ euler1DPressure γ (U m)) j
/-- $x$-directional interface regime classifier at $(j + 1/2, k)$ for 2-D Euler states. -/
noncomputable def classifyEulerInterfaceX2D (ε C₁ C₂ γ : ℝ) (U : ℤ → ℤ → (Fin 4 → ℝ))
    (j k : ℤ) : AdaptiveCellKind :=
  classifyDensityPressureSlice ε C₁ C₂ (fun a ↦ euler2DDensity (U a k))
    (fun a ↦ euler2DPressure γ (U a k)) j
/-- $y$-directional interface regime classifier at $(j, k + 1/2)$ for 2-D Euler states. -/
noncomputable def classifyEulerInterfaceY2D (ε C₁ C₂ γ : ℝ) (U : ℤ → ℤ → (Fin 4 → ℝ))
    (j k : ℤ) : AdaptiveCellKind :=
  classifyDensityPressureSlice ε C₁ C₂ (fun b ↦ euler2DDensity (U j b))
    (fun b ↦ euler2DPressure γ (U j b)) k

/-- Concrete 1-D compressible Euler adaptive hybrid step ($\theta_{\mathrm{oc}}$ in `.contact`,
`Minmod2` $\theta = 2$ in `.roughShock`). -/
noncomputable def adaptiveEulerStep1D (ℓ : ℕ) (lam ε C₁ C₂ γ θ_oc : ℝ)
    (R Rinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (U : ℤ → (Fin 3 → ℝ)) (j : ℤ) : Fin 3 → ℝ :=
  adaptiveStep1D ℓ lam (euler1DFlux γ)
    (charCuInterfaceFlux1D (euler1DFlux γ) R Rinv (euler1DWaveSpeedMinus γ)
      (euler1DWaveSpeedPlus γ) θ_oc)
    (charCuInterfaceFlux1D (euler1DFlux γ) R Rinv (euler1DWaveSpeedMinus γ)
      (euler1DWaveSpeedPlus γ) 2)
    (classifyEulerInterface1D ε C₁ C₂ γ U) U j

theorem adaptiveEulerStep1D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (lam ε C₁ C₂ γ θ_oc : ℝ)
    {R Rinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {c : Fin 3 → ℝ}
    (hc : IsAdmissibleEuler1D γ c) (hR : R c c * Rinv c c = 1) (j : ℤ) :
    adaptiveEulerStep1D ℓ lam ε C₁ C₂ γ θ_oc R Rinv (fun _ ↦ c) j = c :=
  adaptiveStep1D_const hℓ lam (euler1DFlux γ) (classifyEulerInterface1D ε C₁ C₂ γ (fun _ ↦ c))
    (charCuInterfaceFlux1D_const _ θ_oc hR (euler1DWaveSpeed_lt_self hc).ne)
    (charCuInterfaceFlux1D_const _ 2 hR (euler1DWaveSpeed_lt_self hc).ne) j

/-- Concrete 2-D compressible Euler adaptive hybrid step. -/
noncomputable def adaptiveEulerStep2D (ℓ : ℕ) (lam mu ε C₁ C₂ γ θ_oc : ℝ)
    (Rx Rxinv Ry Ryinv : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (U : ℤ → ℤ → (Fin 4 → ℝ)) (j k : ℤ) : Fin 4 → ℝ :=
  adaptiveStep2D ℓ lam mu (euler2DFluxX γ) (euler2DFluxY γ)
    (charCuInterfaceFlux1D (euler2DFluxX γ) Rx Rxinv
      (euler2DWaveSpeedXMinus γ) (euler2DWaveSpeedXPlus γ) θ_oc)
    (charCuInterfaceFlux1D (euler2DFluxX γ) Rx Rxinv
      (euler2DWaveSpeedXMinus γ) (euler2DWaveSpeedXPlus γ) 2)
    (charCuInterfaceFlux1D (euler2DFluxY γ) Ry Ryinv
      (euler2DWaveSpeedYMinus γ) (euler2DWaveSpeedYPlus γ) θ_oc)
    (charCuInterfaceFlux1D (euler2DFluxY γ) Ry Ryinv
      (euler2DWaveSpeedYMinus γ) (euler2DWaveSpeedYPlus γ) 2)
    (classifyEulerInterfaceX2D ε C₁ C₂ γ U) (classifyEulerInterfaceY2D ε C₁ C₂ γ U) U j k

theorem adaptiveEulerStep2D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (lam mu ε C₁ C₂ γ θ_oc : ℝ)
    {Rx Rxinv Ry Ryinv : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {c : Fin 4 → ℝ}
    (hc : IsAdmissibleEuler2D γ c) (hRx : Rx c c * Rxinv c c = 1)
    (hRy : Ry c c * Ryinv c c = 1) (j k : ℤ) :
    adaptiveEulerStep2D ℓ lam mu ε C₁ C₂ γ θ_oc Rx Rxinv Ry Ryinv (fun _ _ ↦ c) j k = c :=
  adaptiveStep2D_const hℓ lam mu (euler2DFluxX γ) (euler2DFluxY γ)
    (classifyEulerInterfaceX2D ε C₁ C₂ γ (fun _ _ ↦ c))
    (classifyEulerInterfaceY2D ε C₁ C₂ γ (fun _ _ ↦ c))
    (charCuInterfaceFlux1D_const _ θ_oc hRx (euler2DWaveSpeedX_lt_self hc).ne)
    (charCuInterfaceFlux1D_const _ 2 hRx (euler2DWaveSpeedX_lt_self hc).ne)
    (charCuInterfaceFlux1D_const _ θ_oc hRy (euler2DWaveSpeedY_lt_self hc).ne)
    (charCuInterfaceFlux1D_const _ 2 hRy (euler2DWaveSpeedY_lt_self hc).ne) j k

private lemma loehnerIndicator1D_periodic (N : ℕ) (ε : ℝ) (q : ℤ → ℝ)
    (hq : ∀ m : ℤ, q (m + (N : ℤ)) = q m) (m : ℤ) :
    loehnerIndicator1D ε q (m + (N : ℤ)) = loehnerIndicator1D ε q m := by
  rw [loehnerIndicator1D_def, loehnerIndicator1D_def,
    show m + (N : ℤ) + 1 = (m + 1) + (N : ℤ) by ring,
    show m + (N : ℤ) - 1 = (m - 1) + (N : ℤ) by ring, hq (m + 1), hq m, hq (m - 1)]

private lemma classifyDensityPressureSlice_periodic (N : ℕ) (ε C₁ C₂ : ℝ) (ρ p : ℤ → ℝ)
    (hρ : ∀ m, ρ (m + (N : ℤ)) = ρ m) (hp : ∀ m, p (m + (N : ℤ)) = p m) (m : ℤ) :
    classifyDensityPressureSlice ε C₁ C₂ ρ p (m + (N : ℤ)) =
      classifyDensityPressureSlice ε C₁ C₂ ρ p m := by
  dsimp only [classifyDensityPressureSlice]
  rw [loehnerIndicator1D_periodic N ε ρ hρ m, loehnerIndicator1D_periodic N ε p hp m,
    show m + (N : ℤ) + 1 = (m + 1) + (N : ℤ) by ring,
    loehnerIndicator1D_periodic N ε ρ hρ (m + 1), loehnerIndicator1D_periodic N ε p hp (m + 1)]

/-- Joint intended-domain non-vacuity theorem for 1-D compressible Euler ($\gamma = 7/5$) at CFL
$\lambda = 2/5$ ($0.4$, $\Delta t = 1/5$, $\Delta x = 1/2$, period $N = 20$) for all $\ell$. -/
theorem euler1D_adaptive_intended_domain_nonvacuous (ε C₁ C₂ θ_oc : ℝ) :
    let u1D : ℤ → (Fin 3 → ℝ) := fun j ↦ accuracy1DInitial (7 / 5) ((j : ℝ) * (1 / 2))
    let R1 : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1
    ContDiff ℝ ⊤ (accuracy1DInitial (7 / 5)) ∧
    (∀ j : ℤ, IsAdmissibleEuler1D (7 / 5) (u1D j)) ∧ u1D 0 ≠ u1D 10 ∧
    (∀ j : ℤ, u1D (j + 20) = u1D j) ∧
    (∀ ℓ : ℕ, ∑ j ∈ Finset.Ico (0 : ℤ) 20,
      qlFluxStep1D ℓ (1 / (2 : ℝ) ^ (2 * ℓ)) (2 / 5) (euler1DFlux (7 / 5)) u1D j =
      ∑ j ∈ Finset.Ico (0 : ℤ) 20, u1D j) ∧
    (∀ ℓ : ℕ, ∑ j ∈ Finset.Ico (0 : ℤ) 20,
      adaptiveEulerStep1D ℓ (2 / 5) ε C₁ C₂ (7 / 5) θ_oc R1 R1 u1D j =
      ∑ j ∈ Finset.Ico (0 : ℤ) 20, u1D j) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → qlFluxStep1D ℓ (1 / (2 : ℝ) ^ (2 * ℓ)) (2 / 5) (euler1DFlux (7 / 5)) u1D =
      qlStep1D ℓ (1 / 5) (1 / 2) (1 / (2 : ℝ) ^ (2 * ℓ)) (euler1DFlux (7 / 5)) u1D) := by
  intro u1D R1; have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hperN : ∀ j : ℤ, u1D (j + ((20 : ℕ) : ℤ)) = u1D j := fun j ↦ by
    dsimp only [u1D]
    rw [show ((j + ((20 : ℕ) : ℤ) : ℤ) : ℝ) * (1 / 2) = (j : ℝ) * (1 / 2) + 10 by push_cast; ring]
    exact periodic_accuracy1DInitial (7 / 5) _
  have hne : u1D 0 ≠ u1D 10 := fun hcontr ↦ by
    have hv := congrArg euler1DVelocity hcontr
    have hv0 : euler1DVelocity (u1D 0) = Real.sin (Real.pi / 4) := by
      dsimp only [u1D]; rw [accuracy1DInitial_def,
        euler1DVelocity_ofPrim _ (accuracy1DDensity0_pos hγ _).ne', accuracy1DVel0_def]
      congr 1; norm_num
    have hv10 : euler1DVelocity (u1D 10) = -Real.sin (Real.pi / 4) := by
      dsimp only [u1D]; rw [accuracy1DInitial_def,
        euler1DVelocity_ofPrim _ (accuracy1DDensity0_pos hγ _).ne', accuracy1DVel0_def,
        show Real.pi * (((10 : ℤ) : ℝ) * (1 / 2)) / 5 + Real.pi / 4 = Real.pi / 4 + Real.pi by
          push_cast; ring, Real.sin_add_pi]
    have hpos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    linarith [hv, hv0, hv10]
  have hreg_per : ∀ j : ℤ, classifyEulerInterface1D ε C₁ C₂ (7 / 5) u1D (j + ((20 : ℕ) : ℤ)) =
      classifyEulerInterface1D ε C₁ C₂ (7 / 5) u1D j := fun j ↦
    classifyDensityPressureSlice_periodic 20 ε C₁ C₂ (fun m ↦ euler1DDensity (u1D m))
      (fun m ↦ euler1DPressure (7 / 5) (u1D m)) (fun m ↦ by rw [hperN]) (fun m ↦ by rw [hperN]) j
  refine ⟨contDiff_accuracy1DInitial hγ, fun j ↦ isAdmissibleEuler1D_accuracy1DInitial hγ _,
    hne, fun j ↦ hperN j,
    fun ℓ ↦ sum_Ico_qlFluxStep1D_periodic (N := 20) (by omega) ℓ _ _ _ hperN,
    fun ℓ ↦ sum_Ico_adaptiveStep1D_periodic (N := 20) (by omega) ℓ (2 / 5) (euler1DFlux (7 / 5))
      hperN hreg_per (fun _ hW j ↦ charCuInterfaceFlux1D_periodic _ _ _ _ _ _ hW j)
      (fun _ hW j ↦ charCuInterfaceFlux1D_periodic _ _ _ _ _ _ hW j),
    fun ℓ hℓ ↦ by
      rw [show (2 / 5 : ℝ) = (1 / 5 : ℝ) / (1 / 2 : ℝ) by norm_num]
      exact qlFluxStep1D_eq_qlStep1D hℓ (by norm_num) (by norm_num) _ _ u1D⟩

/-- Doubly periodic 2-D Euler grid extension of Shu's smooth isentropic vortex. -/
noncomputable def vortexPeriodicGrid (γ : ℝ) (Nx Ny : ℕ) (dx dy : ℝ) (j k : ℤ) : Fin 4 → ℝ :=
  vortexInitial γ (((j % (Nx : ℤ) : ℤ) : ℝ) * dx) (((k % (Ny : ℤ) : ℤ) : ℝ) * dy)

/-- Joint intended-domain non-vacuity theorem for 2-D compressible Euler ($\gamma = 7/5$) at CFL
$\lambda = \mu = 2/5$ ($0.4$, $N_x = N_y = 40$, $\Delta x = \Delta y = 1/2$) for all $\ell$. -/
theorem euler2D_adaptive_intended_domain_nonvacuous (ε C₁ C₂ θ_oc : ℝ) :
    let u2DRaw : ℤ → ℤ → (Fin 4 → ℝ) := fun j k ↦
      vortexInitial (7 / 5) ((j : ℝ) * (1 / 2)) ((k : ℝ) * (1 / 2))
    let u2D : ℤ → ℤ → (Fin 4 → ℝ) := vortexPeriodicGrid (7 / 5) 40 40 (1 / 2) (1 / 2)
    let R2 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun _ _ ↦ 1
    (∀ j k : ℤ, IsAdmissibleEuler2D (7 / 5) (u2DRaw j k)) ∧
    (∀ j ∈ Finset.Ico (0 : ℤ) 40, ∀ k ∈ Finset.Ico (0 : ℤ) 40, u2D j k = u2DRaw j k) ∧
    (∀ j k : ℤ, IsAdmissibleEuler2D (7 / 5) (u2D j k)) ∧ u2D 0 0 ≠ u2D 2 0 ∧
    (∀ j k : ℤ, u2D (j + 40) k = u2D j k) ∧ (∀ j k : ℤ, u2D j (k + 40) = u2D j k) ∧
    (∀ ℓ : ℕ, (∑ j ∈ Finset.Ico (0 : ℤ) 40, ∑ k ∈ Finset.Ico (0 : ℤ) 40,
        qlStep2D ℓ (1 / (2 : ℝ) ^ (2 * ℓ)) (2 / 5) (2 / 5)
          (euler2DFluxX (7 / 5)) (euler2DFluxY (7 / 5)) u2D j k) =
      ∑ j ∈ Finset.Ico (0 : ℤ) 40, ∑ k ∈ Finset.Ico (0 : ℤ) 40, u2D j k) ∧
    (∀ ℓ : ℕ, (∑ j ∈ Finset.Ico (0 : ℤ) 40, ∑ k ∈ Finset.Ico (0 : ℤ) 40,
        adaptiveEulerStep2D ℓ (2 / 5) (2 / 5) ε C₁ C₂ (7 / 5) θ_oc R2 R2 R2 R2 u2D j k) =
      ∑ j ∈ Finset.Ico (0 : ℤ) 40, ∑ k ∈ Finset.Ico (0 : ℤ) 40, u2D j k) := by
  intro u2DRaw u2D R2; have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hperX : ∀ j k : ℤ, u2D (j + ((40 : ℕ) : ℤ)) k = u2D j k := fun j k ↦ by
    dsimp only [u2D, vortexPeriodicGrid]
    rw [show (j + ((40 : ℕ) : ℤ)) % ((40 : ℕ) : ℤ) = j % ((40 : ℕ) : ℤ) by omega]
  have hperY : ∀ j k : ℤ, u2D j (k + ((40 : ℕ) : ℤ)) = u2D j k := fun j k ↦ by
    dsimp only [u2D, vortexPeriodicGrid]
    rw [show (k + ((40 : ℕ) : ℤ)) % ((40 : ℕ) : ℤ) = k % ((40 : ℕ) : ℤ) by omega]
  have hbox : ∀ j ∈ Finset.Ico (0 : ℤ) 40, ∀ k ∈ Finset.Ico (0 : ℤ) 40, u2D j k = u2DRaw j k :=
    fun j hj k hk ↦ by
      rw [Finset.mem_Ico] at hj hk; dsimp only [u2D, u2DRaw, vortexPeriodicGrid]
      rw [show j % ((40 : ℕ) : ℤ) = j by omega, show k % ((40 : ℕ) : ℤ) = k by omega]
  have hne : u2D 0 0 ≠ u2D 2 0 := fun hcontr ↦ by
    have hv := congrArg euler2DVelY hcontr
    have hv0 : euler2DVelY (u2D 0 0) = 1 := by
      rw [hbox 0 (by simp) 0 (by simp)]; dsimp only [u2DRaw]; norm_num
      rw [vortexInitial_def, euler2DVelY_ofPrim _ (vortexDensity0_pos hγ 0 0).ne',
        vortexVelY0_def, mul_zero, add_zero]
    have hv2 : euler2DVelY (u2D 2 0) = 1 + vortexKappa 1 0 := by
      rw [hbox 2 (by simp) 0 (by simp)]; dsimp only [u2DRaw]; norm_num
      rw [vortexInitial_def, euler2DVelY_ofPrim _ (vortexDensity0_pos hγ 1 0).ne',
        vortexVelY0_def, mul_one]
    have hκ : 0 < vortexKappa 1 0 := by rw [vortexKappa_def]; positivity
    linarith [hv, hv0, hv2]
  have hregX : (∀ j k, classifyEulerInterfaceX2D ε C₁ C₂ (7 / 5) u2D (j + ((40 : ℕ) : ℤ)) k =
      classifyEulerInterfaceX2D ε C₁ C₂ (7 / 5) u2D j k) ∧
      (∀ j k, classifyEulerInterfaceX2D ε C₁ C₂ (7 / 5) u2D j (k + ((40 : ℕ) : ℤ)) =
        classifyEulerInterfaceX2D ε C₁ C₂ (7 / 5) u2D j k) :=
    ⟨fun j k ↦ classifyDensityPressureSlice_periodic 40 ε C₁ C₂ (fun a ↦ euler2DDensity (u2D a k))
      (fun a ↦ euler2DPressure (7 / 5) (u2D a k)) (fun a ↦ by rw [hperX])
      (fun a ↦ by rw [hperX]) j,
     fun j k ↦ by dsimp only [classifyEulerInterfaceX2D]; simp_rw [hperY]⟩
  have hregY : (∀ j k, classifyEulerInterfaceY2D ε C₁ C₂ (7 / 5) u2D (j + ((40 : ℕ) : ℤ)) k =
      classifyEulerInterfaceY2D ε C₁ C₂ (7 / 5) u2D j k) ∧
      (∀ j k, classifyEulerInterfaceY2D ε C₁ C₂ (7 / 5) u2D j (k + ((40 : ℕ) : ℤ)) =
        classifyEulerInterfaceY2D ε C₁ C₂ (7 / 5) u2D j k) :=
    ⟨fun j k ↦ by dsimp only [classifyEulerInterfaceY2D]; simp_rw [hperX],
     fun j k ↦ classifyDensityPressureSlice_periodic 40 ε C₁ C₂ (fun b ↦ euler2DDensity (u2D j b))
      (fun b ↦ euler2DPressure (7 / 5) (u2D j b)) (fun b ↦ by rw [hperY])
      (fun b ↦ by rw [hperY]) k⟩
  exact ⟨fun j k ↦ isAdmissibleEuler2D_vortexInitial hγ _ _, hbox,
    fun j k ↦ isAdmissibleEuler2D_vortexInitial hγ _ _, hne,
    fun j k ↦ hperX j k, fun j k ↦ hperY j k,
    fun ℓ ↦ sum_Ico_Ico_qlStep2D_periodic (Nx := 40) (Ny := 40) (by omega) (by omega) ℓ _ _ _ _ _
      hperX hperY,
    fun ℓ ↦ sum_Ico_Ico_adaptiveStep2D_periodic (Nx := 40) (Ny := 40) (by omega) (by omega) ℓ
      (2 / 5) (2 / 5) (euler2DFluxX (7 / 5)) (euler2DFluxY (7 / 5)) hperX hperY hregX hregY
      (fun _ hw m ↦ charCuInterfaceFlux1D_periodic _ _ _ _ _ _ hw m)
      (fun _ hw m ↦ charCuInterfaceFlux1D_periodic _ _ _ _ _ _ hw m)
      (fun _ hw m ↦ charCuInterfaceFlux1D_periodic _ _ _ _ _ _ hw m)
      (fun _ hw m ↦ charCuInterfaceFlux1D_periodic _ _ _ _ _ _ hw m)⟩

end AdaptiveHybridSchemes

end Papers.arxiv_2607_16918
