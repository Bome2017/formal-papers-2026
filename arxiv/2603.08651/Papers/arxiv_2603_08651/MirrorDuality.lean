module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cichocki, Piergiulio Tempesta,
   "Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
   Learning", arXiv:2603.08651 (v2), https://arxiv.org/abs/2603.08651. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08651.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mirror Descent, Mirror Duality, Dual Mirror Descent, and Chain Group Logarithms

This module formalizes Sections 3 and 4 of Andrzej Cichocki and Piergiulio Tempesta,
*Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
Learning* (`arXiv:2603.08651v2`), under standard Lean axioms:
- Separable potentials, group-link Fréchet gradients, and Bregman divergence gradients;
- Implicit/explicit mirror descent, $\ell_1$-simplex normalization, positive-part MMD clipping,
  continuous mirror flow vs. mirrorless mirror descent ODE, EGU, and KL Bregman optimality of EG;
- Generalized $G$-multiplication, centered-gradient orthogonality, mirror duality, Dual Mirror
  Descent (DMD) branch selection (with an explicit witness for the centered-gradient domain
  guard), hard-thresholding sparsity, and diagonal metric positivity;
- Scalar/vector chain group logarithms, composite formal group laws, and the Tsallis–Kaniadakis
  chain link with its monotonicity, strict concavity on $[1, \infty)$, $(0, \infty)$ concavity
  counterexample, and $q \to 1$ hyperbolic limit.

## Source correspondence

In `Cichocki_Tempesta_MD_Group_entropies_arXiv_v2_29_may_2026.tex` (`arXiv:2603.08651v2`):
- Section 3 (`\label{Sec3}`): `\label{Bregman1}`, `\label{Bregman2}`, `\label{Eq-1a}`,
  `\label{MDimplicit}`, `\label{eq:27}`, `\label{f-1fDT}`, `\label{f-1fCT}`, `\label{eq:33}`,
  `\label{diagMD}`, `\label{MDEG1}`, `\label{EGU}`, `\label{eq:38}`, `\label{EG}`.
- Section 4 (`\label{Sec4}`): `\label{eq:41}`, `\label{Grad-Lparc}`, `\label{eq:43}`,
  `\label{diagMDL}`, `\label{diagDMMD}`, `\label{CMD}`, `\label{lnexpk}`.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Filter Finset InformationTheory Optimization Set

namespace Papers.arxiv_2603_08651

/-! ### 1. Separable Potentials and Bregman Divergence Gradients -/

private lemma hasFDerivAt_sum_coord {n : ℕ} {φ : Fin n → ℝ → ℝ} {d : Fin n → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hφ : ∀ i, HasDerivAt (φ i) (d i) (w i)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, φ i (x i))
      (innerSL ℝ (WithLp.toLp 2 d)) w := by
  let p : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hφ i).comp_hasFDerivAt w (p i).hasFDerivAt
  convert hsum using 1
  · ext x; simp only [Finset.sum_apply, Function.comp_apply, p]; rfl
  · ext v
    simp only [innerSL_apply_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, p]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (d i)

private lemma innerSL_inj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : H} (h : innerSL ℝ u = innerSL ℝ v) : u = v :=
  ext_inner_right ℝ fun z ↦ by
    simpa only [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp h z

/-- The Fréchet derivative of $F(w) = \sum_{i=1}^n h(w_i)$ with $h'(w_i) = f(w_i)$ is
`innerSL ℝ (vecLink f w)`. -/
theorem hasFDerivAt_separablePotential {n : ℕ} {h f : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hh : ∀ i, HasDerivAt h (f (w i)) (w i)) :
    HasFDerivAt (separablePotential h) (innerSL ℝ (vecLink f w)) w := by
  rw [funext (separablePotential_def h), vecLink_def]; exact hasFDerivAt_sum_coord hh

/-- Explicit representation of the Bregman divergence of `separablePotential h` via
`vecLink f`. -/
theorem bregmanDivergence_separablePotential_eq {n : ℕ} {h f : ℝ → ℝ}
    (u : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i, HasDerivAt h (f (w i)) (w i)) :
    bregmanDivergence (separablePotential h) u w =
      separablePotential h u - separablePotential h w - ⟪u - w, vecLink f w⟫ := by
  rw [(hasFDerivAt_separablePotential hh).bregmanDivergence_eq u, innerSL_apply_apply,
    real_inner_comm]

/-- Coordinatewise sum formula for the Bregman divergence of a separable potential. -/
theorem bregmanDivergence_separablePotential_sum {n : ℕ} {h f : ℝ → ℝ}
    (u : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i, HasDerivAt h (f (w i)) (w i)) :
    bregmanDivergence (separablePotential h) u w =
      ∑ i : Fin n, (h (u i) - h (w i) - f (w i) * (u i - w i)) := by
  rw [bregmanDivergence_separablePotential_eq u hh, separablePotential_def,
    separablePotential_def]
  simp only [PiLp.inner_apply, PiLp.sub_apply, vecLink_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- First-argument Fréchet gradient $\nabla_u D_F(u \Vert w) = f(u) - f(w)$. -/
theorem hasFDerivAt_bregmanDivergence_separablePotential_left {n : ℕ} {h f : ℝ → ℝ}
    {u w : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, HasDerivAt h (f (u i)) (u i)) (hw : ∀ i, HasDerivAt h (f (w i)) (w i)) :
    HasFDerivAt (fun x ↦ bregmanDivergence (separablePotential h) x w)
      (innerSL ℝ (vecLink f u - vecLink f w)) u := by
  have heq : (fun x ↦ bregmanDivergence (separablePotential h) x w) =
      fun x ↦ separablePotential h x - innerSL ℝ (vecLink f w) x +
        (innerSL ℝ (vecLink f w) w - separablePotential h w) := by
    ext x; rw [(hasFDerivAt_separablePotential hw).bregmanDivergence_eq x, map_sub]; ring
  rw [heq, map_sub]
  exact ((hasFDerivAt_separablePotential hu).sub
    (innerSL ℝ (vecLink f w)).hasFDerivAt).add_const _

/-- Second-argument Fréchet gradient $\nabla_w D_F(u \Vert w) = -\mathrm{diag}(h''(w))(u - w)$. -/
theorem hasFDerivAt_bregmanDivergence_separablePotential_right {n : ℕ} {h f h2 : ℝ → ℝ}
    (u : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i, ∀ᶠ t in 𝓝 (w i), HasDerivAt h (f t) t)
    (hf : ∀ i, HasDerivAt f (h2 (w i)) (w i)) :
    HasFDerivAt (fun y ↦ bregmanDivergence (separablePotential h) u y)
      (innerSL ℝ (WithLp.toLp 2 fun i ↦ -h2 (w i) * (u i - w i))) w := by
  let φ : Fin n → ℝ → ℝ := fun i t ↦ h (u i) - h t - f t * (u i - t)
  have hφ : ∀ i, HasDerivAt (φ i) (-h2 (w i) * (u i - w i)) (w i) := fun i ↦ by
    have hsub := (hasDerivAt_const (w i) (u i)).sub (hasDerivAt_id' (w i))
    have htot := ((hasDerivAt_const (w i) (h (u i))).sub (hh i).self_of_nhds).sub
      ((hf i).mul hsub)
    exact htot.congr_deriv (by dsimp; ring)
  let p : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hev : ∀ᶠ z : EuclideanSpace ℝ (Fin n) in 𝓝 w,
      bregmanDivergence (separablePotential h) u z = ∑ i : Fin n, φ i (z i) :=
    (Filter.eventually_all.mpr fun i ↦
      (p i).continuous.continuousAt.tendsto.eventually (hh i)).mono
      fun _ hz ↦ bregmanDivergence_separablePotential_sum u hz
  exact (hasFDerivAt_sum_coord hφ).congr_of_eventuallyEq hev

/-! ### 2. Implicit/Explicit Mirror Descent, Simplex Normalization, Mirror Flow, EGU, and EG -/

/-- Stationarity characterization of the implicit (proximal) mirror descent update: for
$\eta \neq 0$, $w_{\mathrm{next}}$ is a stationary point of $w \mapsto L(w) + \eta^{-1} D_F(w
\Vert w_t)$ iff $f(w_{\mathrm{next}}) = f(w_t) - \eta g_{\mathrm{next}}$. -/
theorem implicitMD_stationary_iff {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ} {h f : ℝ → ℝ}
    {η : ℝ} (hη : η ≠ 0) {w_t wNext gNext : EuclideanSpace ℝ (Fin n)}
    (hL : HasFDerivAt L (innerSL ℝ gNext) wNext)
    (hNext : ∀ i, HasDerivAt h (f (wNext i)) (wNext i))
    (ht : ∀ i, HasDerivAt h (f (w_t i)) (w_t i)) :
    HasFDerivAt (fun w ↦ L w + η⁻¹ * bregmanDivergence (separablePotential h) w w_t)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) wNext ↔
      vecLink f wNext = vecLink f w_t - η • gNext := by
  have hBreg := (hasFDerivAt_bregmanDivergence_separablePotential_left hNext ht).const_mul η⁻¹
  have hSum : HasFDerivAt (fun w ↦ L w + η⁻¹ * bregmanDivergence (separablePotential h) w w_t)
      (innerSL ℝ (gNext + η⁻¹ • (vecLink f wNext - vecLink f w_t))) wNext := by
    convert hL.add hBreg using 1; rw [map_add, map_smul]
  constructor
  · intro h0
    have heq : innerSL ℝ (gNext + η⁻¹ • (vecLink f wNext - vecLink f w_t)) =
        innerSL ℝ (0 : EuclideanSpace ℝ (Fin n)) := by
      rw [map_zero]; exact hSum.unique h0
    have hv := innerSL_inj heq
    ext i
    have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul] at hi ⊢
    have hmul : η * (gNext i + η⁻¹ * (vecLink f wNext i - vecLink f w_t i)) = 0 := by
      rw [hi, mul_zero]
    linarith [mul_inv_cancel_left₀ hη (vecLink f wNext i - vecLink f w_t i)]
  · intro hlink
    have hzero : gNext + η⁻¹ • (vecLink f wNext - vecLink f w_t) = 0 := by
      rw [hlink]; ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
      field_simp [hη]; ring
    rwa [hzero, map_zero] at hSum

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm w := by
  rw [l1Norm_def]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)

/-- `0 < l1Norm w` holds if and only if $w$ has a nonzero coordinate. -/
theorem l1Norm_pos_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    0 < l1Norm w ↔ ∃ i, w i ≠ 0 := by
  rw [l1Norm_def, Finset.sum_pos_iff_of_nonneg fun i _ ↦ abs_nonneg (w i)]
  simp only [Finset.mem_univ, true_and, abs_pos]

/-- On vectors with nonnegative entries, `l1Norm w` equals the sum of coordinates. -/
theorem l1Norm_eq_sum_of_nonneg {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i) :
    l1Norm w = ∑ i : Fin n, w i := by
  rw [l1Norm_def]; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hw i)

/-- On vectors with nonnegative entries, `l1Normalize w i = w i / ∑ j, w j`. -/
theorem l1Normalize_apply_of_nonneg {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    l1Normalize w i = w i / ∑ j : Fin n, w j := by
  rw [l1Normalize_apply, abs_of_nonneg (hw i), l1Norm_eq_sum_of_nonneg hw]

/-- Any nonzero vector is mapped into `Optimization.stdSimplex` by `l1Normalize`. -/
theorem l1Normalize_mem_stdSimplex {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∃ i, w i ≠ 0) : l1Normalize w ∈ Optimization.stdSimplex (Fin n) := by
  have hpos : 0 < l1Norm w := l1Norm_pos_iff.mpr hw
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun i ↦ by rw [l1Normalize_apply]; exact div_nonneg (abs_nonneg _) hpos.le, ?_⟩
  simp only [l1Normalize_apply, ← Finset.sum_div]
  rw [← l1Norm_def, div_self hpos.ne']

/-- Simplex membership of `normalizedMDStep` whenever `explicitMDStep` is nonzero. -/
theorem normalizedMDStep_mem_stdSimplex {n : ℕ} {f finv : ℝ → ℝ} {η : ℝ}
    {w g : EuclideanSpace ℝ (Fin n)} (h : ∃ i, explicitMDStep f finv η w g i ≠ 0) :
    normalizedMDStep f finv η w g ∈ Optimization.stdSimplex (Fin n) :=
  normalizedMDStep_def f finv η w g ▸ l1Normalize_mem_stdSimplex h

/-- Coordinatewise nonnegativity of `mmdStep`. -/
theorem mmdStep_nonneg {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : 0 ≤ mmdStep fDeriv η w g i := by
  rw [mmdStep_apply]; exact le_max_left 0 _

/-- Simplex membership of `normalizedMMDStep` when at least one unclipped coordinate is
positive. -/
theorem normalizedMMDStep_mem_stdSimplex {n : ℕ} {fDeriv : ℝ → ℝ} {η : ℝ}
    {w g : EuclideanSpace ℝ (Fin n)} (h : ∃ i, 0 < w i - η * (fDeriv (w i))⁻¹ * g i) :
    normalizedMMDStep fDeriv η w g ∈ Optimization.stdSimplex (Fin n) := by
  rw [normalizedMMDStep_def]; obtain ⟨i, hi⟩ := h
  exact l1Normalize_mem_stdSimplex ⟨i, by
    rw [mmdStep_apply]; exact (lt_of_lt_of_le hi (le_max_right 0 _)).ne'⟩

private lemma hasDerivAt_euclideanSpace_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i : Fin n, HasDerivAt (fun τ ↦ γ τ i) (v i) t := by
  let p : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  let e : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ))
  constructor
  · exact fun h i ↦ (p i).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have hbasis : ∀ x : EuclideanSpace ℝ (Fin n), x = ∑ i : Fin n, (x i) • e i := fun x ↦ by
      ext j
      have hj := map_sum (p j) (fun i : Fin n ↦ (x i) • e i) Finset.univ
      change (∑ i : Fin n, (x i) • e i) j =
        ∑ i : Fin n, x i * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j at hj
      rw [hj, Finset.sum_eq_single j
        (fun i _ hij ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) (Ne.symm hij), mul_zero])
        (fun hmem ↦ (hmem (Finset.mem_univ j)).elim),
        Pi.single_eq_same (M := fun _ : Fin n ↦ ℝ), mul_one]
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ (h i).smul_const (e i)
    convert hsum using 1
    · ext τ; rw [hbasis (γ τ), Finset.sum_apply]
    · exact hbasis v

/-- Equivalence of continuous-time mirror flow $d f(w(t)) / dt = -g$ and the mirrorless mirror
descent ODE $dw_i / dt = -(f'(w_i(t)))^{-1} g_i$. -/
theorem mirrorFlow_iff_mmdODE {n : ℕ} {f f' : ℝ → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n)}
    {w' g : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun τ ↦ w τ i) (w' i) t)
    (hf : ∀ i, HasDerivAt f (f' (w t i)) (w t i)) (hf_ne : ∀ i, f' (w t i) ≠ 0) :
    HasDerivAt (fun τ ↦ vecLink f (w τ)) (-g) t ↔
      ∀ i, w' i = -(f' (w t i))⁻¹ * g i := by
  rw [hasDerivAt_euclideanSpace_iff]
  have hchain : ∀ i, HasDerivAt (fun τ ↦ vecLink f (w τ) i) (f' (w t i) * w' i) t :=
    fun i ↦ by simp only [vecLink_apply]; exact (hf i).comp t (hw i)
  constructor
  · intro hflow i
    have heq : f' (w t i) * w' i = -g i := by
      simpa only [PiLp.neg_apply] using (hchain i).unique (hflow i)
    calc w' i = (f' (w t i))⁻¹ * (f' (w t i) * w' i) := by rw [inv_mul_cancel_left₀ (hf_ne i)]
      _ = -(f' (w t i))⁻¹ * g i := by rw [heq]; ring
  · intro hode i
    exact (hchain i).congr_deriv (by simp only [PiLp.neg_apply, hode i]; field_simp [hf_ne i])

/-- Fréchet derivative of $\sum_{i=1}^n (w_i \ln w_i - w_i)$ on the positive orthant. -/
theorem hasFDerivAt_separablePotential_mul_log_sub {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) :
    HasFDerivAt (separablePotential (fun x ↦ x * Real.log x - x))
      (innerSL ℝ (vecLink Real.log w)) w :=
  hasFDerivAt_separablePotential fun i ↦
    ((Real.hasDerivAt_mul_log (hw i).ne').sub (hasDerivAt_id' (w i))).congr_deriv (by ring)

/-- Multiplicative Hadamard-product form of the unnormalized Exponentiated Gradient (EGU) step. -/
theorem eguStep_eq_hadamardMul {n : ℕ} (η : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) (g : EuclideanSpace ℝ (Fin n)) :
    eguStep η w g = hadamardMul w (vecLink Real.exp (-η • g)) := by
  ext i
  rw [eguStep_def, explicitMDStep_apply, hadamardMul_apply, vecLink_apply, PiLp.smul_apply,
    smul_eq_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (hw i), neg_mul]

/-- Identification of `egStep` with `normalizedMDStep Real.log Real.exp` on the positive
orthant. -/
theorem egStep_eq_normalizedMDStep {n : ℕ} (η : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) (g : EuclideanSpace ℝ (Fin n)) :
    egStep η w g = normalizedMDStep Real.log Real.exp η w g := by
  have hexp : ∀ j : Fin n,
      explicitMDStep Real.log Real.exp η w g j = w j * Real.exp (-η * g j) := fun j ↦ by
    rw [explicitMDStep_apply, sub_eq_add_neg, Real.exp_add, Real.exp_log (hw j), neg_mul]
  have hnn : ∀ j : Fin n, 0 ≤ explicitMDStep Real.log Real.exp η w g j := fun j ↦ by
    rw [hexp j]; exact mul_nonneg (hw j).le (Real.exp_pos _).le
  ext i; rw [egStep_apply, normalizedMDStep_def, l1Normalize_apply_of_nonneg hnn]; simp_rw [hexp]

/-- Simplex membership of `egStep` whenever $w$ lies in `Optimization.stdSimplex`. -/
theorem egStep_mem_stdSimplex {n : ℕ} (η : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Optimization.stdSimplex (Fin n)) (g : EuclideanSpace ℝ (Fin n)) :
    egStep η w g ∈ Optimization.stdSimplex (Fin n) := by
  rw [Optimization.mem_stdSimplex_iff] at hw ⊢
  have hex : ∃ j : Fin n, 0 < w j := by
    by_contra! hall
    have h0 : ∑ j : Fin n, w j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hw.1 j)
    linarith [hw.2]
  obtain ⟨j₀, hj₀⟩ := hex
  have hZ : 0 < ∑ j : Fin n, w j * Real.exp (-η * g j) :=
    lt_of_lt_of_le (mul_pos hj₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw.1 j) (Real.exp_pos _).le)
        (Finset.mem_univ j₀))
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [egStep_apply]; exact div_nonneg (mul_nonneg (hw.1 i) (Real.exp_pos _).le) hZ.le
  · simp only [egStep_apply, ← Finset.sum_div]; exact div_self hZ.ne'

private lemma egStep_pos_of_pos {n : ℕ} (η : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw_mem : w ∈ Optimization.stdSimplex (Fin n)) (hw_pos : ∀ i, 0 < w i)
    (g : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ j : Fin n, w j * Real.exp (-η * g j) ∧ ∀ i, 0 < egStep η w g i := by
  have hn_ex : ∃ i₀ : Fin n, True := by
    by_contra! hemp
    have h0 : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ ↦ (hemp i).elim
    linarith [hw_mem.2]
  obtain ⟨i₀, -⟩ := hn_ex
  have hZ : 0 < ∑ j : Fin n, w j * Real.exp (-η * g j) :=
    lt_of_lt_of_le (mul_pos (hw_pos i₀) (Real.exp_pos _))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_pos j).le (Real.exp_pos _).le)
        (Finset.mem_univ i₀))
  exact ⟨hZ, fun i ↦ by rw [egStep_apply]; exact div_pos (mul_pos (hw_pos i) (Real.exp_pos _)) hZ⟩

/-- Scalar Kullback–Leibler Bregman divergence $u \ln(u / w) - u + w$ (with $0 \ln 0 = 0$). -/
def klScalarDiv (u w : ℝ) : ℝ :=
  u * Real.log (u / w) - u + w

lemma klScalarDiv_def (u w : ℝ) :
    klScalarDiv u w = u * Real.log (u / w) - u + w := by rfl

private lemma klScalarDiv_self (w : ℝ) : klScalarDiv w w = 0 := by
  by_cases hw : w = 0
  · subst hw; simp [klScalarDiv_def]
  · simp [klScalarDiv_def, div_self hw]

private lemma klScalarDiv_nonneg {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) :
    0 ≤ klScalarDiv u w := by
  rw [klScalarDiv_def]
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simpa using hw.le
  · have hle := Real.log_le_sub_one_of_pos (div_pos hw hupos)
    rw [← inv_div u w, Real.log_inv] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hupos.le
    rw [mul_neg, mul_sub, mul_one, inv_div, mul_div_cancel₀ _ hupos.ne'] at hmul
    linarith

private lemma klScalarDiv_pos_of_ne {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) (hne : u ≠ w) :
    0 < klScalarDiv u w := by
  rw [klScalarDiv_def]
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simpa using hw
  · have hdiv_ne : w / u ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hupos.ne').mp h).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hw hupos) hdiv_ne
    rw [← inv_div u w, Real.log_inv] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hupos
    rw [mul_neg, mul_sub, mul_one, inv_div, mul_div_cancel₀ _ hupos.ne'] at hmul
    linarith

/-- Exact Kullback–Leibler proximal decomposition on `Optimization.stdSimplex` around `egStep`. -/
theorem klProxObj_eq_add_div_egStep {n : ℕ} {η : ℝ} (hη : η ≠ 0)
    {w u : EuclideanSpace ℝ (Fin n)} (hw_mem : w ∈ Optimization.stdSimplex (Fin n))
    (hw_pos : ∀ i, 0 < w i) (hu : u ∈ Optimization.stdSimplex (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, u⟫ + η⁻¹ * ∑ i : Fin n, klScalarDiv (u i) (w i) =
      -η⁻¹ * Real.log (∑ j : Fin n, w j * Real.exp (-η * g j)) +
        η⁻¹ * ∑ i : Fin n, klScalarDiv (u i) (egStep η w g i) := by
  obtain ⟨hZ, heg_pos⟩ := egStep_pos_of_pos η hw_mem hw_pos g
  have heg_mem := egStep_mem_stdSimplex η hw_mem g
  set Z : ℝ := ∑ j : Fin n, w j * Real.exp (-η * g j)
  have hterm : ∀ i : Fin n,
      klScalarDiv (u i) (w i) =
        klScalarDiv (u i) (egStep η w g i) -
          η * (g i * u i) - u i * Real.log Z + w i - egStep η w g i := fun i ↦ by
    rw [klScalarDiv_def (u i) (w i), klScalarDiv_def (u i) (egStep η w g i)]
    rcases eq_or_lt_of_le (hu.1 i) with hui0 | huipos
    · simp only [← hui0, zero_mul, mul_zero]; ring
    · have hlog_eg : Real.log (egStep η w g i) = Real.log (w i) - η * g i - Real.log Z := by
        rw [egStep_apply, Real.log_div (mul_pos (hw_pos i) (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul (hw_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [Real.log_div huipos.ne' (hw_pos i).ne', Real.log_div huipos.ne' (heg_pos i).ne',
        hlog_eg]; ring
  have hsum : ∑ i : Fin n, klScalarDiv (u i) (w i) =
      (∑ i : Fin n, klScalarDiv (u i) (egStep η w g i)) -
        η * ⟪g, u⟫ - Real.log Z := by
    calc ∑ i : Fin n, klScalarDiv (u i) (w i)
        = ∑ i : Fin n, (klScalarDiv (u i) (egStep η w g i) -
            η * (g i * u i) - u i * Real.log Z + w i - egStep η w g i) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin n, klScalarDiv (u i) (egStep η w g i)) -
            η * (∑ i : Fin n, g i * u i) - (∑ i : Fin n, u i) * Real.log Z +
            (∑ i : Fin n, w i) - (∑ i : Fin n, egStep η w g i) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = (∑ i : Fin n, klScalarDiv (u i) (egStep η w g i)) -
            η * ⟪g, u⟫ - Real.log Z := by
          rw [hu.2, hw_mem.2, heg_mem.2, one_mul]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (g i) (u i)]; ring
  rw [hsum]; field_simp [hη]; ring

/-- `egStep η w g` minimizes the KL Bregman proximal objective on `Optimization.stdSimplex`. -/
theorem isMinOn_egStep_klBregman {n : ℕ} {η : ℝ} (hη : 0 < η)
    {w : EuclideanSpace ℝ (Fin n)} (hw_mem : w ∈ Optimization.stdSimplex (Fin n))
    (hw_pos : ∀ i, 0 < w i) (g : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪g, u⟫ + η⁻¹ * ∑ i : Fin n, klScalarDiv (u i) (w i))
      (Optimization.stdSimplex (Fin n)) (egStep η w g) := by
  obtain ⟨-, heg_pos⟩ := egStep_pos_of_pos η hw_mem hw_pos g
  have heg_mem := egStep_mem_stdSimplex η hw_mem g
  intro u hu
  change ⟪g, egStep η w g⟫ + η⁻¹ * ∑ i, klScalarDiv (egStep η w g i) (w i) ≤
    ⟪g, u⟫ + η⁻¹ * ∑ i, klScalarDiv (u i) (w i)
  rw [klProxObj_eq_add_div_egStep hη.ne' hw_mem hw_pos heg_mem g,
    klProxObj_eq_add_div_egStep hη.ne' hw_mem hw_pos hu g]
  have hself : ∑ i : Fin n, klScalarDiv (egStep η w g i) (egStep η w g i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ klScalarDiv_self (egStep η w g i)
  have hnn : 0 ≤ ∑ i : Fin n, klScalarDiv (u i) (egStep η w g i) :=
    Finset.sum_nonneg fun i _ ↦ klScalarDiv_nonneg (hu.1 i) (heg_pos i)
  rw [hself, mul_zero, add_zero]
  linarith [mul_nonneg (inv_nonneg.mpr hη.le) hnn]

/-- `egStep η w g` is the unique minimizer of the KL Bregman proximal objective on
`Optimization.stdSimplex`. -/
theorem existsUnique_isMinOn_klBregman_stdSimplex {n : ℕ} {η : ℝ} (hη : 0 < η)
    {w : EuclideanSpace ℝ (Fin n)} (hw_mem : w ∈ Optimization.stdSimplex (Fin n))
    (hw_pos : ∀ i, 0 < w i) (g : EuclideanSpace ℝ (Fin n)) :
    ∃! uStar : EuclideanSpace ℝ (Fin n),
      uStar ∈ Optimization.stdSimplex (Fin n) ∧
        IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
          ⟪g, u⟫ + η⁻¹ * ∑ i : Fin n, klScalarDiv (u i) (w i))
          (Optimization.stdSimplex (Fin n)) uStar := by
  obtain ⟨-, heg_pos⟩ := egStep_pos_of_pos η hw_mem hw_pos g
  have heg_mem := egStep_mem_stdSimplex η hw_mem g
  refine ⟨egStep η w g, ⟨heg_mem, isMinOn_egStep_klBregman hη hw_mem hw_pos g⟩,
    fun u ⟨hu_mem, hu_min⟩ ↦ ?_⟩
  by_contra hne
  have hex_i : ∃ i : Fin n, u i ≠ egStep η w g i := by
    by_contra! hall; exact hne (by ext i; exact hall i)
  obtain ⟨i₁, hi₁⟩ := hex_i
  have hsum_pos : 0 < ∑ i : Fin n, klScalarDiv (u i) (egStep η w g i) :=
    lt_of_lt_of_le (klScalarDiv_pos_of_ne (hu_mem.1 i₁) (heg_pos i₁) hi₁)
      (Finset.single_le_sum (fun i _ ↦ klScalarDiv_nonneg (hu_mem.1 i) (heg_pos i))
        (Finset.mem_univ i₁))
  have hle : ⟪g, u⟫ + η⁻¹ * ∑ i, klScalarDiv (u i) (w i) ≤
      ⟪g, egStep η w g⟫ + η⁻¹ * ∑ i, klScalarDiv (egStep η w g i) (w i) :=
    hu_min heg_mem
  rw [klProxObj_eq_add_div_egStep hη.ne' hw_mem hw_pos hu_mem g,
    klProxObj_eq_add_div_egStep hη.ne' hw_mem hw_pos heg_mem g] at hle
  have hself : ∑ i : Fin n, klScalarDiv (egStep η w g i) (egStep η w g i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ klScalarDiv_self (egStep η w g i)
  rw [hself, mul_zero, add_zero] at hle
  linarith [mul_pos (inv_pos.mpr hη) hsum_pos]

/-! ### 3. GEG Updates, Centered Gradients, Mirror Duality, and Dual Mirror Descent -/

/-- Generalized $G$-multiplication identity
$x \otimes_G \mathbf{exp}_{G^{-1}}(y) = \mathbf{exp}_{G^{-1}}(\mathbf{log}_G(x) + y)$. -/
theorem vecGroupMul_vecGroupExp {n : ℕ} {G Ginv : ℝ → ℝ} (hG : ∀ y, G (Ginv y) = y)
    (x y : EuclideanSpace ℝ (Fin n)) :
    vecGroupMul G Ginv x (vecGroupExp Ginv y) = vecGroupExp Ginv (vecGroupLog G x + y) := by
  ext i
  rw [vecGroupMul_apply, vecGroupExp_apply, vecGroupExp_apply, PiLp.add_apply, vecGroupLog_apply,
    groupLog_groupExp (hG (y i))]

/-- Group-multiplicative form of the Generalized Exponentiated Gradient update `gegStep`:
$w_{t+1} = w_t \otimes_G \mathbf{exp}_{G^{-1}}(-\eta \nabla \widehat{L}(w_t))$. -/
theorem gegStep_eq_vecGroupMul {n : ℕ} {G Ginv : ℝ → ℝ} (hG : ∀ y, G (Ginv y) = y)
    (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    gegStep G Ginv η w g =
      vecGroupMul G Ginv w (vecGroupExp Ginv (-η • centeredGrad w g)) := by
  rw [vecGroupMul_vecGroupExp hG]; ext i
  rw [gegStep_apply, vecGroupExp_apply, PiLp.add_apply, vecGroupLog_apply, PiLp.smul_apply,
    smul_eq_mul, neg_mul, sub_eq_add_neg]

/-- Strict coordinatewise positivity of `gegStep`. -/
theorem gegStep_pos {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : 0 < gegStep G Ginv η w g i := by
  rw [gegStep_apply]; exact groupExp_pos Ginv _

/-- Simplex preservation of `gegNormalizedStep` in positive dimension. -/
theorem gegNormalizedStep_mem_stdSimplex {n : ℕ} (hn : 0 < n) (G Ginv : ℝ → ℝ) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) :
    gegNormalizedStep G Ginv η w g ∈ Optimization.stdSimplex (Fin n) := by
  rw [gegNormalizedStep_def]
  exact l1Normalize_mem_stdSimplex ⟨⟨0, hn⟩, (gegStep_pos G Ginv η w g ⟨0, hn⟩).ne'⟩

/-- Orthogonality $\langle w, \nabla \widehat{L}(w) \rangle = 0$ on `Optimization.stdSimplex`. -/
theorem inner_centeredGrad_eq_zero {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Optimization.stdSimplex (Fin n)) (g : EuclideanSpace ℝ (Fin n)) :
    ⟪w, centeredGrad w g⟫ = 0 := by
  simp only [PiLp.inner_apply, centeredGrad_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin n, (g i - ∑ j : Fin n, g j * w j) * w i
      = (∑ i : Fin n, g i * w i) - (∑ j : Fin n, g j * w j) * (∑ i : Fin n, w i) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 0 := by rw [hw.2, mul_one, sub_self]

/-- Invariance of `centeredGrad w` under uniform shifts along the all-ones simplex normal
vector. -/
theorem centeredGrad_add_smul_ones {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Optimization.stdSimplex (Fin n)) (g : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    centeredGrad w (g + c • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) = centeredGrad w g := by
  ext i
  rw [centeredGrad_apply, centeredGrad_apply, inner_add_right, inner_smul_right]
  have hones : ⟪w, WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))⟫ = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, one_mul]; exact hw.2
  rw [hones]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]; ring

private lemma strictConvexOn_of_hasDerivAt_strictMonoOn {s : Set ℝ} (hs : Convex ℝ s)
    {h f : ℝ → ℝ} (hh : ∀ x ∈ s, HasDerivAt h (f x) x) (hf : StrictMonoOn f s) :
    StrictConvexOn ℝ s h := by
  have aux : ∀ {x y : ℝ}, x ∈ s → y ∈ s → x < y → ∀ {a b : ℝ}, 0 < a → 0 < b → a + b = 1 →
      h (a * x + b * y) < a * h x + b * h y := by
    intro x y hx hy hxy a b ha hb hab
    set z : ℝ := a * x + b * y with hz_def
    have hzx : z - x = b * (y - x) := by
      calc z - x = a * x + b * y - (a + b) * x := by rw [hz_def, hab, one_mul]
        _ = b * (y - x) := by ring
    have hyz : y - z = a * (y - x) := by
      calc y - z = (a + b) * y - (a * x + b * y) := by rw [hz_def, hab, one_mul]
        _ = a * (y - x) := by ring
    have hxz : x < z := by nlinarith
    have hzy : z < y := by nlinarith
    have hz_mem : z ∈ s := hs hx hy ha.le hb.le hab
    have hsub1 : Set.Icc x z ⊆ s := hs.ordConnected.out hx hz_mem
    have hsub2 : Set.Icc z y ⊆ s := hs.ordConnected.out hz_mem hy
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope h f hxz
      (fun t ht ↦ (hh t (hsub1 ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hh t (hsub1 (Set.Ioo_subset_Icc_self ht)))
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope h f hzy
      (fun t ht ↦ (hh t (hsub2 ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hh t (hsub2 (Set.Ioo_subset_Icc_self ht)))
    have hfc : f c₁ < f c₂ :=
      hf (hsub1 (Set.Ioo_subset_Icc_self hc₁)) (hsub2 (Set.Ioo_subset_Icc_self hc₂))
        (hc₁.2.trans hc₂.1)
    have eq₁ : h z - h x = f c₁ * (b * (y - x)) := by
      rw [← hzx]; exact ((eq_div_iff (sub_pos.mpr hxz).ne').mp hslope₁).symm
    have eq₂ : h y - h z = f c₂ * (a * (y - x)) := by
      rw [← hyz]; exact ((eq_div_iff (sub_pos.mpr hzy).ne').mp hslope₂).symm
    have hlt_mul : a * (h z - h x) < b * (h y - h z) := by
      calc a * (h z - h x) = a * b * (y - x) * f c₁ := by rw [eq₁]; ring
        _ < a * b * (y - x) * f c₂ := mul_lt_mul_of_pos_left hfc (by positivity)
        _ = b * (h y - h z) := by rw [eq₂]; ring
    have hsum_lt : (a + b) * h z < a * h x + b * h y := by linarith
    rwa [hab, one_mul] at hsum_lt
  refine ⟨hs, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hx hy hlt ha hb hab
  · have h' := aux hy hx hgt hb ha (by linarith)
    rwa [add_comm (b * y) (a * x), add_comm (b * h y) (a * h x)] at h'

/-- Strict convexity of `separablePotential h` when $h$ is strictly convex on $s$. -/
theorem strictConvexOn_separablePotential {n : ℕ} {s : Set ℝ} {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ s h) :
    StrictConvexOn ℝ {w : EuclideanSpace ℝ (Fin n) | ∀ i, w i ∈ s} (separablePotential h) := by
  refine ⟨fun u hu v hv a b ha hb hab i ↦ hh.1 (hu i) (hv i) ha hb hab,
    fun u hu v hv hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ i₀ : Fin n, u i₀ ≠ v i₀ := by
    by_contra! hall; exact hne (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [separablePotential_def, separablePotential_def, separablePotential_def]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hh.convexOn.2 (hu i) (hv i) ha.le hb.le hab
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hh.2 (hu i₀) (hv i₀) hi₀ ha hb hab

/-- Componentwise left-inverse identity $\mathbf{exp}_{G^{-1}}(\mathbf{log}_G(w)) = w$ on the
positive orthant. -/
theorem vecGroupExp_vecGroupLog {n : ℕ} {G Ginv : ℝ → ℝ}
    (hleft : Function.LeftInverse Ginv G) {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    vecGroupExp Ginv (vecGroupLog G w) = w := by
  ext i; rw [vecGroupExp_apply, vecGroupLog_apply, groupExp_groupLog hleft (hw i)]

/-- Componentwise right-inverse identity $\mathbf{log}_G(\mathbf{exp}_{G^{-1}}(y)) = y$. -/
theorem vecGroupLog_vecGroupExp {n : ℕ} {G Ginv : ℝ → ℝ}
    (hright : Function.RightInverse Ginv G) (y : EuclideanSpace ℝ (Fin n)) :
    vecGroupLog G (vecGroupExp Ginv y) = y := by
  ext i; rw [vecGroupLog_apply, vecGroupExp_apply, groupLog_groupExp (hright (y i))]

/-- **Mirror Duality**: mutually inverse strictly increasing bijections $G, G^{-1}$ with
$\log_G$ strictly concave on $(0, \infty)$ induce strictly increasing, strictly convex dual link
$\exp_{G^{-1}}$ on $\mathbb{R}$ and strictly convex separable primal and dual potentials with
mutually inverse Fréchet gradient link maps `vecGroupLog G` and `vecGroupExp Ginv`. -/
theorem mirror_duality {n : ℕ} {G Ginv hPrimal hDual : ℝ → ℝ}
    (hG_mono : StrictMono G) (hleft : Function.LeftInverse Ginv G)
    (hright : Function.RightInverse Ginv G)
    (hlog_conc : StrictConcaveOn ℝ (Set.Ioi 0) (groupLog G))
    (hPrimal_deriv : ∀ x > 0, HasDerivAt hPrimal (groupLog G x) x)
    (hDual_deriv : ∀ y, HasDerivAt hDual (groupExp Ginv y) y) :
    StrictMonoOn (groupLog G) (Set.Ioi 0) ∧
      StrictMono (groupExp Ginv) ∧
      StrictConvexOn ℝ Set.univ (groupExp Ginv) ∧
      StrictConvexOn ℝ {w : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < w i}
        (separablePotential hPrimal) ∧
      StrictConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
        (separablePotential hDual) ∧
      (∀ w : EuclideanSpace ℝ (Fin n), (∀ i, 0 < w i) →
        HasFDerivAt (separablePotential hPrimal) (innerSL ℝ (vecGroupLog G w)) w ∧
          vecGroupExp Ginv (vecGroupLog G w) = w) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        HasFDerivAt (separablePotential hDual) (innerSL ℝ (vecGroupExp Ginv y)) y ∧
          vecGroupLog G (vecGroupExp Ginv y) = y) := by
  have hlog_mono : StrictMonoOn (groupLog G) (Set.Ioi 0) := strictMonoOn_groupLog hG_mono
  have hexp_mono : StrictMono (groupExp Ginv) := strictMono_groupExp fun y₁ y₂ hy ↦ by
    by_contra! hle
    have hle' := hG_mono.monotone hle
    rw [hright y₂, hright y₁] at hle'
    exact not_lt_of_ge hle' hy
  have hexp_conv : StrictConvexOn ℝ Set.univ (groupExp Ginv) :=
    strictConvexOn_groupExp hlog_mono hlog_conc convex_univ fun y _ ↦ groupLog_groupExp (hright y)
  have hPrimal_sc : StrictConvexOn ℝ (Set.Ioi 0) hPrimal :=
    strictConvexOn_of_hasDerivAt_strictMonoOn (convex_Ioi 0) (fun x hx ↦ hPrimal_deriv x hx)
      hlog_mono
  have hDual_sc : StrictConvexOn ℝ Set.univ hDual :=
    strictConvexOn_of_hasDerivAt_strictMonoOn convex_univ (fun y _ ↦ hDual_deriv y)
      (hexp_mono.strictMonoOn Set.univ)
  have heq : {w : EuclideanSpace ℝ (Fin n) | ∀ i, w i ∈ (Set.univ : Set ℝ)} = Set.univ := by
    ext w; simp
  refine ⟨hlog_mono, hexp_mono, hexp_conv, strictConvexOn_separablePotential hPrimal_sc,
    heq ▸ strictConvexOn_separablePotential hDual_sc, ?_, ?_⟩
  · intro w hw
    exact ⟨vecGroupLog_def G w ▸
      hasFDerivAt_separablePotential fun i ↦ hPrimal_deriv (w i) (hw i),
      vecGroupExp_vecGroupLog hleft hw⟩
  · intro y
    exact ⟨vecGroupExp_def Ginv y ▸ hasFDerivAt_separablePotential fun i ↦ hDual_deriv (y i),
      vecGroupLog_vecGroupExp hright y⟩

/-- Nonnegativity of every coordinate of `dmdStep (groupLog G) (groupExp Ginv)`. -/
theorem dmdStep_nonneg {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : 0 ≤ dmdStep (groupLog G) (groupExp Ginv) η w g i := by
  rw [dmdStep_apply, dmdCoordStep_def]; split_ifs
  · exact le_max_left 0 _
  · exact (groupExp_pos Ginv _).le

/-- Simplex preservation of `dmdNormalizedStep` when at least one coordinate of `dmdStep` is
positive. -/
theorem dmdNormalizedStep_mem_stdSimplex {n : ℕ} {logG expG : ℝ → ℝ} {η : ℝ}
    {w g : EuclideanSpace ℝ (Fin n)} (h : ∃ i, 0 < dmdStep logG expG η w g i) :
    dmdNormalizedStep logG expG η w g ∈ Optimization.stdSimplex (Fin n) := by
  rw [dmdNormalizedStep_def]; obtain ⟨i, hi⟩ := h; exact l1Normalize_mem_stdSimplex ⟨i, hi.ne'⟩

/-- When $\eta \hat{g}_i < \exp_G(w_i)$, `dmdCoordStep` selects the dual convex-link branch
$[\log_G(\exp_G(w_i) - \eta \hat{g}_i)]_+$. -/
theorem dmdCoordStep_of_lt (logG expG : ℝ → ℝ) {η w_i gHat_i : ℝ}
    (h : η * gHat_i < expG w_i) :
    dmdCoordStep logG expG η w_i gHat_i = max 0 (logG (expG w_i - η * gHat_i)) := by
  have hz : 0 < expG w_i - η * gHat_i := sub_pos.mpr h
  simp only [dmdCoordStep_def, hz, ↓reduceIte]

/-- For nonpositive centered gradient coordinates $\hat{g}_i \le 0$ and $\eta \ge 0$,
`dmdCoordStep` automatically selects the dual convex-link branch. -/
theorem dmdCoordStep_of_nonpos_grad (G Ginv : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) (w_i : ℝ)
    {gHat_i : ℝ} (hg : gHat_i ≤ 0) :
    dmdCoordStep (groupLog G) (groupExp Ginv) η w_i gHat_i =
      max 0 (groupLog G (groupExp Ginv w_i - η * gHat_i)) :=
  dmdCoordStep_of_lt _ _
    (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hη hg) (groupExp_pos Ginv w_i))

/-- **DMD hard-thresholding sparsity (zero coordinate)**: when $\log_G$ is strictly increasing on
$(0, \infty)$ with $\log_G(1) = 0$ and $z = \exp_G(w_i) - \eta \hat{g}_i > 0$, `dmdCoordStep`
equals $0$ if and only if $z \le 1$. -/
theorem dmdCoordStep_eq_zero_iff {logG expG : ℝ → ℝ} (hmono : StrictMonoOn logG (Set.Ioi 0))
    (h1 : logG 1 = 0) {η w_i gHat_i : ℝ} (hz : 0 < expG w_i - η * gHat_i) :
    dmdCoordStep logG expG η w_i gHat_i = 0 ↔ expG w_i - η * gHat_i ≤ 1 := by
  simp only [dmdCoordStep_def, hz, ↓reduceIte, max_eq_left_iff]
  rw [← h1]
  exact hmono.le_iff_le (Set.mem_Ioi.mpr hz) (Set.mem_Ioi.mpr zero_lt_one)

/-- **DMD hard-thresholding sparsity (active coordinate)**: when $\log_G$ is strictly increasing
on $(0, \infty)$ with $\log_G(1) = 0$ and $z = \exp_G(w_i) - \eta \hat{g}_i > 0$, `dmdCoordStep`
is strictly positive if and only if $1 < z$, in which case it equals $\log_G(z)$. -/
theorem dmdCoordStep_pos_iff {logG expG : ℝ → ℝ} (hmono : StrictMonoOn logG (Set.Ioi 0))
    (h1 : logG 1 = 0) {η w_i gHat_i : ℝ} (hz : 0 < expG w_i - η * gHat_i) :
    (0 < dmdCoordStep logG expG η w_i gHat_i ↔ 1 < expG w_i - η * gHat_i) ∧
      (1 < expG w_i - η * gHat_i →
        dmdCoordStep logG expG η w_i gHat_i = logG (expG w_i - η * gHat_i)) := by
  have hnn : 0 ≤ dmdCoordStep logG expG η w_i gHat_i := by
    simp only [dmdCoordStep_def, hz, ↓reduceIte]; exact le_max_left 0 _
  refine ⟨?_, fun hgt ↦ ?_⟩
  · rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, not_iff_comm, not_lt]
    exact (dmdCoordStep_eq_zero_iff hmono h1 hz).symm
  · simp only [dmdCoordStep_def, hz, ↓reduceIte]
    exact max_eq_right
      (h1 ▸ hmono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hz) hgt).le

/-- Positivity of the diagonal Riemannian metric entry for a concave group-logarithm link
$\log_G$. -/
theorem deriv_groupLog_pos {G : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hdiff : DifferentiableAt ℝ G (Real.log x)) (hG' : 0 < deriv G (Real.log x)) :
    deriv (groupLog G) x = deriv G (Real.log x) / x ∧ 0 < (deriv (groupLog G) x)⁻¹ := by
  have hd : HasDerivAt (groupLog G) (deriv G (Real.log x) * x⁻¹) x := by
    rw [funext (groupLog_def G)]; exact hdiff.hasDerivAt.comp x (Real.hasDerivAt_log hx.ne')
  rw [hd.deriv, ← div_eq_mul_inv]; exact ⟨rfl, inv_pos.mpr (div_pos hG' hx)⟩

/-- Positivity of the diagonal Riemannian metric entry for a convex group-exponential link
$\exp_{G^{-1}}$. -/
theorem deriv_groupExp_pos {Ginv : ℝ → ℝ} {y : ℝ}
    (hdiff : DifferentiableAt ℝ Ginv y) (hGinv' : 0 < deriv Ginv y) :
    deriv (groupExp Ginv) y = groupExp Ginv y * deriv Ginv y ∧
      0 < (deriv (groupExp Ginv) y)⁻¹ := by
  have hd : HasDerivAt (groupExp Ginv) (Real.exp (Ginv y) * deriv Ginv y) y := by
    rw [funext (groupExp_def Ginv)]; exact (Real.hasDerivAt_exp (Ginv y)).comp y hdiff.hasDerivAt
  rw [hd.deriv, ← groupExp_def]; exact ⟨rfl, inv_pos.mpr (mul_pos (groupExp_pos Ginv y) hGinv')⟩

/-! ### 4. Chain Group Logarithms and Tsallis–Kaniadakis Hyperbolic Limit -/

/-- **Scalar chain group logarithm identity**: `chainGroupLog links x` equals the group logarithm
generated by `chainComp links`. -/
theorem chainGroupLog_eq_groupLog_comp (links : List ((ℝ → ℝ) × (ℝ → ℝ))) (x : ℝ) :
    chainGroupLog links x = groupLog (chainComp links) x := by
  induction links with
  | nil => rw [chainGroupLog_nil, chainComp_nil, groupLog_def, id_eq]
  | cons hd tl ih =>
    rcases hd with ⟨G, Ginv⟩
    rw [chainGroupLog_cons, ih, groupLog_def G, groupExp_def, Real.log_exp,
      groupLog_def (chainComp tl), chainComp_cons, groupLog_def]
    rfl

/-- **Vector chain group logarithm lemma**: `vecChainLink links w` equals both
`vecGroupLog (chainComp links) w` and `vecLink (chainComp links) (vecLink Real.log w)`. -/
theorem vecChainLink_eq_vecGroupLog {n : ℕ} (links : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) :
    vecChainLink links w = vecGroupLog (chainComp links) w ∧
      vecChainLink links w = vecLink (chainComp links) (vecLink Real.log w) :=
  ⟨by ext i; rw [vecChainLink_apply, vecGroupLog_apply, chainGroupLog_eq_groupLog_comp],
    by ext i; rw [vecChainLink_apply, vecLink_apply, vecLink_apply,
      chainGroupLog_eq_groupLog_comp, groupLog_def]⟩

/-- **Scalar chain group exponential identity**: `chainGroupExp invLinks y` equals the group
exponential generated by `chainInvComp invLinks`. -/
theorem chainGroupExp_eq_groupExp_comp (invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))) (y : ℝ) :
    chainGroupExp invLinks y = groupExp (chainInvComp invLinks) y := by
  induction invLinks generalizing y with
  | nil => rw [chainGroupExp_nil, chainInvComp_nil, groupExp_def, id_eq]
  | cons hd tl ih =>
    rcases hd with ⟨Ginv, G⟩
    rw [chainGroupExp_cons, ih, groupExp_def (chainInvComp tl), groupLog_def G,
      groupExp_def Ginv, Real.log_exp, chainInvComp_cons, groupExp_def]
    rfl

/-- **Vector chain group exponential identity**: `vecChainInvLink invLinks w` equals
`vecGroupExp (chainInvComp invLinks) w`. -/
theorem vecChainInvLink_eq_vecGroupExp {n : ℕ} (invLinks : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) :
    vecChainInvLink invLinks w = vecGroupExp (chainInvComp invLinks) w := by
  ext i; rw [vecChainInvLink_apply, vecGroupExp_apply, chainGroupExp_eq_groupExp_comp]

/-- Left-inverse cancellation `chainInvComp invLinks (chainComp links t) = t`. -/
theorem chainInvComp_chainComp {links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))}
    (h : List.Forall₂
      (fun p q : (ℝ → ℝ) × (ℝ → ℝ) ↦
        Function.LeftInverse q.1 p.1 ∧ Function.RightInverse p.2 q.2)
      links invLinks) (t : ℝ) :
    chainInvComp invLinks (chainComp links t) = t := by
  induction h generalizing t with
  | nil => simp
  | @cons p q rest restInv hpq _ ih =>
    rcases p with ⟨G, Hinv⟩; rcases q with ⟨Ginv, H⟩; dsimp only at hpq
    simp only [chainComp_cons, chainInvComp_cons, Function.comp_apply]
    rw [hpq.1 (Hinv (chainComp rest t)), hpq.2 (chainComp rest t), ih]

/-- Right-inverse cancellation `chainComp links (chainInvComp invLinks y) = y`. -/
theorem chainComp_chainInvComp {links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))}
    (h : List.Forall₂
      (fun p q : (ℝ → ℝ) × (ℝ → ℝ) ↦
        Function.RightInverse q.1 p.1 ∧ Function.LeftInverse p.2 q.2)
      links invLinks) (y : ℝ) :
    chainComp links (chainInvComp invLinks y) = y := by
  induction h generalizing y with
  | nil => simp
  | @cons p q rest restInv hpq _ ih =>
    rcases p with ⟨G, Hinv⟩; rcases q with ⟨Ginv, H⟩; dsimp only at hpq
    simp only [chainComp_cons, chainInvComp_cons, Function.comp_apply]
    rw [ih (H (Ginv y)), hpq.2 (Ginv y), hpq.1 y]

/-- Componentwise left-inverse identity `vecChainInvLink invLinks (vecChainLink links w) = w` on
the positive orthant. -/
theorem vecChainInvLink_vecChainLink {n : ℕ} {links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))}
    (h : List.Forall₂
      (fun p q : (ℝ → ℝ) × (ℝ → ℝ) ↦
        Function.LeftInverse q.1 p.1 ∧ Function.RightInverse p.2 q.2)
      links invLinks)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    vecChainInvLink invLinks (vecChainLink links w) = w := by
  rw [(vecChainLink_eq_vecGroupLog links w).1, vecChainInvLink_eq_vecGroupExp]
  exact vecGroupExp_vecGroupLog (chainInvComp_chainComp h) hw

/-- Componentwise right-inverse identity `vecChainLink links (vecChainInvLink invLinks y) = y`. -/
theorem vecChainLink_vecChainInvLink {n : ℕ} {links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))}
    (h : List.Forall₂
      (fun p q : (ℝ → ℝ) × (ℝ → ℝ) ↦
        Function.RightInverse q.1 p.1 ∧ Function.LeftInverse p.2 q.2)
      links invLinks) (y : EuclideanSpace ℝ (Fin n)) :
    vecChainLink links (vecChainInvLink invLinks y) = y := by
  rw [(vecChainLink_eq_vecGroupLog links _).1, vecChainInvLink_eq_vecGroupExp]
  exact vecGroupLog_vecGroupExp (chainComp_chainInvComp h) y

/-- Equivalence of `chainMDStep` with `explicitMDStep` under `(chainComp, chainInvComp)`, and
simplex preservation of `chainNormalizedMDStep`. -/
theorem chainMDStep_eq_explicitMDStep {n : ℕ} (links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    chainMDStep links invLinks η w g =
      explicitMDStep (groupLog (chainComp links)) (groupExp (chainInvComp invLinks)) η w g ∧
      (0 < n → chainNormalizedMDStep links invLinks η w g ∈ Optimization.stdSimplex (Fin n)) := by
  have heq : chainMDStep links invLinks η w g =
      explicitMDStep (groupLog (chainComp links)) (groupExp (chainInvComp invLinks)) η w g := by
    ext i; rw [chainMDStep_def, explicitMDStep_apply, explicitMDStep_apply,
      chainGroupLog_eq_groupLog_comp, chainGroupExp_eq_groupExp_comp]
  refine ⟨heq, fun hn ↦ ?_⟩
  rw [chainNormalizedMDStep_def, heq]
  exact l1Normalize_mem_stdSimplex ⟨⟨0, hn⟩, by
    rw [explicitMDStep_apply]; exact (groupExp_pos (chainInvComp invLinks) _).ne'⟩

/-- The composite formal group law $\Phi(x, y) = \chi(\chi^{-1}(x) + \chi^{-1}(y))$ induced by a
chain group logarithm satisfies `InformationTheory.IsGroupCompositionLaw`. -/
theorem isGroupCompositionLaw_chainComp {links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))}
    (h : List.Forall₂
      (fun p q : (ℝ → ℝ) × (ℝ → ℝ) ↦
        Function.LeftInverse q.1 p.1 ∧ Function.RightInverse q.1 p.1 ∧
          Function.LeftInverse p.2 q.2 ∧ Function.RightInverse p.2 q.2)
      links invLinks)
    (h0 : ∀ p ∈ links, p.1 0 = 0 ∧ p.2 0 = 0) :
    IsGroupCompositionLaw
      (fun x y ↦ chainComp links (chainInvComp invLinks x + chainInvComp invLinks y)) := by
  have hzero : ∀ l : List ((ℝ → ℝ) × (ℝ → ℝ)),
      (∀ p ∈ l, p.1 0 = 0 ∧ p.2 0 = 0) → chainComp l 0 = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨G, Hinv⟩
      have hhd := hl (G, Hinv) List.mem_cons_self; dsimp only at hhd
      rw [chainComp_cons, Function.comp_apply, Function.comp_apply,
        ih (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)), hhd.2, hhd.1]
  exact isGroupCompositionLaw_of_bijective
    (chainInvComp_chainComp (h.imp fun _ _ hpq ↦ ⟨hpq.1, hpq.2.2.2⟩))
    (chainComp_chainInvComp (h.imp fun _ _ hpq ↦ ⟨hpq.2.1, hpq.2.2.1⟩))
    (hzero links h0)

/-! ### 5. Tsallis–Kaniadakis Chain Link and $q \to 1$ Hyperbolic Limit -/

private lemma kaniadakisRad_eq_exp_arsinh (κ y : ℝ) :
    Real.sqrt (1 + κ ^ 2 * y ^ 2) + κ * y = Real.exp (Real.arsinh (κ * y)) := by
  rw [Real.exp_arsinh, mul_pow, add_comm]

private lemma kaniadakisExp_eq_groupExp_kaniadakisInvGen (κ y : ℝ) :
    kaniadakisExp κ y = groupExp (kaniadakisInvGen κ) y := by
  by_cases hκ : κ = 0
  · subst hκ; simp [groupExp_def]
  · rw [kaniadakisExp_of_ne_zero hκ, groupExp_def, kaniadakisInvGen_of_ne_zero hκ,
      kaniadakisRad_eq_exp_arsinh, ← Real.exp_mul, ← div_eq_mul_inv]

private lemma kaniadakisExp_pos (κ y : ℝ) : 0 < kaniadakisExp κ y := by
  rw [kaniadakisExp_eq_groupExp_kaniadakisInvGen]; exact groupExp_pos (kaniadakisInvGen κ) y

private lemma kaniadakisLog_eq_groupLog_kaniadakisGen {κ u : ℝ} (hu : 0 < u) :
    kaniadakisLog κ u = groupLog (kaniadakisGen κ) u := by
  by_cases hκ : κ = 0
  · subst hκ; simp [groupLog_def]
  · rw [kaniadakisLog_of_ne_zero hκ, groupLog_def, kaniadakisGen_of_ne_zero hκ,
      Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hu]
    have h1 : Real.log u * κ = κ * Real.log u := mul_comm _ _
    have h2 : Real.log u * -κ = -(κ * Real.log u) := by ring
    rw [h1, h2]

private lemma kaniadakisGen_eq_sinh_div {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    kaniadakisGen κ t = Real.sinh (κ * t) / κ := by
  rw [kaniadakisGen_of_ne_zero hκ, Real.sinh_eq]; field_simp [hκ]

private lemma tsallisLog_eq_groupLog_tsallisGen {q u : ℝ} (hu : 0 < u) :
    tsallisLog q u = groupLog (tsallisGen q) u := by
  by_cases hq : q = 1
  · subst hq; simp [groupLog_def]
  · rw [tsallisLog_of_ne_one hq, groupLog_def, tsallisGen_of_ne_one hq,
      Real.rpow_def_of_pos hu, mul_comm (Real.log u) (1 - q)]

/-- Realization of `tsallisKaniadakisLink q κ` as
`chainGroupLog [(tsallisGen q, kaniadakisInvGen κ)]`, and its closed form for $q \neq 1,
\kappa \neq 0$. -/
theorem tsallisKaniadakisLink_eq_chainGroupLog (q κ x : ℝ) :
    tsallisKaniadakisLink q κ x = chainGroupLog [(tsallisGen q, kaniadakisInvGen κ)] x ∧
      (q ≠ 1 → κ ≠ 0 →
        tsallisKaniadakisLink q κ x =
          ((Real.sqrt (1 + κ ^ 2 * (Real.log x) ^ 2) + κ * Real.log x) ^ ((1 - q) / κ) - 1) /
            (1 - q)) := by
  refine ⟨?_, fun hq hκ ↦ ?_⟩
  · rw [tsallisKaniadakisLink_def, chainGroupLog_cons, chainGroupLog_nil,
      ← kaniadakisExp_eq_groupExp_kaniadakisInvGen,
      tsallisLog_eq_groupLog_tsallisGen (kaniadakisExp_pos κ (Real.log x))]
  · have hpos : 0 < Real.sqrt (1 + κ ^ 2 * (Real.log x) ^ 2) + κ * Real.log x := by
      rw [kaniadakisRad_eq_exp_arsinh]; exact Real.exp_pos _
    rw [tsallisKaniadakisLink_def, tsallisLog_of_ne_one hq, kaniadakisExp_of_ne_zero hκ,
      ← Real.rpow_mul hpos.le, inv_mul_eq_div]

/-- Left-inverse identity $f_{q,\kappa}^{(-1)}(f_{q,\kappa}(x)) = x$ on $(0, \infty)$. -/
theorem tsallisKaniadakisInvLink_tsallisKaniadakisLink (q κ : ℝ) {x : ℝ} (hx : 0 < x) :
    tsallisKaniadakisInvLink q κ (tsallisKaniadakisLink q κ x) = x := by
  rw [tsallisKaniadakisInvLink_def, tsallisKaniadakisLink_def]
  set u : ℝ := kaniadakisExp κ (Real.log x) with hu_def
  have hu : 0 < u := kaniadakisExp_pos κ (Real.log x)
  have hts : tsallisExp q (tsallisLog q u) = u := by
    by_cases hq : q = 1
    · subst hq; simp [Real.exp_log hu]
    · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      rw [tsallisLog_of_ne_one hq, tsallisExp_of_ne_one hq]
      have hinner : 1 + (1 - q) * ((u ^ (1 - q) - 1) / (1 - q)) = u ^ (1 - q) := by
        field_simp [h1q]; ring
      rw [hinner, max_eq_right (Real.rpow_pos_of_pos hu (1 - q)).le, ← Real.rpow_mul hu.le,
        mul_inv_cancel₀ h1q, Real.rpow_one]
  have hkan : kaniadakisLog κ u = Real.log x := by
    rw [kaniadakisLog_eq_groupLog_kaniadakisGen hu, hu_def]
    by_cases hκ : κ = 0
    · subst hκ; simp [groupLog_def]
    · rw [kaniadakisExp_eq_groupExp_kaniadakisInvGen, groupLog_def, groupExp_def, Real.log_exp,
        kaniadakisGen_eq_sinh_div hκ, kaniadakisInvGen_of_ne_zero hκ, mul_div_cancel₀ _ hκ,
        Real.sinh_arsinh, mul_div_cancel_left₀ _ hκ]
  rw [hts, hkan, Real.exp_log hx]

/-- Right-inverse identity $f_{q,\kappa}(f_{q,\kappa}^{(-1)}(y)) = y$ when $1 + (1 - q) y > 0$. -/
theorem tsallisKaniadakisLink_tsallisKaniadakisInvLink (q κ : ℝ) {y : ℝ}
    (hy : 0 < 1 + (1 - q) * y) :
    tsallisKaniadakisLink q κ (tsallisKaniadakisInvLink q κ y) = y := by
  rw [tsallisKaniadakisLink_def, tsallisKaniadakisInvLink_def, Real.log_exp]
  set u : ℝ := tsallisExp q y with hu_def
  have hu : 0 < u := by
    rw [hu_def]
    by_cases hq : q = 1
    · subst hq; simpa using Real.exp_pos y
    · rw [tsallisExp_of_ne_one hq, max_eq_right hy.le]; exact Real.rpow_pos_of_pos hy (1 - q)⁻¹
  have hkan : kaniadakisExp κ (kaniadakisLog κ u) = u := by
    rw [kaniadakisExp_eq_groupExp_kaniadakisInvGen, kaniadakisLog_eq_groupLog_kaniadakisGen hu]
    by_cases hκ : κ = 0
    · subst hκ; simp [groupExp_def, groupLog_def, Real.exp_log hu]
    · rw [groupExp_def, groupLog_def, kaniadakisInvGen_of_ne_zero hκ,
        kaniadakisGen_eq_sinh_div hκ, mul_div_cancel₀ _ hκ, Real.arsinh_sinh,
        mul_div_cancel_left₀ _ hκ, Real.exp_log hu]
  rw [hkan, hu_def]
  by_cases hq : q = 1
  · subst hq; simp
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [tsallisExp_of_ne_one hq, max_eq_right hy.le, tsallisLog_of_ne_one hq,
      ← Real.rpow_mul hy.le, inv_mul_cancel₀ h1q, Real.rpow_one]
    field_simp [h1q]; ring

/-- Equivalence of the Tsallis–Kaniadakis explicit mirror descent update with `chainMDStep` on the
active Tsallis domain. -/
theorem explicitMDStep_tsallisKaniadakis_eq_chainMDStep {n : ℕ} (q κ η : ℝ)
    {w g : EuclideanSpace ℝ (Fin n)}
    (hdom : ∀ i, 0 < 1 + (1 - q) * (tsallisKaniadakisLink q κ (w i) - η * centeredGrad w g i)) :
    explicitMDStep (tsallisKaniadakisLink q κ) (tsallisKaniadakisInvLink q κ) η w
        (centeredGrad w g) =
      chainMDStep [(tsallisGen q, kaniadakisInvGen κ)]
        [(fun z ↦ Real.log (tsallisExp q z), kaniadakisGen κ)] η w (centeredGrad w g) := by
  ext i
  rw [chainMDStep_def, explicitMDStep_apply, explicitMDStep_apply,
    ← (tsallisKaniadakisLink_eq_chainGroupLog q κ (w i)).1, chainGroupExp_cons,
    chainGroupExp_nil, groupExp_def]
  set y : ℝ := tsallisKaniadakisLink q κ (w i) - η * centeredGrad w g i
  have hpos : 0 < tsallisExp q y := by
    by_cases hq : q = 1
    · subst hq; simpa using Real.exp_pos y
    · rw [tsallisExp_of_ne_one hq, max_eq_right (hdom i).le]
      exact Real.rpow_pos_of_pos (hdom i) (1 - q)⁻¹
  rw [Real.exp_log hpos, ← kaniadakisLog_eq_groupLog_kaniadakisGen hpos,
    ← tsallisKaniadakisInvLink_def]

/-- Evaluation of `tsallisKaniadakisLink` at $q = 1$:
$f_{1,\kappa}(x) = \kappa^{-1} \mathrm{arsinh}(\kappa \ln x)$ for $\kappa \neq 0$. -/
theorem tsallisKaniadakisLink_one {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    tsallisKaniadakisLink 1 κ x = Real.arsinh (κ * Real.log x) / κ := by
  rw [tsallisKaniadakisLink_def, tsallisLog_one, kaniadakisExp_eq_groupExp_kaniadakisInvGen,
    groupExp_def, Real.log_exp, kaniadakisInvGen_of_ne_zero hκ]

/-- Hyperbolic $q \to 1$ limit of `tsallisKaniadakisLink q κ x`. -/
theorem tendsto_tsallisKaniadakisLink_one {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    Tendsto (fun q ↦ tsallisKaniadakisLink q κ x) (𝓝 1)
      (𝓝 (Real.arsinh (κ * Real.log x) / κ)) := by
  set u : ℝ := kaniadakisExp κ (Real.log x) with hu_def
  have hu : 0 < u := kaniadakisExp_pos κ (Real.log x)
  let ψ : ℝ → ℝ := fun s ↦ if s = 0 then Real.log u else (Real.exp (s * Real.log u) - 1) / s
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (s * Real.log u)) (Real.log u) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.log u)).exp.congr_deriv (by simp)
  have hcont_ψ : ContinuousAt ψ 0 := by
    rw [continuousAt_iff_punctured_nhds]
    change Tendsto ψ (𝓝[≠] 0) (𝓝 (if (0 : ℝ) = 0 then Real.log u else _))
    simp only [↓reduceIte]
    refine hderiv.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [ψ, Set.mem_compl_singleton_iff.mp hs, smul_eq_mul, div_eq_inv_mul]
  have hsub : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝 1) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ ↦ 1 - q) := continuous_const.sub continuous_id
    simpa only [sub_self] using (hc.continuousAt (x := (1 : ℝ))).tendsto
  have hcomp : Tendsto (fun q ↦ ψ (1 - q)) (𝓝 1) (𝓝 (Real.log u)) := by
    simpa only [Function.comp_def, ψ, ↓reduceIte] using hcont_ψ.tendsto.comp hsub
  have heq : (fun q : ℝ ↦ tsallisKaniadakisLink q κ x) = fun q ↦ ψ (1 - q) := by
    ext q; rw [tsallisKaniadakisLink_def, ← hu_def]
    by_cases hq : q = 1
    · subst hq; simp [ψ]
    · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      simp only [ψ, h1q, ↓reduceIte, tsallisLog_of_ne_one hq, Real.rpow_def_of_pos hu,
        mul_comm (Real.log u) (1 - q)]
  have hlog_u : Real.log u = Real.arsinh (κ * Real.log x) / κ := by
    rw [hu_def]
    simpa only [tsallisKaniadakisLink_def, tsallisLog_one] using tsallisKaniadakisLink_one hκ x
  rw [heq, ← hlog_u]; exact hcomp

/-- Evaluation of `tsallisKaniadakisInvLink` at $q = 1$:
$f_{1,\kappa}^{(-1)}(y) = \exp(\kappa^{-1} \sinh(\kappa y))$ for $\kappa \neq 0$. -/
theorem tsallisKaniadakisInvLink_one {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    tsallisKaniadakisInvLink 1 κ y = Real.exp (Real.sinh (κ * y) / κ) := by
  rw [tsallisKaniadakisInvLink_def, tsallisExp_one,
    kaniadakisLog_eq_groupLog_kaniadakisGen (Real.exp_pos y), groupLog_def, Real.log_exp,
    kaniadakisGen_eq_sinh_div hκ]

/-- Hyperbolic $q \to 1$ limit of `tsallisKaniadakisInvLink q κ y`. -/
theorem tendsto_tsallisKaniadakisInvLink_one {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    Tendsto (fun q ↦ tsallisKaniadakisInvLink q κ y) (𝓝 1)
      (𝓝 (Real.exp (Real.sinh (κ * y) / κ))) := by
  let φ : ℝ → ℝ := fun z ↦ if z = 0 then 1 else Real.log (1 + z) / z
  have hderiv_log : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) 1 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' (0 : ℝ))).log
      (by norm_num)).congr_deriv (by norm_num)
  have hcont_φ : ContinuousAt φ 0 := by
    rw [continuousAt_iff_punctured_nhds]
    change Tendsto φ (𝓝[≠] 0) (𝓝 (if (0 : ℝ) = 0 then 1 else _))
    simp only [↓reduceIte]
    refine hderiv_log.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [φ, Set.mem_compl_singleton_iff.mp hz, smul_eq_mul, div_eq_inv_mul]
  have hz_tend : Tendsto (fun q : ℝ ↦ (1 - q) * y) (𝓝 1) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ ↦ (1 - q) * y) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa only [sub_self, zero_mul] using (hc.continuousAt (x := (1 : ℝ))).tendsto
  have hprod_tend : Tendsto (fun q : ℝ ↦ y * φ ((1 - q) * y)) (𝓝 1) (𝓝 y) := by
    simpa only [Function.comp_def, φ, ↓reduceIte, mul_one] using
      tendsto_const_nhds.mul (hcont_φ.tendsto.comp hz_tend)
  have hexp_tend : Tendsto (fun q : ℝ ↦ tsallisExp q y) (𝓝 1) (𝓝 (Real.exp y)) := by
    have hc : Tendsto (fun q : ℝ ↦ 1 + (1 - q) * y) (𝓝 1) (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hz_tend
    refine (Real.continuous_exp.continuousAt.tendsto.comp hprod_tend).congr' ?_
    filter_upwards [hc.eventually (Ioi_mem_nhds zero_lt_one)] with q hq_pos
    simp only [Function.comp_apply]
    by_cases hq : q = 1
    · subst hq; simp [φ]
    · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      rw [tsallisExp_of_ne_one hq, max_eq_right hq_pos.le, Real.rpow_def_of_pos hq_pos]
      congr 1
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hz0 : (1 - q) * y ≠ 0 := mul_ne_zero h1q hy0
        simp only [φ, hz0, ↓reduceIte]; field_simp [h1q, hy0]
  have houter_cont : ContinuousAt (fun u : ℝ ↦ Real.exp (kaniadakisLog κ u)) (Real.exp y) := by
    have hexp_pos : (Real.exp y : ℝ) ≠ 0 := (Real.exp_pos y).ne'
    have hk_cont : ContinuousAt (kaniadakisLog κ) (Real.exp y) := by
      rw [funext (kaniadakisLog_of_ne_zero hκ)]
      exact (((Real.continuousAt_rpow_const _ κ (Or.inl hexp_pos)).sub
        (Real.continuousAt_rpow_const _ (-κ) (Or.inl hexp_pos))).div_const (2 * κ))
    exact Real.continuous_exp.continuousAt.comp hk_cont
  have hlim := houter_cont.tendsto.comp hexp_tend
  have hval := tsallisKaniadakisInvLink_one hκ y
  rw [tsallisKaniadakisInvLink_def, tsallisExp_one] at hval
  simpa only [Function.comp_def, ← tsallisKaniadakisInvLink_def, hval] using hlim

/-- Hyperbolic mirror descent update identity at $q = 1$: for $\kappa \neq 0$,
`explicitMDStep (tsallisKaniadakisLink 1 κ) (tsallisKaniadakisInvLink 1 κ) η w_t g i` equals
$\exp(\kappa^{-1} \sinh(\mathrm{arsinh}(\kappa \ln w_{t,i}) - \kappa \eta g_i))$. -/
theorem explicitMDStep_tsallisKaniadakis_one {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (η : ℝ)
    (w_t g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    explicitMDStep (tsallisKaniadakisLink 1 κ) (tsallisKaniadakisInvLink 1 κ) η w_t g i =
      Real.exp (Real.sinh (Real.arsinh (κ * Real.log (w_t i)) - κ * η * g i) / κ) := by
  rw [explicitMDStep_apply, tsallisKaniadakisLink_one hκ, tsallisKaniadakisInvLink_one hκ]
  congr 3; field_simp [hκ]

/-- Positive-part clipping representation of the unnormalized mirrorless mirror descent update
`mmdStep` via `vecPosPart`. -/
theorem mmdStep_eq_vecPosPart {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) :
    mmdStep fDeriv η w g =
      vecPosPart (WithLp.toLp 2 fun i ↦ w i - η * (fDeriv (w i))⁻¹ * g i) := by
  ext i; rw [mmdStep_apply, vecPosPart_apply]

/-- Fréchet derivative of a separable potential $F(w) = \sum_{i=1}^n h(w_i)$ with scalar
group-logarithm derivative $h'(w_i) = \log_G(w_i)$, expressed via `groupLink G w`. -/
theorem hasFDerivAt_separablePotential_groupLink {n : ℕ} {h G : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hh : ∀ i, HasDerivAt h (groupLog G (w i)) (w i)) :
    HasFDerivAt (separablePotential h) (innerSL ℝ (groupLink G w)) w := by
  rw [groupLink_def, vecGroupLog_def]; exact hasFDerivAt_separablePotential hh

/-- Explicit interior-simplex witness showing that the uncentered threshold
$\exp_G(w_i) - \eta g_i > 0$ can hold while the centered argument
$\exp_G(w_i) - \eta \nabla_i \widehat{L}(w)$ evaluated inside $\log_G$ is strictly negative. -/
theorem exists_dmd_uncentered_guard_nonpos_arg :
    ∃ w g : EuclideanSpace ℝ (Fin 2),
      w ∈ Optimization.stdSimplex (Fin 2) ∧ (∀ i, 0 < w i) ∧
        0 < groupExp id (w 0) - 1 * g 0 ∧
        groupExp id (w 0) - 1 * centeredGrad w g 0 < 0 := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -5]
  have hw_mem : w ∈ Optimization.stdSimplex (Fin 2) := by
    rw [Optimization.mem_stdSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [w], by simp [w, Fin.sum_univ_two]; norm_num⟩
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> simp [w]
  have hexp_le : Real.exp (1 / 2) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 2)) (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add] at hm; norm_num at hm; linarith
  have hinner : ⟪w, g⟫ = -2 := by simp [w, g, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  refine ⟨w, g, hw_mem, hw_pos, by simp [groupExp_def, w, g], ?_⟩
  rw [groupExp_def, id_eq, centeredGrad_apply, hinner]; simp [w, g]; linarith

private lemma tsallisKaniadakisLink_eq_tsallisGen_comp (q κ x : ℝ) :
    tsallisKaniadakisLink q κ x = tsallisGen q (kaniadakisInvGen κ (Real.log x)) := by
  rw [tsallisKaniadakisLink_def, kaniadakisExp_eq_groupExp_kaniadakisInvGen, groupExp_def]
  by_cases hq : q = 1
  · subst hq; simp
  · rw [tsallisLog_of_ne_one hq, tsallisGen_of_ne_one hq,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

private lemma hasDerivAt_kaniadakisInvGen (κ t : ℝ) :
    HasDerivAt (kaniadakisInvGen κ) (Real.sqrt (1 + κ ^ 2 * t ^ 2))⁻¹ t := by
  by_cases hκ : κ = 0
  · subst hκ; rw [funext kaniadakisInvGen_zero]; simpa using hasDerivAt_id' t
  · rw [funext (kaniadakisInvGen_of_ne_zero hκ)]
    refine ((((hasDerivAt_id' t).const_mul κ).arsinh).div_const κ).congr_deriv ?_
    simp only [smul_eq_mul, mul_one, mul_pow]; exact mul_div_cancel_right₀ _ hκ

private lemma hasDerivAt_tsallisGen (q s : ℝ) :
    HasDerivAt (tsallisGen q) (Real.exp ((1 - q) * s)) s := by
  by_cases hq : q = 1
  · subst hq; rw [funext tsallisGen_one]; simpa using hasDerivAt_id' s
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [funext (tsallisGen_of_ne_one hq)]
    refine (((((hasDerivAt_id' s).const_mul (1 - q)).exp).sub_const 1).div_const
      (1 - q)).congr_deriv (by field_simp [h1q])

private lemma hasDerivAt_tsallisKaniadakisLink (q κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tsallisKaniadakisLink q κ)
      (Real.exp ((1 - q) * kaniadakisInvGen κ (Real.log x)) *
        (Real.sqrt (1 + κ ^ 2 * (Real.log x) ^ 2))⁻¹ * x⁻¹) x := by
  rw [funext (tsallisKaniadakisLink_eq_tsallisGen_comp q κ)]
  have h1 := (hasDerivAt_tsallisGen q (kaniadakisInvGen κ (Real.log x))).comp (Real.log x)
    (hasDerivAt_kaniadakisInvGen κ (Real.log x))
  exact (h1.comp x (Real.hasDerivAt_log hx.ne')).congr_deriv (by ring)

/-- Strict monotonicity of the Tsallis–Kaniadakis chain link $f_{q,\kappa}$ on $(0, \infty)$ for
all parameters $q, \kappa \in \mathbb{R}$. -/
theorem strictMonoOn_tsallisKaniadakisLink (q κ : ℝ) :
    StrictMonoOn (tsallisKaniadakisLink q κ) (Set.Ioi 0) := by
  have hcont : ContinuousOn (tsallisKaniadakisLink q κ) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_tsallisKaniadakisLink q κ hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_tsallisKaniadakisLink q κ hx).deriv]
  have hrad : 0 < Real.sqrt (1 + κ ^ 2 * (Real.log x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr hrad)) (inv_pos.mpr hx)

/-- Strict concavity of the Tsallis–Kaniadakis chain link $f_{q,\kappa}$ on $[1, \infty)$ for
every $q > 0$ and $\kappa > 0$. -/
theorem strictConcaveOn_tsallisKaniadakisLink_Ici_one {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ) :
    StrictConcaveOn ℝ (Set.Ici 1) (tsallisKaniadakisLink q κ) := by
  let φ : ℝ → ℝ :=
    fun t ↦ (1 - q) * kaniadakisInvGen κ t - Real.log (1 + κ ^ 2 * t ^ 2) / 2 - t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      ((1 - q) * (Real.sqrt (1 + κ ^ 2 * t ^ 2))⁻¹ - κ ^ 2 * t / (1 + κ ^ 2 * t ^ 2) - 1) t := by
    intro t
    have hpos : 1 + κ ^ 2 * t ^ 2 ≠ 0 := by positivity
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + κ ^ 2 * u ^ 2) / 2)
        (κ ^ 2 * t / (1 + κ ^ 2 * t ^ 2)) t :=
      (((((hasDerivAt_pow 2 t).const_mul (κ ^ 2)).const_add 1).log hpos).div_const
        2).congr_deriv (by field_simp [hpos]; ring)
    exact (((hasDerivAt_kaniadakisInvGen κ t).const_mul (1 - q)).sub hlog).sub (hasDerivAt_id' t)
  have hφ_anti : StrictAntiOn φ (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hφ_deriv t).deriv]
    set R : ℝ := Real.sqrt (1 + κ ^ 2 * t ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_ge : 1 ≤ R := Real.sqrt_one ▸
      Real.sqrt_le_sqrt (by linarith [mul_pos (sq_pos_of_pos hκ) (sq_pos_of_pos ht)])
    have h1 : 0 < 1 - (1 - q) * R⁻¹ := by
      rw [show 1 - (1 - q) * R⁻¹ = (R - 1 + q) / R by field_simp [hR_pos.ne']; ring]
      exact div_pos (by linarith) hR_pos
    linarith [div_pos (mul_pos (sq_pos_of_pos hκ) ht) (by positivity : 0 < 1 + κ ^ 2 * t ^ 2)]
  let d : ℝ → ℝ := fun x ↦
    Real.exp ((1 - q) * kaniadakisInvGen κ (Real.log x)) *
      (Real.sqrt (1 + κ ^ 2 * (Real.log x) ^ 2))⁻¹ * x⁻¹
  have hd_eq : ∀ x > 0, d x = Real.exp (φ (Real.log x)) := fun x hx ↦ by
    have hu : 0 < 1 + κ ^ 2 * (Real.log x) ^ 2 := by positivity
    simp only [d, φ, sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← Real.log_sqrt hu.le,
      Real.exp_log (Real.sqrt_pos.mpr hu), Real.exp_log hx]
  have hd_mono : StrictMonoOn (fun x ↦ -d x) (Set.Ici 1) := fun x hx y hy hxy ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [neg_lt_neg_iff, hd_eq x hx0, hd_eq y (zero_lt_one.trans_le hy), Real.exp_lt_exp]
    exact hφ_anti (Real.log_nonneg hx) (Real.log_nonneg hy) (Real.log_lt_log hx0 hxy)
  have hsc := strictConvexOn_of_hasDerivAt_strictMonoOn (convex_Ici 1)
    (h := fun x ↦ -tsallisKaniadakisLink q κ x) (f := fun x ↦ -d x)
    (fun x hx ↦ (hasDerivAt_tsallisKaniadakisLink q κ (zero_lt_one.trans_le hx)).neg) hd_mono
  rw [← neg_neg (tsallisKaniadakisLink q κ)]; exact hsc.neg

/-- Counterexample on $(0, \infty)$: at $q = 1 / 10 > 0$ and $\kappa = 1 > 0$, the
Tsallis–Kaniadakis chain link `tsallisKaniadakisLink (1 / 10) 1` is not concave on
$(0, \infty)$. -/
theorem not_concaveOn_Ioi_tsallisKaniadakisLink :
    ¬ ConcaveOn ℝ (Set.Ioi 0) (tsallisKaniadakisLink (1 / 10) 1) := by
  intro hconc
  set f := tsallisKaniadakisLink (1 / 10) 1
  have hanti := hconc.antitoneOn_deriv fun x hx ↦
    (hasDerivAt_tsallisKaniadakisLink (1 / 10) 1 hx).differentiableAt
  have hx_pos : 0 < Real.exp (-3 / 4) := Real.exp_pos (-3 / 4)
  have hle : deriv f 1 ≤ deriv f (Real.exp (-3 / 4)) :=
    hanti hx_pos zero_lt_one (Real.exp_lt_one_iff.mpr (by norm_num)).le
  rw [(hasDerivAt_tsallisKaniadakisLink (1 / 10) 1 zero_lt_one).deriv,
    (hasDerivAt_tsallisKaniadakisLink (1 / 10) 1 hx_pos).deriv,
    Real.log_one, Real.log_exp] at hle
  have hd1 : Real.exp ((1 - 1 / 10) * kaniadakisInvGen 1 0) *
      (Real.sqrt (1 + 1 ^ 2 * (0 : ℝ) ^ 2))⁻¹ * (1 : ℝ)⁻¹ = 1 := by
    simp [kaniadakisInvGen_of_ne_zero]
  have hsqrt : Real.sqrt (1 + 1 ^ 2 * (-3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show 1 + 1 ^ 2 * (-3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  set E : ℝ := Real.exp ((1 - 1 / 10) * kaniadakisInvGen 1 (-3 / 4))
  have hE10 : E ^ 10 = (1 / 2 : ℝ) ^ 9 := by
    rw [show E ^ 10 = Real.exp ((10 : ℕ) * ((1 - 1 / 10) * kaniadakisInvGen 1 (-3 / 4))) from
      (Real.exp_nat_mul _ 10).symm]
    rw [kaniadakisInvGen_of_ne_zero one_ne_zero, one_mul,
      show (10 : ℕ) * ((1 - 1 / 10 : ℝ) * (Real.arsinh (-3 / 4) / 1)) =
        (9 : ℕ) * Real.arsinh (-3 / 4) by norm_num; ring,
      Real.exp_nat_mul, Real.exp_arsinh,
      show 1 + (-3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hE_lt : E < 5 / 9 := by
    by_contra! hge
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 9) hge 10
    rw [hE10] at hp; norm_num at hp
  have hexp_bound : (Real.exp (-3 / 4))⁻¹ < 9 / 4 := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4) by norm_num, Real.exp_neg, inv_inv]
    have h8 : Real.exp (1 / 8) ≤ 8 / 7 := by
      have hm :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 8)) (Real.exp_pos (1 / 8)).le
      rw [← Real.exp_add] at hm; norm_num at hm; linarith
    have h6 : Real.exp (3 / 4) ≤ (8 / 7 : ℝ) ^ 6 := by
      calc Real.exp (3 / 4) = Real.exp ((6 : ℕ) * (1 / 8 : ℝ)) := by norm_num
        _ = (Real.exp (1 / 8)) ^ 6 := Real.exp_nat_mul _ 6
        _ ≤ (8 / 7 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h8 6
    linarith [show (8 / 7 : ℝ) ^ 6 < 9 / 4 by norm_num]
  rw [hd1, hsqrt] at hle
  have hE_pos : 0 < E := Real.exp_pos _
  have h1 : E * (5 / 4 : ℝ)⁻¹ < (5 / 9) * (4 / 5) := by linarith
  have hprod := mul_lt_mul'' h1 hexp_bound (by positivity) (inv_nonneg.mpr hx_pos.le)
  linarith

end Papers.arxiv_2603_08651
