module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.RealAnalytic
public import Papers.arxiv_2609_23145.Linearization
public import Papers.arxiv_2609_23145.Thresholds

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Local Bifurcation from Non-Resonant Block Singularities

This module formalizes Section 5 of *"Local Bifurcations from
Single-Mode Traveling Waves in the Filamentation Equation"* (`arXiv:2609.23145`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Definition  (`IsNonresonantCritical`) and its structural projections,
  positivity, determinant transversality, and uniform tail gap;
- The real-$L^2(\mathbb{T})$ complement splitting of `Xs s`, shifted traveling-wave map
  `twMapBif`, first and second derivatives along the trivial branch, and general Fourier support
  vanishing for `cubicTrilinearOp`;
- The $2 \times 2$ symmetric adjugate trace identity linking determinant transversality to
  Crandall–Rabinowitz range transversality (`isCrandallRabinowitzAt_of_blockKernel`);
- Theorem  (`HasLocalBifurcationBranch`, `local_bifurcation_branch_of_vec`,
  `local_bifurcation_branch`): existence and local uniqueness of real-analytic bifurcating
  traveling-wave branches in $X^s \times (0, \infty)$;
- Corollary  (`nonresonant_of_not_isSquare`,
  `local_bifurcation_branch_of_not_isSquare`);
- Proposition  (`realL2InnerXs_fderiv_fderiv_cubic_eq_zero`,
  `deriv_param_eq_zero_of_branch`): vanishing of the linear parameter correction
  $\lambda'(0) = 0$;
- Concrete non-vacuity witness (`exists_nonresonant_witness_sigma_zero_k2_n1`) at
  $\omega = -1$, $\sigma = 0$, $k = 2$, $n = 1$ ($Q(2, 1, 0) = 6$ non-square) and the
  2-dimensional resonant kernel characterization (`ker_linOp_seven_zero`, `ex:k7`) at
  $\sigma = 0$, $k = 7$, $\lambda_c = -\omega / 14$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology TauCeti

namespace Papers.arxiv_2609_23145

noncomputable section

/-! ### 1. Non-Resonant Critical Values (`def:nonres`) -/

/-- A critical value $\lambda_c \in \{\lambda_-^{(n)}, \lambda_+^{(n)}\}$ is *non-resonant*
(`def:nonres`) if $\omega < 0$, $\sigma \in \{0, 1\}$, $1 \le n < k$, $\sigma < k$,
$\det M^{(q)}(\lambda_c) \ne 0$ for all $1 \le q < k$ with $q \ne n$, and
$\lambda_c \ne \lambda_\infty$. -/
def IsNonresonantCritical (ω σ : ℝ) (k n : ℕ) (lam_c : ℝ) : Prop :=
  ω < 0 ∧ σ ∈ ({0, 1} : Set ℝ) ∧ 1 ≤ n ∧ n < k ∧ σ < (k : ℝ) ∧
    lam_c ∈ ({lambdaMinus ω σ k n, lambdaPlus ω σ k n} : Set ℝ) ∧
    (∀ q : ℕ, 1 ≤ q → q < k → q ≠ n → (blockMatrix ω σ k q lam_c).det ≠ 0) ∧
    lam_c ≠ lambdaInf ω σ k

theorem IsNonresonantCritical_def (ω σ : ℝ) (k n : ℕ) (lam_c : ℝ) :
    IsNonresonantCritical ω σ k n lam_c =
      (ω < 0 ∧ σ ∈ ({0, 1} : Set ℝ) ∧ 1 ≤ n ∧ n < k ∧ σ < (k : ℝ) ∧
        lam_c ∈ ({lambdaMinus ω σ k n, lambdaPlus ω σ k n} : Set ℝ) ∧
        (∀ q : ℕ, 1 ≤ q → q < k → q ≠ n → (blockMatrix ω σ k q lam_c).det ≠ 0) ∧
        lam_c ≠ lambdaInf ω σ k) := (rfl)

@[simp]
theorem isNonresonantCritical_iff {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ} :
    IsNonresonantCritical ω σ k n lam_c ↔
      ω < 0 ∧ σ ∈ ({0, 1} : Set ℝ) ∧ 1 ≤ n ∧ n < k ∧ σ < (k : ℝ) ∧
        lam_c ∈ ({lambdaMinus ω σ k n, lambdaPlus ω σ k n} : Set ℝ) ∧
        (∀ q : ℕ, 1 ≤ q → q < k → q ≠ n → (blockMatrix ω σ k q lam_c).det ≠ 0) ∧
        lam_c ≠ lambdaInf ω σ k := Iff.rfl

namespace IsNonresonantCritical

variable {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ}

theorem omega_neg (h : IsNonresonantCritical ω σ k n lam_c) : ω < 0 := h.1

theorem sigma_mem (h : IsNonresonantCritical ω σ k n lam_c) : σ ∈ ({0, 1} : Set ℝ) := h.2.1

theorem one_le_n (h : IsNonresonantCritical ω σ k n lam_c) : 1 ≤ n := h.2.2.1

theorem n_lt_k (h : IsNonresonantCritical ω σ k n lam_c) : n < k := h.2.2.2.1

theorem one_le_k (h : IsNonresonantCritical ω σ k n lam_c) : 1 ≤ k := by
  have := h.one_le_n; have := h.n_lt_k; omega

theorem sigma_lt_k (h : IsNonresonantCritical ω σ k n lam_c) : σ < (k : ℝ) := h.2.2.2.2.1

theorem k_ne_sigma (h : IsNonresonantCritical ω σ k n lam_c) : (k : ℝ) ≠ σ :=
  h.sigma_lt_k.ne'

theorem mem_roots (h : IsNonresonantCritical ω σ k n lam_c) :
    lam_c ∈ ({lambdaMinus ω σ k n, lambdaPlus ω σ k n} : Set ℝ) := h.2.2.2.2.2.1

theorem det_ne_zero (h : IsNonresonantCritical ω σ k n lam_c) {q : ℕ} (hq : 1 ≤ q)
    (hqk : q < k) (hqn : q ≠ n) : (blockMatrix ω σ k q lam_c).det ≠ 0 :=
  h.2.2.2.2.2.2.1 q hq hqk hqn

theorem ne_lambdaInf (h : IsNonresonantCritical ω σ k n lam_c) :
    lam_c ≠ lambdaInf ω σ k := h.2.2.2.2.2.2.2

theorem pos (h : IsNonresonantCritical ω σ k n lam_c) : 0 < lam_c := by
  rcases h.mem_roots with rfl | rfl
  · exact lambdaMinus_pos h.omega_neg h.sigma_mem h.one_le_n h.n_lt_k
  · exact lambdaPlus_pos h.omega_neg h.sigma_mem h.one_le_n h.n_lt_k

theorem det_blockMatrix_eq_zero (h : IsNonresonantCritical ω σ k n lam_c) :
    (blockMatrix ω σ k n lam_c).det = 0 := by
  rcases h.mem_roots with rfl | rfl
  · exact det_blockMatrix_lambdaMinus h.sigma_mem h.one_le_n h.n_lt_k
  · exact det_blockMatrix_lambdaPlus h.sigma_mem h.one_le_n h.n_lt_k

theorem deriv_det_blockMatrix_ne_zero (h : IsNonresonantCritical ω σ k n lam_c) :
    _root_.deriv (fun lam ↦ (blockMatrix ω σ k n lam).det) lam_c ≠ 0 := by
  rcases h.mem_roots with rfl | rfl
  · exact deriv_det_blockMatrix_lambdaMinus_ne_zero h.omega_neg h.sigma_mem h.one_le_n h.n_lt_k
  · exact deriv_det_blockMatrix_lambdaPlus_ne_zero h.omega_neg h.sigma_mem h.one_le_n h.n_lt_k

theorem exists_tailGap (h : IsNonresonantCritical ω σ k n lam_c) :
    ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r → γ ≤ |tailSymbol ω σ k r lam_c| := by
  refine exists_tailGap_of_mem_roots h.omega_neg h.sigma_mem h.one_le_n h.n_lt_k h.sigma_lt_k
    h.mem_roots ?_
  rintro ⟨rfl, rfl, hσ1, rfl⟩
  have heq : lambdaInf ω 1 2 = lambdaPlus ω 1 2 1 :=
    (lambdaInf_eq_lambdaPlus_iff h.omega_neg (by simp) (by omega) (by omega)
      (by norm_num)).mpr ⟨rfl, rfl, rfl⟩
  exact h.ne_lambdaInf (hσ1 ▸ heq.symm)

end IsNonresonantCritical

/-! ### 2. Real-$L^2$ Complement, Shifted Map, and Cubic Support -/

/-- Parameter-first view $(\lambda, \Phi) \mapsto \mathcal{F}(\Phi, \lambda)$ of the
traveling-wave map on $\mathbb{R} \times X^s$ for bifurcation analysis. -/
def twMapBif {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) : ℝ × Xs s → Xs s :=
  fun q ↦ travelingWaveMap hs ω σ k q.2 q.1

theorem twMapBif_def {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) :
    twMapBif hs ω σ k = fun q ↦ travelingWaveMap hs ω σ k q.2 q.1 := (rfl)

@[simp]
theorem twMapBif_apply {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (q : ℝ × Xs s) :
    twMapBif hs ω σ k q = travelingWaveMap hs ω σ k q.2 q.1 := (rfl)

theorem analyticAt_twMapBif {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) (k : ℕ) (p : ℝ × Xs s) :
    AnalyticAt ℝ (twMapBif hs ω σ k) p := by
  rw [twMapBif_def]
  exact (analyticAt_travelingWaveMap hs ω σ k (p.2, p.1)).comp_of_eq
    (analyticAt_snd.prod analyticAt_fst) rfl

/-- Closedness of the real-$L^2$ orthogonal hyperplane
$\ker \langle \cdot, v \rangle_{\mathbb{R}}$ in $X^s$. -/
theorem isClosed_ker_realL2DualXs {s : ℝ} (hs0 : 0 ≤ s) (v : Xs s) :
    IsClosed (LinearMap.ker (realL2DualXs hs0 v : Xs s →ₗ[ℝ] ℝ) : Set (Xs s)) :=
  isClosed_eq (realL2DualXs hs0 v).continuous continuous_const

/-- Topological direct-sum complement $X^s = \mathrm{span}_{\mathbb{R}}\{v\} \oplus
\ker \langle \cdot, v \rangle_{\mathbb{R}}$ for any nonzero $v \in X^s$. -/
theorem isCompl_span_ker_realL2DualXs {s : ℝ} (hs0 : 0 ≤ s) {v : Xs s} (hv : v ≠ 0) :
    IsCompl (Submodule.span ℝ {v}) (LinearMap.ker (realL2DualXs hs0 v : Xs s →ₗ[ℝ] ℝ)) := by
  let φ : Xs s →L[ℝ] ℝ := realL2DualXs hs0 v
  have hφ : 0 < φ v := realL2DualXs_self_pos hs0 hv
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
    have hcx : φ (c • v) = 0 := hx.2
    rw [map_smul, smul_eq_mul, mul_eq_zero] at hcx
    rw [hcx.resolve_right hφ.ne', zero_smul]
  · rw [Submodule.eq_top_iff']
    intro x
    refine Submodule.mem_sup.mpr ⟨(φ x / φ v) • v, ?_, x - (φ x / φ v) • v, ?_, by abel⟩
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · change φ (x - (φ x / φ v) • v) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ.ne', sub_self]

/-- Analyticity and spatial derivative formulas for the branch-shifted map
$\mathscr{F}(\lambda, v) := \mathcal{F}(\Phi_0(\lambda) + v, \lambda)$ at $(\lambda_c, 0)$. -/
theorem deriv_spatialFDeriv_shifted_twMap {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {lam_c : ℝ} (hlam : 0 < lam_c) :
    let Fshift : ℝ × Xs s → Xs s := fun q ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2)
    AnalyticAt ℝ Fshift (lam_c, 0) ∧
      spatialFDeriv (𝕜 := ℝ) Fshift 0 lam_c = linOp hs ω σ k hk lam_c ∧
      _root_.deriv (spatialFDeriv (𝕜 := ℝ) Fshift 0) lam_c = linOpDeriv hs σ k hk := by
  intro Fshift
  have hF_an : ∀ {lam : ℝ}, 0 < lam → AnalyticAt ℝ Fshift (lam, 0) := fun {lam} hlam' ↦ by
    refine (analyticAt_twMapBif hs ω σ k (lam, trivialWave s k hk lam + 0)).comp_of_eq ?_ rfl
    exact analyticAt_fst.prod
      (((analyticAt_trivialWave s k hk hlam').comp analyticAt_fst).add analyticAt_snd)
  have hsp_ev : spatialFDeriv (𝕜 := ℝ) Fshift 0 =ᶠ[𝓝 lam_c] linOp hs ω σ k hk := by
    filter_upwards [Ioi_mem_nhds hlam] with lam hlam'
    have hdiff : DifferentiableAt ℝ Fshift (lam, 0) := (hF_an hlam').differentiableAt
    rw [← fderiv_timeSlice hdiff]
    exact fderiv_shiftedMap_spatial hs ω σ hk hlam'.le
  refine ⟨hF_an hlam, hsp_ev.self_of_nhds, ?_⟩
  rw [hsp_ev.deriv_eq, linOp_continuousLinear_deriv]

/-- Second spatial Fréchet derivative of the shifted traveling-wave map at $(\lambda_c, 0)$
along $(0, v)$:
$D^2_v \mathscr{F}(\lambda_c, 0)[v, v] = -D^2_\Phi \mathcal{C}_\sigma(\Phi_0)[v, v]$. -/
theorem fderiv_fderiv_shifted_twMap {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {lam_c : ℝ} (hlam : 0 < lam_c) (v : Xs s) :
    let Fshift : ℝ × Xs s → Xs s := fun q ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2)
    let ek := modeXs s k (by exact_mod_cast hk)
    let A := Real.sqrt lam_c
    fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (0, v) (0, v) =
      (-2 * A) • (cubicTrilinearXs hs σ v v ek +
        cubicTrilinearXs hs σ v ek v + cubicTrilinearXs hs σ ek v v) := by
  intro Fshift ek A
  have hF_an : AnalyticAt ℝ Fshift (lam_c, 0) :=
    (deriv_spatialFDeriv_shifted_twMap hs ω σ hk hlam).1
  have hF_c2 : ContDiffAt ℝ 2 Fshift (lam_c, 0) := hF_an.contDiffAt.of_le le_top
  let η : ℝ → ℝ × Xs s := fun t ↦ (lam_c, 0) + t • ((0 : ℝ), v)
  have hη_c2 : ContDiffAt ℝ 2 η 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := Fshift) (γ := η) (t := 0)
    (by simpa [η] using hF_c2) hη_c2
  have hη0 : η 0 = (lam_c, 0) := by simp [η]
  have hdη : _root_.deriv η 0 = ((0 : ℝ), v) :=
    congrFun (TauCeti.deriv_const_add_smul (𝕜 := ℝ) (lam_c, (0 : Xs s)) ((0 : ℝ), v)) 0
  have hd2η : iteratedDeriv 2 η 0 = 0 :=
    congrFun (TauCeti.iteratedDeriv_two_const_add_smul (𝕜 := ℝ) (lam_c, (0 : Xs s))
      ((0 : ℝ), v)) 0
  rw [hη0, hdη, hd2η, map_zero, add_zero] at hcomp
  let Φ₀ : Xs s := trivialWave s k hk lam_c
  have hΦ₀ : Φ₀ = A • ek := trivialWave_def s k hk lam_c
  let c₀ : Xs s := (-waveSpeed ω σ k lam_c) • Φ₀ + ω • lambdaInvXs s Φ₀ -
    cubicTrilinearXs hs σ Φ₀ Φ₀ Φ₀
  let c₁ : Xs s := (-waveSpeed ω σ k lam_c) • v + ω • lambdaInvXs s v -
    (cubicTrilinearXs hs σ v Φ₀ Φ₀ + cubicTrilinearXs hs σ Φ₀ v Φ₀ +
      cubicTrilinearXs hs σ Φ₀ Φ₀ v)
  let c₂ : Xs s := (-A) • (cubicTrilinearXs hs σ v v ek +
    cubicTrilinearXs hs σ v ek v + cubicTrilinearXs hs σ ek v v)
  let c₃ : Xs s := -cubicTrilinearXs hs σ v v v
  have hpoly : Fshift ∘ η = fun t : ℝ ↦ c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ := by
    funext t
    simp only [Function.comp_apply, Fshift, η, Prod.smul_mk, smul_eq_mul, mul_zero,
      Prod.mk_add_mk, add_zero, zero_add, twMapBif_apply]
    change travelingWaveMap hs ω σ k (Φ₀ + t • v) lam_c = _
    rw [travelingWaveMap_def, cubicOpXs_def]
    simp only [map_add, add_apply, map_smul, smul_apply]
    have hc2_eq : -(cubicTrilinearXs hs σ v v Φ₀ + cubicTrilinearXs hs σ v Φ₀ v +
        cubicTrilinearXs hs σ Φ₀ v v) = c₂ := by
      simp only [c₂, hΦ₀, map_smul, smul_apply]
      rw [← smul_add, ← smul_add, neg_smul]
    rw [← hc2_eq]
    simp only [c₀, c₁, c₃, smul_add, smul_sub, smul_smul, smul_neg]
    ring_nf
    abel
  have hd1_poly : _root_.deriv (fun t : ℝ ↦ c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃) =
      fun t : ℝ ↦ c₁ + (2 * t) • c₂ + (3 * t ^ 2) • c₃ := by
    funext t
    have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 t := hasDerivAt_const t c₀
    have h1 : HasDerivAt (fun x : ℝ ↦ x • c₁) c₁ t := by
      simpa using (hasDerivAt_id t).smul_const c₁
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 • c₂) ((2 * t) • c₂) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).smul_const c₂
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 • c₃) ((3 * t ^ 2) • c₃) t := by
      simpa using (hasDerivAt_pow 3 t).smul_const c₃
    simpa [add_assoc] using (((h0.fun_add h1).fun_add h2).fun_add h3).deriv
  have hd2_poly : iteratedDeriv 2 (Fshift ∘ η) 0 = (2 : ℝ) • c₂ := by
    rw [hpoly, iteratedDeriv_succ, iteratedDeriv_one, hd1_poly]
    have h1' : HasDerivAt (fun _ : ℝ ↦ c₁) (0 : Xs s) 0 := hasDerivAt_const 0 c₁
    have h2' : HasDerivAt (fun t : ℝ ↦ (2 * t) • c₂) ((2 : ℝ) • c₂) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const c₂
    have h3' : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 2) • c₃) (0 : Xs s) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).smul_const c₃
    simpa using ((h1'.fun_add h2').fun_add h3').deriv
  rw [← hcomp, hd2_poly]
  simp only [c₂, smul_smul]
  ring_nf

/-- General Fourier support vanishing helper for `cubicTrilinearOp` at frequency $m \ge 1$. -/
theorem coeff_cubicTrilinearOp_eq_zero_of_forall_ne {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ)
    {f g h : CircleSobolev s ℂ} (hf : f ∈ HPlus s) (hg : g ∈ HPlus s) (hh : h ∈ HPlus s)
    {m : ℤ} (hm : 1 ≤ m)
    (hsupp : ∀ i j l : ℤ, 1 ≤ i → 1 ≤ j → 1 ≤ l → m = i - j + l →
      f.coeff i = 0 ∨ g.coeff j = 0 ∨ h.coeff l = 0) :
    (cubicTrilinearOp hs σ f g h).coeff m = 0 := by
  rw [coeff_cubicTrilinearOp_apply hs σ hf hg hh hm]
  refine (tsum_congr fun p ↦ ?_).trans tsum_zero
  split_ifs with hl
  · rcases hsupp p.1.1 p.2.1 (m - p.1.1 + p.2.1) p.1.2 p.2.2 hl (by ring) with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  · rfl

/-! ### 3. Adjugate Trace Identity and Crandall–Rabinowitz Transversality -/

/-- Exact $2 \times 2$ rank-one symmetric matrix entry identities in terms of a unit kernel
vector $v \in \mathbb{R}^2$. -/
theorem symm_fin_two_entries_of_mulVec_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) {v : Fin 2 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hker : M.mulVec v = 0) :
    M 1 1 = (M 0 0 + M 1 1) * v 0 ^ 2 ∧
      -M 0 1 = (M 0 0 + M 1 1) * v 0 * v 1 ∧
      M 0 0 = (M 0 0 + M 1 1) * v 1 ^ 2 := by
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hSymm 0) 1
  have h0 : M 0 0 * v 0 + M 0 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hker 0
  have h1 : M 0 1 * v 0 + M 1 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] using congr_fun hker 1
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -M 1 1 * hv + v 1 * h1 - v 0 * h0
  · linear_combination M 0 1 * hv - v 0 * h1 - v 1 * h0
  · linear_combination -M 0 0 * hv + v 0 * h0 - v 1 * h1

/-- Exact $2 \times 2$ symmetric adjugate trace identity connecting $\partial_\lambda \det M$
to the Rayleigh quotient $\langle M' v, v \rangle_{\mathbb{R}^2}$ along a unit kernel vector. -/
theorem symm_fin_two_adjugate_trace_identity {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (hSymm' : M'.IsSymm) {v : Fin 2 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hker : M.mulVec v = 0) :
    M' 0 0 * M 1 1 + M 0 0 * M' 1 1 - 2 * M 0 1 * M' 0 1 =
      (M 0 0 + M 1 1) * (M'.mulVec v ⬝ᵥ v) := by
  obtain ⟨e11, e01, e00⟩ := symm_fin_two_entries_of_mulVec_eq_zero hSymm hv hker
  have h10' : M' 1 0 = M' 0 1 := by simpa using congr_fun (congr_fun hSymm' 0) 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h10']
  linear_combination M' 0 0 * e11 + M' 1 1 * e00 + 2 * M' 0 1 * e01

private lemma realL2InnerXs_blockVec_eq {s : ℝ} (hs0 : 0 ≤ s) {k n : ℕ} (hn : 1 ≤ n)
    (hnk : n < k) (u v : Fin 2 → ℝ) :
    let e_n := modeXs s n (by exact_mod_cast hn)
    let e_p := modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
    realL2InnerXs hs0 (u 0 • e_n + u 1 • e_p) (v 0 • e_n + v 1 • e_p) = u ⬝ᵥ v := by
  have hnp : (n : ℤ) ≠ ((2 * k - n : ℕ) : ℤ) := by omega
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, realL2InnerXs_apply, coe_modeXs, realL2Inner_modeVec, hnp, hnp.symm, ↓reduceIte,
    dotProduct, Fin.sum_univ_two, Fin.isValue]
  ring

private def blockMatrixDeriv (σ : ℝ) (k n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => (k : ℝ) - 2 * n + σ
  | 0, 1 => -((n : ℝ) - σ)
  | 1, 0 => -((n : ℝ) - σ)
  | 1, 1 => -((k : ℝ) - σ)

private lemma isSymm_blockMatrixDeriv (σ : ℝ) (k n : ℕ) :
    (blockMatrixDeriv σ k n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma deriv_det_blockMatrix_eq_adjugate (ω σ : ℝ) (k n : ℕ) (lam : ℝ) :
    let M := blockMatrix ω σ k n lam
    let M' := blockMatrixDeriv σ k n
    _root_.deriv (fun t ↦ (blockMatrix ω σ k n t).det) lam =
      M' 0 0 * M 1 1 + M 0 0 * M' 1 1 - 2 * M 0 1 * M' 0 1 := by
  intro M M'
  have hdet_eq : (fun t ↦ (blockMatrix ω σ k n t).det) = fun t ↦
      blockMatrix ω σ k n t 0 0 * blockMatrix ω σ k n t 1 1 -
        blockMatrix ω σ k n t 0 1 * blockMatrix ω σ k n t 1 0 := by
    ext t; exact Matrix.det_fin_two _
  have hd00 : HasDerivAt (fun t ↦ blockMatrix ω σ k n t 0 0) (M' 0 0) lam := by
    simp only [blockMatrix_00]
    simpa [M', blockMatrixDeriv] using
      ((hasDerivAt_id lam).mul_const ((k : ℝ) - 2 * n + σ)).const_add (OmegaSymbol ω k n)
  have hd01 : HasDerivAt (fun t ↦ blockMatrix ω σ k n t 0 1) (M' 0 1) lam := by
    simp only [blockMatrix_01]
    simpa [M', blockMatrixDeriv] using ((hasDerivAt_id lam).neg).mul_const ((n : ℝ) - σ)
  have hd10 : HasDerivAt (fun t ↦ blockMatrix ω σ k n t 1 0) (M' 1 0) lam := by
    simp only [blockMatrix_10]
    simpa [M', blockMatrixDeriv] using ((hasDerivAt_id lam).neg).mul_const ((n : ℝ) - σ)
  have hd11 : HasDerivAt (fun t ↦ blockMatrix ω σ k n t 1 1) (M' 1 1) lam := by
    simp only [blockMatrix_11]
    simpa [M', blockMatrixDeriv] using
      ((hasDerivAt_id lam).mul_const ((k : ℝ) - σ)).const_sub
        (OmegaSymbol ω k (2 * k - n : ℕ))
  have hd_det : HasDerivAt (fun t ↦ (blockMatrix ω σ k n t).det)
      ((M' 0 0 * M 1 1 + M 0 0 * M' 1 1) - (M' 0 1 * M 1 0 + M 0 1 * M' 1 0)) lam := by
    rw [hdet_eq]; exact (hd00.fun_mul hd11).fun_sub (hd01.fun_mul hd10)
  have hM10 : M 1 0 = M 0 1 := congr_fun (congr_fun (isSymm_blockMatrix ω σ k n lam) 0) 1
  have hM10' : M' 1 0 = M' 0 1 := rfl
  rw [hd_det.deriv, hM10, hM10']
  ring

private lemma linOpDeriv_blockVec {s : ℝ} (hs : 3 / 2 < s) (σ : ℝ) {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hnk : n < k) (vVec : Fin 2 → ℝ) :
    let e_n := modeXs s n (by exact_mod_cast hn)
    let e_p := modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
    let M' := blockMatrixDeriv σ k n
    linOpDeriv hs σ k hk (vVec 0 • e_n + vVec 1 • e_p) =
      (M'.mulVec vVec 0) • e_n + (M'.mulVec vVec 1) • e_p := by
  intro e_n e_p M'
  rw [map_add, map_smul, map_smul, linOpDeriv_modeXs_block_low hs σ hk hn hnk,
    linOpDeriv_modeXs_block_high hs σ hk hn hnk]
  simp only [M', blockMatrixDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, smul_add, smul_smul, add_smul]
  module

/-- Exact identity $\partial_\lambda \det M^{(n)}(\lambda_c) = \mathrm{tr}\,M^{(n)}(\lambda_c)
\langle L'(\lambda_c) v^*, v^* \rangle_{\mathbb{R}}$ for a normalized two-mode kernel vector
$v^*$ of $M^{(n)}(\lambda_c)$. -/
theorem deriv_det_blockMatrix_eq_trace_mul_realL2DualXs {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hnk : n < k) (lam_c : ℝ) (vVec : Fin 2 → ℝ)
    (hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1)
    (hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0) :
    let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hn) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
    _root_.deriv (fun lam ↦ (blockMatrix ω σ k n lam).det) lam_c =
      (blockMatrix ω σ k n lam_c 0 0 + blockMatrix ω σ k n lam_c 1 1) *
        realL2DualXs (by linarith) vStar (linOpDeriv hs σ k hk vStar) := by
  intro vStar
  have hinner : realL2DualXs (by linarith) vStar (linOpDeriv hs σ k hk vStar) =
      (blockMatrixDeriv σ k n).mulVec vVec ⬝ᵥ vVec := by
    rw [realL2DualXs_apply, linOpDeriv_blockVec hs σ hk hn hnk vVec]
    exact realL2InnerXs_blockVec_eq (by linarith) hn hnk _ _
  rw [hinner, deriv_det_blockMatrix_eq_adjugate]
  exact symm_fin_two_adjugate_trace_identity (isSymm_blockMatrix ω σ k n lam_c)
    (isSymm_blockMatrixDeriv σ k n) hv_unit hv_ker

/-- Transversality $\langle L'(\lambda_c) v^*, v^* \rangle_{\mathbb{R}} \ne 0$ for any
normalized kernel vector $v^*$ at a non-resonant critical value $\lambda_c$. -/
theorem realL2DualXs_linOpDeriv_blockVec_ne_zero {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} {k n : ℕ}
    {lam_c : ℝ} (hnonres : IsNonresonantCritical ω σ k n lam_c) (vVec : Fin 2 → ℝ)
    (hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1)
    (hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0) :
    let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hnonres.one_le_n) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
        (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
          1 ≤ 2 * k - n))
    realL2DualXs (by linarith) vStar (linOpDeriv hs σ k hnonres.one_le_k vStar) ≠ 0 := by
  intro vStar hzero
  have hmul := deriv_det_blockMatrix_eq_trace_mul_realL2DualXs hs ω σ hnonres.one_le_k
    hnonres.one_le_n hnonres.n_lt_k lam_c vVec hv_unit hv_ker
  dsimp only at hmul
  rw [hzero, mul_zero] at hmul
  exact hnonres.deriv_det_blockMatrix_ne_zero hmul

private lemma ker_span_of_unit_blockKernel {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ}
    (hnonres : IsNonresonantCritical ω σ k n lam_c) (vVec : Fin 2 → ℝ)
    (hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1)
    (hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0) :
    vVec ≠ 0 ∧
      ∀ w : Fin 2 → ℝ, (blockMatrix ω σ k n lam_c).mulVec w = 0 → ∃ c : ℝ, w = c • vVec := by
  have hv_ne : vVec ≠ 0 := fun h0 ↦ by simp [h0] at hv_unit
  obtain ⟨v₀, hv₀_ne, -, hv₀_span⟩ := exists_ker_vec_blockMatrix hnonres.one_le_n hnonres.n_lt_k
    hnonres.pos hnonres.det_blockMatrix_eq_zero
  obtain ⟨c₀, hc₀⟩ := hv₀_span vVec hv_ker
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hv_ne (by simp [hc₀, h0])
  refine ⟨hv_ne, fun w hw ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv₀_span w hw
  exact ⟨c / c₀, by rw [hc, hc₀, smul_smul, div_mul_cancel₀ _ hc₀_ne]⟩

/-- Verification of `Bifurcation.IsCrandallRabinowitzAt` for the branch-shifted traveling-wave
map at $(\lambda_c, 0)$ along any normalized two-mode kernel vector $v^*$ of a non-resonant
critical value $\lambda_c$. -/
theorem isCrandallRabinowitzAt_of_blockKernel {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} {k n : ℕ}
    {lam_c : ℝ} (hnonres : IsNonresonantCritical ω σ k n lam_c) (vVec : Fin 2 → ℝ)
    (hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1)
    (hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0) :
    let hk := hnonres.one_le_k
    let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hnonres.one_le_n) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
        (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
          1 ≤ 2 * k - n))
    Bifurcation.IsCrandallRabinowitzAt
      (fun q : ℝ × Xs s ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2))
      lam_c vStar := by
  intro hk vStar
  obtain ⟨hv_ne, hv_span⟩ := ker_span_of_unit_blockKernel hnonres vVec hv_unit hv_ker
  have hfred := fredholm_of_blockSingular hs ω σ hk hnonres.pos hnonres.k_ne_sigma
    hnonres.one_le_n hnonres.n_lt_k vVec hv_ne hv_ker hv_span
    (fun _ hq hqk hqn ↦ hnonres.det_ne_zero hq hqk hqn) hnonres.exists_tailGap
  obtain ⟨hvStar_ne, hker, -, hrange_Yc, hYc_eq, -⟩ := hfred
  obtain ⟨hF_an, hsp, hdsp⟩ := deriv_spatialFDeriv_shifted_twMap hs ω σ hk hnonres.pos
  have htriv : ∀ᶠ lam in 𝓝 lam_c,
      twMapBif hs ω σ k (lam, trivialWave s k hk lam + 0) = 0 := by
    filter_upwards [Ioi_mem_nhds hnonres.pos] with lam hlam'
    rw [add_zero, twMapBif_apply]
    exact travelingWaveMap_trivialWave hs ω σ hk hlam'
  refine Bifurcation.IsCrandallRabinowitzAt.of_continuousLinear_dual
    (hF_an.contDiffAt.of_le le_top) htriv hvStar_ne (by rw [hsp]; exact hker)
    (ℓ := realL2DualXs (by linarith) vStar) (by rw [hsp, hrange_Yc, hYc_eq]) ?_
  rw [hdsp]
  exact realL2DualXs_linOpDeriv_blockVec_ne_zero hs hnonres vVec hv_unit hv_ker

/-! ### 4. Local Bifurcation Theorem (`thm:main`) and Square Corollary (`cor:square`) -/

/-- Support vanishing on `{n, 2 * k - n}ᶜ` for a two-mode vector. -/
private lemma coeff_blockVec_eq_zero_of_ne {s : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k)
    (vVec : Fin 2 → ℝ) {r : ℤ} (hrn : r ≠ (n : ℤ))
    (hrp : r ≠ ((2 * k - n : ℕ) : ℤ)) :
    ((vVec 0 • modeXs s n (by exact_mod_cast hn) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
        (by exact_mod_cast (by omega : 1 ≤ 2 * k - n)) : Xs s) :
      CircleSobolev s ℂ).coeff r = 0 := by
  simp [hrn, hrp]

/-- **Vanishing of the cubic quadratic-form pairing** (`prop:lambda-prime`, Eq.
`\eqref{eq:quadratic-pairing}`): for any $v^*$ supported on $\{n, 2k - n\}$ ($1 \le n < k$),
$\langle D_\Phi^2 \mathcal{C}_\sigma(\Phi_0)[v^*, v^*], v^* \rangle_{\mathbb{R}} = 0$. -/
theorem realL2InnerXs_fderiv_fderiv_cubic_eq_zero {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) {lam_c : ℝ} (hlam : 0 < lam_c) {vStar : Xs s}
    (hsupp : ∀ r : ℤ, r ≠ (n : ℤ) → r ≠ ((2 * k - n : ℕ) : ℤ) →
      (vStar : CircleSobolev s ℂ).coeff r = 0) :
    let hk : 1 ≤ k := by omega
    let Fshift : ℝ × Xs s → Xs s := fun q ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2)
    realL2InnerXs (by linarith)
      (fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (0, vStar) (0, vStar)) vStar = 0 := by
  intro hk Fshift
  rw [fderiv_fderiv_shifted_twMap hs ω σ hk hlam vStar]
  have hs0 : 0 ≤ s := by linarith
  let ek := modeXs s k (by exact_mod_cast hk)
  let Qsum := cubicTrilinearXs hs σ vStar vStar ek +
    cubicTrilinearXs hs σ vStar ek vStar + cubicTrilinearXs hs σ ek vStar vStar
  have hv_mem : (vStar : CircleSobolev s ℂ) ∈ HPlus s := mem_HPlus_of_mem_Xs vStar.2
  have hek_mem : (ek : CircleSobolev s ℂ) ∈ HPlus s := mem_HPlus_of_mem_Xs ek.2
  have hQ_zero : ∀ {m : ℤ}, (m = (n : ℤ) ∨ m = ((2 * k - n : ℕ) : ℤ)) →
      (Qsum : CircleSobolev s ℂ).coeff m = 0 := by
    intro m hm
    have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
    have hdisj : ∀ a b c : ℤ, a = (n : ℤ) ∨ a = ((2 * k - n : ℕ) : ℤ) →
        b = (n : ℤ) ∨ b = ((2 * k - n : ℕ) : ℤ) → c = (k : ℤ) →
        m ≠ a - b + c ∧ m ≠ a - c + b ∧ m ≠ c - a + b := by
      intro a b c ha hb hc
      rcases hm with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        subst hc <;> refine ⟨by omega, by omega, by omega⟩
    have h1 : (cubicTrilinearOp hs σ vStar.1 vStar.1 ek.1).coeff m = 0 := by
      refine coeff_cubicTrilinearOp_eq_zero_of_forall_ne hs σ hv_mem hv_mem hek_mem hm1
        fun i j l _ _ _ hm_eq ↦ ?_
      by_contra hne; push Not at hne
      have hi : i = (n : ℤ) ∨ i = ((2 * k - n : ℕ) : ℤ) := by
        by_contra h'; apply hne.1; exact hsupp i (fun h ↦ h' (.inl h)) (fun h ↦ h' (.inr h))
      have hj : j = (n : ℤ) ∨ j = ((2 * k - n : ℕ) : ℤ) := by
        by_contra h'; apply hne.2.1; exact hsupp j (fun h ↦ h' (.inl h)) (fun h ↦ h' (.inr h))
      have hl : l = (k : ℤ) := by
        by_contra h'; apply hne.2.2; simp [ek, h']
      exact (hdisj i j l hi hj hl).1 hm_eq
    have h2 : (cubicTrilinearOp hs σ vStar.1 ek.1 vStar.1).coeff m = 0 := by
      refine coeff_cubicTrilinearOp_eq_zero_of_forall_ne hs σ hv_mem hek_mem hv_mem hm1
        fun i j l _ _ _ hm_eq ↦ ?_
      by_contra hne; push Not at hne
      have hi : i = (n : ℤ) ∨ i = ((2 * k - n : ℕ) : ℤ) := by
        by_contra h'; apply hne.1; exact hsupp i (fun h ↦ h' (.inl h)) (fun h ↦ h' (.inr h))
      have hj : j = (k : ℤ) := by
        by_contra h'; apply hne.2.1; simp [ek, h']
      have hl : l = (n : ℤ) ∨ l = ((2 * k - n : ℕ) : ℤ) := by
        by_contra h'; apply hne.2.2; exact hsupp l (fun h ↦ h' (.inl h)) (fun h ↦ h' (.inr h))
      exact (hdisj i l j hi hl hj).2.1 hm_eq
    have h3 : (cubicTrilinearOp hs σ ek.1 vStar.1 vStar.1).coeff m = 0 := by
      refine coeff_cubicTrilinearOp_eq_zero_of_forall_ne hs σ hek_mem hv_mem hv_mem hm1
        fun i j l _ _ _ hm_eq ↦ ?_
      by_contra hne; push Not at hne
      have hi : i = (k : ℤ) := by
        by_contra h'; apply hne.1; simp [ek, h']
      have hj : j = (n : ℤ) ∨ j = ((2 * k - n : ℕ) : ℤ) := by
        by_contra h'; apply hne.2.1; exact hsupp j (fun h ↦ h' (.inl h)) (fun h ↦ h' (.inr h))
      have hl : l = (n : ℤ) ∨ l = ((2 * k - n : ℕ) : ℤ) := by
        by_contra h'; apply hne.2.2; exact hsupp l (fun h ↦ h' (.inl h)) (fun h ↦ h' (.inr h))
      exact (hdisj j l i hj hl hi).2.2 hm_eq
    simp only [Qsum, Submodule.coe_add, CircleSobolev.coeff_add, Pi.add_apply,
      coe_cubicTrilinearXs]
    rw [h1, h2, h3, zero_add, zero_add]
  rw [map_smul, smul_apply, smul_eq_mul, realL2InnerXs_apply,
    realL2Inner_eq_tsum_Xs hs0 Qsum.2 vStar.2]
  have htsum : (∑' m : ℤ, ((Qsum : CircleSobolev s ℂ).coeff m).re *
      ((vStar : CircleSobolev s ℂ).coeff m).re) = 0 := by
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    by_cases hmn : m = (n : ℤ)
    · rw [hQ_zero (Or.inl hmn)]; simp
    · by_cases hmp : m = ((2 * k - n : ℕ) : ℤ)
      · rw [hQ_zero (Or.inr hmp)]; simp
      · rw [hsupp m hmn hmp]; simp
  rw [htsum, mul_zero]

/-- Two-mode specialization of `realL2InnerXs_fderiv_fderiv_cubic_eq_zero`. -/
theorem realL2InnerXs_fderiv_fderiv_cubic_blockVec_eq_zero {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) {lam_c : ℝ} (hlam : 0 < lam_c) (vVec : Fin 2 → ℝ) :
    let hk : 1 ≤ k := by omega
    let Fshift : ℝ × Xs s → Xs s := fun q ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2)
    let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hn) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
    realL2InnerXs (by linarith)
      (fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (0, vStar) (0, vStar)) vStar = 0 :=
  realL2InnerXs_fderiv_fderiv_cubic_eq_zero hs ω σ hn hnk hlam
    (fun _ hrn hrp ↦ coeff_blockVec_eq_zero_of_ne hn hnk vVec hrn hrp)

/-- **Local bifurcation theorem (`thm:main`)** specialized to a chosen normalized kernel vector
`vVec` of the singular block $M^{(n)}(\lambda_c)$. -/
theorem local_bifurcation_branch_of_vec {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} {k n : ℕ}
    {lam_c : ℝ} (hnonres : IsNonresonantCritical ω σ k n lam_c) (vVec : Fin 2 → ℝ)
    (hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1)
    (hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0) :
    let hk := hnonres.one_le_k
    let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hnonres.one_le_n) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
        (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
          1 ≤ 2 * k - n))
    realL2InnerXs (by linarith) vStar vStar = 1 ∧
      LinearMap.ker (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk) lam_c ∧
      ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
        (lam_c, trivialWave s k hk lam_c) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
        ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
          AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
          AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
          (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
          lamCurve 0 = lam_c ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
          (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) vStar = 0) ∧
          (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
          (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
            trivialWave s k hk (lamCurve α) + α • vStar + wCurve α ≠
              trivialWave s k hk (lamCurve α)) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
            travelingWaveMap hs ω σ k
              (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            waveSpeed ω σ k (lamCurve α) = ω / (k : ℝ) - lamCurve α * ((k : ℝ) - σ)) ∧
          {q ∈ W | travelingWaveMap hs ω σ k q.2 q.1 = 0} =
            {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
              (fun α : ℝ ↦ (lamCurve α,
                trivialWave s k hk (lamCurve α) + α • vStar + wCurve α)) '' Ioo (-α₀) α₀ := by
  intro hk vStar
  have hs0 : 0 ≤ s := by linarith
  have hv_norm1 : realL2InnerXs hs0 vStar vStar = 1 :=
    (realL2InnerXs_blockVec_eq hs0 hnonres.one_le_n hnonres.n_lt_k vVec vVec).trans
      (by simpa [dotProduct, Fin.sum_univ_two, sq] using hv_unit)
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm1
  obtain ⟨hv_ne, hv_span⟩ := ker_span_of_unit_blockKernel hnonres vVec hv_unit hv_ker
  have hfred := fredholm_of_blockSingular hs ω σ hk hnonres.pos hnonres.k_ne_sigma
    hnonres.one_le_n hnonres.n_lt_k vVec hv_ne hv_ker hv_span
    (fun _ hq hqk hqn ↦ hnonres.det_ne_zero hq hqk hqn) hnonres.exists_tailGap
  obtain ⟨-, hker_Lc, -, hrange_Yc, hYc_eq, -⟩ := hfred
  have hCR := isCrandallRabinowitzAt_of_blockKernel hs hnonres vVec hv_unit hv_ker
  let Z : Submodule ℝ (Xs s) := LinearMap.ker (realL2DualXs hs0 vStar : Xs s →ₗ[ℝ] ℝ)
  have hZ_cl : IsClosed (Z : Set (Xs s)) := isClosed_ker_realL2DualXs hs0 vStar
  have hZ_compl : IsCompl (Submodule.span ℝ {vStar}) Z :=
    isCompl_span_ker_realL2DualXs hs0 hvStar_ne
  have hF_an : AnalyticAt ℝ (twMapBif hs ω σ k) (lam_c, trivialWave s k hk lam_c) :=
    analyticAt_twMapBif hs ω σ k _
  have hγ_an : AnalyticAt ℝ (trivialWave s k hk) lam_c :=
    analyticAt_trivialWave s k hk hnonres.pos
  have hγ_sol : ∀ᶠ lam in 𝓝 lam_c,
      twMapBif hs ω σ k (lam, trivialWave s k hk lam) = 0 := by
    filter_upwards [Ioi_mem_nhds hnonres.pos] with lam hlam'
    exact travelingWaveMap_trivialWave hs ω σ hk hlam'
  obtain ⟨α₁, hα₁, W₁, hW₁_open, hmemW₁, lamCurve, zCurve, hlam_an, -, hw_an, hlam0, -,
      ⟨C, hC, hquad⟩, hne_dir, hbr₁, hbif, hset₁, hderiv_formula⟩ :=
    Bifurcation.exists_analyticOnNhd_crandallRabinowitz_along hF_an hγ_an hγ_sol hCR
      hZ_cl hZ_compl
  let wCurve : ℝ → Xs s := fun α ↦ α • (zCurve α : Xs s)
  have hsp := (deriv_spatialFDeriv_shifted_twMap hs ω σ hk hnonres.pos).2.1
  have hd_lam0 : _root_.deriv lamCurve 0 = 0 := by
    have hker_dual : LinearMap.ker (realL2DualXs hs0 vStar : Xs s →ₗ[ℝ] ℝ) =
        (spatialFDeriv (𝕜 := ℝ)
          (fun q : ℝ × Xs s ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2))
          0 lam_c).range := by
      rw [hsp, hrange_Yc, hYc_eq]
    rw [hderiv_formula (realL2DualXs hs0 vStar) hker_dual, realL2DualXs_apply,
      realL2InnerXs_fderiv_fderiv_cubic_blockVec_eq_zero hs ω σ hnonres.one_le_n hnonres.n_lt_k
        hnonres.pos vVec,
      neg_zero, zero_div]
  have hw_orth : ∀ α, realL2InnerXs hs0 (wCurve α) vStar = 0 := fun α ↦ by
    have hzZ : realL2DualXs hs0 vStar (zCurve α : Xs s) = 0 := (zCurve α).2
    rw [realL2DualXs_apply] at hzZ
    simp only [wCurve, map_smul, smul_apply, smul_eq_mul, hzZ, mul_zero]
  have hlam_pos_nhds : ∀ᶠ α in 𝓝 (0 : ℝ), 0 < lamCurve α :=
    ((hlam_an.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hα₁, hα₁⟩)).eventually (lt_mem_nhds
        (by rw [hlam0]; exact hnonres.pos)))
  obtain ⟨α₀, hα₀, hα₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hα₁, hα₁⟩) hlam_pos_nhds)
  have hIoo_sub : Ioo (-α₀) α₀ ⊆ Ioo (-α₁) α₁ := fun α hα ↦
    (hα₀_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])).1
  have hlam_pos : ∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α := fun α hα ↦
    (hα₀_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])).2
  let φ : ℝ × Xs s → ℝ := fun q ↦ realL2DualXs hs0 vStar (q.2 - trivialWave s k hk q.1)
  have hW_pos_open : IsOpen (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) :=
    hW₁_open.inter (isOpen_Ioi.preimage continuous_fst)
  have hcont_φ : ContinuousOn φ (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) := by
    have h1 : ContinuousOn (fun q : ℝ × Xs s ↦ q.2 - trivialWave s k hk q.1)
        (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) := by
      refine continuousOn_snd.sub ?_
      refine ContinuousOn.comp (t := Ioi (0 : ℝ)) ?_ continuousOn_fst (fun _ hq ↦ hq.2)
      intro lam hlam'
      exact (analyticAt_trivialWave s k hk hlam').continuousAt.continuousWithinAt
    exact (realL2DualXs hs0 vStar).continuous.continuousOn.comp h1 (fun _ _ ↦ Set.mem_univ _)
  let W : Set (ℝ × Xs s) := (W₁ ∩ {q : ℝ × Xs s | 0 < q.1}) ∩ {q | φ q ∈ Ioo (-α₀) α₀}
  have hW_open : IsOpen W := hcont_φ.isOpen_inter_preimage hW_pos_open isOpen_Ioo
  have hmemW : (lam_c, trivialWave s k hk lam_c) ∈ W := by
    refine ⟨⟨hmemW₁, hnonres.pos⟩, ?_⟩
    change φ (lam_c, trivialWave s k hk lam_c) ∈ Ioo (-α₀) α₀
    simp only [φ, sub_self, map_zero]
    exact ⟨neg_neg_of_pos hα₀, hα₀⟩
  have hφ_curve (α : ℝ) : φ (lamCurve α,
      trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) = α := by
    have hdiff : trivialWave s k hk (lamCurve α) + α • vStar + wCurve α -
        trivialWave s k hk (lamCurve α) = α • vStar + wCurve α := by abel
    change realL2DualXs hs0 vStar (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α -
        trivialWave s k hk (lamCurve α)) = α
    rw [hdiff, map_add, map_smul, smul_eq_mul, realL2DualXs_apply, realL2DualXs_apply,
      hv_norm1, hw_orth α, mul_one, add_zero]
  have hbr : ∀ α ∈ Ioo (-α₀) α₀,
      (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
      travelingWaveMap hs ω σ k
        (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0 := by
    intro α hα
    have h1 := hbr₁ α (hIoo_sub hα)
    refine ⟨⟨⟨h1.1, hlam_pos α hα⟩, ?_⟩, h1.2⟩
    change φ _ ∈ Ioo (-α₀) α₀
    rw [hφ_curve α]
    exact hα
  refine ⟨hv_norm1, hker_Lc, hbif, α₀, hα₀, W, hW_open, hmemW, fun q hq ↦ hq.1.2,
    lamCurve, wCurve, hlam_an.mono hIoo_sub, hw_an.mono hIoo_sub, hlam_pos, hlam0,
    by simp [wCurve], hd_lam0, fun α _ ↦ hw_orth α,
    ⟨C, hC, fun α hα ↦ hquad α (hIoo_sub hα)⟩, ?_, hbr,
    fun α _ ↦ waveSpeed_def ω σ k (lamCurve α), ?_⟩
  · intro α hα hne0 heq
    have h0 : α • vStar + wCurve α = 0 := by
      have h' := congrArg (fun u : Xs s ↦ u - trivialWave s k hk (lamCurve α)) heq
      simpa [add_assoc] using h'
    exact hne_dir α (hIoo_sub hα) hne0 h0
  · ext ⟨a, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hqW, hF0⟩
      have hmem₁ : (a, y) ∈ {q ∈ W₁ | twMapBif hs ω σ k q = 0} := ⟨hqW.1.1, hF0⟩
      rw [hset₁] at hmem₁
      rcases hmem₁ with ⟨_, hy⟩ | ⟨α, -, hpair⟩
      · exact Or.inl ⟨hqW, hy⟩
      · have hα_in : α ∈ Ioo (-α₀) α₀ := by
          have hφ_eq := congrArg φ hpair
          rw [hφ_curve α] at hφ_eq
          exact hφ_eq ▸ hqW.2
        exact Or.inr ⟨α, hα_in, hpair⟩
    · rintro (⟨hqW, hy⟩ | ⟨α, hα, hpair⟩)
      · exact ⟨hqW, hy ▸ travelingWaveMap_trivialWave hs ω σ hk hqW.1.2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact hbr α hα

/-- Conclusion predicate of Theorem  at a critical value $\lambda_c$: a
normalized two-mode kernel vector $v^*$, $\ker L(\lambda_c) = \mathrm{span}_{\mathbb{R}}\{v^*\}$,
`IsBifurcationPointAlong`, real-analytic curves $(\lambda(\alpha), w(\alpha))$ on
$(-\alpha_0, \alpha_0)$ with $\lambda(0) = \lambda_c$, $w(0) = 0$, $\lambda'(0) = 0$,
orthogonality $\langle w(\alpha), v^* \rangle_{\mathbb{R}} = 0$, quadratic bound
$\|w(\alpha)\| \le C\alpha^2$, nontriviality away from $0$, wave-speed formula, and local
zero-set exhaustiveness in an open neighborhood $W \subseteq (0, \infty) \times X^s$. -/
def HasLocalBifurcationBranch {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hnk : n < k) (lam_c : ℝ) : Prop :=
  ∃ vVec : Fin 2 → ℝ, vVec 0 ^ 2 + vVec 1 ^ 2 = 1 ∧
    (blockMatrix ω σ k n lam_c).mulVec vVec = 0 ∧
    let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hn) +
      vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ) (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
    realL2InnerXs (by linarith) vStar vStar = 1 ∧
      LinearMap.ker (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk) lam_c ∧
      ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
        (lam_c, trivialWave s k hk lam_c) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
        ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
          AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
          AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
          (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
          lamCurve 0 = lam_c ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
          (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) vStar = 0) ∧
          (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
          (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
            trivialWave s k hk (lamCurve α) + α • vStar + wCurve α ≠
              trivialWave s k hk (lamCurve α)) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
            travelingWaveMap hs ω σ k
              (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0) ∧
          (∀ α ∈ Ioo (-α₀) α₀,
            waveSpeed ω σ k (lamCurve α) = ω / (k : ℝ) - lamCurve α * ((k : ℝ) - σ)) ∧
          {q ∈ W | travelingWaveMap hs ω σ k q.2 q.1 = 0} =
            {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
              (fun α : ℝ ↦ (lamCurve α,
                trivialWave s k hk (lamCurve α) + α • vStar + wCurve α)) '' Ioo (-α₀) α₀

theorem HasLocalBifurcationBranch_def {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hnk : n < k) (lam_c : ℝ) :
    HasLocalBifurcationBranch hs ω σ hk hn hnk lam_c =
      (∃ vVec : Fin 2 → ℝ, vVec 0 ^ 2 + vVec 1 ^ 2 = 1 ∧
        (blockMatrix ω σ k n lam_c).mulVec vVec = 0 ∧
        let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hn) +
          vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
            (by exact_mod_cast (by omega : 1 ≤ 2 * k - n))
        realL2InnerXs (by linarith) vStar vStar = 1 ∧
          LinearMap.ker (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
          Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk) lam_c ∧
          ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
            (lam_c, trivialWave s k hk lam_c) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
            ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
              AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
              AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
              (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
              lamCurve 0 = lam_c ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
              (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) vStar = 0) ∧
              (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
              (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
                trivialWave s k hk (lamCurve α) + α • vStar + wCurve α ≠
                  trivialWave s k hk (lamCurve α)) ∧
              (∀ α ∈ Ioo (-α₀) α₀,
                (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
                travelingWaveMap hs ω σ k
                  (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0) ∧
              (∀ α ∈ Ioo (-α₀) α₀,
                waveSpeed ω σ k (lamCurve α) = ω / (k : ℝ) - lamCurve α * ((k : ℝ) - σ)) ∧
              {q ∈ W | travelingWaveMap hs ω σ k q.2 q.1 = 0} =
                {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
                  (fun α : ℝ ↦ (lamCurve α,
                    trivialWave s k hk (lamCurve α) + α • vStar + wCurve α)) ''
                    Ioo (-α₀) α₀) :=
  (rfl)

/-- **Local bifurcation theorem (`thm:main`)**: at any non-resonant critical value $\lambda_c$,
$(\lambda_c, \Phi_0(\lambda_c))$ is a local bifurcation point in $(0, \infty) \times X^s$ with a
unique local real-analytic bifurcating curve parametrized by amplitude $|\alpha| < \alpha_0$,
tangent to a normalized two-mode kernel vector $v^*$, with $\lambda'(0) = 0$ and
$w(\alpha) = O_{X^s}(\alpha^2)$. -/
theorem local_bifurcation_branch {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ}
    (hnonres : IsNonresonantCritical ω σ k n lam_c) :
    let hk := hnonres.one_le_k
    ∃ vVec : Fin 2 → ℝ, vVec 0 ^ 2 + vVec 1 ^ 2 = 1 ∧
      (blockMatrix ω σ k n lam_c).mulVec vVec = 0 ∧
      let vStar : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hnonres.one_le_n) +
        vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
          (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
            1 ≤ 2 * k - n))
      realL2InnerXs (by linarith) vStar vStar = 1 ∧
        LinearMap.ker (linOp hs ω σ k hk lam_c : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {vStar} ∧
        Bifurcation.IsBifurcationPointAlong (twMapBif hs ω σ k) (trivialWave s k hk) lam_c ∧
        ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × Xs s), IsOpen W ∧
          (lam_c, trivialWave s k hk lam_c) ∈ W ∧ (∀ q ∈ W, 0 < q.1) ∧
          ∃ (lamCurve : ℝ → ℝ) (wCurve : ℝ → Xs s),
            AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
            AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀) ∧
            (∀ α ∈ Ioo (-α₀) α₀, 0 < lamCurve α) ∧
            lamCurve 0 = lam_c ∧ wCurve 0 = 0 ∧ _root_.deriv lamCurve 0 = 0 ∧
            (∀ α ∈ Ioo (-α₀) α₀, realL2InnerXs (by linarith) (wCurve α) vStar = 0) ∧
            (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2) ∧
            (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 →
              trivialWave s k hk (lamCurve α) + α • vStar + wCurve α ≠
                trivialWave s k hk (lamCurve α)) ∧
            (∀ α ∈ Ioo (-α₀) α₀,
              (lamCurve α, trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) ∈ W ∧
              travelingWaveMap hs ω σ k
                (trivialWave s k hk (lamCurve α) + α • vStar + wCurve α) (lamCurve α) = 0) ∧
            (∀ α ∈ Ioo (-α₀) α₀,
              waveSpeed ω σ k (lamCurve α) = ω / (k : ℝ) - lamCurve α * ((k : ℝ) - σ)) ∧
            {q ∈ W | travelingWaveMap hs ω σ k q.2 q.1 = 0} =
              {q ∈ W | q.2 = trivialWave s k hk q.1} ∪
                (fun α : ℝ ↦ (lamCurve α,
                  trivialWave s k hk (lamCurve α) + α • vStar + wCurve α)) '' Ioo (-α₀) α₀ := by
  obtain ⟨v₀, hv₀_ne, hv₀_ker, -⟩ := exists_ker_vec_blockMatrix hnonres.one_le_n hnonres.n_lt_k
    hnonres.pos hnonres.det_blockMatrix_eq_zero
  have hsq_pos : 0 < v₀ 0 ^ 2 + v₀ 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : v₀ 0 = 0 := by nlinarith
    have h1 : v₀ 1 = 0 := by nlinarith
    exact hv₀_ne (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
  let nr : ℝ := Real.sqrt (v₀ 0 ^ 2 + v₀ 1 ^ 2)
  have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hsq_pos
  have hnr_sq : nr ^ 2 = v₀ 0 ^ 2 + v₀ 1 ^ 2 := Real.sq_sqrt hsq_pos.le
  let vVec : Fin 2 → ℝ := nr⁻¹ • v₀
  have hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1 := by
    dsimp only [vVec, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, mul_pow, ← mul_add, ← hnr_sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hnr_pos.ne')]
  have hv_ker : (blockMatrix ω σ k n lam_c).mulVec vVec = 0 := by
    dsimp only [vVec]
    rw [Matrix.mulVec_smul, hv₀_ker, smul_zero]
  exact ⟨vVec, hv_unit, hv_ker, local_bifurcation_branch_of_vec hs hnonres vVec hv_unit hv_ker⟩

/-- **Non-square sufficient condition (`cor:square`)**: if $\omega < 0$, $\sigma \in \{0, 1\}$,
$1 \le n < k$, $\sigma < k$, and $Q(k, n, \sigma)$ is not a perfect square in $\mathbb{Z}$, then
both $\lambda_-^{(n)}$ and $\lambda_+^{(n)}$ are non-resonant critical values. -/
theorem nonresonant_of_not_isSquare {ω : ℝ} {σ : ℤ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℤ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℤ))
    (hnsq : ¬ IsSquare (polyDetQInt (k : ℤ) (n : ℤ) σ)) :
    IsNonresonantCritical ω (σ : ℝ) k n (lambdaMinus ω (σ : ℝ) k n) ∧
      IsNonresonantCritical ω (σ : ℝ) k n (lambdaPlus ω (σ : ℝ) k n) := by
  have hσr : (σ : ℝ) ∈ ({0, 1} : Set ℝ) := by rcases hσ with rfl | rfl <;> simp
  have hkσr : (σ : ℝ) < (k : ℝ) := by exact_mod_cast hkσ
  have hdet_minus : ∀ q : ℕ, 1 ≤ q → q < k → q ≠ n →
      (blockMatrix ω (σ : ℝ) k q (lambdaMinus ω (σ : ℝ) k n)).det ≠ 0 := fun q hq hqk hqn ↦
    det_blockMatrix_ne_zero_of_not_isSquare_polyDetQInt hω hσ hn hnk hkσ hnsq hq hqk hqn
      (Or.inl rfl)
  have hdet_plus : ∀ q : ℕ, 1 ≤ q → q < k → q ≠ n →
      (blockMatrix ω (σ : ℝ) k q (lambdaPlus ω (σ : ℝ) k n)).det ≠ 0 := fun q hq hqk hqn ↦
    det_blockMatrix_ne_zero_of_not_isSquare_polyDetQInt hω hσ hn hnk hkσ hnsq hq hqk hqn
      (Or.inr rfl)
  have hne_minus : lambdaMinus ω (σ : ℝ) k n ≠ lambdaInf ω (σ : ℝ) k := by
    have hord := lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus hω hσr hn hnk hkσr
      (le_refl (2 * k))
    linarith
  have hne_plus : lambdaPlus ω (σ : ℝ) k n ≠ lambdaInf ω (σ : ℝ) k := by
    intro heq
    obtain ⟨rfl, rfl, hσ1⟩ :=
      (lambdaInf_eq_lambdaPlus_iff hω hσr hn hnk hkσr).mp heq.symm
    have hσz : σ = 1 := by exact_mod_cast hσ1
    subst hσz
    apply hnsq
    refine ⟨1, ?_⟩
    rw [polyDetQInt_def]
    norm_num
  exact ⟨⟨hω, hσr, hn, hnk, hkσr, Or.inl rfl, hdet_minus, hne_minus⟩,
    ⟨hω, hσr, hn, hnk, hkσr, Or.inr rfl, hdet_plus, hne_plus⟩⟩

/-- Application of Theorem  (`HasLocalBifurcationBranch`) at both critical
values $\lambda_\pm^{(n)}$ when $Q(k, n, \sigma)$ is not a perfect square (`cor:square`). -/
theorem local_bifurcation_branch_of_not_isSquare {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} {σ : ℤ}
    {k n : ℕ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℤ)) (hn : 1 ≤ n) (hnk : n < k)
    (hkσ : σ < (k : ℤ)) (hnsq : ¬ IsSquare (polyDetQInt (k : ℤ) (n : ℤ) σ)) :
    HasLocalBifurcationBranch hs ω (σ : ℝ) (by omega) hn hnk (lambdaMinus ω (σ : ℝ) k n) ∧
      HasLocalBifurcationBranch hs ω (σ : ℝ) (by omega) hn hnk (lambdaPlus ω (σ : ℝ) k n) := by
  have hnr := nonresonant_of_not_isSquare hω hσ hn hnk hkσ hnsq
  exact ⟨local_bifurcation_branch hs hnr.1, local_bifurcation_branch hs hnr.2⟩

/-! ### 5. Vanishing of the Linear Parameter Correction (`prop:lambda-prime`) & Witness -/

/-- A function bounded by $C \alpha^2$ near $0$ vanishes at $0$ and has derivative $0$ at $0$. -/
theorem hasDerivAt_zero_of_norm_le_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C : ℝ} (hbd : ∀ᶠ α in 𝓝 (0 : ℝ), ‖f α‖ ≤ C * α ^ 2) :
    f 0 = 0 ∧ HasDerivAt f 0 0 := by
  have hf0 : f 0 = 0 := by
    have h0 := hbd.self_of_nhds
    norm_num at h0
    exact h0
  refine ⟨hf0, hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [hbd, Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hM_pos)] with x hx hball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
  rw [zero_add, hf0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs]
  have hCx : C * x ^ 2 ≤ M * |x| * |x| := by
    rw [← sq_abs x, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (mul_nonneg (abs_nonneg x) (abs_nonneg x))
  have hMx : M * |x| ≤ c := by
    have hlt := (lt_div_iff₀ hM_pos).mp hball
    rw [mul_comm]
    exact hlt.le
  calc ‖f x‖ ≤ C * x ^ 2 := hx
    _ ≤ M * |x| * |x| := hCx
    _ ≤ c * |x| := mul_le_mul_of_nonneg_right hMx (abs_nonneg x)

/-- **Vanishing of the linear parameter correction** (`prop:lambda-prime`): for *any* $C^2$
bifurcating curve $(\lambda(\alpha), \Phi_0(\lambda(\alpha)) + \alpha v^* + w(\alpha))$ tangent
to a nonzero kernel vector $v^* \in \ker L(\lambda_c)$ at a non-resonant critical value
$\lambda_c$, one has $\lambda'(0) = 0$. -/
theorem deriv_param_eq_zero_of_branch {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ}
    (hnonres : IsNonresonantCritical ω σ k n lam_c) {vStar : Xs s} (hv_ne : vStar ≠ 0)
    (hv_ker : linOp hs ω σ k hnonres.one_le_k lam_c vStar = 0)
    {lamCurve : ℝ → ℝ} {wCurve : ℝ → Xs s}
    (hlam_c2 : ContDiffAt ℝ 2 lamCurve 0) (hw_c2 : ContDiffAt ℝ 2 wCurve 0)
    (hlam0 : lamCurve 0 = lam_c) (hw0 : wCurve 0 = 0) (hw_d0 : HasDerivAt wCurve 0 0)
    (hsol : ∀ᶠ α in 𝓝 (0 : ℝ),
      travelingWaveMap hs ω σ k
        (trivialWave s k hnonres.one_le_k (lamCurve α) + α • vStar + wCurve α)
        (lamCurve α) = 0) :
    _root_.deriv lamCurve 0 = 0 := by
  let hk : 1 ≤ k := hnonres.one_le_k
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨v₀, hv₀_ne, hv₀_ker, hv₀_span⟩ := exists_ker_vec_blockMatrix hnonres.one_le_n
    hnonres.n_lt_k hnonres.pos hnonres.det_blockMatrix_eq_zero
  have hsq_pos : 0 < v₀ 0 ^ 2 + v₀ 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : v₀ 0 = 0 := by nlinarith
    have h1 : v₀ 1 = 0 := by nlinarith
    exact hv₀_ne (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
  let nr : ℝ := Real.sqrt (v₀ 0 ^ 2 + v₀ 1 ^ 2)
  have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hsq_pos
  let vVec : Fin 2 → ℝ := nr⁻¹ • v₀
  have hv_unit : vVec 0 ^ 2 + vVec 1 ^ 2 = 1 := by
    dsimp only [vVec, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, mul_pow, ← mul_add, ← Real.sq_sqrt hsq_pos.le, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hnr_pos.ne')]
  have hv_ker_vec : (blockMatrix ω σ k n lam_c).mulVec vVec = 0 := by
    dsimp only [vVec]; rw [Matrix.mulVec_smul, hv₀_ker, smul_zero]
  obtain ⟨-, hv_span⟩ := ker_span_of_unit_blockKernel hnonres vVec hv_unit hv_ker_vec
  have hv_ne_vec : vVec ≠ 0 := fun h0 ↦ by simp [h0] at hv_unit
  have hfred := fredholm_of_blockSingular hs ω σ hk hnonres.pos hnonres.k_ne_sigma
    hnonres.one_le_n hnonres.n_lt_k vVec hv_ne_vec hv_ker_vec hv_span
    (fun _ hq hqk hqn ↦ hnonres.det_ne_zero hq hqk hqn) hnonres.exists_tailGap
  let v₀Star : Xs s := vVec 0 • modeXs s n (by exact_mod_cast hnonres.one_le_n) +
    vVec 1 • modeXs s ((2 * k - n : ℕ) : ℤ)
      (by exact_mod_cast (by have := hnonres.one_le_n; have := hnonres.n_lt_k; omega :
        1 ≤ 2 * k - n))
  have hv_mem_span : vStar ∈ Submodule.span ℝ {v₀Star} := by
    rw [← hfred.2.1, LinearMap.mem_ker]
    exact hv_ker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem_span
  have hc_ne : c ≠ 0 := fun h0 ↦ hv_ne (by rw [← hc, h0, zero_smul])
  have hsupp : ∀ r : ℤ, r ≠ (n : ℤ) → r ≠ ((2 * k - n : ℕ) : ℤ) →
      (vStar : CircleSobolev s ℂ).coeff r = 0 := fun r hrn hrp ↦ by
    rw [← hc, Submodule.coe_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul,
      coeff_blockVec_eq_zero_of_ne hnonres.one_le_n hnonres.n_lt_k vVec hrn hrp, mul_zero]
  have htrans_ne : realL2InnerXs hs0 (linOpDeriv hs σ k hk vStar) vStar ≠ 0 := by
    have heq : realL2InnerXs hs0 (linOpDeriv hs σ k hk vStar) vStar =
        c ^ 2 * realL2DualXs hs0 v₀Star (linOpDeriv hs σ k hk v₀Star) := by
      rw [← hc]
      simp only [map_smul, smul_apply, smul_eq_mul, realL2DualXs_apply]
      ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 hc_ne)
      (realL2DualXs_linOpDeriv_blockVec_ne_zero hs hnonres vVec hv_unit hv_ker_vec)
  let Fshift : ℝ × Xs s → Xs s :=
    fun q ↦ twMapBif hs ω σ k (q.1, trivialWave s k hk q.1 + q.2)
  obtain ⟨hF_an, hsp, hdsp⟩ := deriv_spatialFDeriv_shifted_twMap hs ω σ hk hnonres.pos
  have hF_c2 : ContDiffAt ℝ 2 Fshift (lam_c, 0) := hF_an.contDiffAt.of_le le_top
  let γ : ℝ → ℝ × Xs s := fun α ↦ (lamCurve α, α • vStar + wCurve α)
  have hγ_c2 : ContDiffAt ℝ 2 γ 0 :=
    hlam_c2.prodMk ((contDiffAt_id.smul contDiffAt_const).add hw_c2)
  have hγ0 : γ 0 = (lam_c, 0) := by simp [γ, hlam0, hw0]
  have hcomp := TauCeti.iteratedDeriv_two_comp (hγ0 ▸ hF_c2) hγ_c2
  have hcomp_zero : (Fshift ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hsol] with α hα
    change travelingWaveMap hs ω σ k (trivialWave s k hk (lamCurve α) + (α • vStar + wCurve α))
      (lamCurve α) = 0
    simpa [add_assoc] using hα
  have hlhs : iteratedDeriv 2 (Fshift ∘ γ) 0 = 0 := by
    rw [hcomp_zero.iteratedDeriv_eq 2]
    simp
  have hlam_hd : HasDerivAt lamCurve (_root_.deriv lamCurve 0) 0 :=
    (hlam_c2.differentiableAt (by norm_num)).hasDerivAt
  have hv_hd : HasDerivAt (fun α : ℝ ↦ α • vStar + wCurve α) vStar 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vStar).fun_add hw_d0
  have hdγ : _root_.deriv γ 0 = (_root_.deriv lamCurve 0, vStar) := (hlam_hd.prodMk hv_hd).deriv
  have hdγ_split : (_root_.deriv lamCurve 0, vStar) =
      _root_.deriv lamCurve 0 • ((1 : ℝ), (0 : Xs s)) + ((0 : ℝ), vStar) := by
    ext <;> simp
  have hD2_11 : fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (1, 0) (1, 0) = 0 := by
    refine TauCeti.fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_add_smul
      (z := (0 : Xs s)) hF_c2 ?_
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < lam_c + t :=
      (continuousAt_const.add continuousAt_id).eventually
        (Ioi_mem_nhds (by simpa using hnonres.pos))
    filter_upwards [hnear] with t ht
    simp only [Fshift, twMapBif_apply, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
      Prod.mk_add_mk, add_zero]
    rw [travelingWaveMap_trivialWave hs ω σ hk ht,
      travelingWaveMap_trivialWave hs ω σ hk hnonres.pos]
  have hD2_12 : fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (1, 0) (0, vStar) =
      linOpDeriv hs σ k hk vStar := by
    rw [← Bifurcation.deriv_spatialFDeriv_apply_eq_fderiv_fderiv hF_c2 vStar, hdsp]
  have hD2_21 : fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (0, vStar) (1, 0) =
      linOpDeriv hs σ k hk vStar := by
    rw [hF_c2.isSymmSndFDerivAt (by simp) (0, vStar) (1, 0), hD2_12]
  have hD1_1 : fderiv ℝ Fshift (lam_c, 0) (1, 0) = 0 := by
    rw [← timeFDeriv_apply]
    have hd_triv : HasDerivAt (fun t ↦ Fshift (t, 0)) (timeFDeriv Fshift lam_c 0) lam_c :=
      hasDerivAt_parameterCurve (hF_c2.differentiableAt (by norm_num))
    have hev_triv : (fun t ↦ Fshift (t, 0)) =ᶠ[𝓝 lam_c] 0 := by
      filter_upwards [Ioi_mem_nhds hnonres.pos] with t ht
      simpa [Fshift] using travelingWaveMap_trivialWave hs ω σ hk ht
    have hd_zero : HasDerivAt (fun t ↦ Fshift (t, 0)) 0 lam_c :=
      (hasDerivAt_const lam_c (0 : Xs s)).congr_of_eventuallyEq hev_triv
    exact hd_triv.unique hd_zero
  let p₂ := iteratedDeriv 2 γ 0
  have hp₂_split : p₂ = p₂.1 • ((1 : ℝ), (0 : Xs s)) + ((0 : ℝ), p₂.2) := by
    ext <;> simp
  have hD1_p₂ : fderiv ℝ Fshift (lam_c, 0) p₂ = linOp hs ω σ k hk lam_c p₂.2 := by
    calc fderiv ℝ Fshift (lam_c, 0) p₂
        = fderiv ℝ Fshift (lam_c, 0) (p₂.1 • ((1 : ℝ), (0 : Xs s)) + ((0 : ℝ), p₂.2)) := by
          rw [← hp₂_split]
      _ = p₂.1 • fderiv ℝ Fshift (lam_c, 0) (1, 0) + fderiv ℝ Fshift (lam_c, 0) (0, p₂.2) := by
          rw [map_add, map_smul]
      _ = linOp hs ω σ k hk lam_c p₂.2 := by
          rw [hD1_1, smul_zero, zero_add, ← spatialFDeriv_apply, hsp]
  rw [hlhs, hγ0, hdγ, hdγ_split] at hcomp
  simp only [map_add, add_apply, map_smul, smul_apply,
    hD2_11, hD2_12, hD2_21, smul_zero, zero_add] at hcomp
  change 0 = (_root_.deriv lamCurve 0 • linOpDeriv hs σ k hk vStar +
    (_root_.deriv lamCurve 0 • linOpDeriv hs σ k hk vStar +
      fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (0, vStar) (0, vStar))) +
    fderiv ℝ Fshift (lam_c, 0) p₂ at hcomp
  rw [hD1_p₂] at hcomp
  have hpair := congrArg (fun u : Xs s ↦ realL2InnerXs hs0 u vStar) hcomp
  have hL_orth : realL2InnerXs hs0 (linOp hs ω σ k hk lam_c p₂.2) vStar = 0 := by
    rw [realL2InnerXs_linOp_symm hs ω σ hk lam_c p₂.2 vStar, hv_ker, map_zero]
  have hcub_orth : realL2InnerXs hs0
      (fderiv ℝ (fderiv ℝ Fshift) (lam_c, 0) (0, vStar) (0, vStar)) vStar = 0 :=
    realL2InnerXs_fderiv_fderiv_cubic_eq_zero hs ω σ hnonres.one_le_n hnonres.n_lt_k hnonres.pos
      hsupp
  simp only [map_zero, map_add, map_smul, zero_apply, add_apply, smul_apply, smul_eq_mul,
    hL_orth, hcub_orth, add_zero] at hpair
  have hmul0 : (2 * realL2InnerXs hs0 (linOpDeriv hs σ k hk vStar) vStar) *
      _root_.deriv lamCurve 0 = 0 := by
    linarith [hpair]
  exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero htrans_ne)

/-- Specialization of `deriv_param_eq_zero_of_branch` using the quadratic remainder bound
$\|w(\alpha)\| \le C \alpha^2$ of Theorem . -/
theorem deriv_param_eq_zero_of_local_bifurcation_branch {s : ℝ} (hs : 3 / 2 < s) {ω σ : ℝ}
    {k n : ℕ} {lam_c : ℝ} (hnonres : IsNonresonantCritical ω σ k n lam_c) {vStar : Xs s}
    (hv_ne : vStar ≠ 0) (hv_ker : linOp hs ω σ k hnonres.one_le_k lam_c vStar = 0)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {lamCurve : ℝ → ℝ} {wCurve : ℝ → Xs s}
    (hlam_an : AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀))
    (hw_an : AnalyticOnNhd ℝ wCurve (Ioo (-α₀) α₀))
    (hlam0 : lamCurve 0 = lam_c)
    (hquad : ∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖wCurve α‖ ≤ C * α ^ 2)
    (hsol : ∀ α ∈ Ioo (-α₀) α₀,
      travelingWaveMap hs ω σ k
        (trivialWave s k hnonres.one_le_k (lamCurve α) + α • vStar + wCurve α)
        (lamCurve α) = 0) :
    _root_.deriv lamCurve 0 = 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-α₀) α₀ := ⟨neg_neg_of_pos hα₀, hα₀⟩
  have hIoo_nhds : Ioo (-α₀) α₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  obtain ⟨C, -, hC_bd⟩ := hquad
  obtain ⟨hw0, hw_d0⟩ := hasDerivAt_zero_of_norm_le_sq (eventually_of_mem hIoo_nhds hC_bd)
  exact deriv_param_eq_zero_of_branch hs hnonres hv_ne hv_ker
    ((hlam_an 0 h0_mem).contDiffAt.of_le le_top) ((hw_an 0 h0_mem).contDiffAt.of_le le_top)
    hlam0 hw0 hw_d0 (eventually_of_mem hIoo_nhds hsol)

/-- **Intended-domain non-vacuity witness**: for $s > 3/2$, $\omega = -1$, $\sigma = 0$, $k = 2$,
and $n = 1$, $Q(2, 1, 0) = 6$ is not a square in $\mathbb{Z}$, so both $\lambda_\pm^{(1)}$ are
non-resonant critical values yielding nontrivial real-analytic bifurcating traveling-wave branches
in $X^s$. -/
theorem exists_nonresonant_witness_sigma_zero_k2_n1 {s : ℝ} (hs : 3 / 2 < s) :
    ¬ IsSquare (polyDetQInt 2 1 0) ∧
      IsNonresonantCritical (-1) 0 2 1 (lambdaMinus (-1) 0 2 1) ∧
      IsNonresonantCritical (-1) 0 2 1 (lambdaPlus (-1) 0 2 1) ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs (-1) 0 2) (trivialWave s 2 (by omega))
        (lambdaMinus (-1) 0 2 1) ∧
      Bifurcation.IsBifurcationPointAlong (twMapBif hs (-1) 0 2) (trivialWave s 2 (by omega))
        (lambdaPlus (-1) 0 2 1) ∧
      (∃ α₀ > (0 : ℝ), ∃ (lamCurve : ℝ → ℝ) (ΦCurve : ℝ → Xs s),
        AnalyticOnNhd ℝ lamCurve (Ioo (-α₀) α₀) ∧
        AnalyticOnNhd ℝ ΦCurve (Ioo (-α₀) α₀) ∧
        lamCurve 0 = lambdaMinus (-1) 0 2 1 ∧
        _root_.deriv lamCurve 0 = 0 ∧
        (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 → ΦCurve α ≠ trivialWave s 2 (by omega) (lamCurve α)) ∧
        ∀ α ∈ Ioo (-α₀) α₀,
          travelingWaveMap hs (-1) 0 2 (ΦCurve α) (lamCurve α) = 0) := by
  have hnsq : ¬ IsSquare (polyDetQInt 2 1 0) := by
    rintro ⟨a, ha⟩
    rw [polyDetQInt_zero] at ha
    norm_num at ha
    rcases le_or_gt a (-3) with h1 | h1
    · nlinarith
    · rcases le_or_gt 3 a with h2 | h2
      · nlinarith
      · interval_cases a <;> norm_num at ha
  obtain ⟨hminus, hplus⟩ := nonresonant_of_not_isSquare (ω := -1) (σ := 0) (k := 2) (n := 1)
    (by norm_num) (by simp) (by omega) (by omega) (by norm_num) hnsq
  rw [Int.cast_zero] at hminus hplus
  obtain ⟨vVec, -, -, -, -, hbif_minus, α₀, hα₀, W, -, -, -, lamCurve, wCurve, hlam_an, hw_an,
    hlam_pos, hlam0, -, hd_lam0, -, -, hne, hbr, -⟩ := local_bifurcation_branch hs hminus
  obtain ⟨-, -, -, -, -, hbif_plus, -⟩ := local_bifurcation_branch hs hplus
  let vStar : Xs s := vVec 0 • modeXs s 1 (by omega) +
    vVec 1 • modeXs s ((2 * 2 - 1 : ℕ) : ℤ) (by omega)
  let ΦCurve : ℝ → Xs s := fun α ↦
    trivialWave s 2 (by omega) (lamCurve α) + α • vStar + wCurve α
  have hΦ_an : AnalyticOnNhd ℝ ΦCurve (Ioo (-α₀) α₀) := by
    intro α hα
    exact (((analyticAt_trivialWave s 2 (by omega) (hlam_pos α hα)).comp_of_eq
      (hlam_an α hα) rfl).add (analyticAt_id.smul analyticAt_const)).add (hw_an α hα)
  exact ⟨hnsq, hminus, hplus, hbif_minus, hbif_plus, α₀, hα₀, lamCurve, ΦCurve, hlam_an,
    hΦ_an, hlam0, hd_lam0, hne, fun α hα ↦ (hbr α hα).2⟩

/-! ### 6. Resonant $k = 7, \sigma = 0$ Two-Dimensional Kernel (`ex:k7`) -/

private lemma coeff_seven_four_mode {s : ℝ} (r : ℤ) :
    (((8 : ℝ) • modeXs s 4 (by omega) - (5 : ℝ) • modeXs s 10 (by omega) : Xs s) :
        CircleSobolev s ℂ).coeff r =
      if r = 4 then (8 : ℂ) else if r = 10 then (-5 : ℂ) else 0 := by
  rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, CircleSobolev.coeff_sub,
    CircleSobolev.coeff_real_smul, CircleSobolev.coeff_real_smul, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, Complex.real_smul, Complex.real_smul, coe_modeXs, coe_modeXs, coeff_modeVec,
    coeff_modeVec]
  split_ifs <;> norm_num; omega

private lemma coeff_seven_six_mode {s : ℝ} (r : ℤ) :
    (((9 : ℝ) • modeXs s 6 (by omega) - (8 : ℝ) • modeXs s 8 (by omega) : Xs s) :
        CircleSobolev s ℂ).coeff r =
      if r = 6 then (9 : ℂ) else if r = 8 then (-8 : ℂ) else 0 := by
  rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, CircleSobolev.coeff_sub,
    CircleSobolev.coeff_real_smul, CircleSobolev.coeff_real_smul, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, Complex.real_smul, Complex.real_smul, coe_modeXs, coe_modeXs, coeff_modeVec,
    coeff_modeVec]
  split_ifs <;> norm_num; omega

/-- **Resonant $k = 7, \sigma = 0$ operator kernel (`ex:k7`)**: for $s > 3/2$ and $\omega < 0$
at $\lambda_c = -\omega / 14$, $\ker L(\lambda_c)$ is $2$-dimensional (`finrank = 2`) and spanned
by two independent vectors supported on the frequency pairs $\{4, 10\}$ and $\{6, 8\}$. -/
theorem ker_linOp_seven_zero {s : ℝ} (hs : 3 / 2 < s) {ω : ℝ} (hω : ω < 0) :
    let hk : 1 ≤ 7 := by omega
    let Lc := linOp hs ω 0 7 hk (-ω / 14)
    let v₄ : Xs s := (8 : ℝ) • modeXs s 4 (by omega) - (5 : ℝ) • modeXs s 10 (by omega)
    let v₆ : Xs s := (9 : ℝ) • modeXs s 6 (by omega) - (8 : ℝ) • modeXs s 8 (by omega)
    v₄ ≠ 0 ∧ v₆ ≠ 0 ∧
      (∀ r : ℤ, r ≠ 4 → r ≠ 10 → (v₄ : CircleSobolev s ℂ).coeff r = 0) ∧
      (∀ r : ℤ, r ≠ 6 → r ≠ 8 → (v₆ : CircleSobolev s ℂ).coeff r = 0) ∧
      LinearIndependent ℝ ![v₄, v₆] ∧
      LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {v₄, v₆} ∧
      Module.finrank ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) = 2 := by
  intro hk Lc v₄ v₆
  have hv4_ne : v₄ ≠ 0 := fun h0 ↦ by
    have h4 := congr_arg (fun z : Xs s ↦ (z : CircleSobolev s ℂ).coeff 4) h0
    simp [v₄] at h4
  have hv6_ne : v₆ ≠ 0 := fun h0 ↦ by
    have h6 := congr_arg (fun z : Xs s ↦ (z : CircleSobolev s ℂ).coeff 6) h0
    simp [v₆] at h6
  have hv4_supp : ∀ r : ℤ, r ≠ 4 → r ≠ 10 → (v₄ : CircleSobolev s ℂ).coeff r = 0 :=
    fun r h4 h10 ↦ by simp [v₄, h4, h10]
  have hv6_supp : ∀ r : ℤ, r ≠ 6 → r ≠ 8 → (v₆ : CircleSobolev s ℂ).coeff r = 0 :=
    fun r h6 h8 ↦ by simp [v₆, h6, h8]
  have hv_li : LinearIndependent ℝ ![v₄, v₆] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have h4 := congr_arg (fun z : Xs s ↦ (z : CircleSobolev s ℂ).coeff 4) hg
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_add, Submodule.coe_smul, CircleSobolev.coeff_add,
        CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        Submodule.coe_zero, CircleSobolev.coeff_zero, Pi.zero_apply] at h4
      rw [show (v₄ : CircleSobolev s ℂ).coeff 4 = 8 from coeff_seven_four_mode 4,
        show (v₆ : CircleSobolev s ℂ).coeff 4 = 0 from coeff_seven_six_mode 4] at h4
      norm_num at h4
      exact_mod_cast h4
    · have h6 := congr_arg (fun z : Xs s ↦ (z : CircleSobolev s ℂ).coeff 6) hg
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_add, Submodule.coe_smul, CircleSobolev.coeff_add,
        CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        Submodule.coe_zero, CircleSobolev.coeff_zero, Pi.zero_apply] at h6
      rw [show (v₄ : CircleSobolev s ℂ).coeff 6 = 0 from coeff_seven_four_mode 6,
        show (v₆ : CircleSobolev s ℂ).coeff 6 = 9 from coeff_seven_six_mode 6] at h6
      norm_num at h6
      exact_mod_cast h6
  have hv4_ker : Lc v₄ = 0 := by
    have hv4_eq : v₄ = (![(8 : ℝ), -5] 0) • modeXs s (4 : ℕ) (by omega) +
        (![(8 : ℝ), -5] 1) • modeXs s ((2 * 7 - 4 : ℕ) : ℤ) (by omega) := by
      apply Subtype.ext; ext r
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, CircleSobolev.coeff_add,
        CircleSobolev.coeff_real_smul, CircleSobolev.coeff_real_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul, coe_modeXs,
        coe_modeXs, coeff_modeVec, coeff_modeVec, show (v₄ : CircleSobolev s ℂ).coeff r =
          if r = 4 then (8 : ℂ) else if r = 10 then (-5 : ℂ) else 0 from
          coeff_seven_four_mode r]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      split_ifs <;> norm_num <;> omega
    have hmul : (blockMatrix ω 0 7 4 (-ω / 14)).mulVec ![8, -5] = 0 := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OmegaSymbol_def] <;> ring
    rw [hv4_eq]
    dsimp only [Lc]
    rw [linOp_blockVec hs ω 0 hk (q := 4) (by omega) (by omega) (-ω / 14) ![8, -5], hmul]
    simp
  have hv6_ker : Lc v₆ = 0 := by
    have hv6_eq : v₆ = (![(9 : ℝ), -8] 0) • modeXs s (6 : ℕ) (by omega) +
        (![(9 : ℝ), -8] 1) • modeXs s ((2 * 7 - 6 : ℕ) : ℤ) (by omega) := by
      apply Subtype.ext; ext r
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, CircleSobolev.coeff_add,
        CircleSobolev.coeff_real_smul, CircleSobolev.coeff_real_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul, coe_modeXs,
        coe_modeXs, coeff_modeVec, coeff_modeVec, show (v₆ : CircleSobolev s ℂ).coeff r =
          if r = 6 then (9 : ℂ) else if r = 8 then (-8 : ℂ) else 0 from
          coeff_seven_six_mode r]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      split_ifs <;> norm_num <;> omega
    have hmul : (blockMatrix ω 0 7 6 (-ω / 14)).mulVec ![9, -8] = 0 := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OmegaSymbol_def] <;> ring
    rw [hv6_eq]
    dsimp only [Lc]
    rw [linOp_blockVec hs ω 0 hk (q := 6) (by omega) (by omega) (-ω / 14) ![9, -8], hmul]
    simp
  have hker_eq : LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s) = Submodule.span ℝ {v₄, v₆} := by
    apply le_antisymm
    · intro u hu
      have hu_ker : Lc u = 0 := hu
      have hblock_mul (q : ℕ) (hq : 1 ≤ q) (hq7 : q < 7) :
          (blockMatrix ω 0 7 q (-ω / 14)).mulVec
            ![((u : CircleSobolev s ℂ).coeff (q : ℤ)).re,
              ((u : CircleSobolev s ℂ).coeff ((2 * 7 - q : ℕ) : ℤ)).re] = 0 := by
        have h1 : (((Lc u : Xs s) : CircleSobolev s ℂ).coeff (q : ℤ)).re = 0 :=
          congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff (q : ℤ)).re) hu_ker
        have h2 : (((Lc u : Xs s) : CircleSobolev s ℂ).coeff ((2 * 7 - q : ℕ) : ℤ)).re = 0 :=
          congr_arg (fun z : Xs s ↦
            ((z : CircleSobolev s ℂ).coeff ((2 * 7 - q : ℕ) : ℤ)).re) hu_ker
        dsimp only [Lc] at h1 h2
        rw [re_coeff_linOp_block_low hs ω 0 hk hq hq7 (-ω / 14) u] at h1
        rw [re_coeff_linOp_block_high hs ω 0 hk hq hq7 (-ω / 14) u] at h2
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
      have hzero_block (q : ℕ) (hq : 1 ≤ q) (hq7 : q < 7) (hq4 : q ≠ 4) (hq6 : q ≠ 6) :
          ((u : CircleSobolev s ℂ).coeff (q : ℤ)).re = 0 ∧
            ((u : CircleSobolev s ℂ).coeff ((2 * 7 - q : ℕ) : ℤ)).re = 0 := by
        have hdet : (blockMatrix ω 0 7 q (-ω / 14)).det ≠ 0 := by
          intro h0
          rcases (det_blockMatrix_seven_zero_eq_zero_iff hω hq hq7).mp h0 with rfl | rfl
          · exact hq4 rfl
          · exact hq6 rfl
        have hw0 : ![((u : CircleSobolev s ℂ).coeff (q : ℤ)).re,
            ((u : CircleSobolev s ℂ).coeff ((2 * 7 - q : ℕ) : ℤ)).re] = 0 := by
          simpa [Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using
            congr_arg ((blockMatrix ω 0 7 q (-ω / 14))⁻¹.mulVec ·) (hblock_mul q hq hq7)
        exact ⟨by simpa using congr_fun hw0 0, by simpa using congr_fun hw0 1⟩
      have h1_13 := hzero_block 1 (by omega) (by omega) (by omega) (by omega)
      have h2_12 := hzero_block 2 (by omega) (by omega) (by omega) (by omega)
      have h3_11 := hzero_block 3 (by omega) (by omega) (by omega) (by omega)
      have h5_9 := hzero_block 5 (by omega) (by omega) (by omega) (by omega)
      have h7 : ((u : CircleSobolev s ℂ).coeff 7).re = 0 := by
        have h7' : (((Lc u : Xs s) : CircleSobolev s ℂ).coeff ((7 : ℕ) : ℤ)).re = 0 :=
          congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff 7).re) hu_ker
        dsimp only [Lc] at h7'
        rw [re_coeff_linOp_carrier hs ω 0 hk (-ω / 14) u] at h7'
        have hfac : -2 * (-ω / 14) * ((7 : ℝ) - 0) = ω := by ring
        rw [Nat.cast_ofNat, hfac, mul_eq_zero] at h7'
        exact h7'.resolve_left hω.ne
      have h4_10 : ((u : CircleSobolev s ℂ).coeff 10).re =
          (((u : CircleSobolev s ℂ).coeff 4).re / 8) * (-5) := by
        have hrow0 : (blockMatrix ω 0 7 4 (-ω / 14)).mulVec
            ![((u : CircleSobolev s ℂ).coeff 4).re, ((u : CircleSobolev s ℂ).coeff 10).re] 0 =
            0 := by
          simpa using congr_fun (hblock_mul 4 (by omega) (by omega)) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, blockMatrix_00,
          blockMatrix_01, OmegaSymbol_def] at hrow0
        norm_num at hrow0
        have hmul : ω * (5 * ((u : CircleSobolev s ℂ).coeff 4).re +
            8 * ((u : CircleSobolev s ℂ).coeff 10).re) = 0 := by
          linear_combination 28 * hrow0
        have hlin := (mul_eq_zero.mp hmul).resolve_left hω.ne
        linarith
      have h6_8 : ((u : CircleSobolev s ℂ).coeff 8).re =
          (((u : CircleSobolev s ℂ).coeff 6).re / 9) * (-8) := by
        have hrow0 : (blockMatrix ω 0 7 6 (-ω / 14)).mulVec
            ![((u : CircleSobolev s ℂ).coeff 6).re, ((u : CircleSobolev s ℂ).coeff 8).re] 0 =
            0 := by
          simpa using congr_fun (hblock_mul 6 (by omega) (by omega)) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, blockMatrix_00,
          blockMatrix_01, OmegaSymbol_def] at hrow0
        norm_num at hrow0
        have hmul : ω * (8 * ((u : CircleSobolev s ℂ).coeff 6).re +
            9 * ((u : CircleSobolev s ℂ).coeff 8).re) = 0 := by
          linear_combination 21 * hrow0
        have hlin := (mul_eq_zero.mp hmul).resolve_left hω.ne
        linarith
      let c₄ : ℝ := ((u : CircleSobolev s ℂ).coeff 4).re / 8
      let c₆ : ℝ := ((u : CircleSobolev s ℂ).coeff 6).re / 9
      have hu_eq : u = c₄ • v₄ + c₆ • v₆ := by
        apply Subtype.ext; ext r
        rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, CircleSobolev.coeff_add,
          CircleSobolev.coeff_real_smul, CircleSobolev.coeff_real_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
          coeff_eq_ofReal_re_of_mem_Xs u.2 r, coeff_seven_four_mode r, coeff_seven_six_mode r]
        by_cases hr1 : r ≤ 0
        · have hz : ((u : CircleSobolev s ℂ).coeff r).re = 0 := by
            rw [u.2.1 r hr1, Complex.zero_re]
          simp [hz, show r ≠ 4 by omega, show r ≠ 10 by omega, show r ≠ 6 by omega,
            show r ≠ 8 by omega]
        · by_cases hr14 : (14 : ℤ) ≤ r
          · have htr : (((Lc u : Xs s) : CircleSobolev s ℂ).coeff r).re = 0 :=
              congr_arg (fun z : Xs s ↦ ((z : CircleSobolev s ℂ).coeff r).re) hu_ker
            dsimp only [Lc] at htr
            rw [re_coeff_linOp_tail hs ω 0 hk (-ω / 14) u hr14] at htr
            have hsym_ne : tailSymbol ω 0 7 r (-ω / 14) ≠ 0 := by
              rw [tailSymbol_def, OmegaSymbol_apply (by omega : r ≠ 0)]
              have hfac : ω * ((r : ℝ)⁻¹ - ((7 : ℕ) : ℝ)⁻¹) -
                  (-ω / 14) * (((7 : ℕ) : ℝ) - 0) = ω * ((r : ℝ)⁻¹ + 5 / 14) := by
                norm_num; ring
              have hpos_r : (0 : ℝ) < (r : ℝ)⁻¹ + 5 / 14 := by positivity
              rw [hfac]
              exact mul_ne_zero hω.ne hpos_r.ne'
            have hz := (mul_eq_zero.mp htr).resolve_left hsym_ne
            simp [hz, show r ≠ 4 by omega, show r ≠ 10 by omega, show r ≠ 6 by omega,
              show r ≠ 8 by omega]
          · have hbd : 1 ≤ r ∧ r ≤ 13 := by omega
            have hi13 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
                r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
            rcases hi13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl
            · norm_num at h1_13; simp [h1_13.1]
            · norm_num at h2_12; simp [h2_12.1]
            · norm_num at h3_11; simp [h3_11.1]
            · simp only [↓reduceIte, c₄]; norm_num
            · norm_num at h5_9; simp [h5_9.1]
            · simp only [↓reduceIte, c₆]; norm_num
            · simp [h7]
            · simp only [↓reduceIte, h6_8, c₆]; norm_num
            · norm_num at h5_9; simp [h5_9.2]
            · simp only [↓reduceIte, h4_10, c₄]; norm_num
            · norm_num at h3_11; simp [h3_11.2]
            · norm_num at h2_12; simp [h2_12.2]
            · norm_num at h1_13; simp [h1_13.2]
      rw [hu_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact hv4_ker
      · exact hv6_ker
  have hfin : Module.finrank ℝ (LinearMap.ker (Lc : Xs s →ₗ[ℝ] Xs s)) = 2 := by
    have hset : Set.range ![v₄, v₆] = {v₄, v₆} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hker_eq, ← hset]
    exact (finrank_span_eq_card hv_li).trans (by simp)
  exact ⟨hv4_ne, hv6_ne, hv4_supp, hv6_supp, hv_li, hker_eq, hfin⟩

end

end Papers.arxiv_2609_23145
end

