module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "Filon Methods
   for Highly Oscillatory Controlled Quantum Systems", arXiv:2607.13580 (v2),
   https://arxiv.org/abs/2607.13580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13580.ScalarFilon

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix-Vector and Controlled Filon Methods for Linear ODEs

Formalization of Sections 3.2, 3.3, and 3.4 (`\label{sec:matrix-vector-product-filon}`,
`\label{sec:filon-for-ODEs}`, `\label{sec:controlled-filon}`) of Lee and Appelö,
*Filon Methods for Highly Oscillatory Controlled Quantum Systems* (`arXiv:2607.13580v2`):

1. **Carrier-envelope decomposition and matrix-vector Filon quadrature**:
   `Papers.arxiv_2607_13580.carrierMatrix`, `Papers.arxiv_2607_13580.envelopeVec`,
   `Papers.arxiv_2607_13580.filonWeightMatrixLeft`,
   `Papers.arxiv_2607_13580.filonWeightMatrixRight`,
   `Papers.arxiv_2607_13580.picardMatVecIntegral`, `Papers.arxiv_2607_13580.matVecFilonQuad`,
   `Papers.arxiv_2607_13580.filonFreqMin`, `Papers.arxiv_2607_13580.matVecFilonDerivMax`, and
   the componentwise reduction `Papers.arxiv_2607_13580.matVecFilonQuad_apply`.
2. **Matrix-vector Filon quadrature accuracy and polynomial exactness**:
   `Papers.arxiv_2607_13580.matVecFilon_accuracy`,
   `Papers.arxiv_2607_13580.matVecFilon_accuracy_of_ne_zero`,
   `Papers.arxiv_2607_13580.matVecFilon_simple_error`, and
   `Papers.arxiv_2607_13580.matVecFilon_exact_poly`.
3. **Filon timestepping for linear ODEs and autonomous diagonal exactness**:
   `Papers.arxiv_2607_13580.filon_timestep_local_error`,
   `Papers.arxiv_2607_13580.filon_exact_autonomous_diagonal`, and
   `Papers.arxiv_2607_13580.filon_exact_autonomous_diagonal_of_ode`.
4. **Controlled Filon method for multicarrier quantum control**:
   `Papers.arxiv_2607_13580.controlledFilonStep`,
   `Papers.arxiv_2607_13580.controlledFilon_eq_system`,
   `Papers.arxiv_2607_13580.controlledFilon_local_error`,
   `Papers.arxiv_2607_13580.controlledFilon_local_error_of_ne_zero`, and
   `Papers.arxiv_2607_13580.controlledFilon_exact_poly`.

## Main declarations

* `Papers.arxiv_2607_13580.carrierMatrix`, `Papers.arxiv_2607_13580.envelopeVec`: diagonal
  carrier-wave matrix $R(t) = e^{-\mathrm{i}\mathrm{diag}(\boldsymbol{\omega})t}$ and envelope
  vector $\boldsymbol{f}(t) = R(t)\boldsymbol{\psi}(t)$.
* `Papers.arxiv_2607_13580.filonWeightMatrixLeft`,
  `Papers.arxiv_2607_13580.filonWeightMatrixRight`,
  `Papers.arxiv_2607_13580.picardMatVecIntegral`, `Papers.arxiv_2607_13580.matVecFilonQuad`:
  diagonal rescaled weight matrices $B_{\mathrm{E},j}^s(\boldsymbol{\omega}),
  B_{\mathrm{I},j}^s(\boldsymbol{\omega})$, Picard integral $I[A, \boldsymbol{\psi}]$, and
  matrix-vector Filon rule $\mathcal{Q}_{\boldsymbol{\omega}}^s[A, \boldsymbol{\psi}]$.
* `Papers.arxiv_2607_13580.filonFreqMin`, `Papers.arxiv_2607_13580.matVecFilonDerivMax`:
  minimum carrier frequency $\omega_{\min} = \min_k |\omega_k|$ and maximum derivative supremum
  norm $g_{\max}^j = \max_{m, k} \|(a_{mk} f_k)^{(j)}\|_{L^\infty([t_0, t_1])}$.
* `Papers.arxiv_2607_13580.matVecFilonQuad_apply`,
  `Papers.arxiv_2607_13580.matVecFilon_accuracy`,
  `Papers.arxiv_2607_13580.matVecFilon_accuracy_of_ne_zero`,
  `Papers.arxiv_2607_13580.matVecFilon_simple_error`,
  `Papers.arxiv_2607_13580.matVecFilon_exact_poly`: componentwise scalar Filon decomposition,
  $\ell^\infty$ error bounds, and degree-`2 * s + 1` exactness.
* `Papers.arxiv_2607_13580.filon_timestep_local_error`,
  `Papers.arxiv_2607_13580.filon_exact_autonomous_diagonal`,
  `Papers.arxiv_2607_13580.filon_exact_autonomous_diagonal_of_ode`: one-step local truncation
  error for $\dot{\boldsymbol{\psi}}(t) = A(t)\boldsymbol{\psi}(t)$ and exactness for autonomous
  diagonal drift $A(t) \equiv -\mathrm{i}\mathrm{diag}(\boldsymbol{d})$ with
  $\boldsymbol{\omega} = -\boldsymbol{d}$.
* `Papers.arxiv_2607_13580.controlledFilonStep`,
  `Papers.arxiv_2607_13580.controlledFilon_eq_system`,
  `Papers.arxiv_2607_13580.controlledFilon_local_error`,
  `Papers.arxiv_2607_13580.controlledFilon_local_error_of_ne_zero`,
  `Papers.arxiv_2607_13580.controlledFilon_exact_poly`: Controlled Filon timestepping rule,
  equivalent linear system, $\ell^\infty$ local truncation error bound, and polynomial exactness.

## Source correspondence

* `main.tex` (`arXiv:2607.13580v2`, Sections 3.2–3.4, lines 317–504):
  - `\eqref{eq:oscillatory-ansatz}` (lines 207–215): `carrierMatrix`, `envelopeVec`.
  - `\eqref{eq:picard-integral}`, `\eqref{eq:matvec-quadrature-rule}`,
    `\eqref{eq:diagonal-weight-matrices}`: `picardMatVecIntegral`, `matVecFilonQuad`,
    `filonWeightMatrixLeft`, `filonWeightMatrixRight`.
  - `\label{thm:filon-picard-quadrature}` (`\eqref{eq:matvec-quadrature-error}`):
    `matVecFilonQuad_apply`, `matVecFilon_accuracy`, `matVecFilon_accuracy_of_ne_zero`.
  - `\label{cor:matvec-quadrature-simple-error}`: `filonFreqMin`, `matVecFilonDerivMax`,
    `matVecFilon_simple_error`.
  - `\label{cor:exact-quadrature}`: `matVecFilon_exact_poly`.
  - `\label{cor:filon-timestepping}` (`\eqref{eq:filon-ode-local-truncation-error}`):
    `filon_timestep_local_error`.
  - Remark in `\Cref{sec:filon-for-ODEs}` (line 441): `filon_exact_autonomous_diagonal`,
    `filon_exact_autonomous_diagonal_of_ode`.
  - `\eqref{eq:controlled-filon-quadrature-timestep}`,
    `\eqref{eq:controlled-filon-timestep-system-of-equations}`: `controlledFilonStep`,
    `controlledFilon_eq_system` (where the shorthand
    $\mathcal{Q}_{\tilde{\boldsymbol{\omega}}_{k,l}}^s[\tilde{c}_{k,l} A_k, \boldsymbol{\psi}]$
    applies the shifted-frequency Filon quadrature to the carrier-modulated state
    $e^{\mathrm{i}\nu_{k,l} t}\boldsymbol{\psi}(t)$ whose envelope with respect to
    $\tilde{\boldsymbol{\omega}}_{k,l} = \boldsymbol{\omega} + \nu_{k,l}\mathbf{1}$ is
    $\boldsymbol{f}(t) = R(t)\boldsymbol{\psi}(t)$).
  - `\label{cor:controlled-filon}` (`\eqref{eq:controlled-filon-local-truncation-error}`):
    `controlledFilon_local_error`, `controlledFilon_local_error_of_ne_zero`.
  - Remark in `\Cref{sec:controlled-filon}` (line 502): `controlledFilon_exact_poly`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2607_13580

private lemma complex_poly_contDiff_local (p : ℂ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval (x : ℂ)) := by
  have hsum : (fun x : ℝ ↦ p.eval (x : ℂ)) =
      fun x : ℝ ↦ ∑ k ∈ p.support, p.coeff k * (x : ℂ) ^ k := by
    ext x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hsum]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)

private lemma hasDerivAt_ofReal_pow (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ k) ((k : ℂ) * (u : ℂ) ^ (k - 1)) u := by
  induction k with
  | zero => simpa using hasDerivAt_const u (1 : ℂ)
  | succ k ih =>
    have hfn : (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) = fun x : ℝ ↦ (x : ℂ) * (x : ℂ) ^ k := by
      ext x; rw [pow_succ']
    rw [hfn]
    have hu : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    convert hu.mul ih using 1
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ']
      ring

private lemma iteratedDeriv_ofReal_pow_eq_zero :
    ∀ (n k : ℕ) (x : ℝ), k < n → iteratedDeriv n (fun u : ℝ ↦ (u : ℂ) ^ k) x = 0
  | 0, k, _, hkn => by omega
  | n + 1, 0, x, _ => by
    have hderiv : deriv (fun u : ℝ ↦ (u : ℂ) ^ 0) = fun _ : ℝ ↦ (0 : ℂ) := by ext u; simp
    rw [iteratedDeriv_succ', hderiv]
    simp
  | n + 1, k + 1, x, hkn => by
    have hderiv : deriv (fun u : ℝ ↦ (u : ℂ) ^ (k + 1)) =
        fun u : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k := by
      ext u; simpa using (hasDerivAt_ofReal_pow (k + 1) u).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
      iteratedDeriv_ofReal_pow_eq_zero n k x (by omega), mul_zero]

private lemma complex_poly_iteratedDerivWithin_eq_zero {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    {f : ℝ → ℂ} {p : ℂ[X]} (hdeg : p.degree ≤ 2 * s + 1)
    (hf : ∀ t ∈ Set.Icc t₀ t₁, f t = p.eval (t : ℂ))
    {t : ℝ} (ht_mem : t ∈ Set.Icc t₀ t₁) :
    iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁) t = 0 := by
  have hnat : p.natDegree ≤ 2 * s + 1 :=
    Polynomial.natDegree_le_of_degree_le (by exact_mod_cast hdeg)
  rw [iteratedDerivWithin_congr hf ht_mem,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      (complex_poly_contDiff_local p _).contDiffAt ht_mem]
  have hfn : (fun u : ℝ ↦ p.eval (u : ℂ)) =
      ∑ k ∈ Finset.range (p.natDegree + 1), fun u : ℝ ↦ p.coeff k * (u : ℂ) ^ k := by
    ext u; rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
  have hcd : ∀ k ∈ Finset.range (p.natDegree + 1),
      ContDiffAt ℝ (2 * s + 2) (fun u : ℝ ↦ p.coeff k * (u : ℂ) ^ k) t :=
    fun k _ ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)).contDiffAt
  rw [hfn, iteratedDeriv_sum hcd]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k < 2 * s + 2 := (Finset.mem_range.mp hk).trans_le (by omega)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow_eq_zero (2 * s + 2) k t hk_lt,
    mul_zero]

private lemma intervalIntegrable_pi_of_coord {N : ℕ} {t₀ t₁ : ℝ} {g : ℝ → Fin N → ℂ}
    (hg : ∀ m : Fin N, IntervalIntegrable (fun t ↦ g t m) MeasureTheory.volume t₀ t₁) :
    IntervalIntegrable g MeasureTheory.volume t₀ t₁ := by
  have hfn : g = ∑ m : Fin N, fun t ↦ Pi.single m (g t m) := by ext t m; simp
  rw [hfn]
  refine IntervalIntegrable.sum Finset.univ fun m _ ↦ ?_
  let singleCLM : ℂ →L[ℝ] (Fin N → ℂ) :=
    (LinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) m).toContinuousLinearMap
  exact ⟨singleCLM.integrable_comp (hg m).1, singleCLM.integrable_comp (hg m).2⟩

private lemma hasDerivAt_cexp_const_mul_local (r : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (r * (τ : ℂ))) (r * Complex.exp (r * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ r * (τ : ℂ)) r t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma sSup_const_mul_image_univ {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (f : Fin N → ℝ) :
    sSup ((fun m : Fin N ↦ c * f m) '' Set.univ) = c * sSup (f '' Set.univ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty : (Set.univ : Set (Fin 0)) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
    simp [hempty]
  · rcases eq_or_lt_of_le hc with h0 | hpos
    · have hc0 : c = 0 := h0.symm
      rw [hc0, zero_mul]
      refine le_antisymm ?_ (Real.sSup_nonneg ?_)
      · refine csSup_le
          (s := (fun m : Fin N ↦ 0 * f m) '' Set.univ)
          ⟨0 * f ⟨0, hN⟩, ⟨0, hN⟩, Set.mem_univ _, rfl⟩ ?_
        rintro x ⟨m, _, rfl⟩
        simp
      · rintro x ⟨m, _, rfl⟩
        simp
    · refine le_antisymm ?_ ?_
      · refine csSup_le
          (s := (fun m : Fin N ↦ c * f m) '' Set.univ)
          ⟨c * f ⟨0, hN⟩, ⟨0, hN⟩, Set.mem_univ _, rfl⟩ ?_
        rintro x ⟨m, _, rfl⟩
        exact mul_le_mul_of_nonneg_left
          (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨m, Set.mem_univ m, rfl⟩) hc
      · rw [← le_div_iff₀' hpos]
        refine csSup_le
          (s := f '' Set.univ)
          ⟨f ⟨0, hN⟩, ⟨0, hN⟩, Set.mem_univ _, rfl⟩ ?_
        rintro x ⟨m, _, rfl⟩
        rw [le_div_iff₀' hpos]
        exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨m, Set.mem_univ m, rfl⟩

/-- Diagonal carrier-wave matrix $R(t) = e^{-\mathrm{i}\mathrm{diag}(\boldsymbol{\omega})t}$
for frequency vector $\boldsymbol{\omega} : \mathrm{Fin}\, N \to \mathbb{R}$. -/
noncomputable def carrierMatrix {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ))

theorem carrierMatrix_def {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) :
    carrierMatrix ω t =
      Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ)) :=
  rfl

@[simp]
theorem carrierMatrix_apply {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    carrierMatrix ω t i j =
      if i = j then Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) else 0 := by
  rw [carrierMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem carrierMatrix_zero {N : ℕ} (ω : Fin N → ℝ) :
    carrierMatrix ω 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem conjTranspose_carrierMatrix_mul_self {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) :
    (carrierMatrix ω t)ᴴ * carrierMatrix ω t = 1 := by
  rw [carrierMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hsum : -(-Complex.I) * (ω i : ℂ) * (t : ℂ) +
        -Complex.I * (ω i : ℂ) * (t : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  · simp [hij]

theorem carrierMatrix_mul_conjTranspose_self {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) :
    carrierMatrix ω t * (carrierMatrix ω t)ᴴ = 1 := by
  rw [carrierMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hsum : -Complex.I * (ω i : ℂ) * (t : ℂ) +
        -(-Complex.I) * (ω i : ℂ) * (t : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  · simp [hij]

/-- Slowly varying envelope vector $\boldsymbol{f}(t) = R(t)\boldsymbol{\psi}(t)$ associated with
carrier frequencies $\boldsymbol{\omega}$ and state $\boldsymbol{\psi}$. -/
noncomputable def envelopeVec {N : ℕ} (ω : Fin N → ℝ) (ψ : ℝ → Fin N → ℂ) (t : ℝ) :
    Fin N → ℂ :=
  carrierMatrix ω t *ᵥ ψ t

theorem envelopeVec_def {N : ℕ} (ω : Fin N → ℝ) (ψ : ℝ → Fin N → ℂ) (t : ℝ) :
    envelopeVec ω ψ t = carrierMatrix ω t *ᵥ ψ t :=
  rfl

@[simp]
theorem envelopeVec_apply {N : ℕ} (ω : Fin N → ℝ) (ψ : ℝ → Fin N → ℂ) (t : ℝ) (k : Fin N) :
    envelopeVec ω ψ t k = Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ)) * ψ t k := by
  rw [envelopeVec_def, carrierMatrix_def, Matrix.mulVec_diagonal]

@[simp]
theorem envelopeVec_zero {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) :
    envelopeVec ω (fun _ _ ↦ 0) t = 0 := by
  ext k
  simp

theorem cexp_mul_envelopeVec {N : ℕ} (ω : Fin N → ℝ) (ψ : ℝ → Fin N → ℂ) (t : ℝ) (k : Fin N) :
    Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)) * envelopeVec ω ψ t k = ψ t k := by
  rw [envelopeVec_apply, ← mul_assoc, ← Complex.exp_add]
  have hsum : Complex.I * (ω k : ℂ) * (t : ℂ) + -Complex.I * (ω k : ℂ) * (t : ℂ) = 0 := by ring
  rw [hsum, Complex.exp_zero, one_mul]

theorem conjTranspose_carrierMatrix_mulVec_envelopeVec {N : ℕ} (ω : Fin N → ℝ)
    (ψ : ℝ → Fin N → ℂ) (t : ℝ) :
    (carrierMatrix ω t)ᴴ *ᵥ envelopeVec ω ψ t = ψ t := by
  rw [envelopeVec_def, Matrix.mulVec_mulVec, conjTranspose_carrierMatrix_mul_self,
    Matrix.one_mulVec]

@[simp]
theorem envelopeVec_add_freq_cexp_smul {N : ℕ} (ω : Fin N → ℝ) (ν : ℝ)
    (ψ : ℝ → Fin N → ℂ) (t : ℝ) :
    envelopeVec (fun i ↦ ω i + ν)
        (fun τ ↦ Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) • ψ τ) t =
      envelopeVec ω ψ t := by
  ext k
  simp only [envelopeVec_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma continuousOn_matVec_of_contDiffOn {N : ℕ} {t₀ t₁ : ℝ} {n : WithTop ℕ∞}
    (ω : Fin N → ℝ) {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {ψ : ℝ → Fin N → ℂ}
    (hAf : ∀ m k : Fin N,
      ContDiffOn ℝ n (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) :
    ContinuousOn (fun t ↦ A t *ᵥ ψ t) (Set.Icc t₀ t₁) := by
  rw [continuousOn_pi]
  intro m
  have hcoord : (fun t ↦ (A t *ᵥ ψ t) m) =
      fun t ↦ ∑ k : Fin N, (A t m k * envelopeVec ω ψ t k) *
        Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)) := by
    ext t
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← cexp_mul_envelopeVec ω ψ t k]
    ring
  rw [hcoord]
  refine (contDiffOn_zero (𝕜 := ℝ)).mp (ContDiffOn.sum fun k _ ↦
    (contDiffOn_zero (𝕜 := ℝ)).mpr ?_)
  exact (hAf m k).continuousOn.mul (by fun_prop)

/-- Explicit (left-endpoint) diagonal Filon weight matrix
$B_{\mathrm{E},j}^s(\boldsymbol{\omega}) =
\mathrm{diag}(\tilde{b}_{\mathrm{E},j}^s(\omega_1), \dots,
\tilde{b}_{\mathrm{E},j}^s(\omega_N))$ on `[t₀, t₁]`. -/
noncomputable def filonWeightMatrixLeft {N : ℕ} (t₀ t₁ : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦ Quadrature.filonRescaledWeightLeft t₀ t₁ s j (ω k)

theorem filonWeightMatrixLeft_def {N : ℕ} (t₀ t₁ : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    filonWeightMatrixLeft t₀ t₁ s j ω =
      Matrix.diagonal fun k ↦ Quadrature.filonRescaledWeightLeft t₀ t₁ s j (ω k) :=
  rfl

@[simp]
theorem filonWeightMatrixLeft_apply {N : ℕ} (t₀ t₁ : ℝ) (s j : ℕ) (ω : Fin N → ℝ)
    (m k : Fin N) :
    filonWeightMatrixLeft t₀ t₁ s j ω m k =
      if m = k then Quadrature.filonRescaledWeightLeft t₀ t₁ s j (ω m) else 0 := by
  rw [filonWeightMatrixLeft_def, Matrix.diagonal_apply]

/-- Implicit (right-endpoint) diagonal Filon weight matrix
$B_{\mathrm{I},j}^s(\boldsymbol{\omega}) =
\mathrm{diag}(\tilde{b}_{\mathrm{I},j}^s(\omega_1), \dots,
\tilde{b}_{\mathrm{I},j}^s(\omega_N))$ on `[t₀, t₁]`. -/
noncomputable def filonWeightMatrixRight {N : ℕ} (t₀ t₁ : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦ Quadrature.filonRescaledWeightRight t₀ t₁ s j (ω k)

theorem filonWeightMatrixRight_def {N : ℕ} (t₀ t₁ : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    filonWeightMatrixRight t₀ t₁ s j ω =
      Matrix.diagonal fun k ↦ Quadrature.filonRescaledWeightRight t₀ t₁ s j (ω k) :=
  rfl

@[simp]
theorem filonWeightMatrixRight_apply {N : ℕ} (t₀ t₁ : ℝ) (s j : ℕ) (ω : Fin N → ℝ)
    (m k : Fin N) :
    filonWeightMatrixRight t₀ t₁ s j ω m k =
      if m = k then Quadrature.filonRescaledWeightRight t₀ t₁ s j (ω m) else 0 := by
  rw [filonWeightMatrixRight_def, Matrix.diagonal_apply]

/-- Picard matrix-vector integral
$I[A, \boldsymbol{\psi}] = \int_{t_0}^{t_1} A(t)\boldsymbol{\psi}(t)\,\mathrm{d}t$. -/
noncomputable def picardMatVecIntegral {N : ℕ} (t₀ t₁ : ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) : Fin N → ℂ :=
  ∫ t in t₀..t₁, A t *ᵥ ψ t

theorem picardMatVecIntegral_def {N : ℕ} (t₀ t₁ : ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) :
    picardMatVecIntegral t₀ t₁ A ψ = ∫ t in t₀..t₁, A t *ᵥ ψ t :=
  rfl

@[simp]
theorem picardMatVecIntegral_zero_left {N : ℕ} (t₀ t₁ : ℝ) (ψ : ℝ → Fin N → ℂ) :
    picardMatVecIntegral t₀ t₁ (fun _ ↦ 0) ψ = 0 := by
  simp [picardMatVecIntegral_def]

@[simp]
theorem picardMatVecIntegral_zero_right {N : ℕ} (t₀ t₁ : ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    picardMatVecIntegral t₀ t₁ A (fun _ _ ↦ 0) = 0 := by
  have hzero : (fun t : ℝ ↦ A t *ᵥ (fun _ : Fin N ↦ (0 : ℂ))) = fun _ ↦ 0 := by
    ext t m
    simp only [Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  rw [picardMatVecIntegral_def, hzero, intervalIntegral.integral_zero]

theorem picardMatVecIntegral_apply {N : ℕ} (t₀ t₁ : ℝ) (ω : Fin N → ℝ)
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {ψ : ℝ → Fin N → ℂ}
    (hInt : ∀ m k : Fin N,
      IntervalIntegrable (fun t ↦ A t m k * envelopeVec ω ψ t k) MeasureTheory.volume t₀ t₁)
    (m : Fin N) :
    picardMatVecIntegral t₀ t₁ A ψ m =
      ∑ k : Fin N,
        Quadrature.oscExpIntegral t₀ t₁ (ω k) (fun t ↦ A t m k * envelopeVec ω ψ t k) := by
  have hcexp_cont : ∀ k : Fin N,
      Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ))) :=
    fun k ↦ by fun_prop
  have hterm_int : ∀ m' k : Fin N,
      IntervalIntegrable
        (fun t ↦ (A t m' k * envelopeVec ω ψ t k) *
          Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)))
        MeasureTheory.volume t₀ t₁ :=
    fun m' k ↦ (hInt m' k).mul_continuousOn (hcexp_cont k).continuousOn
  have hcoord_eq : ∀ m' : Fin N, (fun t ↦ (A t *ᵥ ψ t) m') =
      fun t ↦ ∑ k : Fin N, (A t m' k * envelopeVec ω ψ t k) *
        Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)) := by
    intro m'
    ext t
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← cexp_mul_envelopeVec ω ψ t k]
    ring
  have hvec_int : IntervalIntegrable (fun t ↦ A t *ᵥ ψ t) MeasureTheory.volume t₀ t₁ := by
    refine intervalIntegrable_pi_of_coord fun m' ↦ ?_
    have hpi : (fun t ↦ (A t *ᵥ ψ t) m') =
        ∑ k : Fin N, fun t ↦ (A t m' k * envelopeVec ω ψ t k) *
          Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)) := by
      rw [hcoord_eq m']
      ext t
      simp
    rw [hpi]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hterm_int m' k
  let proj : (Fin N → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) m
  have hproj := proj.intervalIntegral_comp_comm hvec_int
  simp only [proj, ContinuousLinearMap.proj_apply] at hproj
  rw [picardMatVecIntegral_def, ← hproj, hcoord_eq m,
    intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_int m k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Quadrature.oscExpIntegral_def]

theorem picardMatVecIntegral_eq_sub_of_ode {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {ψ : ℝ → Fin N → ℂ}
    (hode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt ψ (A t *ᵥ ψ t) (Set.Icc t₀ t₁) t)
    (hcont : ContinuousOn (fun t ↦ A t *ᵥ ψ t) (Set.Icc t₀ t₁)) :
    picardMatVecIntegral t₀ t₁ A ψ = ψ t₁ - ψ t₀ := by
  rw [picardMatVecIntegral_def]
  have hψ_cont : ContinuousOn ψ (Set.Icc t₀ t₁) :=
    fun t ht_mem ↦ (hode t ht_mem).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hψ_cont
    (fun t ht_mem ↦ (hode t (Set.Ioo_subset_Icc_self ht_mem)).hasDerivAt
      (Icc_mem_nhds ht_mem.1 ht_mem.2))
    (hcont.intervalIntegrable_of_Icc ht.le)

/-- Matrix-vector two-point Hermite–Filon quadrature rule
$\mathcal{Q}_{\boldsymbol{\omega}}^s[A, \boldsymbol{\psi}] =
\sum_{j=0}^s \frac{d^j}{dt^j}
(A(t) B_{\mathrm{E},j}^s(\boldsymbol{\omega})\boldsymbol{f}(t))|_{t_0} +
\sum_{j=0}^s \frac{d^j}{dt^j}
(A(t) B_{\mathrm{I},j}^s(\boldsymbol{\omega})\boldsymbol{f}(t))|_{t_1}$
using within-interval derivatives on `[t₀, t₁]`. -/
noncomputable def matVecFilonQuad {N : ℕ} (t₀ t₁ : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) : Fin N → ℂ :=
  ∑ j ∈ Finset.range (s + 1),
    (iteratedDerivWithin j
        (fun t ↦ (A t * filonWeightMatrixLeft t₀ t₁ s j ω) *ᵥ envelopeVec ω ψ t)
        (Set.Icc t₀ t₁) t₀ +
      iteratedDerivWithin j
        (fun t ↦ (A t * filonWeightMatrixRight t₀ t₁ s j ω) *ᵥ envelopeVec ω ψ t)
        (Set.Icc t₀ t₁) t₁)

theorem matVecFilonQuad_def {N : ℕ} (t₀ t₁ : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) :
    matVecFilonQuad t₀ t₁ s ω A ψ =
      ∑ j ∈ Finset.range (s + 1),
        (iteratedDerivWithin j
            (fun t ↦ (A t * filonWeightMatrixLeft t₀ t₁ s j ω) *ᵥ envelopeVec ω ψ t)
            (Set.Icc t₀ t₁) t₀ +
          iteratedDerivWithin j
            (fun t ↦ (A t * filonWeightMatrixRight t₀ t₁ s j ω) *ᵥ envelopeVec ω ψ t)
            (Set.Icc t₀ t₁) t₁) :=
  rfl

@[simp]
theorem matVecFilonQuad_zero_left {N : ℕ} (t₀ t₁ : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (ψ : ℝ → Fin N → ℂ) :
    matVecFilonQuad t₀ t₁ s ω (fun _ ↦ 0) ψ = 0 := by
  simp [matVecFilonQuad_def]

@[simp]
theorem matVecFilonQuad_zero_right {N : ℕ} (t₀ t₁ : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    matVecFilonQuad t₀ t₁ s ω A (fun _ _ ↦ 0) = 0 := by
  simp [matVecFilonQuad_def]

private lemma iteratedDerivWithin_matVec_diagonal_apply {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (D : Fin N → ℂ) (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (f : ℝ → Fin N → ℂ)
    {j : ℕ} (hAf : ∀ m k : Fin N, ContDiffOn ℝ j (fun t ↦ A t m k * f t k) (Set.Icc t₀ t₁))
    {x : ℝ} (hx : x ∈ Set.Icc t₀ t₁) (m : Fin N) :
    iteratedDerivWithin j
        (fun t ↦ (A t * Matrix.diagonal D) *ᵥ f t) (Set.Icc t₀ t₁) x m =
      ∑ k : Fin N, D k * iteratedDerivWithin j (fun t ↦ A t m k * f t k) (Set.Icc t₀ t₁) x := by
  have hu : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc ht
  have hcoord : ∀ m' : Fin N, (fun t ↦ ((A t * Matrix.diagonal D) *ᵥ f t) m') =
      fun t ↦ ∑ k : Fin N, D k * (A t m' k * f t k) := by
    intro m'
    ext t
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hterm_cd : ∀ m' k : Fin N,
      ContDiffOn ℝ j (fun t ↦ D k * (A t m' k * f t k)) (Set.Icc t₀ t₁) :=
    fun m' k ↦ contDiffOn_const.mul (hAf m' k)
  have hvec_cd : ContDiffOn ℝ j (fun t ↦ (A t * Matrix.diagonal D) *ᵥ f t) (Set.Icc t₀ t₁) := by
    rw [contDiffOn_pi]
    intro m'
    rw [hcoord m']
    exact ContDiffOn.sum fun k _ ↦ hterm_cd m' k
  let proj : (Fin N → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) m
  have hproj := Quadrature.iteratedDerivWithin_clm_comp ht proj hvec_cd hx
  simp only [proj, ContinuousLinearMap.proj_apply] at hproj
  have hcoord_pi : (fun t ↦ ((A t * Matrix.diagonal D) *ᵥ f t) m) =
      ∑ k : Fin N, fun t ↦ D k * (A t m k * f t k) := by
    rw [hcoord m]
    ext t
    simp
  rw [← hproj, hcoord_pi, iteratedDerivWithin_sum hx hu (fun k _ ↦ hterm_cd m k x hx)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let mulD : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (D k)
  have hmulD := Quadrature.iteratedDerivWithin_clm_comp ht mulD (hAf m k) hx
  simp

/-- Componentwise scalar Filon decomposition of `Papers.arxiv_2607_13580.matVecFilonQuad`
(`\Cref{sec:matrix-vector-product-filon}`, lines 377–385). -/
theorem matVecFilonQuad_apply {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hAf : ∀ m k : Fin N,
      ContDiffOn ℝ s (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))
    (m : Fin N) :
    matVecFilonQuad t₀ t₁ s ω A ψ m =
      ∑ k : Fin N,
        Quadrature.filonQuad t₀ t₁ s (ω k) (fun t ↦ A t m k * envelopeVec ω ψ t k) := by
  have ht0 : t₀ ∈ Set.Icc t₀ t₁ := Set.left_mem_Icc.mpr ht.le
  have ht1 : t₁ ∈ Set.Icc t₀ t₁ := Set.right_mem_Icc.mpr ht.le
  rw [matVecFilonQuad_def, Finset.sum_apply]
  have hterm : ∀ j ∈ Finset.range (s + 1),
      (iteratedDerivWithin j
          (fun t ↦ (A t * filonWeightMatrixLeft t₀ t₁ s j ω) *ᵥ envelopeVec ω ψ t)
          (Set.Icc t₀ t₁) t₀ +
        iteratedDerivWithin j
          (fun t ↦ (A t * filonWeightMatrixRight t₀ t₁ s j ω) *ᵥ envelopeVec ω ψ t)
          (Set.Icc t₀ t₁) t₁) m =
      ∑ k : Fin N,
        (Quadrature.filonRescaledWeightLeft t₀ t₁ s j (ω k) *
            iteratedDerivWithin j (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁) t₀ +
          Quadrature.filonRescaledWeightRight t₀ t₁ s j (ω k) *
            iteratedDerivWithin j (fun t ↦ A t m k * envelopeVec ω ψ t k)
              (Set.Icc t₀ t₁) t₁) := by
    intro j hj
    have hj_le : (j : WithTop ℕ∞) ≤ s :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hAf_j : ∀ m' k : Fin N,
        ContDiffOn ℝ j (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁) :=
      fun m' k ↦ (hAf m' k).of_le hj_le
    rw [Pi.add_apply, filonWeightMatrixLeft_def, filonWeightMatrixRight_def,
      iteratedDerivWithin_matVec_diagonal_apply ht _ A (envelopeVec ω ψ) hAf_j ht0 m,
      iteratedDerivWithin_matVec_diagonal_apply ht _ A (envelopeVec ω ψ) hAf_j ht1 m,
      ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Quadrature.filonQuad_def]

/-- Minimum carrier frequency magnitude $\omega_{\min} = \min_k |\omega_k|$. -/
noncomputable def filonFreqMin {N : ℕ} (ω : Fin N → ℝ) : ℝ :=
  sInf ((fun k : Fin N ↦ |ω k|) '' Set.univ)

theorem filonFreqMin_def {N : ℕ} (ω : Fin N → ℝ) :
    filonFreqMin ω = sInf ((fun k : Fin N ↦ |ω k|) '' Set.univ) :=
  rfl

theorem filonFreqMin_nonneg {N : ℕ} (ω : Fin N → ℝ) : 0 ≤ filonFreqMin ω := by
  rw [filonFreqMin_def]
  refine Real.sInf_nonneg ?_
  rintro x ⟨k, _, rfl⟩
  exact abs_nonneg (ω k)

theorem filonFreqMin_le {N : ℕ} (ω : Fin N → ℝ) (k : Fin N) :
    filonFreqMin ω ≤ |ω k| := by
  rw [filonFreqMin_def]
  exact csInf_le (Set.Finite.bddBelow (Set.toFinite _)) ⟨k, Set.mem_univ k, rfl⟩

theorem le_filonFreqMin_iff {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) (c : ℝ) :
    c ≤ filonFreqMin ω ↔ ∀ k : Fin N, c ≤ |ω k| := by
  rw [filonFreqMin_def]
  have hne : ((fun k : Fin N ↦ |ω k|) '' Set.univ).Nonempty :=
    ⟨|ω ⟨0, hN⟩|, ⟨0, hN⟩, Set.mem_univ _, rfl⟩
  constructor
  · intro hc k
    exact hc.trans (csInf_le (Set.Finite.bddBelow (Set.toFinite _)) ⟨k, Set.mem_univ k, rfl⟩)
  · intro hc
    refine le_csInf hne ?_
    rintro x ⟨k, _, rfl⟩
    exact hc k

theorem filonFreqMin_pos_iff {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) :
    0 < filonFreqMin ω ↔ ∀ k : Fin N, ω k ≠ 0 := by
  constructor
  · intro h k
    exact abs_pos.mp (lt_of_lt_of_le h (filonFreqMin_le ω k))
  · intro h
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hN⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty)
      (fun k ↦ |ω k|)
    have hle : |ω k₀| ≤ filonFreqMin ω := (le_filonFreqMin_iff hN ω |ω k₀|).mpr fun k ↦
      hk₀ ▸ Finset.inf'_le (fun k ↦ |ω k|) (Finset.mem_univ k)
    exact lt_of_lt_of_le (abs_pos.mpr (h k₀)) hle

/-- Maximum $j$-th derivative supremum norm
$g_{\max}^j = \max_{m, k} \|(a_{mk} f_k)^{(j)}\|_{L^\infty([t_0, t_1])}$. -/
noncomputable def matVecFilonDerivMax {N : ℕ} (t₀ t₁ : ℝ) (j : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) : ℝ :=
  sSup ((fun p : Fin N × Fin N ↦
    intervalSupNorm t₀ t₁
      (iteratedDerivWithin j (fun t ↦ A t p.1 p.2 * envelopeVec ω ψ t p.2)
        (Set.Icc t₀ t₁))) '' Set.univ)

theorem matVecFilonDerivMax_def {N : ℕ} (t₀ t₁ : ℝ) (j : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) :
    matVecFilonDerivMax t₀ t₁ j ω A ψ =
      sSup ((fun p : Fin N × Fin N ↦
        intervalSupNorm t₀ t₁
          (iteratedDerivWithin j (fun t ↦ A t p.1 p.2 * envelopeVec ω ψ t p.2)
            (Set.Icc t₀ t₁))) '' Set.univ) :=
  rfl

theorem matVecFilonDerivMax_nonneg {N : ℕ} (t₀ t₁ : ℝ) (j : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) :
    0 ≤ matVecFilonDerivMax t₀ t₁ j ω A ψ := by
  rw [matVecFilonDerivMax_def]
  refine Real.sSup_nonneg ?_
  rintro x ⟨p, _, rfl⟩
  exact intervalSupNorm_nonneg t₀ t₁ _

theorem le_matVecFilonDerivMax {N : ℕ} (t₀ t₁ : ℝ) (j : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ) (m k : Fin N) :
    intervalSupNorm t₀ t₁
        (iteratedDerivWithin j (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) ≤
      matVecFilonDerivMax t₀ t₁ j ω A ψ := by
  rw [matVecFilonDerivMax_def]
  exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨(m, k), Set.mem_univ (m, k), rfl⟩

theorem matVecFilonDerivMax_le {N : ℕ} {t₀ t₁ M : ℝ} (hM0 : 0 ≤ M) (j : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hM : ∀ m k : Fin N,
      intervalSupNorm t₀ t₁
        (iteratedDerivWithin j (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) ≤ M) :
    matVecFilonDerivMax t₀ t₁ j ω A ψ ≤ M := by
  rw [matVecFilonDerivMax_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Set.univ_eq_empty_iff.mpr inferInstance, Set.image_empty, Real.sSup_empty]
    exact hM0
  · refine csSup_le ⟨_, ⟨⟨0, hN⟩, ⟨0, hN⟩⟩, Set.mem_univ _, rfl⟩ ?_
    rintro x ⟨p, _, rfl⟩
    exact hM p.1 p.2

/-- **Matrix-vector Filon quadrature error bound** (`\label{thm:filon-picard-quadrature}`,
`\eqref{eq:matvec-quadrature-error}`): for any `ω : Fin N → ℝ`, `t₀ < t₁`, and
$a_{mk} f_k \in C^{2s+2}[t_0, t_1]$,
$\|I[A, \boldsymbol{\psi}] - \mathcal{Q}_{\boldsymbol{\omega}}^s[A, \boldsymbol{\psi}]\|_\infty
\le C_s (t_1 - t_0)^{s+1} \sum_{k=1}^N \max_m \|(a_{mk} f_k)^{(2s+2)}\|_{L^\infty([t_0, t_1])}
\min\bigl((t_1 - t_0)^{s+2}, |\omega_k|^{-s-2}\bigr)$. -/
theorem matVecFilon_accuracy {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hAf : ∀ m k : Fin N,
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) :
    ‖picardMatVecIntegral t₀ t₁ A ψ - matVecFilonQuad t₀ t₁ s ω A ψ‖ ≤
      filonConstant s * (t₁ - t₀) ^ (s + 1) *
        ∑ k : Fin N,
          sSup ((fun m : Fin N ↦ intervalSupNorm t₀ t₁
            (iteratedDerivWithin (2 * s + 2)
              (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
          filonScaleMin (t₁ - t₀) s (ω k) := by
  have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hC0 : 0 ≤ filonConstant s := filonConstant_nonneg s
  have hdt0 : 0 ≤ (t₁ - t₀) ^ (s + 1) := pow_nonneg hdt_pos.le _
  have hrhs_nonneg : 0 ≤ filonConstant s * (t₁ - t₀) ^ (s + 1) *
      ∑ k : Fin N,
        sSup ((fun m : Fin N ↦ intervalSupNorm t₀ t₁
          (iteratedDerivWithin (2 * s + 2)
            (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
        filonScaleMin (t₁ - t₀) s (ω k) := by
    refine mul_nonneg (mul_nonneg hC0 hdt0) (Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_)
    · refine Real.sSup_nonneg ?_
      rintro x ⟨m, _, rfl⟩
      exact intervalSupNorm_nonneg t₀ t₁ _
    · exact filonScaleMin_nonneg hdt_pos.le s (ω k)
  rw [pi_norm_le_iff_of_nonneg hrhs_nonneg]
  intro m
  have hInt : ∀ m' k : Fin N,
      IntervalIntegrable (fun t ↦ A t m' k * envelopeVec ω ψ t k) MeasureTheory.volume t₀ t₁ :=
    fun m' k ↦ (hAf m' k).continuousOn.intervalIntegrable_of_Icc ht.le
  have hs_le : (s : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
    exact_mod_cast (by omega : s ≤ 2 * s + 2)
  have hAf_s : ∀ m' k : Fin N,
      ContDiffOn ℝ s (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁) :=
    fun m' k ↦ (hAf m' k).of_le hs_le
  rw [Pi.sub_apply, picardMatVecIntegral_apply t₀ t₁ ω hInt m,
    matVecFilonQuad_apply ht s ω A ψ hAf_s m, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin N,
          (Quadrature.oscExpIntegral t₀ t₁ (ω k) (fun t ↦ A t m k * envelopeVec ω ψ t k) -
            Quadrature.filonQuad t₀ t₁ s (ω k) (fun t ↦ A t m k * envelopeVec ω ψ t k))‖
      ≤ ∑ k : Fin N,
          ‖Quadrature.oscExpIntegral t₀ t₁ (ω k) (fun t ↦ A t m k * envelopeVec ω ψ t k) -
            Quadrature.filonQuad t₀ t₁ s (ω k) (fun t ↦ A t m k * envelopeVec ω ψ t k)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ k : Fin N,
          filonConstant s *
            intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2)
                (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) *
            (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s (ω k) := by
          refine Finset.sum_le_sum fun k _ ↦ scalarFilon_accuracy ht s (ω k) (hAf m k)
    _ ≤ ∑ k : Fin N,
          filonConstant s * (t₁ - t₀) ^ (s + 1) *
            (sSup ((fun m' : Fin N ↦ intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2)
                (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
            filonScaleMin (t₁ - t₀) s (ω k)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle_sup : intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2)
                (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) ≤
              sSup ((fun m' : Fin N ↦ intervalSupNorm t₀ t₁
                (iteratedDerivWithin (2 * s + 2)
                  (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) :=
            le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨m, Set.mem_univ m, rfl⟩
          have hsc : 0 ≤ filonScaleMin (t₁ - t₀) s (ω k) :=
            filonScaleMin_nonneg hdt_pos.le s (ω k)
          calc filonConstant s *
                  intervalSupNorm t₀ t₁
                    (iteratedDerivWithin (2 * s + 2)
                      (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) *
                  (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s (ω k)
              ≤ filonConstant s *
                  sSup ((fun m' : Fin N ↦ intervalSupNorm t₀ t₁
                    (iteratedDerivWithin (2 * s + 2)
                      (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
                  (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s (ω k) := by gcongr
            _ = filonConstant s * (t₁ - t₀) ^ (s + 1) *
                  (sSup ((fun m' : Fin N ↦ intervalSupNorm t₀ t₁
                    (iteratedDerivWithin (2 * s + 2)
                      (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
                  filonScaleMin (t₁ - t₀) s (ω k)) := by ring
    _ = filonConstant s * (t₁ - t₀) ^ (s + 1) *
          ∑ k : Fin N,
            sSup ((fun m' : Fin N ↦ intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2)
                (fun t ↦ A t m' k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
            filonScaleMin (t₁ - t₀) s (ω k) := by
          rw [← Finset.mul_sum]

/-- Nonzero-frequency specialization of `Papers.arxiv_2607_13580.matVecFilon_accuracy` with
literal `min ((t₁ - t₀) ^ (s + 2)) (|ω k|⁻¹ ^ (s + 2))`. -/
theorem matVecFilon_accuracy_of_ne_zero {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    {ω : Fin N → ℝ} (hω : ∀ k : Fin N, ω k ≠ 0)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hAf : ∀ m k : Fin N,
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) :
    ‖picardMatVecIntegral t₀ t₁ A ψ - matVecFilonQuad t₀ t₁ s ω A ψ‖ ≤
      filonConstant s * (t₁ - t₀) ^ (s + 1) *
        ∑ k : Fin N,
          sSup ((fun m : Fin N ↦ intervalSupNorm t₀ t₁
            (iteratedDerivWithin (2 * s + 2)
              (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
          min ((t₁ - t₀) ^ (s + 2)) (|ω k|⁻¹ ^ (s + 2)) := by
  have hacc := matVecFilon_accuracy ht s ω A ψ hAf
  refine hacc.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [filonScaleMin_of_ne_zero _ _ (hω k)]

/-- Simplified matrix-vector Filon quadrature error bound
(`\label{cor:matvec-quadrature-simple-error}`):
$\|I[A, \boldsymbol{\psi}] - \mathcal{Q}_{\boldsymbol{\omega}}^s[A, \boldsymbol{\psi}]\|_\infty
\le N C_s g_{\max}^{2s+2} (t_1 - t_0)^{s+1}
\min\bigl((t_1 - t_0)^{s+2}, \omega_{\min}^{-s-2}\bigr)$. -/
theorem matVecFilon_simple_error {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hAf : ∀ m k : Fin N,
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) :
    ‖picardMatVecIntegral t₀ t₁ A ψ - matVecFilonQuad t₀ t₁ s ω A ψ‖ ≤
      (N : ℝ) * filonConstant s * matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ *
        (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s (filonFreqMin ω) := by
  have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hC0 : 0 ≤ filonConstant s := filonConstant_nonneg s
  have hdt0 : 0 ≤ (t₁ - t₀) ^ (s + 1) := pow_nonneg hdt_pos.le _
  have hg0 : 0 ≤ matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ :=
    matVecFilonDerivMax_nonneg t₀ t₁ (2 * s + 2) ω A ψ
  calc ‖picardMatVecIntegral t₀ t₁ A ψ - matVecFilonQuad t₀ t₁ s ω A ψ‖
      ≤ filonConstant s * (t₁ - t₀) ^ (s + 1) *
          ∑ k : Fin N,
            sSup ((fun m : Fin N ↦ intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2)
                (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ) *
            filonScaleMin (t₁ - t₀) s (ω k) :=
          matVecFilon_accuracy ht s ω A ψ hAf
    _ ≤ filonConstant s * (t₁ - t₀) ^ (s + 1) *
          ∑ _k : Fin N,
            matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ *
            filonScaleMin (t₁ - t₀) s (filonFreqMin ω) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (mul_nonneg hC0 hdt0)
          refine mul_le_mul ?_ ?_ (filonScaleMin_nonneg hdt_pos.le s (ω k)) hg0
          · refine csSup_le
              (s := (fun m : Fin N ↦ intervalSupNorm t₀ t₁
                (iteratedDerivWithin (2 * s + 2)
                  (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁))) '' Set.univ)
              ⟨_, ⟨k, Set.mem_univ k, rfl⟩⟩ ?_
            rintro x ⟨m, _, rfl⟩
            exact le_matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ m k
          · refine filonScaleMin_mono_freq (t₁ - t₀) s ?_
            rw [abs_of_nonneg (filonFreqMin_nonneg ω)]
            exact filonFreqMin_le ω k
    _ = (N : ℝ) * filonConstant s * matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ *
          (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s (filonFreqMin ω) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring

/-- Exactness of matrix-vector Filon quadrature (`\label{cor:exact-quadrature}`): if each
product $a_{mk}(t) f_k(t)$ agrees on `[t₀, t₁]` with a complex polynomial of degree at most
`2 * s + 1`, then
$\mathcal{Q}_{\boldsymbol{\omega}}^s[A, \boldsymbol{\psi}] = I[A, \boldsymbol{\psi}]$. -/
theorem matVecFilon_exact_poly {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hpoly : ∀ m k : Fin N, ∃ p : ℂ[X], p.degree ≤ 2 * s + 1 ∧
      ∀ t ∈ Set.Icc t₀ t₁, A t m k * envelopeVec ω ψ t k = p.eval (t : ℂ)) :
    matVecFilonQuad t₀ t₁ s ω A ψ = picardMatVecIntegral t₀ t₁ A ψ := by
  have hAf : ∀ m k : Fin N,
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁) := by
    intro m k
    obtain ⟨p, _, hp⟩ := hpoly m k
    exact (complex_poly_contDiff_local p _).contDiffOn.congr hp
  have hg_zero : matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ = 0 := by
    refine le_antisymm ?_ (matVecFilonDerivMax_nonneg t₀ t₁ (2 * s + 2) ω A ψ)
    refine matVecFilonDerivMax_le le_rfl (2 * s + 2) ω A ψ fun m k ↦ ?_
    obtain ⟨p, hdeg, hp⟩ := hpoly m k
    rw [intervalSupNorm_congr (fun t ht_mem ↦
      complex_poly_iteratedDerivWithin_eq_zero ht s hdeg hp ht_mem), intervalSupNorm_zero]
  have hbound := matVecFilon_simple_error ht s ω A ψ hAf
  rw [hg_zero] at hbound
  simp only [mul_zero, zero_mul] at hbound
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hbound)).symm

/-- **Local truncation error of the Filon ODE method** (`\label{cor:filon-timestepping}`,
`\eqref{eq:filon-ode-local-truncation-error}`): for any solution $\boldsymbol{\psi}$ of
$\dot{\boldsymbol{\psi}}(t) = A(t)\boldsymbol{\psi}(t)$ on `[t₀, t₁]` (`t₀ < t₁`) with
$a_{mk} f_k \in C^{2s+2}[t_0, t_1]$,
$\|\boldsymbol{\psi}(t_1) -
(\boldsymbol{\psi}(t_0) + \mathcal{Q}_{\boldsymbol{\omega}}^s[A, \boldsymbol{\psi}])\|_\infty
\le N C_s g_{\max}^{2s+2} (t_1 - t_0)^{s+1}
\min\bigl((t_1 - t_0)^{s+2}, \omega_{\min}^{-s-2}\bigr)$. -/
theorem filon_timestep_local_error {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (ω : Fin N → ℝ) (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (ψ : ℝ → Fin N → ℂ)
    (hode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt ψ (A t *ᵥ ψ t) (Set.Icc t₀ t₁) t)
    (hAf : ∀ m k : Fin N,
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ A t m k * envelopeVec ω ψ t k) (Set.Icc t₀ t₁)) :
    ‖ψ t₁ - (ψ t₀ + matVecFilonQuad t₀ t₁ s ω A ψ)‖ ≤
      (N : ℝ) * filonConstant s * matVecFilonDerivMax t₀ t₁ (2 * s + 2) ω A ψ *
        (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s (filonFreqMin ω) := by
  have hcont : ContinuousOn (fun t ↦ A t *ᵥ ψ t) (Set.Icc t₀ t₁) :=
    continuousOn_matVec_of_contDiffOn ω hAf
  have hpicard := picardMatVecIntegral_eq_sub_of_ode ht hode hcont
  have hdiff : ψ t₁ - (ψ t₀ + matVecFilonQuad t₀ t₁ s ω A ψ) =
      picardMatVecIntegral t₀ t₁ A ψ - matVecFilonQuad t₀ t₁ s ω A ψ := by
    rw [hpicard]
    abel
  rw [hdiff]
  exact matVecFilon_simple_error ht s ω A ψ hAf

/-- Exactness of the Filon method for an autonomous diagonal drift system
$A(t) \equiv -\mathrm{i}\mathrm{diag}(\boldsymbol{d})$ (`\Cref{sec:filon-for-ODEs}`,
line 441): for $\boldsymbol{\psi}(t) =
e^{-\mathrm{i}\mathrm{diag}(\boldsymbol{d})t}\boldsymbol{\psi}_0$,
taking ansatz frequencies $\boldsymbol{\omega} = -\boldsymbol{d}$ makes one timestep exact:
$\boldsymbol{\psi}(t_0) + \mathcal{Q}_{-\boldsymbol{d}}^s[A, \boldsymbol{\psi}] =
\boldsymbol{\psi}(t_1)$. -/
theorem filon_exact_autonomous_diagonal {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (d : Fin N → ℝ) (ψ₀ : Fin N → ℂ) :
    let A : ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun _ ↦ Matrix.diagonal fun k ↦ -Complex.I * (d k : ℂ)
    let ψ : ℝ → Fin N → ℂ := fun t ↦ carrierMatrix d t *ᵥ ψ₀
    ψ t₀ + matVecFilonQuad t₀ t₁ s (-d) A ψ = ψ t₁ := by
  intro A ψ
  have henv : ∀ t : ℝ, ∀ k : Fin N, envelopeVec (-d) ψ t k = ψ₀ k := by
    intro t k
    simp only [ψ, envelopeVec_apply, carrierMatrix_def, Matrix.mulVec_diagonal, Pi.neg_apply,
      Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add]
    have hsum : -Complex.I * -(d k : ℂ) * (t : ℂ) + -Complex.I * (d k : ℂ) * (t : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero, one_mul]
  have hpoly : ∀ m k : Fin N, ∃ p : ℂ[X], p.degree ≤ 2 * s + 1 ∧
      ∀ t ∈ Set.Icc t₀ t₁, A t m k * envelopeVec (-d) ψ t k = p.eval (t : ℂ) := by
    intro m k
    refine ⟨Polynomial.C (A 0 m k * ψ₀ k), ?_, fun t _ ↦ ?_⟩
    · exact Polynomial.degree_C_le.trans (by exact_mod_cast (by omega : 0 ≤ 2 * s + 1))
    · rw [henv t k]
      simp [A]
  have hexact := matVecFilon_exact_poly ht s (-d) A ψ hpoly
  have hode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt ψ (A t *ᵥ ψ t) (Set.Icc t₀ t₁) t := by
    intro t _
    have hψ_eq : ψ = ∑ k : Fin N, fun τ : ℝ ↦ Pi.single (M := fun _ : Fin N ↦ ℂ) k (ψ τ k) := by
      ext τ k; simp
    have hder_eq :
        A t *ᵥ ψ t = ∑ k : Fin N, Pi.single (M := fun _ : Fin N ↦ ℂ) k ((A t *ᵥ ψ t) k) := by
      ext k; simp
    have hterm_deriv : ∀ k : Fin N,
        HasDerivWithinAt (fun τ : ℝ ↦ Pi.single (M := fun _ : Fin N ↦ ℂ) k (ψ τ k))
          (Pi.single (M := fun _ : Fin N ↦ ℂ) k ((A t *ᵥ ψ t) k)) (Set.Icc t₀ t₁) t := by
      intro k
      have hfn : (fun τ : ℝ ↦ ψ τ k) =
          fun τ : ℝ ↦ Complex.exp (-Complex.I * (d k : ℂ) * (τ : ℂ)) * ψ₀ k := by
        ext τ; simp [ψ, carrierMatrix_def, Matrix.mulVec_diagonal]
      have hd : HasDerivAt (fun τ : ℝ ↦ ψ τ k)
          ((-Complex.I * (d k : ℂ) * Complex.exp (-Complex.I * (d k : ℂ) * (t : ℂ))) * ψ₀ k) t := by
        rw [hfn]
        exact (hasDerivAt_cexp_const_mul_local (-Complex.I * (d k : ℂ)) t).mul_const (ψ₀ k)
      have hrhs : (A t *ᵥ ψ t) k =
          (-Complex.I * (d k : ℂ) * Complex.exp (-Complex.I * (d k : ℂ) * (t : ℂ))) * ψ₀ k := by
        simp only [A, ψ, carrierMatrix_def, Matrix.mulVec_diagonal]
        ring
      rw [hrhs]
      let singleCLM : ℂ →L[ℝ] (Fin N → ℂ) :=
        (LinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k).toContinuousLinearMap
      exact (singleCLM.hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt
    have hsum_deriv :
        HasDerivWithinAt (∑ k : Fin N, fun τ : ℝ ↦ Pi.single (M := fun _ : Fin N ↦ ℂ) k (ψ τ k))
          (∑ k : Fin N, Pi.single (M := fun _ : Fin N ↦ ℂ) k ((A t *ᵥ ψ t) k))
          (Set.Icc t₀ t₁) t :=
      HasDerivWithinAt.sum fun k _ ↦ hterm_deriv k
    simpa [← hψ_eq, ← hder_eq] using hsum_deriv
  have hcont : ContinuousOn (fun t ↦ A t *ᵥ ψ t) (Set.Icc t₀ t₁) := by
    rw [continuousOn_pi]
    intro k
    have hfn : (fun t : ℝ ↦ (A t *ᵥ ψ t) k) =
        fun t : ℝ ↦ (-Complex.I * (d k : ℂ)) *
          (Complex.exp (-Complex.I * (d k : ℂ) * (t : ℂ)) * ψ₀ k) := by
      ext t; simp [A, ψ, carrierMatrix_def, Matrix.mulVec_diagonal]
    rw [hfn]
    fun_prop
  rw [hexact, picardMatVecIntegral_eq_sub_of_ode ht hode hcont]
  abel

/-- ODE-solution variant of `Papers.arxiv_2607_13580.filon_exact_autonomous_diagonal`: for any
solution $\boldsymbol{\psi}$ of
$\dot{\boldsymbol{\psi}}(t) = -\mathrm{i}\mathrm{diag}(\boldsymbol{d})\boldsymbol{\psi}(t)$
on `[t₀, t₁]`, one timestep of the Filon method with $\boldsymbol{\omega} = -\boldsymbol{d}$
is exact. -/
theorem filon_exact_autonomous_diagonal_of_ode {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (d : Fin N → ℝ) (ψ : ℝ → Fin N → ℂ)
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt ψ
        ((Matrix.diagonal fun k ↦ -Complex.I * (d k : ℂ)) *ᵥ ψ t)
        (Set.Icc t₀ t₁) t) :
    ψ t₀ +
      matVecFilonQuad t₀ t₁ s (-d)
        (fun _ ↦ Matrix.diagonal fun k ↦ -Complex.I * (d k : ℂ)) ψ =
      ψ t₁ := by
  let A : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun _ ↦ Matrix.diagonal fun k ↦ -Complex.I * (d k : ℂ)
  have hψ_cont : ContinuousOn ψ (Set.Icc t₀ t₁) :=
    fun t ht_mem ↦ (hode t ht_mem).continuousWithinAt
  have henv_const : ∀ t ∈ Set.Icc t₀ t₁, ∀ k : Fin N,
      envelopeVec (-d) ψ t k = envelopeVec (-d) ψ t₀ k := by
    intro t ht_mem k
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht₀t
    · rfl
    · let g : ℝ → ℂ := fun τ ↦ envelopeVec (-d) ψ τ k
      have hg_cont : ContinuousOn g (Set.Icc t₀ t) := by
        have hfn : g = fun τ : ℝ ↦
            Complex.exp (Complex.I * (d k : ℂ) * (τ : ℂ)) * ψ τ k := by
          ext τ; simp [g, envelopeVec_apply]
        rw [hfn]
        exact ((by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (Complex.I * (d k : ℂ) * (τ : ℂ))).continuousOn.mul
          ((continuousOn_pi.mp hψ_cont) k)).mono (Set.Icc_subset_Icc_right ht_mem.2)
      have hg_deriv : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt g 0 τ := by
        intro τ hτ
        have hτ_ioo : τ ∈ Set.Ioo t₀ t₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 ht_mem.2⟩
        have hτ_icc : τ ∈ Set.Icc t₀ t₁ := Set.Ioo_subset_Icc_self hτ_ioo
        have hψ_at : HasDerivAt ψ (A τ *ᵥ ψ τ) τ :=
          (hode τ hτ_icc).hasDerivAt (Icc_mem_nhds hτ_ioo.1 hτ_ioo.2)
        let proj : (Fin N → ℂ) →L[ℝ] ℂ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k
        have hψk : HasDerivAt (fun u : ℝ ↦ ψ u k) ((A τ *ᵥ ψ τ) k) τ :=
          proj.hasFDerivAt.comp_hasDerivAt τ hψ_at
        have hexp := hasDerivAt_cexp_const_mul_local (Complex.I * (d k : ℂ)) τ
        have hfn : g = fun u : ℝ ↦
            Complex.exp (Complex.I * (d k : ℂ) * (u : ℂ)) * ψ u k := by
          ext u; simp [g, envelopeVec_apply]
        rw [hfn]
        convert hexp.mul hψk using 1
        simp only [A, Matrix.mulVec_diagonal]
        ring
      have hg_re_cont : ContinuousOn (fun τ ↦ (g τ).re) (Set.Icc t₀ t) :=
        Complex.continuous_re.comp_continuousOn hg_cont
      have hg_im_cont : ContinuousOn (fun τ ↦ (g τ).im) (Set.Icc t₀ t) :=
        Complex.continuous_im.comp_continuousOn hg_cont
      have hg_re_deriv : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun τ ↦ (g τ).re) 0 τ :=
        fun τ hτ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hg_deriv τ hτ)
      have hg_im_deriv : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun τ ↦ (g τ).im) 0 τ :=
        fun τ hτ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hg_deriv τ hτ)
      obtain ⟨_, _, hc_re⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ (g τ).re) (fun _ ↦ 0)
        ht₀t hg_re_cont hg_re_deriv
      obtain ⟨_, _, hc_im⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ (g τ).im) (fun _ ↦ 0)
        ht₀t hg_im_cont hg_im_deriv
      have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht₀t.ne'
      have hre_eq : (g t).re = (g t₀).re := by
        symm at hc_re
        rw [div_eq_zero_iff] at hc_re
        exact sub_eq_zero.mp (hc_re.resolve_right hsub_ne)
      have him_eq : (g t).im = (g t₀).im := by
        symm at hc_im
        rw [div_eq_zero_iff] at hc_im
        exact sub_eq_zero.mp (hc_im.resolve_right hsub_ne)
      exact Complex.ext hre_eq him_eq
  have hpoly : ∀ m k : Fin N, ∃ p : ℂ[X], p.degree ≤ 2 * s + 1 ∧
      ∀ t ∈ Set.Icc t₀ t₁, A t m k * envelopeVec (-d) ψ t k = p.eval (t : ℂ) := by
    intro m k
    refine ⟨Polynomial.C (A 0 m k * envelopeVec (-d) ψ t₀ k), ?_, fun t ht_mem ↦ ?_⟩
    · exact Polynomial.degree_C_le.trans (by exact_mod_cast (by omega : 0 ≤ 2 * s + 1))
    · rw [henv_const t ht_mem k]
      simp [A]
  have hexact := matVecFilon_exact_poly ht s (-d) A ψ hpoly
  have hcont : ContinuousOn (fun t ↦ A t *ᵥ ψ t) (Set.Icc t₀ t₁) := by
    rw [continuousOn_pi]
    intro k
    have hfn : (fun t : ℝ ↦ (A t *ᵥ ψ t) k) =
        fun t : ℝ ↦ (-Complex.I * (d k : ℂ)) * ψ t k := by
      ext t; simp [A, Matrix.mulVec_diagonal]
    rw [hfn]
    exact continuousOn_const.mul ((continuousOn_pi.mp hψ_cont) k)
  rw [hexact, picardMatVecIntegral_eq_sub_of_ode ht hode hcont]
  abel

/-- One timestep of the Controlled Filon method (`\eqref{eq:controlled-filon-quadrature-timestep}`)
for a multicarrier controlled linear ODE system
$\dot{\boldsymbol{\psi}}(t) = \sum_{k=1}^{N_{\mathrm{H}}} \sum_{l=1}^{N_{\mathrm{F},k}}
\tilde{c}_{k,l}(t) e^{\mathrm{i}\nu_{k,l} t} A_k \boldsymbol{\psi}(t)$ on `[t₀, t₁]`. -/
noncomputable def controlledFilonStep {N NH : ℕ} (t₀ t₁ : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (ψ : ℝ → Fin N → ℂ) : Fin N → ℂ :=
  ψ t₀ + ∑ k : Fin NH, ∑ l : Fin (NF k),
    matVecFilonQuad t₀ t₁ s (fun i ↦ ω i + ν k l) (fun t ↦ c k l t • A k)
      (fun t ↦ Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ)) • ψ t)

theorem controlledFilonStep_def {N NH : ℕ} (t₀ t₁ : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (ψ : ℝ → Fin N → ℂ) :
    controlledFilonStep t₀ t₁ s ω NF A c ν ψ =
      ψ t₀ + ∑ k : Fin NH, ∑ l : Fin (NF k),
        matVecFilonQuad t₀ t₁ s (fun i ↦ ω i + ν k l) (fun t ↦ c k l t • A k)
          (fun t ↦ Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ)) • ψ t) :=
  rfl

private lemma controlledFilon_quad_term_eq {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (ω : Fin N → ℝ) (Ak : Matrix (Fin N) (Fin N) ℂ) (ckl : ℝ → ℂ) (νkl : ℝ)
    (ψ : ℝ → Fin N → ℂ)
    (hcf : ∀ j : Fin N, ContDiffOn ℝ s (fun t ↦ ckl t * envelopeVec ω ψ t j) (Set.Icc t₀ t₁)) :
    matVecFilonQuad t₀ t₁ s (fun i ↦ ω i + νkl) (fun t ↦ ckl t • Ak)
        (fun t ↦ Complex.exp (Complex.I * (νkl : ℂ) * (t : ℂ)) • ψ t) =
      Ak *ᵥ (∑ j ∈ Finset.range (s + 1),
        filonWeightMatrixLeft t₀ t₁ s j (fun i ↦ ω i + νkl) *ᵥ
          iteratedDerivWithin j (fun t ↦ ckl t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₀) +
      Ak *ᵥ (∑ j ∈ Finset.range (s + 1),
        filonWeightMatrixRight t₀ t₁ s j (fun i ↦ ω i + νkl) *ᵥ
          iteratedDerivWithin j (fun t ↦ ckl t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₁) := by
  have ht0 : t₀ ∈ Set.Icc t₀ t₁ := Set.left_mem_Icc.mpr ht.le
  have ht1 : t₁ ∈ Set.Icc t₀ t₁ := Set.right_mem_Icc.mpr ht.le
  let ωkl : Fin N → ℝ := fun i ↦ ω i + νkl
  let ψkl : ℝ → Fin N → ℂ := fun t ↦ Complex.exp (Complex.I * (νkl : ℂ) * (t : ℂ)) • ψ t
  have henv : ∀ t : ℝ, envelopeVec ωkl ψkl t = envelopeVec ω ψ t :=
    fun t ↦ envelopeVec_add_freq_cexp_smul ω νkl ψ t
  have hcf_cd : ContDiffOn ℝ s (fun t ↦ ckl t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) := by
    rw [contDiffOn_pi]
    intro j
    exact hcf j
  have hpull : ∀ (B : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) {x : ℝ},
      j ≤ s → x ∈ Set.Icc t₀ t₁ →
      iteratedDerivWithin j
          (fun t ↦ ((ckl t • Ak) * B) *ᵥ envelopeVec ωkl ψkl t) (Set.Icc t₀ t₁) x =
        Ak *ᵥ (B *ᵥ iteratedDerivWithin j (fun t ↦ ckl t • envelopeVec ω ψ t)
          (Set.Icc t₀ t₁) x) := by
    intro B j x hj hx
    have hfn : (fun t ↦ ((ckl t • Ak) * B) *ᵥ envelopeVec ωkl ψkl t) =
        fun t ↦ (Ak * B) *ᵥ (ckl t • envelopeVec ω ψ t) := by
      ext t m
      rw [henv t]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    let φ : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
      ((Ak * B).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
    have hφ : (fun t ↦ (Ak * B) *ᵥ (ckl t • envelopeVec ω ψ t)) =
        fun t ↦ φ (ckl t • envelopeVec ω ψ t) := rfl
    have hj_le : (j : WithTop ℕ∞) ≤ s := Nat.cast_le.mpr hj
    rw [hfn, hφ, Quadrature.iteratedDerivWithin_clm_comp ht φ (hcf_cd.of_le hj_le) hx]
    simp [φ, Matrix.mulVec_mulVec]
  rw [matVecFilonQuad_def, Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hpull (filonWeightMatrixLeft t₀ t₁ s j ωkl) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ht0
  · rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hpull (filonWeightMatrixRight t₀ t₁ s j ωkl) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ht1

/-- Algebraic linear-system equivalence for the Controlled Filon timestepping rule
(`\eqref{eq:controlled-filon-timestep-system-of-equations}`):
$\boldsymbol{\psi}_1 = \mathrm{controlledFilonStep}$ if and only if
$\boldsymbol{\psi}_1 - \sum_{k,l,j} A_k B_{\mathrm{I},j}^s(\tilde{\boldsymbol{\omega}}_{k,l})
(\tilde{c}_{k,l}\boldsymbol{f})^{(j)}(t_1) =
\boldsymbol{\psi}(t_0) + \sum_{k,l,j} A_k B_{\mathrm{E},j}^s(\tilde{\boldsymbol{\omega}}_{k,l})
(\tilde{c}_{k,l}\boldsymbol{f})^{(j)}(t_0)$. -/
theorem controlledFilon_eq_system {N NH : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (ω : Fin N → ℝ) (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (ψ : ℝ → Fin N → ℂ)
    (hcf : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N),
      ContDiffOn ℝ s (fun t ↦ c k l t * envelopeVec ω ψ t j) (Set.Icc t₀ t₁))
    (ψ₁ : Fin N → ℂ) :
    ψ₁ = controlledFilonStep t₀ t₁ s ω NF A c ν ψ ↔
      ψ₁ - ∑ k : Fin NH, A k *ᵥ ∑ l : Fin (NF k), ∑ j ∈ Finset.range (s + 1),
        filonWeightMatrixRight t₀ t₁ s j (fun i ↦ ω i + ν k l) *ᵥ
          iteratedDerivWithin j (fun t ↦ c k l t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₁ =
      ψ t₀ + ∑ k : Fin NH, A k *ᵥ ∑ l : Fin (NF k), ∑ j ∈ Finset.range (s + 1),
        filonWeightMatrixLeft t₀ t₁ s j (fun i ↦ ω i + ν k l) *ᵥ
          iteratedDerivWithin j (fun t ↦ c k l t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₀ := by
  let expTerm : Fin NH → Fin N → ℂ := fun k ↦
    A k *ᵥ ∑ l : Fin (NF k), ∑ j ∈ Finset.range (s + 1),
      filonWeightMatrixLeft t₀ t₁ s j (fun i ↦ ω i + ν k l) *ᵥ
        iteratedDerivWithin j (fun t ↦ c k l t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₀
  let impTerm : Fin NH → Fin N → ℂ := fun k ↦
    A k *ᵥ ∑ l : Fin (NF k), ∑ j ∈ Finset.range (s + 1),
      filonWeightMatrixRight t₀ t₁ s j (fun i ↦ ω i + ν k l) *ᵥ
        iteratedDerivWithin j (fun t ↦ c k l t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₁
  have hstep_eq : controlledFilonStep t₀ t₁ s ω NF A c ν ψ =
      ψ t₀ + ∑ k : Fin NH, impTerm k + ∑ k : Fin NH, expTerm k := by
    rw [controlledFilonStep_def]
    have hk_eq : ∀ k : Fin NH,
        (∑ l : Fin (NF k),
          matVecFilonQuad t₀ t₁ s (fun i ↦ ω i + ν k l) (fun t ↦ c k l t • A k)
            (fun t ↦ Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ)) • ψ t)) =
        expTerm k + impTerm k := by
      intro k
      have hl_eq : ∀ l : Fin (NF k),
          matVecFilonQuad t₀ t₁ s (fun i ↦ ω i + ν k l) (fun t ↦ c k l t • A k)
            (fun t ↦ Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ)) • ψ t) =
          A k *ᵥ (∑ j ∈ Finset.range (s + 1),
            filonWeightMatrixLeft t₀ t₁ s j (fun i ↦ ω i + ν k l) *ᵥ
              iteratedDerivWithin j (fun t ↦ c k l t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₀) +
          A k *ᵥ (∑ j ∈ Finset.range (s + 1),
            filonWeightMatrixRight t₀ t₁ s j (fun i ↦ ω i + ν k l) *ᵥ
              iteratedDerivWithin j (fun t ↦ c k l t • envelopeVec ω ψ t) (Set.Icc t₀ t₁) t₁) :=
        fun l ↦ controlledFilon_quad_term_eq ht s ω (A k) (c k l) (ν k l) ψ (hcf k l)
      rw [Finset.sum_congr rfl (fun l _ ↦ hl_eq l), Finset.sum_add_distrib,
        ← Matrix.mulVec_sum, ← Matrix.mulVec_sum]
    rw [Finset.sum_congr rfl (fun k _ ↦ hk_eq k), Finset.sum_add_distrib]
    abel
  change ψ₁ = controlledFilonStep t₀ t₁ s ω NF A c ν ψ ↔
    ψ₁ - ∑ k : Fin NH, impTerm k = ψ t₀ + ∑ k : Fin NH, expTerm k
  rw [hstep_eq, sub_eq_iff_eq_add]
  constructor <;> intro h <;> rw [h] <;> abel

/-- **Local truncation error of the Controlled Filon method** (`\label{cor:controlled-filon}`,
`\eqref{eq:controlled-filon-local-truncation-error}`): for any solution $\boldsymbol{\psi}$ of
$\dot{\boldsymbol{\psi}}(t) = \sum_{k=1}^{N_{\mathrm{H}}} \sum_{l=1}^{N_{\mathrm{F},k}}
\tilde{c}_{k,l}(t) e^{\mathrm{i}\nu_{k,l} t} A_k \boldsymbol{\psi}(t)$ on `[t₀, t₁]`
(`t₀ < t₁`) with $\tilde{c}_{k,l} f_j \in C^{2s+2}[t_0, t_1]$,
$\|\boldsymbol{\psi}(t_1) - \mathrm{controlledFilonStep}\|_\infty \le
C_s (t_1 - t_0)^{s+1} \sum_{k=1}^{N_{\mathrm{H}}} \sum_{l=1}^{N_{\mathrm{F},k}} \sum_{j=1}^N
\|(\tilde{c}_{k,l} f_j)^{(2s+2)}\|_{L^\infty([t_0, t_1])}
\min\bigl((t_1 - t_0)^{s+2}, |\omega_j + \nu_{k,l}|^{-s-2}\bigr)
\max_m |(A_k)_{mj}|$. -/
theorem controlledFilon_local_error {N NH : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (ω : Fin N → ℝ) (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (ψ : ℝ → Fin N → ℂ)
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt ψ
        ((∑ k : Fin NH, (∑ l : Fin (NF k),
          c k l t * Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ))) • A k) *ᵥ ψ t)
        (Set.Icc t₀ t₁) t)
    (hcf : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N),
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j) (Set.Icc t₀ t₁)) :
    ‖ψ t₁ - controlledFilonStep t₀ t₁ s ω NF A c ν ψ‖ ≤
      filonConstant s * (t₁ - t₀) ^ (s + 1) *
        ∑ k : Fin NH, ∑ l : Fin (NF k), ∑ j : Fin N,
          intervalSupNorm t₀ t₁
            (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j)
              (Set.Icc t₀ t₁)) *
          filonScaleMin (t₁ - t₀) s (ω j + ν k l) *
          sSup ((fun m : Fin N ↦ ‖A k m j‖) '' Set.univ) := by
  let A_tot : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦
    ∑ k : Fin NH, (∑ l : Fin (NF k),
      c k l t * Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ))) • A k
  let Akl : (k : Fin NH) → Fin (NF k) → ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun k l t ↦ c k l t • A k
  let ψkl : (k : Fin NH) → Fin (NF k) → ℝ → Fin N → ℂ :=
    fun k l t ↦ Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ)) • ψ t
  let ωkl : (k : Fin NH) → Fin (NF k) → Fin N → ℝ :=
    fun k l i ↦ ω i + ν k l
  have hprod_cd : ∀ (k : Fin NH) (l : Fin (NF k)) (m j : Fin N),
      ContDiffOn ℝ (2 * s + 2)
        (fun t ↦ Akl k l t m j * envelopeVec (ωkl k l) (ψkl k l) t j) (Set.Icc t₀ t₁) := by
    intro k l m j
    have hfn : (fun t ↦ Akl k l t m j * envelopeVec (ωkl k l) (ψkl k l) t j) =
        fun t ↦ A k m j * (c k l t * envelopeVec ω ψ t j) := by
      ext t
      rw [envelopeVec_add_freq_cexp_smul]
      simp only [Akl, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hfn]
    exact contDiffOn_const.mul (hcf k l j)
  have hterm_cont : ∀ (k : Fin NH) (l : Fin (NF k)),
      ContinuousOn (fun t ↦ Akl k l t *ᵥ ψkl k l t) (Set.Icc t₀ t₁) :=
    fun k l ↦ continuousOn_matVec_of_contDiffOn (ωkl k l) (hprod_cd k l)
  have htot_eq : ∀ t : ℝ, A_tot t *ᵥ ψ t =
      ∑ k : Fin NH, ∑ l : Fin (NF k), Akl k l t *ᵥ ψkl k l t := by
    intro t
    ext m
    simp only [A_tot, Akl, ψkl, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htot_cont : ContinuousOn (fun t ↦ A_tot t *ᵥ ψ t) (Set.Icc t₀ t₁) := by
    have hfn : (fun t ↦ A_tot t *ᵥ ψ t) =
        fun t ↦ ∑ k : Fin NH, ∑ l : Fin (NF k), Akl k l t *ᵥ ψkl k l t := by
      ext t; rw [htot_eq t]
    rw [hfn]
    exact (contDiffOn_zero (𝕜 := ℝ)).mp (ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
      (contDiffOn_zero (𝕜 := ℝ)).mpr (hterm_cont k l))
  have hpicard : ψ t₁ - ψ t₀ =
      ∑ k : Fin NH, ∑ l : Fin (NF k), picardMatVecIntegral t₀ t₁ (Akl k l) (ψkl k l) := by
    rw [← picardMatVecIntegral_eq_sub_of_ode ht hode htot_cont, picardMatVecIntegral_def]
    have hfn : (fun t ↦ A_tot t *ᵥ ψ t) =
        fun t ↦ ∑ k : Fin NH, ∑ l : Fin (NF k), Akl k l t *ᵥ ψkl k l t := by
      ext t; rw [htot_eq t]
    rw [hfn, intervalIntegral.integral_finsetSum (fun k _ ↦ by
      have hpi : (fun t ↦ ∑ l : Fin (NF k), Akl k l t *ᵥ ψkl k l t) =
          ∑ l : Fin (NF k), fun t ↦ Akl k l t *ᵥ ψkl k l t := by
        ext t m; simp [Finset.sum_apply]
      rw [hpi]
      exact IntervalIntegrable.sum Finset.univ fun l _ ↦
        (hterm_cont k l).intervalIntegrable_of_Icc ht.le)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun l _ ↦
      (hterm_cont k l).intervalIntegrable_of_Icc ht.le]
    rfl
  have hdiff : ψ t₁ - controlledFilonStep t₀ t₁ s ω NF A c ν ψ =
      ∑ k : Fin NH, ∑ l : Fin (NF k),
        (picardMatVecIntegral t₀ t₁ (Akl k l) (ψkl k l) -
          matVecFilonQuad t₀ t₁ s (ωkl k l) (Akl k l) (ψkl k l)) := by
    rw [controlledFilonStep_def, ← sub_sub, hpicard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hterm_bound : ∀ (k : Fin NH) (l : Fin (NF k)),
      ‖picardMatVecIntegral t₀ t₁ (Akl k l) (ψkl k l) -
          matVecFilonQuad t₀ t₁ s (ωkl k l) (Akl k l) (ψkl k l)‖ ≤
        filonConstant s * (t₁ - t₀) ^ (s + 1) *
          ∑ j : Fin N,
            intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j)
                (Set.Icc t₀ t₁)) *
            filonScaleMin (t₁ - t₀) s (ω j + ν k l) *
            sSup ((fun m : Fin N ↦ ‖A k m j‖) '' Set.univ) := by
    intro k l
    refine (matVecFilon_accuracy ht s (ωkl k l) (Akl k l) (ψkl k l) (hprod_cd k l)).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let Iklj : ℝ := intervalSupNorm t₀ t₁
      (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j) (Set.Icc t₀ t₁))
    have hm_eq : ∀ m : Fin N, intervalSupNorm t₀ t₁
        (iteratedDerivWithin (2 * s + 2)
          (fun t ↦ Akl k l t m j * envelopeVec (ωkl k l) (ψkl k l) t j)
          (Set.Icc t₀ t₁)) =
        Iklj * ‖A k m j‖ := by
      intro m
      have hderiv_congr : ∀ t ∈ Set.Icc t₀ t₁,
          iteratedDerivWithin (2 * s + 2)
            (fun τ ↦ Akl k l τ m j * envelopeVec (ωkl k l) (ψkl k l) τ j)
            (Set.Icc t₀ t₁) t =
          A k m j * iteratedDerivWithin (2 * s + 2)
            (fun τ ↦ c k l τ * envelopeVec ω ψ τ j) (Set.Icc t₀ t₁) t := by
        intro t ht_mem
        have hfn : (fun τ ↦ Akl k l τ m j * envelopeVec (ωkl k l) (ψkl k l) τ j) =
            fun τ ↦ A k m j * (c k l τ * envelopeVec ω ψ τ j) := by
          ext τ
          rw [envelopeVec_add_freq_cexp_smul]
          simp only [Akl, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hfn]
        let mulA : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (A k m j)
        exact Quadrature.iteratedDerivWithin_clm_comp ht mulA (hcf k l j) ht_mem
      rw [intervalSupNorm_congr hderiv_congr,
        intervalSupNorm_const_mul (A k m j)
          ((hcf k l j).continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc ht)),
        mul_comm]
    have hfun_eq : (fun m : Fin N ↦ intervalSupNorm t₀ t₁
        (iteratedDerivWithin (2 * s + 2)
          (fun t ↦ Akl k l t m j * envelopeVec (ωkl k l) (ψkl k l) t j)
          (Set.Icc t₀ t₁))) =
        fun m : Fin N ↦ Iklj * ‖A k m j‖ := funext hm_eq
    rw [hfun_eq, sSup_const_mul_image_univ (intervalSupNorm_nonneg t₀ t₁ _)]
    ring
  rw [hdiff]
  calc ‖∑ k : Fin NH, ∑ l : Fin (NF k),
          (picardMatVecIntegral t₀ t₁ (Akl k l) (ψkl k l) -
            matVecFilonQuad t₀ t₁ s (ωkl k l) (Akl k l) (ψkl k l))‖
      ≤ ∑ k : Fin NH, ‖∑ l : Fin (NF k),
          (picardMatVecIntegral t₀ t₁ (Akl k l) (ψkl k l) -
            matVecFilonQuad t₀ t₁ s (ωkl k l) (Akl k l) (ψkl k l))‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin NH, ∑ l : Fin (NF k),
          ‖picardMatVecIntegral t₀ t₁ (Akl k l) (ψkl k l) -
            matVecFilonQuad t₀ t₁ s (ωkl k l) (Akl k l) (ψkl k l)‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
    _ ≤ ∑ k : Fin NH, ∑ l : Fin (NF k),
          filonConstant s * (t₁ - t₀) ^ (s + 1) *
            ∑ j : Fin N,
              intervalSupNorm t₀ t₁
                (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j)
                  (Set.Icc t₀ t₁)) *
              filonScaleMin (t₁ - t₀) s (ω j + ν k l) *
              sSup ((fun m : Fin N ↦ ‖A k m j‖) '' Set.univ) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm_bound k l
    _ = filonConstant s * (t₁ - t₀) ^ (s + 1) *
          ∑ k : Fin NH, ∑ l : Fin (NF k), ∑ j : Fin N,
            intervalSupNorm t₀ t₁
              (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j)
                (Set.Icc t₀ t₁)) *
            filonScaleMin (t₁ - t₀) s (ω j + ν k l) *
            sSup ((fun m : Fin N ↦ ‖A k m j‖) '' Set.univ) := by
          simp_rw [← Finset.mul_sum]

/-- Nonzero-modified-frequency specialization of
`Papers.arxiv_2607_13580.controlledFilon_local_error`
with literal `min ((t₁ - t₀) ^ (s + 2)) (|ω j + ν k l|⁻¹ ^ (s + 2))`. -/
theorem controlledFilon_local_error_of_ne_zero {N NH : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (ω : Fin N → ℝ) (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (hων : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N), ω j + ν k l ≠ 0)
    (ψ : ℝ → Fin N → ℂ)
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt ψ
        ((∑ k : Fin NH, (∑ l : Fin (NF k),
          c k l t * Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ))) • A k) *ᵥ ψ t)
        (Set.Icc t₀ t₁) t)
    (hcf : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N),
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j) (Set.Icc t₀ t₁)) :
    ‖ψ t₁ - controlledFilonStep t₀ t₁ s ω NF A c ν ψ‖ ≤
      filonConstant s * (t₁ - t₀) ^ (s + 1) *
        ∑ k : Fin NH, ∑ l : Fin (NF k), ∑ j : Fin N,
          intervalSupNorm t₀ t₁
            (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j)
              (Set.Icc t₀ t₁)) *
          min ((t₁ - t₀) ^ (s + 2)) (|ω j + ν k l|⁻¹ ^ (s + 2)) *
          sSup ((fun m : Fin N ↦ ‖A k m j‖) '' Set.univ) := by
  have herr := controlledFilon_local_error ht s ω NF A c ν ψ hode hcf
  refine herr.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [filonScaleMin_of_ne_zero _ _ (hων k l j)]

/-- Exactness of the Controlled Filon method (`\Cref{sec:controlled-filon}`, line 502):
when each product $\tilde{c}_{k,l}(t) f_j(t)$ agrees on `[t₀, t₁]` with a complex
polynomial of degree at most `2 * s + 1`, one timestep of Controlled Filon is exact:
$\mathrm{controlledFilonStep} = \boldsymbol{\psi}(t_1)$. -/
theorem controlledFilon_exact_poly {N NH : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (ω : Fin N → ℝ) (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (ψ : ℝ → Fin N → ℂ)
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt ψ
        ((∑ k : Fin NH, (∑ l : Fin (NF k),
          c k l t * Complex.exp (Complex.I * (ν k l : ℂ) * (t : ℂ))) • A k) *ᵥ ψ t)
        (Set.Icc t₀ t₁) t)
    (hpoly : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N),
      ∃ p : ℂ[X], p.degree ≤ 2 * s + 1 ∧
        ∀ t ∈ Set.Icc t₀ t₁, c k l t * envelopeVec ω ψ t j = p.eval (t : ℂ)) :
    controlledFilonStep t₀ t₁ s ω NF A c ν ψ = ψ t₁ := by
  have hcf : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N),
      ContDiffOn ℝ (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j) (Set.Icc t₀ t₁) := by
    intro k l j
    obtain ⟨p, _, hp⟩ := hpoly k l j
    exact (complex_poly_contDiff_local p _).contDiffOn.congr hp
  have herr := controlledFilon_local_error ht s ω NF A c ν ψ hode hcf
  have hzero : ∀ (k : Fin NH) (l : Fin (NF k)) (j : Fin N),
      intervalSupNorm t₀ t₁
        (iteratedDerivWithin (2 * s + 2) (fun t ↦ c k l t * envelopeVec ω ψ t j)
          (Set.Icc t₀ t₁)) = 0 := by
    intro k l j
    obtain ⟨p, hdeg, hp⟩ := hpoly k l j
    rw [intervalSupNorm_congr (fun t ht_mem ↦
      complex_poly_iteratedDerivWithin_eq_zero ht s hdeg hp ht_mem), intervalSupNorm_zero]
  simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero] at herr
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp herr)).symm

end Papers.arxiv_2607_13580
