module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22460.CutoutRegions

/-!
# Applications to GMRES and Rational Arnoldi Convergence Bounds

This module formalizes Section 5 (lines 419–454) of Michel Crouzeix and Anne Greenbaum,
*Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`), deriving GMRES
residual bounds and rational Arnoldi approximation bounds on $K$-spectral sets, on the
numerical range $\overline{W(A)}$ with $K = 2$, and on circular cutout regions with $K = 4$.

## Main declarations

- `Papers.arxiv_2609_22460.ContinuousLinearMap.norm_aeval_apply_le_of_isKSpectralSet` and
  `gmres_residual_bound_of_isKSpectralSet`: GMRES residual bounds
  $\|p(A) r_0\| \le K \|r_0\| \sup_{z \in X} |p(z)|$ and
  $\inf_{\deg p \le k,\, p(0) = 1} \|p(A) r_0\| \le
  K \|r_0\| \inf_{\deg p \le k,\, p(0) = 1} \sup_{z \in X} |p(z)|$ on any bounded $K$-spectral
  set $X$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.norm_aeval_apply_le_numericalRange` and
  `gmres_residual_bound_numericalRange`: specialization to $X = \overline{W(A)}$ with $K = 2$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.`
  `norm_aeval_apply_le_convexCutoutDisk` and `gmres_residual_bound_convexCutoutDisk`:
  specialization to a circular cutout region $\overline{\Omega}$ with $K = 4$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.rational_arnoldi_error_bound_of_isKSpectralSet`
  and `rational_arnoldi_min_error_bound_of_isKSpectralSet`: rational Arnoldi approximation bounds
  $\|f(A) b - (p/q)(A) b\| \le K \|b\| \|f - p/q\|_{\infty, X}$ and infimum over
  $p \in \mathcal{P}_{m-1}$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.rational_arnoldi_error_bound_numericalRange` and
  `rational_arnoldi_min_error_bound_numericalRange`: specialization to $X = \overline{W(A)}$ with
  $K = 2$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.rational_arnoldi_error_bound_cutout`
  and `rational_arnoldi_min_error_bound_cutout`: specialization to a circular cutout region
  $\overline{\Omega}$ with $K = 4$.

## Source correspondence

- `CR_GR_n5more.tex`, Section 5 (lines 419–454):
  - GMRES residual bounds (lines 421–439):
    `ContinuousLinearMap.norm_aeval_apply_le_of_isKSpectralSet`,
    `ContinuousLinearMap.gmres_residual_bound_of_isKSpectralSet`,
    `ContinuousLinearMap.norm_aeval_apply_le_numericalRange`,
    `ContinuousLinearMap.gmres_residual_bound_numericalRange`,
    `Complex.RectifiableBoundaryDomain.norm_aeval_apply_le_convexCutoutDisk`,
    `Complex.RectifiableBoundaryDomain.gmres_residual_bound_convexCutoutDisk`.
  - Rational Arnoldi error bounds (lines 441–454):
    `ContinuousLinearMap.rational_arnoldi_error_bound_of_isKSpectralSet`,
    `ContinuousLinearMap.rational_arnoldi_min_error_bound_of_isKSpectralSet`,
    `ContinuousLinearMap.rational_arnoldi_error_bound_numericalRange`,
    `ContinuousLinearMap.rational_arnoldi_min_error_bound_numericalRange`,
    `Complex.RectifiableBoundaryDomain.rational_arnoldi_error_bound_cutout`,
    `Complex.RectifiableBoundaryDomain.rational_arnoldi_min_error_bound_cutout`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section Applications

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Section 5 (Polynomial residual norm bound on a $K$-spectral set, lines 421–428)**: if $X$
is a bounded $K$-spectral set for $A$, $r_0 \in H$, and $p \in \mathbb{C}[z]$, then
$\|p(A) r_0\| \le K \|r_0\| \sup_{z \in X} |p(z)|$. -/
theorem norm_aeval_apply_le_of_isKSpectralSet {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (hX : Bornology.IsBounded X) (r₀ : H)
    (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p r₀‖ ≤ K * ‖r₀‖ * Complex.uniformNormOn (fun z ↦ p.eval z) X := by
  have hbdd : BddAbove ((fun z ↦ ‖p.eval z / (1 : Polynomial ℂ).eval z‖) '' X) := by
    have hcont : ContinuousOn (fun z ↦ ‖p.eval z / (1 : Polynomial ℂ).eval z‖) (closure X) :=
      (p.continuous.continuousOn.div (1 : Polynomial ℂ).continuous.continuousOn
        fun _ _ ↦ by simp).norm
    exact (hX.isCompact_closure.image_of_continuousOn hcont).bddAbove.mono
      (image_mono subset_closure)
  have hrat := hA.norm_ratEval_le (p := p) (q := 1) (fun _ _ ↦ by simp) hbdd
  rw [ratEval_one_right] at hrat
  have hsup_eq : Complex.uniformNormOn (fun z ↦ p.eval z / (1 : Polynomial ℂ).eval z) X =
      Complex.uniformNormOn (fun z ↦ p.eval z) X := by
    simp [Complex.uniformNormOn_def]
  rw [hsup_eq] at hrat
  calc ‖Polynomial.aeval A p r₀‖
      ≤ ‖Polynomial.aeval A p‖ * ‖r₀‖ := (Polynomial.aeval A p).le_opNorm r₀
    _ ≤ (K * Complex.uniformNormOn (fun z ↦ p.eval z) X) * ‖r₀‖ :=
      mul_le_mul_of_nonneg_right hrat (norm_nonneg r₀)
    _ = K * ‖r₀‖ * Complex.uniformNormOn (fun z ↦ p.eval z) X := by ring

/-- **Section 5 (GMRES residual minimization bound on a $K$-spectral set, lines 424–428)**: for
any bounded $K$-spectral set $X$ of $A$ ($0 \le K$), initial residual $r_0 \in H$, and step
$k \in \mathbb{N}$,
$\inf_{\substack{p \in \mathcal{P}_k \\ p(0) = 1}} \|p(A) r_0\| \le
K \|r_0\| \inf_{\substack{p \in \mathcal{P}_k \\ p(0) = 1}} \sup_{z \in X} |p(z)|$. -/
theorem gmres_residual_bound_of_isKSpectralSet {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (hK : 0 ≤ K) (hX : Bornology.IsBounded X) (r₀ : H) (k : ℕ) :
    sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
        ‖Polynomial.aeval A p r₀‖ = r} ≤
      K * ‖r₀‖ *
        sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
          Complex.uniformNormOn (fun z ↦ p.eval z) X = r} := by
  let S_lhs : Set ℝ :=
    {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ‖Polynomial.aeval A p r₀‖ = r}
  let S_rhs : Set ℝ :=
    {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      Complex.uniformNormOn (fun z ↦ p.eval z) X = r}
  have h1_deg : (1 : Polynomial ℂ).natDegree ≤ k := by simp
  have h1_eval : (1 : Polynomial ℂ).eval 0 = 1 := by simp
  have hS_lhs_bdd : BddBelow S_lhs := ⟨0, by rintro _ ⟨p, _, _, rfl⟩; exact norm_nonneg _⟩
  have hS_rhs_ne : S_rhs.Nonempty := ⟨_, ⟨1, h1_deg, h1_eval, rfl⟩⟩
  have hKr₀_nn : 0 ≤ K * ‖r₀‖ := mul_nonneg hK (norm_nonneg r₀)
  rcases hKr₀_nn.eq_or_lt with hKr₀_zero | hKr₀_pos
  · rw [← hKr₀_zero, zero_mul]
    have hmem : ‖Polynomial.aeval A (1 : Polynomial ℂ) r₀‖ ∈ S_lhs := ⟨1, h1_deg, h1_eval, rfl⟩
    have hle := csInf_le hS_lhs_bdd hmem
    have h1_norm : ‖Polynomial.aeval A (1 : Polynomial ℂ) r₀‖ ≤ 0 := by
      have hb := norm_aeval_apply_le_of_isKSpectralSet hA hX r₀ (1 : Polynomial ℂ)
      rwa [← hKr₀_zero, zero_mul] at hb
    exact hle.trans h1_norm
  · rw [← div_le_iff₀' hKr₀_pos]
    refine le_csInf hS_rhs_ne ?_
    rintro _ ⟨p, hdeg, hev, rfl⟩
    rw [div_le_iff₀' hKr₀_pos]
    have hmem : ‖Polynomial.aeval A p r₀‖ ∈ S_lhs := ⟨p, hdeg, hev, rfl⟩
    exact (csInf_le hS_lhs_bdd hmem).trans
      (norm_aeval_apply_le_of_isKSpectralSet hA hX r₀ p)

/-- **Section 5 (GMRES bound on $\overline{W(A)}$ with $K = 2$, lines 424–428)**:
$\|p(A) r_0\| \le 2 \|r_0\| \sup_{z \in \overline{W(A)}} |p(z)|$ for every $p \in \mathbb{C}[z]$.
-/
theorem norm_aeval_apply_le_numericalRange [CompleteSpace H] (A : H →L[ℂ] H) (r₀ : H)
    (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p r₀‖ ≤
      2 * ‖r₀‖ * Complex.uniformNormOn (fun z ↦ p.eval z) (closure A.numericalRange) :=
  norm_aeval_apply_le_of_isKSpectralSet
    (ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two A)
    A.isBounded_numericalRange.closure r₀ p

/-- **Section 5 (GMRES minimization bound on $\overline{W(A)}$ with $K = 2$, lines 424–428)**. -/
theorem gmres_residual_bound_numericalRange [CompleteSpace H] (A : H →L[ℂ] H) (r₀ : H) (k : ℕ) :
    sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
        ‖Polynomial.aeval A p r₀‖ = r} ≤
      2 * ‖r₀‖ *
        sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
          Complex.uniformNormOn (fun z ↦ p.eval z) (closure A.numericalRange) = r} :=
  gmres_residual_bound_of_isKSpectralSet
    (ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two A)
    (by norm_num) A.isBounded_numericalRange.closure r₀ k

/-- **Section 5 (Rational Arnoldi error bound on a $K$-spectral set, lines 441–451)**: for any
$K$-spectral set $X$ of $A$, $f \in \mathcal{A}(X)$, $b \in H$, and rational approximation
$r = p / q$ pole-free and bounded on $X$,
$\|f(A) b - r(A) b\| \le K \|b\| \|f - r\|_{\infty, X}$. -/
theorem rational_arnoldi_error_bound_of_isKSpectralSet [CompleteSpace H]
    {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ} (hA : IsKSpectralSet A X K)
    (f : Complex.rationalUniformClosure X) (b : H) {q : Polynomial ℂ}
    (hq : ∀ z ∈ X, q.eval z ≠ 0) (p : Polynomial ℂ)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) :
    ‖spectralAlgebraEval hA f b - ratEval A p q b‖ ≤
      K * ‖b‖ * ‖f - Complex.mkBoundedRationalOn X p q hq hbdd‖ := by
  let g : Complex.rationalUniformClosure X :=
    ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
      boundedRationalSubalgebra_le_rationalUniformClosure X
        (Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd)⟩
  have hg_eval : spectralAlgebraEval hA g = ratEval A p q :=
    spectralAlgebraEval_mkBoundedRationalOn hA p q hq hbdd
  have hdiff : spectralAlgebraEval hA f b - ratEval A p q b =
      (spectralAlgebraEval hA (f - g)) b := by
    rw [map_sub, hg_eval, sub_apply]
  have hnorm_diff : ‖f - g‖ = ‖f - Complex.mkBoundedRationalOn X p q hq hbdd‖ := rfl
  rw [hdiff]
  calc ‖(spectralAlgebraEval hA (f - g)) b‖
      ≤ ‖spectralAlgebraEval hA (f - g)‖ * ‖b‖ := (spectralAlgebraEval hA (f - g)).le_opNorm b
    _ ≤ (K * ‖f - g‖) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (norm_spectralAlgebraEval_le hA (f - g)) (norm_nonneg b)
    _ = K * ‖b‖ * ‖f - Complex.mkBoundedRationalOn X p q hq hbdd‖ := by
      rw [hnorm_diff]; ring

/-- **Section 5 (Rational Arnoldi best-approximation bound over $\mathcal{P}_{m-1} / q_{m-1}$,
lines 447–451)**: for a bounded $K$-spectral set $X$ of $A$ ($0 \le K$), $f \in \mathcal{A}(X)$,
$b \in H$, $m \in \mathbb{N}$, and denominator $q \in \mathbb{C}[z]$ nonvanishing on $X$,
$\inf_{\deg p \le m - 1} \|f(A) b - (p/q)(A) b\| \le
K \|b\| \inf_{\deg p \le m - 1} \|f - p/q\|_{\infty, X}$. -/
theorem rational_arnoldi_min_error_bound_of_isKSpectralSet [CompleteSpace H]
    {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ} (hA : IsKSpectralSet A X K) (hK : 0 ≤ K)
    (hX : Bornology.IsBounded X) (f : Complex.rationalUniformClosure X) (b : H) (m : ℕ)
    {q : Polynomial ℂ} (hq : ∀ z ∈ X, q.eval z ≠ 0) :
    let hbdd : ∀ p : Polynomial ℂ, BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) := fun p ↦
      ((Metric.isCompact_of_isClosed_isBounded hA.isClosed hX).image_of_continuousOn
        ((p.continuous.continuousOn.div q.continuous.continuousOn hq).norm)).bddAbove
    sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
        ‖spectralAlgebraEval hA f b - ratEval A p q b‖ = r} ≤
      K * ‖b‖ *
        sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
          ‖f - Complex.mkBoundedRationalOn X p q hq (hbdd p)‖ = r} := by
  intro hbdd
  let S_lhs : Set ℝ :=
    {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
      ‖spectralAlgebraEval hA f b - ratEval A p q b‖ = r}
  let S_rhs : Set ℝ :=
    {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
      ‖f - Complex.mkBoundedRationalOn X p q hq (hbdd p)‖ = r}
  have h0_deg : (0 : Polynomial ℂ).natDegree ≤ m - 1 := by simp
  have hS_lhs_bdd : BddBelow S_lhs := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _⟩
  have hS_rhs_ne : S_rhs.Nonempty := ⟨_, ⟨0, h0_deg, rfl⟩⟩
  have hKb_nn : 0 ≤ K * ‖b‖ := mul_nonneg hK (norm_nonneg b)
  rcases hKb_nn.eq_or_lt with hKb_zero | hKb_pos
  · rw [← hKb_zero, zero_mul]
    have hmem : ‖spectralAlgebraEval hA f b - ratEval A 0 q b‖ ∈ S_lhs := ⟨0, h0_deg, rfl⟩
    have hle := csInf_le hS_lhs_bdd hmem
    have h0_norm : ‖spectralAlgebraEval hA f b - ratEval A 0 q b‖ ≤ 0 := by
      have hb := rational_arnoldi_error_bound_of_isKSpectralSet hA f b hq 0 (hbdd 0)
      rwa [← hKb_zero, zero_mul] at hb
    exact hle.trans h0_norm
  · rw [← div_le_iff₀' hKb_pos]
    refine le_csInf hS_rhs_ne ?_
    rintro _ ⟨p, hdeg, rfl⟩
    rw [div_le_iff₀' hKb_pos]
    have hmem : ‖spectralAlgebraEval hA f b - ratEval A p q b‖ ∈ S_lhs := ⟨p, hdeg, rfl⟩
    exact (csInf_le hS_lhs_bdd hmem).trans
      (rational_arnoldi_error_bound_of_isKSpectralSet hA f b hq p (hbdd p))

/-- **Section 5 (Rational Arnoldi error bound on $\overline{W(A)}$ with $K = 2$,
lines 447–451)** (which in particular implies the $4 \|b\|$ bound of line 448). -/
theorem rational_arnoldi_error_bound_numericalRange [CompleteSpace H] (A : H →L[ℂ] H)
    (f : Complex.rationalUniformClosure (closure A.numericalRange)) (b : H)
    {q : Polynomial ℂ} (hq : ∀ z ∈ closure A.numericalRange, q.eval z ≠ 0) (p : Polynomial ℂ)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' closure A.numericalRange)) :
    let hW := ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two A
    ‖spectralAlgebraEval hW f b - ratEval A p q b‖ ≤
      2 * ‖b‖ *
        ‖f - Complex.mkBoundedRationalOn (closure A.numericalRange) p q hq hbdd‖ :=
  rational_arnoldi_error_bound_of_isKSpectralSet
    (ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two A) f b hq p hbdd

/-- **Section 5 (Rational Arnoldi best-approximation bound on $\overline{W(A)}$ with $K = 2$,
lines 447–451)** (which in particular implies the $4 \|b\|$ bound of line 448). -/
theorem rational_arnoldi_min_error_bound_numericalRange [CompleteSpace H] (A : H →L[ℂ] H)
    (f : Complex.rationalUniformClosure (closure A.numericalRange)) (b : H) (m : ℕ)
    {q : Polynomial ℂ} (hq : ∀ z ∈ closure A.numericalRange, q.eval z ≠ 0) :
    let hW := ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two A
    let hbdd : ∀ p : Polynomial ℂ,
        BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' closure A.numericalRange) := fun p ↦
      (A.isBounded_numericalRange.isCompact_closure.image_of_continuousOn
        ((p.continuous.continuousOn.div q.continuous.continuousOn hq).norm)).bddAbove
    sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
        ‖spectralAlgebraEval hW f b - ratEval A p q b‖ = r} ≤
      2 * ‖b‖ *
        sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
          ‖f - Complex.mkBoundedRationalOn (closure A.numericalRange) p q hq (hbdd p)‖ = r} :=
  rational_arnoldi_min_error_bound_of_isKSpectralSet
    (ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two A) (by norm_num)
    A.isBounded_numericalRange.closure f b m hq

end ContinuousLinearMap

namespace Complex.RectifiableBoundaryDomain

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 5 (GMRES polynomial residual bound on a circular cutout region, lines 431–439)**:
on a circular cutout domain $\overline{\Omega}$ ($K = 4$),
$\|p(A) r_0\| \le 4 \|r_0\| \sup_{z \in \overline{\Omega}} |p(z)|$ for every
$p \in \mathbb{C}[z]$. -/
theorem norm_aeval_apply_le_convexCutoutDisk
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = D.paramDomain)
    (hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    {ξ : ℂ} (hξ : ξ ∈ resolventSet ℂ A) {R : ℝ} (hR : 0 < R)
    (hnum : (resolvent A ξ).numericalRadius ≤ R)
    (harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s)
    (r₀ : H) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p r₀‖ ≤
      4 * ‖r₀‖ * Complex.uniformNormOn (fun z ↦ p.eval z) (closure Ω) :=
  ContinuousLinearMap.norm_aeval_apply_le_of_isKSpectralSet
    (D.isKSpectralSet_closure_convexCutoutDisk_four hA hS₁ hS₂ hdisj hunion hconv
      hξ hR hnum harc)
    D.isBounded_domain.closure r₀ p

/-- **Section 5 (GMRES minimization bound on a circular cutout region, lines 431–439)**: on a
circular cutout domain $\overline{\Omega}$ ($K = 4$),
$\inf_{\deg p \le k,\, p(0) = 1} \|p(A) r_0\| \le
4 \|r_0\| \inf_{\deg p \le k,\, p(0) = 1} \sup_{z \in \overline{\Omega}} |p(z)|$. -/
theorem gmres_residual_bound_convexCutoutDisk
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = D.paramDomain)
    (hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    {ξ : ℂ} (hξ : ξ ∈ resolventSet ℂ A) {R : ℝ} (hR : 0 < R)
    (hnum : (resolvent A ξ).numericalRadius ≤ R)
    (harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s)
    (r₀ : H) (k : ℕ) :
    sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
        ‖Polynomial.aeval A p r₀‖ = r} ≤
      4 * ‖r₀‖ *
        sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
          Complex.uniformNormOn (fun z ↦ p.eval z) (closure Ω) = r} :=
  ContinuousLinearMap.gmres_residual_bound_of_isKSpectralSet
    (D.isKSpectralSet_closure_convexCutoutDisk_four hA hS₁ hS₂ hdisj hunion hconv
      hξ hR hnum harc)
    (by norm_num) D.isBounded_domain.closure r₀ k

/-- **Section 5 (Rational Arnoldi error bound on a circular cutout region, lines 441–451)**: on a
circular cutout domain $\overline{\Omega}$ ($K = 4$),
$\|f(A) b - (p/q)(A) b\| \le 4 \|b\| \|f - p/q\|_{\infty, \overline{\Omega}}$. -/
theorem rational_arnoldi_error_bound_cutout
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = D.paramDomain)
    (hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    {ξ : ℂ} (hξ : ξ ∈ resolventSet ℂ A) {R : ℝ} (hR : 0 < R)
    (hnum : (resolvent A ξ).numericalRadius ≤ R)
    (harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s)
    (f : Complex.rationalUniformClosure (closure Ω)) (b : H)
    {q : Polynomial ℂ} (hq : ∀ z ∈ closure Ω, q.eval z ≠ 0) (p : Polynomial ℂ)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' closure Ω)) :
    let hcut := D.isKSpectralSet_closure_convexCutoutDisk_four hA hS₁ hS₂ hdisj hunion hconv
      hξ hR hnum harc
    ‖ContinuousLinearMap.spectralAlgebraEval hcut f b - ContinuousLinearMap.ratEval A p q b‖ ≤
      4 * ‖b‖ * ‖f - Complex.mkBoundedRationalOn (closure Ω) p q hq hbdd‖ :=
  ContinuousLinearMap.rational_arnoldi_error_bound_of_isKSpectralSet
    (D.isKSpectralSet_closure_convexCutoutDisk_four hA hS₁ hS₂ hdisj hunion hconv
      hξ hR hnum harc) f b hq p hbdd

/-- **Section 5 (Rational Arnoldi best-approximation bound on a circular cutout region,
lines 447–451)**: on a circular cutout domain $\overline{\Omega}$ ($K = 4$),
$\inf_{\deg p \le m - 1} \|f(A) b - (p/q)(A) b\| \le
4 \|b\| \inf_{\deg p \le m - 1} \|f - p/q\|_{\infty, \overline{\Omega}}$. -/
theorem rational_arnoldi_min_error_bound_cutout
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = D.paramDomain)
    (hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    {ξ : ℂ} (hξ : ξ ∈ resolventSet ℂ A) {R : ℝ} (hR : 0 < R)
    (hnum : (resolvent A ξ).numericalRadius ≤ R)
    (harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s)
    (f : Complex.rationalUniformClosure (closure Ω)) (b : H) (m : ℕ)
    {q : Polynomial ℂ} (hq : ∀ z ∈ closure Ω, q.eval z ≠ 0) :
    let hcut := D.isKSpectralSet_closure_convexCutoutDisk_four hA hS₁ hS₂ hdisj hunion hconv
      hξ hR hnum harc
    let hbdd : ∀ p : Polynomial ℂ,
        BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' closure Ω) := fun p ↦
      (D.isBounded_domain.isCompact_closure.image_of_continuousOn
        ((p.continuous.continuousOn.div q.continuous.continuousOn hq).norm)).bddAbove
    sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
        ‖ContinuousLinearMap.spectralAlgebraEval hcut f b -
          ContinuousLinearMap.ratEval A p q b‖ = r} ≤
      4 * ‖b‖ *
        sInf {r : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ m - 1 ∧
          ‖f - Complex.mkBoundedRationalOn (closure Ω) p q hq (hbdd p)‖ = r} :=
  ContinuousLinearMap.rational_arnoldi_min_error_bound_of_isKSpectralSet
    (D.isKSpectralSet_closure_convexCutoutDisk_four hA hS₁ hS₂ hdisj hunion hconv
      hξ hR hnum harc)
    (by norm_num) D.isBounded_domain.closure f b m hq

end Complex.RectifiableBoundaryDomain

end Applications

end Papers.arxiv_2609_22460
