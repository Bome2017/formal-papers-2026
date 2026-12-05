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

public import PaperLib.Analysis.CrouzeixPalencia.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Rational Functional Calculus, $K$-Spectral Sets, and the Uniform-Closure Algebra $\mathcal{A}(X)$

This module formalizes the rational functional calculus, $K$-spectral sets, and the uniform-closure
algebra $\mathcal{A}(X)$ from Section 1 of Michel Crouzeix and Anne Greenbaum,
*Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.ContinuousLinearMap.ratEval`: rational functional calculus
  $p(A) q(A)^{-1} \in B(H)$ for a bounded Hilbert-space operator $A$ and complex polynomials $p, q$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.IsKSpectralSet`: closed $K$-spectral sets
  $X \subseteq \mathbb{C}$ satisfying $\mathrm{Sp}(A) \subseteq X$ and
  $\|f(A)\| \le K \sup_{z \in X} |f(z)|$ for all rational functions $f$ bounded and pole-free on
  $X$, together with compact and `RatFunc ℂ` characterizations (`isKSpectralSet_iff_of_isCompact`,
  `isKSpectralSet_iff_ratFunc`).
- `Papers.arxiv_2609_22460.Complex.boundedRationalSubalgebra` and
  `Papers.arxiv_2609_22460.Complex.rationalUniformClosure`: the subalgebra of bounded pole-free
  rational functions on $X$ and its uniform closure $\mathcal{A}(X) \subseteq C_b(X, \mathbb{C})$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.spectralAlgebraEval` and
  `Papers.arxiv_2609_22460.ContinuousLinearMap.norm_spectralAlgebraEval_le`: continuous unital
  algebra homomorphism $f \mapsto f(A)$ on $\mathcal{A}(X)$ satisfying
  $\|f(A)\| \le K \|f\|_{\mathcal{A}(X)}$.

## Source correspondence

- `CR_GR_n5more.tex`, Section 1 (lines 67–75, equation `\label{eq1}`):
  - `ContinuousLinearMap.ratEval`, `ContinuousLinearMap.IsKSpectralSet`,
    `ContinuousLinearMap.isKSpectralSet_iff_of_isCompact`,
    `ContinuousLinearMap.isKSpectralSet_iff_ratFunc`,
    `Complex.rationalUniformClosure`, `ContinuousLinearMap.spectralAlgebraEval`,
    `ContinuousLinearMap.norm_spectralAlgebraEval_le`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped Real BoundedContinuousFunction

namespace Papers.arxiv_2609_22460

section SupNormHelpers

/-- For a function continuous on `closure Ω`, the supremum norm on `closure Ω` equals the supremum
norm on `Ω`. -/
theorem Complex.uniformNormOn_closure_eq_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℂ → E} {Ω : Set ℂ} (hf : ContinuousOn f (closure Ω)) :
    Complex.uniformNormOn f (closure Ω) = Complex.uniformNormOn f Ω := by
  have hpoint : ∀ {M : ℝ}, (∀ w ∈ Ω, ‖f w‖ ≤ M) → ∀ z ∈ closure Ω, ‖f z‖ ≤ M := by
    intro M hM z hz
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont_at : ContinuousWithinAt (fun w ↦ ‖f w‖) (closure Ω) z := hf.norm z hz
    have hev : ∀ᶠ w in 𝓝[closure Ω] z, ‖f w‖ < ‖f z‖ + ε := by
      have : Iio (‖f z‖ + ε) ∈ 𝓝 ‖f z‖ := Iio_mem_nhds (lt_add_of_pos_right _ hε)
      exact hcont_at this
    -- Use reverse inequality: find w ∈ Ω close to z where ‖f z‖ - ε < ‖f w‖
    have hev_gt : ∀ᶠ w in 𝓝[closure Ω] z, ‖f z‖ - ε < ‖f w‖ :=
      hcont_at (Ioi_mem_nhds (sub_lt_self _ hε))
    rw [eventually_nhdsWithin_iff] at hev_gt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_gt
    obtain ⟨w, hwΩ, hdist⟩ := Metric.mem_closure_iff.mp hz δ hδ_pos
    have hlt := hball w (Metric.mem_ball_comm.mp hdist) (subset_closure hwΩ)
    linarith [hM w hwΩ]
  by_cases hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Ω)
  · have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) := by
      refine ⟨Complex.uniformNormOn f Ω, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hpoint (fun w hw ↦ Complex.norm_le_uniformNormOn_of_bddAbove hbdd hw) z hz
    apply le_antisymm
    · exact Complex.uniformNormOn_le_of_forall_le (Complex.uniformNormOn_nonneg f Ω)
        (hpoint fun w hw ↦ Complex.norm_le_uniformNormOn_of_bddAbove hbdd hw)
    · exact Complex.uniformNormOn_mono subset_closure hbdd_cl
  · have hnot_cl : ¬BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
      fun h ↦ hbdd (h.mono (image_mono subset_closure))
    rw [Complex.uniformNormOn_def, Complex.uniformNormOn_def,
      Real.sSup_of_not_bddAbove hnot_cl, Real.sSup_of_not_bddAbove hbdd]

/-- A coprime rational function $p / q$ ($q \ne 0$) that is bounded on an open set
$\Omega \subseteq \mathbb{C}$ has no poles anywhere on $\overline{\Omega}$. -/
theorem Complex.forall_mem_closure_eval_ne_zero_of_bddAbove {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {p q : Polynomial ℂ} (hcop : IsCoprime p q) (hq0 : q ≠ 0) {M : ℝ}
    (hbdd : ∀ z ∈ Ω, q.eval z ≠ 0 → ‖p.eval z / q.eval z‖ ≤ M) :
    ∀ z ∈ closure Ω, q.eval z ≠ 0 := by
  intro z₀ hz₀ hqz₀
  obtain ⟨u, v, huv⟩ := hcop
  have hpz₀ : p.eval z₀ ≠ 0 := by
    intro hp0
    have h1 := congrArg (Polynomial.eval z₀) huv
    simp [hp0, hqz₀] at h1
  have hp_pos : 0 < ‖p.eval z₀‖ := norm_pos_iff.mpr hpz₀
  let C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  have hp_cont : ContinuousAt (fun z ↦ ‖p.eval z‖) z₀ := p.continuous.continuousAt.norm
  have hq_cont : ContinuousAt (fun z ↦ ‖q.eval z‖) z₀ := q.continuous.continuousAt.norm
  have hp_ev : ∀ᶠ z in 𝓝 z₀, ‖p.eval z₀‖ / 2 < ‖p.eval z‖ :=
    hp_cont.eventually (lt_mem_nhds (half_lt_self hp_pos))
  have hq_ev : ∀ᶠ z in 𝓝 z₀, ‖q.eval z‖ < (‖p.eval z₀‖ / 2) / C := by
    have hq_zero : ‖q.eval z₀‖ < (‖p.eval z₀‖ / 2) / C := by
      rw [hqz₀, norm_zero]; positivity
    exact hq_cont.eventually (gt_mem_nhds hq_zero)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hp_ev.and hq_ev)
  obtain ⟨w₀, hw₀_Ω, hw₀_dist⟩ := Metric.mem_closure_iff.mp hz₀ δ hδ_pos
  have hw₀_open : IsOpen (Ω ∩ Metric.ball z₀ δ) := hΩ.inter Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp hw₀_open w₀ ⟨hw₀_Ω, Metric.mem_ball_comm.mp hw₀_dist⟩
  have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  let seq : ℕ → ℂ := fun n ↦ w₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have h1 : ((r / ((m : ℝ) + 2) : ℝ) : ℂ) = ((r / ((n : ℝ) + 2) : ℝ) : ℂ) :=
      add_left_cancel hmn
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_injective h1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have := (div_eq_div_iff hm_pos.ne' hn_pos.ne').mp h2
      nlinarith [hr_pos]
    have h4 : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective h4
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  obtain ⟨z, ⟨n, rfl⟩, hz_not_root⟩ := (hinf.sdiff hfin).nonempty
  have hz_in_ball : seq n ∈ Metric.ball w₀ r := by
    dsimp only [seq]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact div_lt_self hr_pos (by linarith)
  obtain ⟨hz_Ω, hz_δ⟩ := hr_sub hz_in_ball
  have hqz_ne : q.eval (seq n) ≠ 0 := by
    intro h0
    exact hz_not_root (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hq0).mpr h0)))
  obtain ⟨hp_z, hq_z⟩ := hball (seq n) hz_δ
  have hqz_pos : 0 < ‖q.eval (seq n)‖ := norm_pos_iff.mpr hqz_ne
  have hgt : C < ‖p.eval (seq n) / q.eval (seq n)‖ := by
    rw [norm_div, lt_div_iff₀ hqz_pos]
    have hmul : C * ‖q.eval (seq n)‖ < ‖p.eval z₀‖ / 2 := by
      have := mul_lt_mul_of_pos_left hq_z hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
    linarith
  have hle := hbdd (seq n) hz_Ω hqz_ne
  have hC_gt : M < C := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  linarith

end SupNormHelpers

section RationalUniformAlgebra

/-- Subalgebra of bounded continuous functions on $X \subseteq \mathbb{C}$ represented by rational
functions $p / q$ with no poles on $X$. -/
noncomputable def Complex.boundedRationalSubalgebra (X : Set ℂ) : Subalgebra ℂ (X →ᵇ ℂ) where
  carrier := {g : X →ᵇ ℂ | ∃ p q : Polynomial ℂ,
    (∀ z ∈ X, q.eval z ≠ 0) ∧ ∀ z : X, g z = p.eval z.1 / q.eval z.1}
  mul_mem' := by
    rintro g₁ g₂ ⟨p₁, q₁, hq₁, hg₁⟩ ⟨p₂, q₂, hq₂, hg₂⟩
    refine ⟨p₁ * p₂, q₁ * q₂, fun z hz ↦ ?_, fun z ↦ ?_⟩
    · rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁ z hz) (hq₂ z hz)
    · simp only [mul_apply, hg₁ z, hg₂ z, Polynomial.eval_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨p₁, q₁, hq₁, hg₁⟩ ⟨p₂, q₂, hq₂, hg₂⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, fun z hz ↦ ?_, fun z ↦ ?_⟩
    · rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁ z hz) (hq₂ z hz)
    · simp only [add_apply, hg₁ z, hg₂ z, Polynomial.eval_add, Polynomial.eval_mul]
      rw [div_add_div _ _ (hq₁ z.1 z.2) (hq₂ z.1 z.2)]
      ring
  zero_mem' := ⟨0, 1, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  algebraMap_mem' c := ⟨Polynomial.C c, 1, fun _ _ ↦ by simp, fun z ↦ by
    simp [Algebra.algebraMap_eq_smul_one]⟩

/-- Construct a bounded continuous function on $X$ from a pole-free rational function $p / q$ that
is bounded on $X$. -/
noncomputable def Complex.mkBoundedRationalOn (X : Set ℂ) (p q : Polynomial ℂ)
    (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : X ↦ p.eval z.1 / q.eval z.1)
    ((p.continuous.comp continuous_subtype_val).div
      (q.continuous.comp continuous_subtype_val) fun z ↦ hq z.1 z.2)
    (Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X)
    fun z ↦ Complex.norm_le_uniformNormOn_of_bddAbove hbdd z.2

@[simp]
theorem Complex.mkBoundedRationalOn_apply (X : Set ℂ) (p q : Polynomial ℂ)
    (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) (z : X) :
    Complex.mkBoundedRationalOn X p q hq hbdd z = p.eval z.1 / q.eval z.1 := by rfl

/-- The norm in $C_b(X, \mathbb{C})$ of `mkBoundedRationalOn X p q hq hbdd` equals
`uniformNormOn (fun z ↦ p.eval z / q.eval z) X`. -/
theorem Complex.norm_mkBoundedRationalOn (X : Set ℂ) (p q : Polynomial ℂ)
    (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) :
    ‖Complex.mkBoundedRationalOn X p q hq hbdd‖ =
      Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (Complex.uniformNormOn_nonneg _ X)).mpr fun z ↦
      Complex.norm_le_uniformNormOn_of_bddAbove hbdd z.2
  · refine Complex.uniformNormOn_le_of_forall_le (norm_nonneg _) fun z hz ↦ ?_
    exact BoundedContinuousFunction.norm_coe_le_norm
      (Complex.mkBoundedRationalOn X p q hq hbdd) ⟨z, hz⟩

/-- Every bounded pole-free rational function on $X$ belongs to `boundedRationalSubalgebra X`. -/
theorem Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra (X : Set ℂ) (p q : Polynomial ℂ)
    (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) :
    Complex.mkBoundedRationalOn X p q hq hbdd ∈ Complex.boundedRationalSubalgebra X :=
  ⟨p, q, hq, fun _ ↦ rfl⟩

/-- Uniform-closure algebra $\mathcal{A}(X) \subseteq C_b(X, \mathbb{C})$ of rational functions
bounded and pole-free on $X$. -/
noncomputable def Complex.rationalUniformClosure (X : Set ℂ) : Subalgebra ℂ (X →ᵇ ℂ) :=
  (Complex.boundedRationalSubalgebra X).topologicalClosure

/-- Definitional expansion of `Complex.rationalUniformClosure`. -/
theorem Complex.rationalUniformClosure_def (X : Set ℂ) :
    Complex.rationalUniformClosure X = (Complex.boundedRationalSubalgebra X).topologicalClosure :=
  by rfl

/-- Membership characterization of $\mathcal{A}(X)$ as uniform limits on $X$ of bounded rational
functions without poles on $X$. -/
theorem Complex.mem_rationalUniformClosure_iff {X : Set ℂ} {f : X →ᵇ ℂ} :
    f ∈ Complex.rationalUniformClosure X ↔
      ∀ ε > 0, ∃ p q : Polynomial ℂ, ∃ (hq : ∀ z ∈ X, q.eval z ≠ 0)
        (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)),
        ‖f - Complex.mkBoundedRationalOn X p q hq hbdd‖ < ε := by
  rw [Complex.rationalUniformClosure_def, ← SetLike.mem_coe, Subalgebra.topologicalClosure_coe,
    Metric.mem_closure_iff]
  constructor
  · intro hf ε hε
    obtain ⟨g, ⟨p, q, hq, hg_eq⟩, hdist⟩ := hf ε hε
    have hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) := by
      refine ⟨‖g‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simpa [hg_eq ⟨z, hz⟩] using g.norm_coe_le_norm ⟨z, hz⟩
    refine ⟨p, q, hq, hbdd, ?_⟩
    have hg_mk : g = Complex.mkBoundedRationalOn X p q hq hbdd := by
      ext z; exact hg_eq z
    rwa [← hg_mk, ← dist_eq_norm]
  · intro hf ε hε
    obtain ⟨p, q, hq, hbdd, hlt⟩ := hf ε hε
    exact ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
      Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd,
      by rwa [dist_eq_norm]⟩

end RationalUniformAlgebra

end Papers.arxiv_2609_22460

namespace Papers.arxiv_2609_22460.ContinuousLinearMap

section BasicDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rational functional calculus $f(A) = p(A) q(A)^{-1} \in B(H)$ for complex polynomials
$p, q \in \mathbb{C}[z]$. When $q$ has no roots on $\mathrm{Sp}(A)$, $q(A)$ is invertible in
$B(H)$ and this agrees with the Riesz--Dunford holomorphic functional calculus. -/
noncomputable def ratEval (A : H →L[ℂ] H) (p q : Polynomial ℂ) : H →L[ℂ] H :=
  Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)

/-- Definitional expansion of `ContinuousLinearMap.ratEval`. -/
theorem ratEval_def (A : H →L[ℂ] H) (p q : Polynomial ℂ) :
    ratEval A p q = Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q) := by rfl

@[simp, grind =]
theorem ratEval_one_right (A : H →L[ℂ] H) (p : Polynomial ℂ) :
    ratEval A p 1 = Polynomial.aeval A p := by
  simp [ratEval_def]

@[simp, grind =]
theorem ratEval_zero_left (A : H →L[ℂ] H) (q : Polynomial ℂ) :
    ratEval A 0 q = 0 := by
  simp [ratEval_def]

/-- Evaluation of `1 / 1` at `A` equals `1`. -/
@[grind =]
theorem ratEval_one_one (A : H →L[ℂ] H) :
    ratEval A 1 1 = 1 := by
  simp [ratEval_def]

/-- Scalar-multiple law for `ratEval`. -/
theorem ratEval_C_mul (A : H →L[ℂ] H) (c : ℂ) (p q : Polynomial ℂ) :
    ratEval A (Polynomial.C c * p) q = c • ratEval A p q := by
  rw [ratEval_def, ratEval_def, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mul_assoc]

/-- A closed set $X \subseteq \mathbb{C}$ is a **$K$-spectral set** for $A \in B(H)$ if
$\mathrm{Sp}(A) \subseteq X$ and $\|f(A)\| \le K \sup_{z \in X} |f(z)|$ holds for every rational
function $f = p / q$ that has no poles in $X$ and is bounded on $X$. -/
def IsKSpectralSet (A : H →L[ℂ] H) (X : Set ℂ) (K : ℝ) : Prop :=
  IsClosed X ∧ spectrum ℂ A ⊆ X ∧
    ∀ p q : Polynomial ℂ, (∀ z ∈ X, q.eval z ≠ 0) →
      BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) →
      ‖ratEval A p q‖ ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X

/-- Definitional expansion of `ContinuousLinearMap.IsKSpectralSet`. -/
theorem isKSpectralSet_def (A : H →L[ℂ] H) (X : Set ℂ) (K : ℝ) :
    IsKSpectralSet A X K ↔
      IsClosed X ∧ spectrum ℂ A ⊆ X ∧
        ∀ p q : Polynomial ℂ, (∀ z ∈ X, q.eval z ≠ 0) →
          BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) →
          ‖ratEval A p q‖ ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X := by
  rfl

/-- Closedness of a $K$-spectral set $X$. -/
theorem IsKSpectralSet.isClosed {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (h : IsKSpectralSet A X K) : IsClosed X := h.1

/-- Spectral inclusion $\mathrm{Sp}(A) \subseteq X$ for a $K$-spectral set $X$. -/
theorem IsKSpectralSet.spectrum_subset {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (h : IsKSpectralSet A X K) : spectrum ℂ A ⊆ X := h.2.1

/-- Rational norm bound $\|f(A)\| \le K \sup_{z \in X} |f(z)|$ on a $K$-spectral set $X$. -/
theorem IsKSpectralSet.norm_ratEval_le {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (h : IsKSpectralSet A X K) {p q : Polynomial ℂ} (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) :
    ‖ratEval A p q‖ ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X :=
  h.2.2 p q hq hbdd

/-- Monotonicity of $K$-spectral sets with respect to the constant $K$. -/
theorem IsKSpectralSet.mono_const {A : H →L[ℂ] H} {X : Set ℂ} {K₁ K₂ : ℝ}
    (h : IsKSpectralSet A X K₁) (hK : K₁ ≤ K₂) :
    IsKSpectralSet A X K₂ := by
  refine ⟨h.isClosed, h.spectrum_subset, fun p q hq hbdd ↦ ?_⟩
  exact (h.norm_ratEval_le hq hbdd).trans
    (mul_le_mul_of_nonneg_right hK (Complex.uniformNormOn_nonneg _ X))

/-- Monotonicity of $K$-spectral sets under enlarging the closed superset $X \subseteq Y$ when
$0 \le K$. -/
theorem IsKSpectralSet.mono_set {A : H →L[ℂ] H} {X Y : Set ℂ} {K : ℝ}
    (h : IsKSpectralSet A X K) (hY : IsClosed Y) (hXY : X ⊆ Y) (hK : 0 ≤ K) :
    IsKSpectralSet A Y K := by
  refine ⟨hY, h.spectrum_subset.trans hXY, fun p q hq hbdd ↦ ?_⟩
  have hqX : ∀ z ∈ X, q.eval z ≠ 0 := fun z hz ↦ hq z (hXY hz)
  have hbddX : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) :=
    hbdd.mono (image_mono hXY)
  exact (h.norm_ratEval_le hqX hbddX).trans
    (mul_le_mul_of_nonneg_left (Complex.uniformNormOn_mono hXY hbdd) hK)

/-- On any nonempty set $X$, a $K$-spectral constant satisfies $0 \le K$. -/
theorem IsKSpectralSet.nonneg_of_nonempty {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (h : IsKSpectralSet A X K) (hne : X.Nonempty) : 0 ≤ K := by
  have hbdd :
      BddAbove ((fun z : ℂ ↦ ‖(1 : Polynomial ℂ).eval z / (1 : Polynomial ℂ).eval z‖) '' X) :=
    ⟨1, fun _ ⟨_, _, heq⟩ ↦ by simp [← heq]⟩
  have h1 := h.norm_ratEval_le (p := 1) (q := 1) (fun _ _ ↦ by simp) hbdd
  have hsup : Complex.uniformNormOn
      (fun z : ℂ ↦ (1 : Polynomial ℂ).eval z / (1 : Polynomial ℂ).eval z) X = 1 := by
    simpa using Complex.uniformNormOn_const (1 : ℂ) hne
  rw [ratEval_one_one, hsup, mul_one] at h1
  exact (norm_nonneg _).trans h1

/-- On a compact set $X \subseteq \mathbb{C}$, every pole-free rational function is automatically
bounded on $X$, simplifying `IsKSpectralSet`. -/
theorem isKSpectralSet_iff_of_isCompact {A : H →L[ℂ] H} {X : Set ℂ} (hX : IsCompact X) {K : ℝ} :
    IsKSpectralSet A X K ↔
      spectrum ℂ A ⊆ X ∧
        ∀ p q : Polynomial ℂ, (∀ z ∈ X, q.eval z ≠ 0) →
          ‖ratEval A p q‖ ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X := by
  refine ⟨fun h ↦ ⟨h.spectrum_subset, fun p q hq ↦ h.norm_ratEval_le hq ?_⟩,
    fun ⟨hsp, hrat⟩ ↦ ⟨hX.isClosed, hsp, fun p q hq _ ↦ hrat p q hq⟩⟩
  have hcont : ContinuousOn (fun z ↦ ‖p.eval z / q.eval z‖) X :=
    (p.continuous.continuousOn.div q.continuous.continuousOn hq).norm
  exact (hX.image_of_continuousOn hcont).bddAbove

end BasicDefs

section CompleteSpaceCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a nontrivial Hilbert space $H$, every $K$-spectral constant satisfies $1 \le K$. -/
theorem IsKSpectralSet.one_le [Nontrivial H] {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (h : IsKSpectralSet A X K) : 1 ≤ K := by
  have hne : X.Nonempty := (spectrum.nonempty A).mono h.spectrum_subset
  have hbdd :
      BddAbove ((fun z : ℂ ↦ ‖(1 : Polynomial ℂ).eval z / (1 : Polynomial ℂ).eval z‖) '' X) :=
    ⟨1, fun _ ⟨_, _, heq⟩ ↦ by simp [← heq]⟩
  have h1 := h.norm_ratEval_le (p := 1) (q := 1) (fun _ _ ↦ by simp) hbdd
  have hsup : Complex.uniformNormOn
      (fun z : ℂ ↦ (1 : Polynomial ℂ).eval z / (1 : Polynomial ℂ).eval z) X = 1 := by
    simpa using Complex.uniformNormOn_const (1 : ℂ) hne
  rwa [ratEval_one_one, norm_one, hsup, mul_one] at h1

/-- If a polynomial $q \in \mathbb{C}[z]$ has no zeros on $\mathrm{Sp}(A)$, then $q(A)$ is a unit
in $B(H)$. -/
theorem isUnit_aeval_of_forall_mem_spectrum_ne_zero (A : H →L[ℂ] H) {q : Polynomial ℂ}
    (hq : ∀ z ∈ spectrum ℂ A, q.eval z ≠ 0) :
    IsUnit (Polynomial.aeval A q) := by
  let U : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | q.eval z ≠ 0}, isOpen_ne.preimage q.continuous⟩
  have ha : spectrum ℂ A ⊆ U := hq
  let Φ := TauCeti.holomorphicCalculusOn A U ha
  let qf := TauCeti.HolomorphicFunctions.of U (fun z ↦ q.eval z) q.differentiable.differentiableOn
  let qinv := TauCeti.HolomorphicFunctions.of U (fun z ↦ (q.eval z)⁻¹)
    (q.differentiable.differentiableOn.inv fun z hz ↦ hz)
  have hmul1 : qf * qinv = 1 := by
    apply Subtype.ext; ext z
    dsimp only [qf, qinv]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, ContinuousMap.mul_apply,
      ContinuousMap.one_apply, TauCeti.HolomorphicFunctions.of_apply]
    exact mul_inv_cancel₀ z.2
  have hmul2 : qinv * qf = 1 := by
    rw [mul_comm, hmul1]
  have hΦq : Φ qf = Polynomial.aeval A q :=
    TauCeti.holomorphicCalculusOn_polynomial A U ha q
  refine ⟨⟨Polynomial.aeval A q, Φ qinv, ?_, ?_⟩, rfl⟩
  · rw [← hΦq, ← map_mul, hmul1, map_one]
  · rw [← hΦq, ← map_mul, hmul2, map_one]

/-- `ratEval A p q` agrees with the Riesz--Dunford holomorphic functional calculus on any open
neighborhood $U \supseteq \mathrm{Sp}(A)$ on which $q$ has no zeros. -/
theorem ratEval_eq_holomorphicCalculusOn (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (ha : spectrum ℂ A ⊆ U) (p : Polynomial ℂ) {q : Polynomial ℂ} (hq : ∀ z ∈ U, q.eval z ≠ 0) :
    ratEval A p q =
      TauCeti.holomorphicCalculusOn A ⟨U, hU⟩ ha
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ (fun z ↦ p.eval z / q.eval z)
          (p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq)) := by
  let Uo : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
  let Φ := TauCeti.holomorphicCalculusOn A Uo ha
  let rf := TauCeti.HolomorphicFunctions.of Uo (fun z ↦ p.eval z / q.eval z)
    (p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq)
  let pf := TauCeti.HolomorphicFunctions.of Uo (fun z ↦ p.eval z)
    p.differentiable.differentiableOn
  let qf := TauCeti.HolomorphicFunctions.of Uo (fun z ↦ q.eval z)
    q.differentiable.differentiableOn
  have hprod : rf * qf = pf := by
    apply Subtype.ext; ext z
    dsimp only [rf, qf, pf]
    simp only [Subalgebra.coe_mul, ContinuousMap.mul_apply, TauCeti.HolomorphicFunctions.of_apply]
    exact div_mul_cancel₀ _ (hq z.1 z.2)
  have hΦ : Φ rf * Polynomial.aeval A q = Polynomial.aeval A p := by
    rw [← TauCeti.holomorphicCalculusOn_polynomial A Uo ha q,
      ← TauCeti.holomorphicCalculusOn_polynomial A Uo ha p, ← map_mul, hprod]
  have hu : IsUnit (Polynomial.aeval A q) :=
    isUnit_aeval_of_forall_mem_spectrum_ne_zero A fun z hz ↦ hq z (ha hz)
  rw [ratEval_def, ← hΦ, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- When $q$ has no zeros on $\Omega \supseteq \overline{W(A)}$, `ratEval A p q` agrees with
`evalOnOpen`. -/
theorem ratEval_eq_evalOnOpen (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) (p : Polynomial ℂ) {q : Polynomial ℂ}
    (hq : ∀ z ∈ Ω, q.eval z ≠ 0) :
    ratEval A p q =
      A.evalOnOpen hΩ hA (fun z ↦ p.eval z / q.eval z)
        (p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq) := by
  rw [A.evalOnOpen_def]
  exact ratEval_eq_holomorphicCalculusOn A hΩ
    (A.spectrum_subset_closure_numericalRange.trans hA) p hq

/-- Congruence of `ratEval` under polynomial cross-multiplication $p_1 q_2 = p_2 q_1$ when $q_1$
and $q_2$ have no zeros on $\mathrm{Sp}(A)$. -/
theorem ratEval_congr (A : H →L[ℂ] H) {p₁ q₁ p₂ q₂ : Polynomial ℂ}
    (hq₁ : ∀ z ∈ spectrum ℂ A, q₁.eval z ≠ 0)
    (hq₂ : ∀ z ∈ spectrum ℂ A, q₂.eval z ≠ 0)
    (heq : p₁ * q₂ = p₂ * q₁) :
    ratEval A p₁ q₁ = ratEval A p₂ q₂ := by
  let U : Set ℂ := {z : ℂ | q₁.eval z ≠ 0 ∧ q₂.eval z ≠ 0}
  have hU : IsOpen U :=
    (isOpen_ne.preimage q₁.continuous).inter (isOpen_ne.preimage q₂.continuous)
  have ha : spectrum ℂ A ⊆ U := fun z hz ↦ ⟨hq₁ z hz, hq₂ z hz⟩
  rw [ratEval_eq_holomorphicCalculusOn A hU ha p₁ (fun z hz ↦ hz.1),
    ratEval_eq_holomorphicCalculusOn A hU ha p₂ (fun z hz ↦ hz.2)]
  congr 1
  apply Subtype.ext; ext z
  simp only [TauCeti.HolomorphicFunctions.of_apply]
  rw [div_eq_div_iff z.2.1 z.2.2]
  have h := congrArg (Polynomial.eval z.1) heq
  simpa only [Polynomial.eval_mul] using h

private def nonvanishingPairOpen (q₁ q₂ : Polynomial ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | q₁.eval z ≠ 0 ∧ q₂.eval z ≠ 0},
    (isOpen_ne.preimage q₁.continuous).inter (isOpen_ne.preimage q₂.continuous)⟩

/-- Additivity of `ratEval` for rational functions without poles on $\mathrm{Sp}(A)$. -/
theorem ratEval_add (A : H →L[ℂ] H) (p₁ : Polynomial ℂ) {q₁ : Polynomial ℂ}
    (p₂ : Polynomial ℂ) {q₂ : Polynomial ℂ}
    (hq₁ : ∀ z ∈ spectrum ℂ A, q₁.eval z ≠ 0)
    (hq₂ : ∀ z ∈ spectrum ℂ A, q₂.eval z ≠ 0) :
    ratEval A (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) = ratEval A p₁ q₁ + ratEval A p₂ q₂ := by
  let U := nonvanishingPairOpen q₁ q₂
  have ha : spectrum ℂ A ⊆ U := fun z hz ↦ ⟨hq₁ z hz, hq₂ z hz⟩
  rw [ratEval_eq_holomorphicCalculusOn A U.2 ha _
      (fun _ hz ↦ by rw [Polynomial.eval_mul]; exact mul_ne_zero hz.1 hz.2),
    ratEval_eq_holomorphicCalculusOn A U.2 ha p₁ (fun _ hz ↦ hz.1),
    ratEval_eq_holomorphicCalculusOn A U.2 ha p₂ (fun _ hz ↦ hz.2),
    ← map_add]
  congr 1
  apply Subtype.ext; ext z
  simp only [Subalgebra.coe_add, ContinuousMap.add_apply, TauCeti.HolomorphicFunctions.of_apply,
    Polynomial.eval_add, Polynomial.eval_mul]
  rw [div_add_div _ _ z.2.1 z.2.2]
  ring

/-- Subtraction law for `ratEval` for rational functions without poles on $\mathrm{Sp}(A)$. -/
theorem ratEval_sub (A : H →L[ℂ] H) (p₁ : Polynomial ℂ) {q₁ : Polynomial ℂ}
    (p₂ : Polynomial ℂ) {q₂ : Polynomial ℂ}
    (hq₁ : ∀ z ∈ spectrum ℂ A, q₁.eval z ≠ 0)
    (hq₂ : ∀ z ∈ spectrum ℂ A, q₂.eval z ≠ 0) :
    ratEval A (p₁ * q₂ - p₂ * q₁) (q₁ * q₂) = ratEval A p₁ q₁ - ratEval A p₂ q₂ := by
  have heq : p₁ * q₂ - p₂ * q₁ = p₁ * q₂ + (Polynomial.C (-1) * p₂) * q₁ := by simp [sub_eq_add_neg]
  rw [heq, ratEval_add A p₁ (Polynomial.C (-1) * p₂) hq₁ hq₂, ratEval_C_mul A (-1) p₂ q₂,
    neg_one_smul, sub_eq_add_neg]

/-- Multiplicativity of `ratEval` for rational functions without poles on $\mathrm{Sp}(A)$. -/
theorem ratEval_mul (A : H →L[ℂ] H) (p₁ : Polynomial ℂ) {q₁ : Polynomial ℂ}
    (p₂ : Polynomial ℂ) {q₂ : Polynomial ℂ}
    (hq₁ : ∀ z ∈ spectrum ℂ A, q₁.eval z ≠ 0)
    (hq₂ : ∀ z ∈ spectrum ℂ A, q₂.eval z ≠ 0) :
    ratEval A (p₁ * p₂) (q₁ * q₂) = ratEval A p₁ q₁ * ratEval A p₂ q₂ := by
  let U := nonvanishingPairOpen q₁ q₂
  have ha : spectrum ℂ A ⊆ U := fun z hz ↦ ⟨hq₁ z hz, hq₂ z hz⟩
  rw [ratEval_eq_holomorphicCalculusOn A U.2 ha _
      (fun _ hz ↦ by rw [Polynomial.eval_mul]; exact mul_ne_zero hz.1 hz.2),
    ratEval_eq_holomorphicCalculusOn A U.2 ha p₁ (fun _ hz ↦ hz.1),
    ratEval_eq_holomorphicCalculusOn A U.2 ha p₂ (fun _ hz ↦ hz.2),
    ← map_mul]
  congr 1
  apply Subtype.ext; ext z
  simp [TauCeti.HolomorphicFunctions.of_apply, div_mul_div_comm]

/-- Power law `(p^n / q^n)(A) = (p / q)(A)^n` for rational functions without poles on
$\mathrm{Sp}(A)$. -/
theorem ratEval_pow (A : H →L[ℂ] H) (p : Polynomial ℂ) {q : Polynomial ℂ}
    (hq : ∀ z ∈ spectrum ℂ A, q.eval z ≠ 0) (n : ℕ) :
    ratEval A (p ^ n) (q ^ n) = ratEval A p q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hqn : ∀ z ∈ spectrum ℂ A, (q ^ n).eval z ≠ 0 := fun z hz ↦ by
      rw [Polynomial.eval_pow]; exact pow_ne_zero n (hq z hz)
    rw [pow_succ, pow_succ, ratEval_mul A (p ^ n) p hqn hq, ih, pow_succ]

/-- Equivalence of `IsKSpectralSet` with the bound over reduced rational functions `f : RatFunc ℂ`
having no poles in $X$ and bounded on $X$. -/
theorem isKSpectralSet_iff_ratFunc {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ} :
    IsKSpectralSet A X K ↔
      IsClosed X ∧ spectrum ℂ A ⊆ X ∧
        ∀ f : RatFunc ℂ, (∀ z ∈ X, f.denom.eval z ≠ 0) →
          BddAbove ((fun z ↦ ‖f.num.eval z / f.denom.eval z‖) '' X) →
          ‖ratEval A f.num f.denom‖ ≤
            K * Complex.uniformNormOn (fun z ↦ f.num.eval z / f.denom.eval z) X := by
  refine ⟨fun h ↦ ⟨h.isClosed, h.spectrum_subset, fun f hf hbdd ↦ h.norm_ratEval_le hf hbdd⟩, ?_⟩
  rintro ⟨hcl, hsp, hrf⟩
  refine ⟨hcl, hsp, fun p q hq hbdd ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hsp_empty : spectrum ℂ A = ∅ := Subset.antisymm hsp (empty_subset _)
    have : Subsingleton H := by
      by_contra h_not
      rw [not_subsingleton_iff_nontrivial] at h_not
      exact (spectrum.nonempty A).ne_empty hsp_empty
    have h0 : ratEval A p q = 0 := Subsingleton.elim _ _
    simp [h0]
  · have hq_ne : q ≠ 0 := fun hq0 ↦ hq z₀ hz₀ (by simp [hq0])
    let f : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q
    have hnum_denom : f.num * q = p * f.denom := by
      have hdiv : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) q := f.num_div_denom
      have hfd_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero f.denom_ne_zero
      have hq_alg_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq_ne
      rw [div_eq_div_iff hfd_ne hq_alg_ne, ← map_mul, ← map_mul] at hdiv
      exact (RatFunc.algebraMap_injective ℂ) hdiv
    have hdvd : f.denom ∣ q := by
      have hdvd_mul : f.denom ∣ f.num * q := ⟨p, by rw [hnum_denom, mul_comm]⟩
      exact f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left hdvd_mul
    obtain ⟨c, hc⟩ := hdvd
    have hfd_ne_X : ∀ z ∈ X, f.denom.eval z ≠ 0 := fun z hz h0 ↦
      hq z hz (by rw [hc, Polynomial.eval_mul, h0, zero_mul])
    have heq_on : ∀ z ∈ X, f.num.eval z / f.denom.eval z = p.eval z / q.eval z := by
      intro z hz
      rw [div_eq_div_iff (hfd_ne_X z hz) (hq z hz)]
      have h := congrArg (Polynomial.eval z) hnum_denom
      simpa only [Polynomial.eval_mul] using h
    have himg_eq : ((fun z ↦ ‖f.num.eval z / f.denom.eval z‖) '' X) =
        ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) :=
      image_congr fun z hz ↦ congrArg norm (heq_on z hz)
    have hbdd_f : BddAbove ((fun z ↦ ‖f.num.eval z / f.denom.eval z‖) '' X) := by
      rwa [himg_eq]
    have hsup_eq : Complex.uniformNormOn (fun z ↦ f.num.eval z / f.denom.eval z) X =
        Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X := by
      rw [Complex.uniformNormOn_def, Complex.uniformNormOn_def, himg_eq]
    have hrat_eq : ratEval A p q = ratEval A f.num f.denom :=
      ratEval_congr A (fun z hz ↦ hq z (hsp hz)) (fun z hz ↦ hfd_ne_X z (hsp hz))
        hnum_denom.symm
    rw [hrat_eq, ← hsup_eq]
    exact hrf f hfd_ne_X hbdd_f

/-! ### Continuous Extension of $f \mapsto f(A)$ to $\mathcal{A}(X)$ -/

/-- Well-definedness of rational evaluation on `Complex.boundedRationalSubalgebra X` when $X$ is a
$K$-spectral set for $A$: two rational representations agreeing on $X$ evaluate to the same
operator. -/
theorem ratEval_eq_of_eqOn_kSpectralSet {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) {p₁ q₁ p₂ q₂ : Polynomial ℂ}
    (hq₁ : ∀ z ∈ X, q₁.eval z ≠ 0) (hq₂ : ∀ z ∈ X, q₂.eval z ≠ 0)
    (heq : ∀ z ∈ X, p₁.eval z / q₁.eval z = p₂.eval z / q₂.eval z) :
    ratEval A p₁ q₁ = ratEval A p₂ q₂ := by
  have hq12 : ∀ z ∈ X, (q₁ * q₂).eval z ≠ 0 := fun z hz ↦ by
    rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁ z hz) (hq₂ z hz)
  have hzero_on : ∀ z ∈ X, (p₁ * q₂ - p₂ * q₁).eval z / (q₁ * q₂).eval z = 0 := by
    intro z hz
    have hdiff : p₁.eval z / q₁.eval z - p₂.eval z / q₂.eval z = 0 :=
      sub_eq_zero.mpr (heq z hz)
    rw [div_sub_div _ _ (hq₁ z hz) (hq₂ z hz)] at hdiff
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    convert hdiff using 2; ring
  have hbdd0 : BddAbove
      ((fun z ↦ ‖(p₁ * q₂ - p₂ * q₁).eval z / (q₁ * q₂).eval z‖) '' X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hzero_on z hz, norm_zero]
  have hsup0 : Complex.uniformNormOn
      (fun z ↦ (p₁ * q₂ - p₂ * q₁).eval z / (q₁ * q₂).eval z) X = 0 := by
    apply le_antisymm _ (Complex.uniformNormOn_nonneg _ X)
    refine Complex.uniformNormOn_le_of_forall_le le_rfl fun z hz ↦ ?_
    rw [hzero_on z hz, norm_zero]
  have hbound := hA.norm_ratEval_le hq12 hbdd0
  rw [hsup0, mul_zero, norm_le_zero_iff,
    ratEval_sub A p₁ p₂ (fun z hz ↦ hq₁ z (hA.spectrum_subset hz))
      (fun z hz ↦ hq₂ z (hA.spectrum_subset hz)), sub_eq_zero] at hbound
  exact hbound

/-- Unital algebra homomorphism evaluating elements of `boundedRationalSubalgebra X` at $A$. -/
noncomputable def boundedRationalAlgHom {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) :
    Complex.boundedRationalSubalgebra X →ₐ[ℂ] (H →L[ℂ] H) where
  toFun g := ratEval A g.2.choose g.2.choose_spec.choose
  map_one' := by
    obtain ⟨hq1, hg1⟩ := (1 : Complex.boundedRationalSubalgebra X).2.choose_spec.choose_spec
    refine (ratEval_eq_of_eqOn_kSpectralSet hA hq1 (p₂ := 1) (q₂ := 1) (fun _ _ ↦ by simp)
      fun z hz ↦ ?_).trans (ratEval_one_one A)
    have h := hg1 ⟨z, hz⟩
    change (1 : X →ᵇ ℂ) ⟨z, hz⟩ = _ at h
    rw [Polynomial.eval_one, div_one]
    rw [one_apply] at h
    exact h.symm
  map_mul' g₁ g₂ := by
    obtain ⟨hq₁, hg₁⟩ := g₁.2.choose_spec.choose_spec
    obtain ⟨hq₂, hg₂⟩ := g₂.2.choose_spec.choose_spec
    obtain ⟨hqm, hgm⟩ := (g₁ * g₂).2.choose_spec.choose_spec
    refine (ratEval_eq_of_eqOn_kSpectralSet hA hqm
      (fun z hz ↦ by rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁ z hz) (hq₂ z hz))
      fun z hz ↦ ?_).trans (ratEval_mul A _ _
        (fun z hz ↦ hq₁ z (hA.spectrum_subset hz))
        (fun z hz ↦ hq₂ z (hA.spectrum_subset hz)))
    have hm := hgm ⟨z, hz⟩
    change (g₁.1 * g₂.1) ⟨z, hz⟩ = _ at hm
    rw [mul_apply, hg₁ ⟨z, hz⟩, hg₂ ⟨z, hz⟩] at hm
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ← div_mul_div_comm]
    exact hm.symm
  map_zero' := by
    obtain ⟨hq0, hg0⟩ := (0 : Complex.boundedRationalSubalgebra X).2.choose_spec.choose_spec
    refine (ratEval_eq_of_eqOn_kSpectralSet hA hq0 (p₂ := 0) (q₂ := 1) (fun _ _ ↦ by simp)
      fun z hz ↦ ?_).trans (ratEval_zero_left A 1)
    have h := hg0 ⟨z, hz⟩
    change (0 : X →ᵇ ℂ) ⟨z, hz⟩ = _ at h
    rw [Polynomial.eval_zero, Polynomial.eval_one, zero_div]
    rw [zero_apply] at h
    exact h.symm
  map_add' g₁ g₂ := by
    obtain ⟨hq₁, hg₁⟩ := g₁.2.choose_spec.choose_spec
    obtain ⟨hq₂, hg₂⟩ := g₂.2.choose_spec.choose_spec
    obtain ⟨hqa, hga⟩ := (g₁ + g₂).2.choose_spec.choose_spec
    refine (ratEval_eq_of_eqOn_kSpectralSet hA hqa
      (fun z hz ↦ by rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁ z hz) (hq₂ z hz))
      fun z hz ↦ ?_).trans (ratEval_add A _ _
        (fun z hz ↦ hq₁ z (hA.spectrum_subset hz))
        (fun z hz ↦ hq₂ z (hA.spectrum_subset hz)))
    have ha := hga ⟨z, hz⟩
    change (g₁.1 + g₂.1) ⟨z, hz⟩ = _ at ha
    rw [add_apply, hg₁ ⟨z, hz⟩, hg₂ ⟨z, hz⟩, div_add_div _ _ (hq₁ z hz) (hq₂ z hz)] at ha
    rw [← ha]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    ring
  commutes' c := by
    let gc : Complex.boundedRationalSubalgebra X := algebraMap ℂ _ c
    obtain ⟨hqc, hgc⟩ := gc.2.choose_spec.choose_spec
    refine (ratEval_eq_of_eqOn_kSpectralSet hA hqc (p₂ := Polynomial.C c) (q₂ := 1)
      (fun _ _ ↦ by simp) fun z hz ↦ ?_).trans (by rw [ratEval_one_right, Polynomial.aeval_C])
    have h := hgc ⟨z, hz⟩
    change (algebraMap ℂ (X →ᵇ ℂ) c) ⟨z, hz⟩ = _ at h
    rw [Polynomial.eval_C, Polynomial.eval_one, div_one]
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, smul_eq_mul, mul_one] at h
    exact h.symm

/-- Agreement of `boundedRationalAlgHom` with `ratEval` on `mkBoundedRationalOn`. -/
theorem boundedRationalAlgHom_mk {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (p q : Polynomial ℂ) (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) :
    boundedRationalAlgHom hA
      ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
        Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd⟩ =
      ratEval A p q := by
  let g : Complex.boundedRationalSubalgebra X :=
    ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
      Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd⟩
  change ratEval A g.2.choose g.2.choose_spec.choose = ratEval A p q
  obtain ⟨hq', hg'⟩ := g.2.choose_spec.choose_spec
  exact ratEval_eq_of_eqOn_kSpectralSet hA hq' hq fun z hz ↦ (hg' ⟨z, hz⟩).symm

/-- Operator norm bound on `boundedRationalAlgHom`. -/
theorem norm_boundedRationalAlgHom_le {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (g : Complex.boundedRationalSubalgebra X) :
    ‖boundedRationalAlgHom hA g‖ ≤ max K 0 * ‖g‖ := by
  let p := g.2.choose
  let q := g.2.choose_spec.choose
  obtain ⟨hq, hg_eq⟩ := g.2.choose_spec.choose_spec
  have hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X) := by
    refine ⟨‖g.1‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [p, q]
    rw [← hg_eq ⟨z, hz⟩]
    exact g.1.norm_coe_le_norm ⟨z, hz⟩
  have hmk : g = ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
      Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd⟩ := by
    apply Subtype.ext; ext z; exact hg_eq z
  have hnorm_eq : ‖g‖ = Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) X := by
    change ‖g.1‖ = _
    have h1 : g.1 = Complex.mkBoundedRationalOn X p q hq hbdd := congrArg Subtype.val hmk
    rw [h1, Complex.norm_mkBoundedRationalOn]
  conv_lhs => rw [hmk, boundedRationalAlgHom_mk]
  rw [hnorm_eq]
  exact (hA.norm_ratEval_le hq hbdd).trans
    (mul_le_mul_of_nonneg_right (le_max_left K 0) (Complex.uniformNormOn_nonneg _ X))

/-- Inclusion of `boundedRationalSubalgebra X` in its uniform closure `rationalUniformClosure X`. -/
theorem boundedRationalSubalgebra_le_rationalUniformClosure (X : Set ℂ) :
    Complex.boundedRationalSubalgebra X ≤ Complex.rationalUniformClosure X :=
  (Complex.boundedRationalSubalgebra X).le_topologicalClosure

private theorem norm_boundedRationalAlgHom_le_incl {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (g : Complex.boundedRationalSubalgebra X) :
    ‖(boundedRationalAlgHom hA).toLinearMap g‖ ≤
      max K 0 *
        ‖(Subalgebra.inclusion
          (boundedRationalSubalgebra_le_rationalUniformClosure X)).toLinearMap g‖ :=
  norm_boundedRationalAlgHom_le hA g

/-- Continuous linear map extending rational evaluation $f \mapsto f(A)$ from bounded pole-free
rational functions on $X$ to the uniform closure $\mathcal{A}(X)$. -/
noncomputable def spectralAlgebraCLM {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) :
    Complex.rationalUniformClosure X →L[ℂ] (H →L[ℂ] H) :=
  ((boundedRationalAlgHom hA).toLinearMap).extendOfNorm
    (Subalgebra.inclusion (boundedRationalSubalgebra_le_rationalUniformClosure X)).toLinearMap

private theorem denseRange_boundedRationalInclusion (X : Set ℂ) :
    DenseRange
      (Subalgebra.inclusion
        (boundedRationalSubalgebra_le_rationalUniformClosure X)).toLinearMap := by
  rw [DenseRange]
  intro ⟨f, hf⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf' : f ∈ closure (Complex.boundedRationalSubalgebra X : Set (X →ᵇ ℂ)) := hf
  rw [Metric.mem_closure_iff] at hf'
  obtain ⟨g, hg, hdist⟩ := hf' ε hε
  exact ⟨⟨g, boundedRationalSubalgebra_le_rationalUniformClosure X hg⟩,
    ⟨⟨g, hg⟩, rfl⟩, hdist⟩

/-- Continuous unital $\mathbb{C}$-algebra homomorphism $f \mapsto f(A)$ on the uniform-closure
algebra $\mathcal{A}(X)$ for a $K$-spectral set $X$ of $A$. -/
noncomputable def spectralAlgebraEval {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) :
    Complex.rationalUniformClosure X →ₐ[ℂ] (H →L[ℂ] H) where
  toFun := spectralAlgebraCLM hA
  map_one' := by
    let incl := (Subalgebra.inclusion
      (boundedRationalSubalgebra_le_rationalUniformClosure X)).toLinearMap
    have heq := LinearMap.extendOfNorm_eq (f := (boundedRationalAlgHom hA).toLinearMap) (e := incl)
      (denseRange_boundedRationalInclusion X)
      ⟨max K 0, norm_boundedRationalAlgHom_le_incl hA⟩ 1
    exact heq.trans (map_one (boundedRationalAlgHom hA))
  map_mul' := by
    let incl := (Subalgebra.inclusion
      (boundedRationalSubalgebra_le_rationalUniformClosure X)).toLinearMap
    have hd := denseRange_boundedRationalInclusion X
    have hbd : ∃ C, ∀ x, ‖(boundedRationalAlgHom hA).toLinearMap x‖ ≤ C * ‖incl x‖ :=
      ⟨max K 0, norm_boundedRationalAlgHom_le_incl hA⟩
    have hmul_on : ∀ x y : Complex.rationalUniformClosure X,
        x ∈ LinearMap.range incl → y ∈ LinearMap.range incl →
          spectralAlgebraCLM hA (x * y) = spectralAlgebraCLM hA x * spectralAlgebraCLM hA y := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      have hprod : incl a * incl b = incl (a * b) := rfl
      rw [hprod]
      dsimp only [spectralAlgebraCLM]
      rw [LinearMap.extendOfNorm_eq hd hbd (a * b),
        LinearMap.extendOfNorm_eq hd hbd a,
        LinearMap.extendOfNorm_eq hd hbd b]
      exact map_mul (boundedRationalAlgHom hA) a b
    intro x y
    refine hd.induction (fun x₀ hx₀ ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    exact hd.induction (fun y₀ hy₀ ↦ hmul_on x₀ y₀ hx₀ hy₀)
      (isClosed_eq (by fun_prop) (by fun_prop)) y
  map_zero' := map_zero (spectralAlgebraCLM hA)
  map_add' := map_add (spectralAlgebraCLM hA)
  commutes' c := by
    let incl := (Subalgebra.inclusion
      (boundedRationalSubalgebra_le_rationalUniformClosure X)).toLinearMap
    have heq := LinearMap.extendOfNorm_eq (f := (boundedRationalAlgHom hA).toLinearMap) (e := incl)
      (denseRange_boundedRationalInclusion X)
      ⟨max K 0, norm_boundedRationalAlgHom_le_incl hA⟩ (algebraMap ℂ _ c)
    exact heq.trans ((boundedRationalAlgHom hA).commutes c)

/-- Continuity of `spectralAlgebraEval hA` with respect to the uniform norm on $X$. -/
theorem continuous_spectralAlgebraEval {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) :
    Continuous (spectralAlgebraEval hA) :=
  (spectralAlgebraCLM hA).continuous

/-- `spectralAlgebraEval hA` extends `ratEval A p q` on every bounded pole-free rational function
on $X$. -/
theorem spectralAlgebraEval_mkBoundedRationalOn {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (p q : Polynomial ℂ) (hq : ∀ z ∈ X, q.eval z ≠ 0)
    (hbdd : BddAbove ((fun z ↦ ‖p.eval z / q.eval z‖) '' X)) :
    spectralAlgebraEval hA
      ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
        boundedRationalSubalgebra_le_rationalUniformClosure X
          (Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd)⟩ =
      ratEval A p q := by
  let g₀ : Complex.boundedRationalSubalgebra X :=
    ⟨Complex.mkBoundedRationalOn X p q hq hbdd,
      Complex.mkBoundedRationalOn_mem_boundedRationalSubalgebra X p q hq hbdd⟩
  exact (LinearMap.extendOfNorm_eq (denseRange_boundedRationalInclusion X)
    ⟨max K 0, norm_boundedRationalAlgHom_le_incl hA⟩ g₀).trans
    (boundedRationalAlgHom_mk hA p q hq hbdd)

/-- **Uniform-Closure $K$-Spectral Bound**: for every $f \in \mathcal{A}(X)$ on a $K$-spectral set
$X$ of $A$, $\|f(A)\| \le K \|f\|_{\mathcal{A}(X)}$. -/
theorem norm_spectralAlgebraEval_le {A : H →L[ℂ] H} {X : Set ℂ} {K : ℝ}
    (hA : IsKSpectralSet A X K) (f : Complex.rationalUniformClosure X) :
    ‖spectralAlgebraEval hA f‖ ≤ K * ‖f‖ := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have hsp_empty : spectrum ℂ A = ∅ := Subset.antisymm hA.spectrum_subset (empty_subset _)
    have : Subsingleton H := by
      by_contra h_not
      rw [not_subsingleton_iff_nontrivial] at h_not
      exact (spectrum.nonempty A).ne_empty hsp_empty
    have hf1 : f.1 = 0 := by ext ⟨_, hz⟩; exact hz.elim
    have hf0 : ‖f‖ = 0 := by change ‖f.1‖ = 0; rw [hf1, norm_zero]
    have hT0 : spectralAlgebraEval hA f = 0 := Subsingleton.elim _ _
    simp [hT0, hf0]
  · have hK0 : 0 ≤ K := hA.nonneg_of_nonempty hne
    have hmax : max K 0 = K := max_eq_left hK0
    have hle := LinearMap.norm_extendOfNorm_apply_le (denseRange_boundedRationalInclusion X)
      (max K 0) (norm_boundedRationalAlgHom_le_incl hA) f
    rwa [hmax] at hle

end CompleteSpaceCalculus

end Papers.arxiv_2609_22460.ContinuousLinearMap

