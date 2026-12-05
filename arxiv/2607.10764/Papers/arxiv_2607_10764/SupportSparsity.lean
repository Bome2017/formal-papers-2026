module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_10764.OptimalStructure

import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Support Sparsity of Optimal Dual Measures and Algorithmic Finiteness

This module formalizes Section III-C of `arXiv:2607.10764v1` under standard Lean axioms, covering
complementary-slackness active-set support confinement, moment-matrix sufficiency, the $M^2$ real
dimension of $M \times M$ Hermitian matrices, the finite-dimensional conic Tchakaloff theorem,
Theorem 2 ($K \le M^2$ atomic dual sparsity), and the Remark 2 finite-working-set optimality
certificate.

## Main declarations

- `Papers.arxiv_2607_10764.activeLeakageSet`,
  `Papers.arxiv_2607_10764.isCompact_activeLeakageSet`,
  `Papers.arxiv_2607_10764.support_restrict_subset_activeLeakageSet`,
  `Papers.arxiv_2607_10764.restrict_eq_restrict_activeLeakageSet`.
- `Papers.arxiv_2607_10764.real_activeLeakageSet_eq_of_steeringMomentMatrix_eq`,
  `Papers.arxiv_2607_10764.isBeamDualOptimal_of_steeringMomentMatrix_eq`.
- `Papers.arxiv_2607_10764.hermitianMatrixLinearEquiv`,
  `Papers.arxiv_2607_10764.finrank_hermitianMatrix_eq_sq`,
  `Papers.arxiv_2607_10764.exists_atomic_finsupp_eq_setIntegral_le_finrank`,
  `Papers.arxiv_2607_10764.exists_sparse_atomic_dual_optimal`,
  `Papers.arxiv_2607_10764.exists_atomic_dual_optimal_le_sq`.
- `Papers.arxiv_2607_10764.exists_finite_working_set_le_sq_eq_optimalValue`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- `\label{thm:sparsity}`, `\label{eq:atomic}` (Section III-C, lines 1610–1715):
  `activeLeakageSet`, `support_restrict_subset_activeLeakageSet`,
  `restrict_eq_restrict_activeLeakageSet`, `isBeamDualOptimal_of_steeringMomentMatrix_eq`,
  `finrank_hermitianMatrix_eq_sq`, `exists_atomic_finsupp_eq_setIntegral_le_finrank`,
  `exists_sparse_atomic_dual_optimal`, `exists_atomic_dual_optimal_le_sq`.
- `\label{rem:sparsity-use}` (Section III-C, lines 1717–1727):
  `exists_finite_working_set_le_sq_eq_optimalValue`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10764

open MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology
/-! ### 1. Active Leakage Set and Complementary Slackness Confinement -/

/-- Active leakage set $\mathcal{G}^\star = \{q \in \mathcal{G} \mid |a(q)^H w|^2 = \tau\}$. -/
def activeLeakageSet {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q) (τ : ℝ)
    (w : Fin M → ℂ) : Set Q := {q ∈ G | ‖star (a q) ⬝ᵥ w‖ ^ 2 = τ}

theorem activeLeakageSet_def {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q) (τ : ℝ)
    (w : Fin M → ℂ) : activeLeakageSet a G τ w = {q ∈ G | ‖star (a q) ⬝ᵥ w‖ ^ 2 = τ} := rfl

@[simp, grind =]
theorem mem_activeLeakageSet_iff {M : ℕ} {Q : Type*} {a : Q → Fin M → ℂ} {G : Set Q} {τ : ℝ}
    {w : Fin M → ℂ} {q : Q} :
    q ∈ activeLeakageSet a G τ w ↔ q ∈ G ∧ ‖star (a q) ⬝ᵥ w‖ ^ 2 = τ := Iff.rfl

/-- `activeLeakageSet a G τ w` is contained in the protection region `G`. -/
theorem activeLeakageSet_subset {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q) (τ : ℝ)
    (w : Fin M → ℂ) : activeLeakageSet a G τ w ⊆ G := fun _ h ↦ h.1

private theorem continuousOn_star_dotProduct_local {M : ℕ} {Q : Type*} [TopologicalSpace Q]
    {a : Q → Fin M → ℂ} {G : Set Q} (ha : ContinuousOn a G) (w : Fin M → ℂ) :
    ContinuousOn (fun q ↦ star (a q) ⬝ᵥ w) G :=
  (by simp_rw [dotProduct]; fun_prop : Continuous fun u : Fin M → ℂ ↦ star u ⬝ᵥ w).comp_continuousOn
    ha

/-- When $\mathcal{G}$ is compact and $a$ is continuous on $\mathcal{G}$, the active leakage set
`activeLeakageSet a G τ w` is compact. -/
theorem isCompact_activeLeakageSet {M : ℕ} {Q : Type*} [TopologicalSpace Q]
    {a : Q → Fin M → ℂ} {G : Set Q} (hG : IsCompact G) (ha : ContinuousOn a G) (τ : ℝ)
    (w : Fin M → ℂ) : IsCompact (activeLeakageSet a G τ w) := by
  have hcont : ContinuousOn (fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) G :=
    (continuous_norm.pow 2).comp_continuousOn (continuousOn_star_dotProduct_local ha w)
  obtain ⟨F, hF_cl, hFG⟩ := continuousOn_iff_isClosed.mp hcont {τ} isClosed_singleton
  exact (show activeLeakageSet a G τ w = G ∩ F by
    ext q; simpa [and_comm] using congrArg (q ∈ ·) hFG) ▸ hG.inter_right hF_cl

section SupportConfinement

variable {M : ℕ} {Q : Type*} [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q]
  [OpensMeasurableSpace Q]

private theorem ae_mem_activeLeakageSet_of_optimal {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) {w_star : Fin M → ℂ}
    (hw_star : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) {μ_star : Measure Q} {ν_star : ℝ}
    (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star) :
    ∀ᵐ q ∂(μ_star.restrict G), q ∈ activeLeakageSet a G τ w_star := by
  have hcs := (exists_primal_dual_optimal_and_strong_duality a_t hG ha hslater).2.2
    w_star μ_star ν_star hw_star hdual |>.1
  have : IsFiniteMeasure (μ_star.restrict G) := hdual.1.1
  have hfin : μ_star G ≠ ⊤ := by rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ univ
  let f : Q → ℝ := fun q ↦ τ - ‖star (a q) ⬝ᵥ w_star‖ ^ 2
  have hf_cont : ContinuousOn f G := continuousOn_const.sub
    ((continuous_norm.pow 2).comp_continuousOn (continuousOn_star_dotProduct_local ha w_star))
  have hf_int : Integrable f (μ_star.restrict G) :=
    hf_cont.integrableOn_of_subset_isCompact hG hG.measurableSet Subset.rfl hfin
  have hf_nn : 0 ≤ᵐ[μ_star.restrict G] f :=
    (ae_restrict_mem hG.measurableSet).mono fun q hq ↦ sub_nonneg.mpr (hw_star.1.1 q hq)
  filter_upwards [ae_restrict_mem hG.measurableSet,
    (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hcs] with q hqG hq0
  exact ⟨hqG, (sub_eq_zero.mp hq0).symm⟩

/-- Complementary slackness confines the support of $\mu^\star|_{\mathcal{G}}$ to the active
leakage set $\mathcal{G}^\star$, with zero $\mu^\star|_{\mathcal{G}}$-mass outside
$\mathcal{G}^\star$. -/
theorem support_restrict_subset_activeLeakageSet {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) {w_star : Fin M → ℂ}
    (hw_star : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) {μ_star : Measure Q} {ν_star : ℝ}
    (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star) :
    (μ_star.restrict G).support ⊆ activeLeakageSet a G τ w_star ∧
      (μ_star.restrict G) (activeLeakageSet a G τ w_star)ᶜ = 0 := by
  have hae := ae_mem_activeLeakageSet_of_optimal hG ha hslater hw_star hdual
  exact ⟨Measure.support_subset_of_isClosed (isCompact_activeLeakageSet hG ha τ w_star).isClosed
    hae, mem_ae_iff.mp hae⟩

/-- Restricting an optimal dual measure $\mu^\star$ to $\mathcal{G}$ agrees with restricting
$\mu^\star$ to `activeLeakageSet a G τ w_star`. -/
theorem restrict_eq_restrict_activeLeakageSet {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) {w_star : Fin M → ℂ}
    (hw_star : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) {μ_star : Measure Q} {ν_star : ℝ}
    (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star) :
    μ_star.restrict G = μ_star.restrict (activeLeakageSet a G τ w_star) := by
  have hae := ae_mem_activeLeakageSet_of_optimal hG ha hslater hw_star hdual
  have hmeas := (isCompact_activeLeakageSet hG ha τ w_star).isClosed.measurableSet
  calc μ_star.restrict G
      = (μ_star.restrict G).restrict (activeLeakageSet a G τ w_star) :=
        (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ = μ_star.restrict (activeLeakageSet a G τ w_star) := by
        rw [Measure.restrict_restrict hmeas,
          inter_eq_self_of_subset_left (activeLeakageSet_subset a G τ w_star)]

/-! ### 2. Moment-Matrix Sufficiency on the Active Set -/

private theorem quadForm_restrict_activeLeakageSet {a : Q → Fin M → ℂ} {G : Set Q} {τ : ℝ}
    {w_star : Fin M → ℂ} (hG : IsCompact G) (ha : ContinuousOn a G) {μ : Measure Q}
    [IsFiniteMeasure (μ.restrict G)]
    (hμ : μ.restrict G = μ.restrict (activeLeakageSet a G τ w_star)) :
    (star w_star ⬝ᵥ (steeringMomentMatrix a (μ.restrict G) *ᵥ w_star)).re = τ * μ.real G := by
  have hint := integrableOn_steering_mul_star_of_isCompact (μ := μ) hG ha
  have hmeas := (isCompact_activeLeakageSet hG ha τ w_star).isClosed.measurableSet
  have hreal_eq : μ.real (activeLeakageSet a G τ w_star) = μ.real G := by
    rw [Measure.real_def, Measure.real_def, ← Measure.restrict_apply_univ G, hμ,
      Measure.restrict_apply_univ]
  rw [(quadForm_steeringMomentMatrix hint w_star).2, hμ,
    setIntegral_congr_fun hmeas (fun q hq ↦ hq.2), setIntegral_const, smul_eq_mul, hreal_eq,
    mul_comm]

/-- When $\tau > 0$, any two finite measures $\mu_1, \mu_2$ supported on
`activeLeakageSet a G τ w_star` with equal steering moment matrices have equal total mass
$\mu_1(\mathcal{G}) = \mu_2(\mathcal{G})$. -/
theorem real_activeLeakageSet_eq_of_steeringMomentMatrix_eq {a : Q → Fin M → ℂ} {G : Set Q}
    {τ : ℝ} {w_star : Fin M → ℂ} (hG : IsCompact G) (ha : ContinuousOn a G) (hτ : 0 < τ)
    {μ₁ μ₂ : Measure Q} [IsFiniteMeasure (μ₁.restrict G)] [IsFiniteMeasure (μ₂.restrict G)]
    (hμ₁ : μ₁.restrict G = μ₁.restrict (activeLeakageSet a G τ w_star))
    (hμ₂ : μ₂.restrict G = μ₂.restrict (activeLeakageSet a G τ w_star))
    (hmom : steeringMomentMatrix a (μ₁.restrict G) = steeringMomentMatrix a (μ₂.restrict G)) :
    μ₁.real G = μ₂.real G := by
  have hq₁ := quadForm_restrict_activeLeakageSet hG ha hμ₁
  rw [hmom] at hq₁
  exact mul_left_cancel₀ hτ.ne' (hq₁.symm.trans (quadForm_restrict_activeLeakageSet hG ha hμ₂))

/-- Any finite measure $\tilde{\mu}$ supported on `activeLeakageSet a G τ w_star` whose steering
moment matrix matches that of an optimal dual measure $\mu^\star$ preserves the effective
covariance, the dual objective value, and dual optimality. -/
theorem isBeamDualOptimal_of_steeringMomentMatrix_eq {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) {w_star : Fin M → ℂ}
    (hw_star : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) {μ_star : Measure Q} {ν_star : ℝ}
    (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star) {μ_tilde : Measure Q}
    [IsFiniteMeasure (μ_tilde.restrict G)]
    (hμ_tilde : μ_tilde.restrict G = μ_tilde.restrict (activeLeakageSet a G τ w_star))
    (hmom : steeringMomentMatrix a (μ_tilde.restrict G) =
      steeringMomentMatrix a (μ_star.restrict G)) :
    effectiveCovariance a G μ_tilde ν_star = effectiveCovariance a G μ_star ν_star ∧
      beamDualFunction a_t a G τ P_tot μ_tilde ν_star =
        beamDualFunction a_t a G τ P_tot μ_star ν_star ∧
      IsBeamDualOptimal a_t a G τ P_tot μ_tilde ν_star := by
  have hReff : effectiveCovariance a G μ_tilde ν_star = effectiveCovariance a G μ_star ν_star := by
    rw [effectiveCovariance_def, effectiveCovariance_def, hmom]
  have hreal : μ_tilde.real G = μ_star.real G := by
    rcases G.eq_empty_or_nonempty with hG_emp | ⟨q₀, hq₀⟩
    · simp [hG_emp]
    · have ⟨_, hw₀_leak, _⟩ := hslater
      have hτ : 0 < τ := (sq_nonneg _).trans_lt (hw₀_leak q₀ hq₀)
      have : IsFiniteMeasure (μ_star.restrict G) := hdual.1.1
      have hμ_star := restrict_eq_restrict_activeLeakageSet hG ha hslater hw_star hdual
      exact real_activeLeakageSet_eq_of_steeringMomentMatrix_eq hG ha hτ hμ_tilde hμ_star hmom
  have hlag : (fun w ↦ beamLagrangian a_t a G τ P_tot w μ_tilde ν_star) =
      (fun w ↦ beamLagrangian a_t a G τ P_tot w μ_star ν_star) := by
    ext w; rw [beamLagrangian_def, beamLagrangian_def, hReff, hreal]
  have hg : beamDualFunction a_t a G τ P_tot μ_tilde ν_star =
      beamDualFunction a_t a G τ P_tot μ_star ν_star := by
    rw [beamDualFunction_def, beamDualFunction_def, hlag]
  have hfeas : IsBeamDualFeasible a_t a G τ P_tot μ_tilde ν_star :=
    ⟨inferInstance, hdual.1.2.1, hlag ▸ hdual.1.2.2⟩
  exact ⟨hReff, hg, hfeas, fun μ ν h ↦ hg.trans_le (hdual.2 μ ν h)⟩

end SupportConfinement

/-! ### 3. Real Dimension $M^2$ of Hermitian Matrices, Conic Tchakaloff, and Atomic Sparsity -/

/-- Explicit $\mathbb{R}$-linear equivalence between the space of $M \times M$ complex Hermitian
matrices `selfAdjoint (Matrix (Fin M) (Fin M) ℂ)` and `Fin M × Fin M → ℝ`, encoding diagonal real
parts, strict upper-triangular real parts, and strict upper-triangular imaginary parts. -/
def hermitianMatrixLinearEquiv (M : ℕ) :
    selfAdjoint (Matrix (Fin M) (Fin M) ℂ) ≃ₗ[ℝ] (Fin M × Fin M → ℝ) where
  toFun H p :=
    if p.1 = p.2 then ((H : Matrix (Fin M) (Fin M) ℂ) p.1 p.2).re
    else if p.1 < p.2 then ((H : Matrix (Fin M) (Fin M) ℂ) p.1 p.2).re
    else ((H : Matrix (Fin M) (Fin M) ℂ) p.2 p.1).im
  map_add' H₁ H₂ := by ext ⟨i, j⟩; by_cases hij : i = j <;> by_cases hlt : i < j <;> simp [hij, hlt]
  map_smul' c H := by
    ext ⟨i, j⟩; by_cases hij : i = j <;> by_cases hlt : i < j <;> simp [hij, hlt, Complex.real_smul]
  invFun f := ⟨Matrix.of fun i j ↦
      if i = j then (f (i, i) : ℂ) else if i < j then ⟨f (i, j), f (j, i)⟩
      else ⟨f (j, i), -f (i, j)⟩, by
      rw [selfAdjoint.mem_iff]; ext i j
      change star (if j = i then (f (j, j) : ℂ) else if j < i then (⟨f (j, i), f (i, j)⟩ : ℂ)
        else ⟨f (i, j), -f (j, i)⟩) = _
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        by_cases hlt : i < j
        · simp [hij, hji, hlt, asymm hlt, RCLike.star_def, Complex.ext_iff]
        · simp [hij, hji, hlt, lt_of_le_of_ne (not_lt.mp hlt) hji, RCLike.star_def,
            Complex.ext_iff]⟩
  left_inv H := by
    ext i j; have hH : (H : Matrix (Fin M) (Fin M) ℂ).IsHermitian := H.prop
    change (if i = j then _ else if i < j then _ else _) = (H : Matrix (Fin M) (Fin M) ℂ) i j
    by_cases hij : i = j
    · subst hij; have hdiag := congrArg Complex.im (hH.apply i i)
      simp only [RCLike.star_def, Complex.conj_im] at hdiag
      have him0 : ((H : Matrix (Fin M) (Fin M) ℂ) i i).im = 0 := by linarith
      simp only [↓reduceIte]; exact Complex.ext rfl him0.symm
    · have hji : j ≠ i := Ne.symm hij
      by_cases hlt : i < j
      · simp [hij, hji, hlt, asymm hlt]
      · simp [hij, hji, hlt, lt_of_le_of_ne (not_lt.mp hlt) hji, (hH.apply i j).symm,
          RCLike.star_def, Complex.ext_iff]
  right_inv f := by
    ext ⟨i, j⟩
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      by_cases hlt : i < j
      · simp [hij, hlt]
      · simp [hij, hji, hlt, lt_of_le_of_ne (not_lt.mp hlt) hji]

/-- The real vector space `selfAdjoint (Matrix (Fin M) (Fin M) ℂ)` of $M \times M$ complex
Hermitian matrices has real dimension $M^2$. -/
theorem finrank_hermitianMatrix_eq_sq (M : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin M) (Fin M) ℂ)) = M ^ 2 :=
  (hermitianMatrixLinearEquiv M).finrank_eq.trans (by rw [Module.finrank_pi]; simp [sq])

/-- Finite-dimensional conic Tchakaloff theorem: for any compact set $K \subseteq Q$, finite
restricted measure $\mu|_K$, and continuous map $F : Q \to E$ into a finite-dimensional real normed
space $E$, the Bochner integral $\int_K F(q)\, d\mu(q)$ equals a non-negative combination of at most
$\dim_{\mathbb{R}} E$ points of $K$. -/
theorem exists_atomic_finsupp_eq_setIntegral_le_finrank {Q E : Type*} [TopologicalSpace Q]
    [MeasurableSpace Q] {K : Set Q} (hK : IsCompact K) (μ : Measure Q)
    [IsFiniteMeasure (μ.restrict K)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Q → E} (hF : ContinuousOn F K) :
    ∃ w_f : Q →₀ ℝ, (∀ q, 0 ≤ w_f q) ∧ (w_f.support : Set Q) ⊆ K ∧
      w_f.support.card ≤ Module.finrank ℝ E ∧ w_f.sum (fun q c ↦ c • F q) = ∫ q in K, F q ∂μ := by
  by_cases hint : IntegrableOn F K μ
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := K)) with h0 | hpos
    · have hfin : μ K ≠ ⊤ := by rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ univ
      have hrest0 : μ.restrict K = 0 := Measure.measure_univ_eq_zero.mp
        (by rw [Measure.restrict_apply_univ, (measureReal_eq_zero_iff hfin).mp h0.symm])
      exact ⟨0, fun _ ↦ le_rfl, by simp, Nat.zero_le _, by simp [hrest0]⟩
    · have hmem_conv : (μ.real K)⁻¹ • ∫ q in K, F q ∂μ ∈ convexHull ℝ (F '' K) := by
        by_contra hnot
        obtain ⟨f, u, hfu, hub⟩ := geometric_hahn_banach_point_closed
          (convex_convexHull ℝ (F '' K)) (hK.image_of_continuousOn hF).convexHull.isClosed hnot
        have hfF_int : Integrable (fun q ↦ f (F q)) (μ.restrict K) := f.integrable_comp hint
        have hnull : (μ.restrict K) {q | f (F q) < u} = 0 := by
          have hnm : NullMeasurableSet {q | f (F q) < u} (μ.restrict K) :=
            hfF_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Iio
          have hdisj : {q | f (F q) < u} ∩ K = ∅ := by
            ext q; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            exact fun hlt hqK ↦ hlt.not_gt (hub (F q) (subset_convexHull ℝ (F '' K) ⟨q, hqK, rfl⟩))
          rw [Measure.restrict_apply₀ hnm, hdisj, measure_empty]
        have hae : ∀ᵐ q ∂(μ.restrict K), u ≤ f (F q) := by
          rw [ae_iff]; simpa only [not_le] using hnull
        have hint_le := integral_mono_ae (integrable_const u) hfF_int hae
        have hconst : ∫ _ : Q, u ∂(μ.restrict K) = μ.real K * u := by simp [Measure.real_def]
        rw [hconst, f.integral_comp_comm hint] at hint_le
        have hdiv : u ≤ f ((μ.real K)⁻¹ • ∫ q in K, F q ∂μ) := by
          rw [f.map_smul, smul_eq_mul]; exact (le_inv_mul_iff₀ hpos).mpr (by linarith)
        linarith
      have hcone_mem : ∫ q in K, F q ∂μ ∈ VariationalAnalysis.indexedConicHull F K := by
        rw [VariationalAnalysis.indexedConicHull_eq_pointedCone_hull]
        have hc : (μ.real K)⁻¹ • ∫ q in K, F q ∂μ ∈ (PointedCone.hull ℝ (F '' K) : Set E) :=
          convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ (F '' K)).convex hmem_conv
        simpa [NNReal.smul_def, smul_smul, mul_inv_cancel₀ hpos.ne'] using
          Submodule.smul_mem (PointedCone.hull ℝ (F '' K)) (⟨μ.real K, hpos.le⟩ : NNReal) hc
      exact VariationalAnalysis.mem_indexedConicHull_iff_exists_card_le_finrank.mp hcone_mem
  · exact ⟨0, fun _ ↦ le_rfl, by simp, Nat.zero_le _, by simp [integral_undef hint]⟩

section SparseDualOptimal

variable {M : ℕ} {Q : Type*} [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]

/-- Given any primal optimum $w^\star$ and dual optimum $(\mu_0, \nu^\star)$, there exists a purely
atomic optimal dual measure $\mu^\star = \sum_{i=1}^K c_i \delta_{q_i^\star}$ with $K \le M^2$
distinct active-set atoms $q_i^\star \in \mathcal{G}^\star$ and strictly positive weights $c_i > 0$
reproducing the steering moment matrix, effective covariance, and strong-duality value. -/
theorem exists_sparse_atomic_dual_optimal {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) {w_star : Fin M → ℂ}
    (hw_star : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) {μ_0 : Measure Q} {ν_star : ℝ}
    (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_0 ν_star) :
    ∃ (K : ℕ) (c : Fin K → ℝ) (q_star : Fin K → Q),
      K ≤ M ^ 2 ∧ Function.Injective q_star ∧ (∀ i, 0 < c i) ∧
      (∀ i, q_star i ∈ activeLeakageSet a G τ w_star) ∧
      let μ_star := ∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (q_star i)
      steeringMomentMatrix a (μ_star.restrict G) = steeringMomentMatrix a (μ_0.restrict G) ∧
      effectiveCovariance a G μ_star ν_star = effectiveCovariance a G μ_0 ν_star ∧
      IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star ∧
      beamDualFunction a_t a G τ P_tot μ_star ν_star =
        canonicalBeamOptimalValue a_t a G τ P_tot := by
  classical
  let G_act := activeLeakageSet a G τ w_star
  have hG_act : IsCompact G_act := isCompact_activeLeakageSet hG ha τ w_star
  have hrest_0 : μ_0.restrict G = μ_0.restrict G_act :=
    restrict_eq_restrict_activeLeakageSet hG ha hslater hw_star hdual
  have : IsFiniteMeasure (μ_0.restrict G) := hdual.1.1
  have : IsFiniteMeasure (μ_0.restrict G_act) := hrest_0 ▸ inferInstance
  let F : Q → (Fin M × Fin M → ℝ) := fun q ↦
    hermitianMatrixLinearEquiv M ⟨steeringOuterProd (a q), isHermitian_steeringOuterProd (a q)⟩
  have hF_cont : ContinuousOn F G_act := by
    refine continuousOn_pi.mpr fun ⟨i, j⟩ ↦ ?_
    have ha_act := ha.mono (activeLeakageSet_subset a G τ w_star)
    have hi := (continuous_apply i).comp_continuousOn ha_act
    have hj := (continuous_apply j).comp_continuousOn ha_act
    dsimp only [F, hermitianMatrixLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, steeringOuterProd_apply]
    split_ifs
    · exact Complex.continuous_re.comp_continuousOn (hi.mul (continuous_star.comp_continuousOn hj))
    · exact Complex.continuous_re.comp_continuousOn (hi.mul (continuous_star.comp_continuousOn hj))
    · exact Complex.continuous_im.comp_continuousOn (hj.mul (continuous_star.comp_continuousOn hi))
  obtain ⟨w_f, hw_nn, hw_supp, hw_card, hw_sum⟩ :=
    exists_atomic_finsupp_eq_setIntegral_le_finrank hG_act μ_0 hF_cont
  have hcard_sq : w_f.support.card ≤ M ^ 2 :=
    hw_card.trans_eq (by rw [Module.finrank_pi]; simp [sq])
  have hint_0 := integrableOn_steering_mul_star_of_isCompact (μ := μ_0) hG ha
  have hint_act : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G_act μ_0 :=
    fun i j ↦ by rw [IntegrableOn, ← hrest_0]; exact hint_0 i j
  have hint_F_coord : ∀ p : Fin M × Fin M, Integrable (fun q ↦ F q p) (μ_0.restrict G_act) := by
    rintro ⟨i, j⟩
    dsimp only [F, hermitianMatrixLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, steeringOuterProd_apply]
    split_ifs
    · exact Complex.reCLM.integrable_comp (hint_act i j)
    · exact Complex.reCLM.integrable_comp (hint_act i j)
    · exact Complex.imCLM.integrable_comp (hint_act j i)
  have hint_eq : ∫ q in G_act, F q ∂μ_0 = hermitianMatrixLinearEquiv M
      ⟨steeringMomentMatrix a (μ_0.restrict G_act),
        isHermitian_steeringMomentMatrix a (μ_0.restrict G_act)⟩ := by
    ext ⟨i, j⟩; rw [eval_integral hint_F_coord]
    dsimp only [F, hermitianMatrixLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, steeringOuterProd_apply, steeringMomentMatrix_apply]
    split_ifs
    · exact Complex.reCLM.integral_comp_comm (hint_act i j)
    · exact Complex.reCLM.integral_comp_comm (hint_act i j)
    · exact Complex.imCLM.integral_comp_comm (hint_act j i)
  let K := w_f.support.card; let e : Fin K ≃ w_f.support := w_f.support.equivFin.symm
  let q_star : Fin K → Q := fun i ↦ (e i).1; let c : Fin K → ℝ := fun i ↦ w_f (q_star i)
  have hinj : Function.Injective q_star := Subtype.val_injective.comp e.injective
  have hc_pos : ∀ i, 0 < c i := fun i ↦
    lt_of_le_of_ne (hw_nn (q_star i)) (Ne.symm (Finsupp.mem_support_iff.mp (e i).2))
  have hq_act : ∀ i, q_star i ∈ G_act := fun i ↦ hw_supp (e i).2
  let μ_star : Measure Q := ∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (q_star i)
  obtain ⟨hrest_G, hfin_star, _, hmom_star⟩ := atomic_sum_restrict_and_moment
    (Finset.univ : Finset (Fin K)) c q_star hG.measurableSet (fun i _ ↦ (hc_pos i).le)
    (fun i _ ↦ (hq_act i).1) a
  obtain ⟨hrest_act, _, _, _⟩ := atomic_sum_restrict_and_moment
    (Finset.univ : Finset (Fin K)) c q_star hG_act.isClosed.measurableSet (fun i _ ↦ (hc_pos i).le)
    (fun i _ ↦ hq_act i) a
  have : IsFiniteMeasure (μ_star.restrict G) := hrest_G.symm ▸ hfin_star
  have hmom_eq : steeringMomentMatrix a (μ_star.restrict G) =
      steeringMomentMatrix a (μ_0.restrict G) := by
    have hsym := congrArg (fun x ↦ (selfAdjoint (Matrix (Fin M) (Fin M) ℂ)).subtype
      ((hermitianMatrixLinearEquiv M).symm x)) (hw_sum.trans hint_eq)
    rw [LinearEquiv.symm_apply_apply] at hsym
    have hlin : (selfAdjoint (Matrix (Fin M) (Fin M) ℂ)).subtype
        ((hermitianMatrixLinearEquiv M).symm (w_f.sum fun q r ↦ r • F q)) =
        ∑ i : Fin K, (c i : ℂ) • steeringOuterProd (a (q_star i)) := by
      rw [Finsupp.sum, map_sum, map_sum]
      have h1 : (∑ q ∈ w_f.support, (selfAdjoint (Matrix (Fin M) (Fin M) ℂ)).subtype
          ((hermitianMatrixLinearEquiv M).symm (w_f q • F q))) =
          ∑ q ∈ w_f.support, (w_f q : ℂ) • steeringOuterProd (a q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul, AddSubgroup.coe_subtype, selfAdjoint.val_smul, LinearEquiv.symm_apply_apply]
        ext m n; simp [Complex.real_smul]
      rw [h1, ← Finset.sum_coe_sort w_f.support, ← Equiv.sum_comp e]
    change _ = steeringMomentMatrix a (μ_0.restrict G_act) at hsym
    rw [hrest_G, hmom_star, ← hlin, hsym, ← hrest_0]
  obtain ⟨hReff, hg_eq, hopt_star⟩ := isBeamDualOptimal_of_steeringMomentMatrix_eq hG ha hslater
    hw_star hdual (hrest_G.trans hrest_act.symm) hmom_eq
  obtain ⟨_, ⟨μ_1, ν_1, hopt_1, hval_1⟩, _⟩ :=
    exists_primal_dual_optimal_and_strong_duality a_t hG ha hslater
  have hg_val : beamDualFunction a_t a G τ P_tot μ_0 ν_star =
      canonicalBeamOptimalValue a_t a G τ P_tot :=
    (le_antisymm (hdual.2 μ_1 ν_1 hopt_1.1) (hopt_1.2 μ_0 ν_star hdual.1)).trans hval_1
  exact ⟨K, c, q_star, hcard_sq, hinj, hc_pos, hq_act, hmom_eq, hReff, hopt_star,
    hg_eq.trans hg_val⟩

/-- Standalone existence of a primal optimizer $w^\star$ and a purely atomic dual optimizer
$\mu^\star = \sum_{i=1}^K c_i \delta_{q_i^\star}$ with $K \le M^2$ distinct atoms in
`activeLeakageSet a G τ w_star`, strictly positive weights, and zero duality gap. -/
theorem exists_atomic_dual_optimal_le_sq (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) :
    ∃ (w_star : Fin M → ℂ) (ν_star : ℝ) (K : ℕ) (c : Fin K → ℝ) (q_star : Fin K → Q),
      K ≤ M ^ 2 ∧ Function.Injective q_star ∧ (∀ i, 0 < c i) ∧
      (∀ i, q_star i ∈ activeLeakageSet a G τ w_star) ∧
      IsCanonicalBeamOptimal a_t a G τ P_tot w_star ∧
      IsBeamDualOptimal a_t a G τ P_tot
        (∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (q_star i)) ν_star ∧
      beamDualFunction a_t a G τ P_tot
        (∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (q_star i)) ν_star =
        canonicalBeamOptimalValue a_t a G τ P_tot := by
  obtain ⟨⟨w_star, hw_star⟩, ⟨μ_0, ν_star, hdual, _⟩, _⟩ :=
    exists_primal_dual_optimal_and_strong_duality a_t hG ha hslater
  obtain ⟨K, c, q_star, hK, hinj, hc, hq, _, _, hopt, hval⟩ :=
    exists_sparse_atomic_dual_optimal hG ha hslater hw_star hdual
  exact ⟨w_star, ν_star, K, c, q_star, hK, hinj, hc, hq, hw_star, hopt, hval⟩

/-! ### 4. Algorithmic Finiteness Certificate -/

/-- Algorithmic finiteness certificate: under compact $\mathcal{G}$, continuous $a$, and Slater's
condition, there exists a finite working set $S^\star \subseteq \mathcal{G}$ of cardinality at most
$M^2$ such that every intermediate working set $S$ with $S^\star \subseteq S \subseteq \mathcal{G}$
achieves the exact global semi-infinite optimal value $J^\star$. -/
theorem exists_finite_working_set_le_sq_eq_optimalValue (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) :
    ∃ S_star : Finset Q, (S_star : Set Q) ⊆ G ∧ S_star.card ≤ M ^ 2 ∧
      ∀ S : Set Q, (S_star : Set Q) ⊆ S → S ⊆ G →
        canonicalBeamOptimalValue a_t a S τ P_tot =
          canonicalBeamOptimalValue a_t a G τ P_tot := by
  classical
  obtain ⟨w_star, ν_star, K, c, q_star, hK, _, hc_pos, hq_act, hw_opt, hdual, hval⟩ :=
    exists_atomic_dual_optimal_le_sq a_t hG ha hslater
  let S_star : Finset Q := Finset.univ.image q_star
  have hS_sub : (S_star : Set Q) ⊆ G := fun q hq ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq); exact (hq_act i).1
  have hS_card : S_star.card ≤ M ^ 2 := Finset.card_image_le.trans (by simpa using hK)
  refine ⟨S_star, hS_sub, hS_card, fun S hS_low hS_up ↦ ?_⟩
  have hw_feas_S : IsCanonicalBeamFeasible a S τ P_tot w_star :=
    ⟨fun q hq ↦ hw_opt.1.1 q (hS_up hq), hw_opt.1.2⟩
  obtain ⟨w_S, hw_S⟩ := exists_isCanonicalBeamOptimal a_t ⟨w_star, hw_feas_S⟩
  have hge : canonicalBeamOptimalValue a_t a G τ P_tot ≤
      canonicalBeamOptimalValue a_t a S τ P_tot := by
    rw [← re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hw_opt,
      ← re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hw_S]
    exact hw_S.2 w_star hw_feas_S
  let μ_star : Measure Q := ∑ i : Fin K, ENNReal.ofReal (c i) • Measure.dirac (q_star i)
  have hS_comp : IsCompact (S_star : Set Q) := S_star.finite_toSet.isCompact
  obtain ⟨hrest_G, _, hreal_G, _⟩ := atomic_sum_restrict_and_moment
    (Finset.univ : Finset (Fin K)) c q_star hG.measurableSet (fun i _ ↦ (hc_pos i).le)
    (fun i _ ↦ (hq_act i).1) a
  obtain ⟨hrest_S, hfin_S, hreal_S, _⟩ := atomic_sum_restrict_and_moment
    (Finset.univ : Finset (Fin K)) c q_star hS_comp.isClosed.measurableSet
    (fun i _ ↦ (hc_pos i).le)
    (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))) a
  have hlag_eq : (fun w ↦ beamLagrangian a_t a (S_star : Set Q) τ P_tot w μ_star ν_star) =
      (fun w ↦ beamLagrangian a_t a G τ P_tot w μ_star ν_star) := by
    ext w
    rw [beamLagrangian_def, beamLagrangian_def, effectiveCovariance_def, effectiveCovariance_def,
      hrest_S, hrest_G, hreal_S, hreal_G]
  have hdual_S : IsBeamDualFeasible a_t a (S_star : Set Q) τ P_tot μ_star ν_star :=
    ⟨hrest_S.symm ▸ hfin_S, hdual.1.2.1, hlag_eq ▸ hdual.1.2.2⟩
  have hg_S : beamDualFunction a_t a (S_star : Set Q) τ P_tot μ_star ν_star =
      canonicalBeamOptimalValue a_t a G τ P_tot := by
    rw [beamDualFunction_def, hlag_eq, ← beamDualFunction_def, hval]
  have hle : canonicalBeamOptimalValue a_t a S τ P_tot ≤
      canonicalBeamOptimalValue a_t a G τ P_tot := by
    rw [← re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hw_S, ← hg_S]
    exact weak_duality_beam hS_comp (ha.mono hS_sub)
      ⟨fun q hq ↦ hw_S.1.1 q (hS_low hq), hw_S.1.2⟩ hdual_S
  exact le_antisymm hle hge

end SparseDualOptimal


end Papers.arxiv_2607_10764
