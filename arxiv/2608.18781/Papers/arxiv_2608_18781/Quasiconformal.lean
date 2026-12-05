module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, "Characterizations of
   extremal hyperbolic rates via Herglotz measures and Koenigs linearization", arXiv:2608.18781,
   https://arxiv.org/abs/2608.18781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HyperbolicDomain.DeckLimitSet
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2608_18781.BallValiron
public import Papers.arxiv_2608_18781.DiskGeometry
public import Papers.arxiv_2608_18781.KoenigsDomains
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Covering.Homeomorph

/-!
# Sobolev Quasiconformal Self-Maps on the Unit Ball and Multiply Connected Domains

Formalization of Sections 4.2 and 4.3 of Rahim Kargar, *Characterizations of
Extremal Hyperbolic Rates via Herglotz Measures and Koenigs Linearization* (`arXiv:2608.18781`),
proved under standard Lean axioms.

## Source correspondence

- `Kargar_Extremal_Rate_arXiv.tex`:
  - Section 4.2: `IsSobolevQCHomeoOn`, projections, `isSobolevQCHomeoOn_id`,
    `not_isSobolevQCHomeoOn_conj`, `isSobolevQCHomeoOn_of_differentiableOn_homeomorph`.
  - `\label{thm:qc}`: `qc_ball_extremal_hyperbolic_rate`, `ballAutomorphFinTwo_isSobolevQCHomeoOn`,
    `ballAutomorphFinTwo_boundary_contraction`, `witness_qc_fin_two`.
  - Section 4.3:
    `qc_multiply_connected_extremal_rate_general`, `qc_multiply_connected_extremal_rate`,
    `witness_qc_multiply_disk`.

## Formalization Notes and repaired multiply-connected witness

On the punctured unit disk `puncturedUnitDisk` (`ball (0 : ℂ) 1 \ {0}`, a hyperbolic domain with
two boundary components) with universal covering `puncturedDiskCover`:
- `erratum_qc_multiply_no_homeomorph_lift_puncturedUnitDisk` shows that no injective
  (in particular, no Sobolev quasiconformal) self-homeomorphism lift $\widetilde{F}$ of
  $\mathbb{D}$ can send every forward orbit to an ordinary boundary point
  $\tau \in \partial\mathbb{D} \setminus \Lambda(\Gamma)$.
- `erratum_qc_multiply_exact_distance_false_puncturedUnitDisk` shows that the exact eventual
  distance equality `\label{eq:qc_multiply_distance}` fails for the non-trivial deck translate
  $w_1 = i \pi / (-1 + i \pi)$ of $0$ along the forward orbit of `puncturedDiskLift`, even though
  the difference remains $O(1)$ (which suffices for the repaired theorem).
- `witness_repaired_qc_multiply_puncturedUnitDisk` verifies that `puncturedDiskMap` (a
  $1$-quasiconformal conformal embedding into `puncturedUnitDisk`) and its non-injective lift
  `puncturedDiskLift` satisfy every hypothesis and conclusion of
  `qc_multiply_connected_extremal_rate_general` at $\tau = -1$, $\alpha = 1 / 2$, $\beta = 1$.
-/

public section

namespace Papers.arxiv_2608_18781

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Section 1: Sobolev $K$-quasiconformal homeomorphisms -/

section SobolevQCPredicate

/-- Analytic $W^{1,d}_{\mathrm{loc}}$ definition of an orientation-preserving Sobolev
$K$-quasiconformal homeomorphism $f : \Omega \to \Omega'$ on an open subset $\Omega$ of a
finite-dimensional real inner product space $E$ ($d = \dim_{\mathbb{R}} E$): $1 \le K$, $f$
restricts to a homeomorphism $\Omega \simeq_t \Omega'$, and $f$ admits a weak Fréchet derivative
$Df$ with $\|Df\|^d \in L^1_{\mathrm{loc}}(\Omega)$ satisfying $0 \le \det Df(z)$ and
$\|Df(z)\|^d \le K \det Df(z)$ a.e. on $\Omega$. -/
def IsSobolevQCHomeoOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ℝ) (f : E → E) (Ω Ω' : Set E) : Prop :=
  1 ≤ K ∧ ∃ hΩ : IsOpen Ω, (∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : E) = f z.1) ∧
    ∃ Df : E → E →L[ℝ] E, TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f Df ∧
      LocallyIntegrableOn (fun z ↦ ‖Df z‖ ^ Module.finrank ℝ E) Ω volume ∧
      (∀ᵐ z ∂volume.restrict Ω,
        0 ≤ (Df z).det ∧ ‖Df z‖ ^ Module.finrank ℝ E ≤ K * (Df z).det)

/-- Definitional formula for `IsSobolevQCHomeoOn`. -/
lemma isSobolevQCHomeoOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ℝ) (f : E → E) (Ω Ω' : Set E) :
    IsSobolevQCHomeoOn K f Ω Ω' = (1 ≤ K ∧ ∃ hΩ : IsOpen Ω,
      (∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : E) = f z.1) ∧ ∃ Df : E → E →L[ℝ] E,
        TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f Df ∧
        LocallyIntegrableOn (fun z ↦ ‖Df z‖ ^ Module.finrank ℝ E) Ω volume ∧
        (∀ᵐ z ∂volume.restrict Ω,
          0 ≤ (Df z).det ∧ ‖Df z‖ ^ Module.finrank ℝ E ≤ K * (Df z).det)) := by
  rfl

/-- Characterization of `IsSobolevQCHomeoOn`. -/
@[simp, grind =] lemma isSobolevQCHomeoOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ} {f : E → E} {Ω Ω' : Set E} :
    IsSobolevQCHomeoOn K f Ω Ω' ↔ 1 ≤ K ∧ ∃ hΩ : IsOpen Ω,
      (∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : E) = f z.1) ∧ ∃ Df : E → E →L[ℝ] E,
        TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f Df ∧
        LocallyIntegrableOn (fun z ↦ ‖Df z‖ ^ Module.finrank ℝ E) Ω volume ∧
        (∀ᵐ z ∂volume.restrict Ω,
          0 ≤ (Df z).det ∧ ‖Df z‖ ^ Module.finrank ℝ E ≤ K * (Df z).det) := by
  rfl

section Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : ℝ} {f : E → E} {Ω Ω' : Set E}

/-- Dilatation lower bound $1 \le K$ from `IsSobolevQCHomeoOn`. -/
lemma IsSobolevQCHomeoOn.one_le (h : IsSobolevQCHomeoOn K f Ω Ω') : 1 ≤ K := by exact h.1

/-- Openness of $\Omega$ from `IsSobolevQCHomeoOn`. -/
lemma IsSobolevQCHomeoOn.isOpen (h : IsSobolevQCHomeoOn K f Ω Ω') : IsOpen Ω := by
  exact h.2.choose

/-- Restricted homeomorphism $\Omega \simeq_t \Omega'$ from `IsSobolevQCHomeoOn`. -/
lemma IsSobolevQCHomeoOn.exists_homeomorph (h : IsSobolevQCHomeoOn K f Ω Ω') :
    ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : E) = f z.1 := by exact h.2.choose_spec.1

/-- Every `IsSobolevQCHomeoOn` map sends $\Omega$ into $\Omega'$. -/
theorem IsSobolevQCHomeoOn.mapsTo (h : IsSobolevQCHomeoOn K f Ω Ω') : MapsTo f Ω Ω' := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  exact fun z hz ↦ by rw [← he ⟨z, hz⟩]; exact (e ⟨z, hz⟩).2

/-- Continuity on $\Omega$ for `IsSobolevQCHomeoOn`. -/
theorem IsSobolevQCHomeoOn.continuousOn (h : IsSobolevQCHomeoOn K f Ω Ω') : ContinuousOn f Ω := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  rw [continuousOn_iff_continuous_domRestrict,
    show Ω.domRestrict f = fun z : Ω ↦ (e z : E) from funext fun z ↦ (he z).symm]
  exact continuous_subtype_val.comp e.continuous

/-- Weak Fréchet derivative witness from `IsSobolevQCHomeoOn`. -/
lemma IsSobolevQCHomeoOn.exists_weakFDeriv (h : IsSobolevQCHomeoOn K f Ω Ω') :
    ∃ (hΩ : IsOpen Ω) (Df : E → E →L[ℝ] E), TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f Df ∧
      LocallyIntegrableOn (fun z ↦ ‖Df z‖ ^ Module.finrank ℝ E) Ω volume ∧
      (∀ᵐ z ∂volume.restrict Ω,
        0 ≤ (Df z).det ∧ ‖Df z‖ ^ Module.finrank ℝ E ≤ K * (Df z).det) := by
  exact ⟨h.2.choose, h.2.choose_spec.2⟩

/-- Injectivity on $\Omega$ for `IsSobolevQCHomeoOn`. -/
theorem IsSobolevQCHomeoOn.injOn (h : IsSobolevQCHomeoOn K f Ω Ω') : InjOn f Ω := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  intro z₁ hz₁ z₂ hz₂ hEq
  have hsub : e ⟨z₁, hz₁⟩ = e ⟨z₂, hz₂⟩ := Subtype.ext (by rw [he, he, hEq])
  exact congrArg Subtype.val (e.injective hsub)

end Projections

/-- Positive witness: `id` on any open $\Omega \subseteq E$ is `IsSobolevQCHomeoOn` for every
$K \ge 1$. -/
theorem isSobolevQCHomeoOn_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ} (hK : 1 ≤ K) {Ω : Set E} (hΩ : IsOpen Ω) : IsSobolevQCHomeoOn K id Ω Ω := by
  have hderiv : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by ext z v; simp
  have hpow_le : ‖ContinuousLinearMap.id ℝ E‖ ^ Module.finrank ℝ E ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have hdet : (ContinuousLinearMap.id ℝ E).det = 1 := by simp [ContinuousLinearMap.det]
  have hweak := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⟨Ω, hΩ⟩)
    (by rw [hderiv]; exact locallyIntegrableOn_const _) fun _ _ ↦ differentiableAt_id
  refine ⟨hK, hΩ, ⟨Homeomorph.refl Ω, fun _ ↦ rfl⟩, fderiv ℝ id, hweak, ?_, ?_⟩
  · rw [hderiv]; exact locallyIntegrableOn_const _
  · exact Filter.Eventually.of_forall fun _ ↦ by
      rw [hderiv, hdet]; exact ⟨zero_le_one, by linarith⟩

/-- Negative witness: complex conjugation fails `IsSobolevQCHomeoOn` on every nonempty planar
domain $\Omega \subseteq \mathbb{C}$ and for every $K \in \mathbb{R}$. -/
theorem not_isSobolevQCHomeoOn_conj (K : ℝ) {Ω Ω' : Set ℂ} (hΩ_ne : Ω.Nonempty) :
    ¬ IsSobolevQCHomeoOn K (starRingEnd ℂ) Ω Ω' := by
  intro hqc; obtain ⟨hΩ, Df, hweak, _, hae⟩ := hqc.exists_weakFDeriv
  have hfderiv : ∀ z : ℂ, fderiv ℝ (starRingEnd ℂ : ℂ → ℂ) z =
      Complex.conjCLE.toContinuousLinearMap := fun _ ↦ Complex.conjCLE.toContinuousLinearMap.fderiv
  have hloc : LocallyIntegrableOn (fderiv ℝ (starRingEnd ℂ : ℂ → ℂ))
      (⟨Ω, hΩ⟩ : Opens ℂ) volume := by
    rw [show fderiv ℝ (starRingEnd ℂ : ℂ → ℂ) = fun _ ↦ Complex.conjCLE.toContinuousLinearMap
      from funext hfderiv]; exact locallyIntegrableOn_const _
  have hae_eq := hweak.ae_eq_fderiv hloc fun _ _ ↦ Complex.conjCLE.differentiableAt
  have hfalse : ∀ᵐ _ : ℂ ∂volume.restrict Ω, False := by
    filter_upwards [hae, hae_eq] with z hdet heq
    have hdet_neg : (Df z).det = -1 := by
      rw [heq, hfderiv z, ContinuousLinearMap.det]
      exact (LinearMap.det_complex (Complex.conjCLE.toContinuousLinearMap : ℂ →ₗ[ℝ] ℂ)).trans
        (by simp)
    linarith [hdet.1]
  have hzero : volume.restrict Ω Set.univ = 0 :=
    measure_mono_null (subset_univ _) (by simpa using ae_iff.mp hfalse)
  rw [Measure.restrict_apply_univ] at hzero; exact (hΩ.measure_pos volume hΩ_ne).ne' hzero

/-- Every holomorphic homeomorphism $f : \Omega \simeq_t \Omega'$ on an open planar set
$\Omega \subseteq \mathbb{C}$ is conformal and therefore Sobolev $K$-quasiconformal for every
$K \ge 1$ (in particular $K = 1$). -/
theorem isSobolevQCHomeoOn_of_differentiableOn_homeomorph {K : ℝ} (hK : 1 ≤ K)
    {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hf_diff : DifferentiableOn ℂ f Ω)
    (he : ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.1) : IsSobolevQCHomeoOn K f Ω Ω' := by
  let Df : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ (deriv f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hcont_c : ContinuousOn (fun z : ℂ ↦ deriv f z • ContinuousLinearMap.id ℂ ℂ) Ω :=
    (hf_diff.deriv hΩ).continuousOn.smul continuousOn_const
  have hcont_D : ContinuousOn Df Ω :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ ℂ ℂ ℝ ℝ).continuous.comp_continuousOn hcont_c
  have hfderiv_eq : ∀ z ∈ Ω, fderiv ℝ f z = Df z := fun z hz ↦ by
    have hda : DifferentiableAt ℂ f z := hf_diff.differentiableAt (hΩ.mem_nhds hz)
    rw [hda.fderiv_restrictScalars ℝ]
    congr 1
    ext
    have hfd := hda.hasDerivAt.hasFDerivAt.fderiv
    simp [hfd]
  have hweak := (TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume)
    (Ω := (⟨Ω, hΩ⟩ : Opens ℂ))
    ((hcont_D.congr fun z hz ↦ hfderiv_eq z hz).locallyIntegrableOn hΩ.measurableSet)
    fun z hz ↦ (hf_diff.differentiableAt (hΩ.mem_nhds hz)).restrictScalars ℝ).congr_ae_deriv (by
      rw [Filter.EventuallyEq, ae_restrict_iff' (⟨Ω, hΩ⟩ : Opens ℂ).isOpen.measurableSet]
      exact Filter.Eventually.of_forall hfderiv_eq)
  have hfinrank : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hloc_norm : LocallyIntegrableOn (fun z ↦ ‖Df z‖ ^ Module.finrank ℝ ℂ) Ω volume :=
    ((continuous_norm.comp_continuousOn hcont_D).pow (Module.finrank ℝ ℂ)).locallyIntegrableOn
      hΩ.measurableSet
  have hae_qc : ∀ᵐ z ∂volume.restrict Ω,
      0 ≤ (Df z).det ∧ ‖Df z‖ ^ Module.finrank ℝ ℂ ≤ K * (Df z).det := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hnorm : ‖Df z‖ = ‖deriv f z‖ := by
      dsimp only [Df]
      rw [ContinuousLinearMap.norm_restrictScalars, norm_smul, ContinuousLinearMap.norm_id,
        mul_one]
    have hdet : (Df z).det = ‖deriv f z‖ ^ 2 := by
      dsimp only [Df]
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
        LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]
      have hdet_c : ((deriv f z • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap).det =
          deriv f z := by
        change (deriv f z • LinearMap.id (R := ℂ) (M := ℂ)).det = deriv f z
        rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
      rw [hdet_c]
    rw [hfinrank, hnorm, hdet]
    exact ⟨sq_nonneg _, by nlinarith [sq_nonneg ‖deriv f z‖]⟩
  exact ⟨hK, hΩ, he, Df, hweak, hloc_norm, hae_qc⟩

end SobolevQCPredicate

/-! ### Section 2: Quasiconformal extremal hyperbolic rate on $\mathbb{B}^n$ -/

section BallQuasiconformalRate

private lemma abs_log_one_add_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lo : -1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2; have hpos : 0 < 1 + x := by linarith
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hx0]
    linarith [Real.log_le_sub_one_of_pos hpos]
  · have h2 : -Real.log (1 + x) ≤ -x / (1 + x) := by
      rw [← Real.log_inv (1 + x)]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans_eq
        (by field_simp [hpos.ne']; ring)
    have h5 : -x / (1 + x) ≤ -x / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), abs_of_neg (lt_of_not_ge hx0)]
    linarith

private lemma asymptotic_geometric_log_rate {d : ℕ → ℝ} {α β C₁ : ℝ}
    (hd_pos : ∀ k : ℕ, 0 < d k) (hd_tend : Tendsto d atTop (𝓝 0))
    (hα : α ∈ Set.Ioo 0 1) (hβ : 0 < β) (hC₁ : 0 < C₁) {N₁ : ℕ}
    (hrec : ∀ k ≥ N₁, |d (k + 1) / d k - α| ≤ α * C₁ * (d k) ^ β) :
    let η : ℕ → ℝ := fun k ↦ d (k + 1) / (α * d k) - 1
    Summable (fun k ↦ |η k|) ∧ Summable (fun k ↦ |Real.log (1 + η k)|) ∧
      ∃ C : ℝ, ∀ k : ℕ, |Real.log (1 / d k) - k * Real.log (1 / α)| ≤ C := by
  intro η; obtain ⟨hα_pos, hα_lt⟩ := hα
  have hη_b : ∀ k ≥ N₁, |η k| ≤ C₁ * (d k) ^ β := fun k hk ↦ by
    rw [show η k = (d (k + 1) / d k - α) / α by
        dsimp [η]; field_simp [hα_pos.ne', (hd_pos k).ne'],
      abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]; linarith [hrec k hk]
  have hη_t : Tendsto η atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop N₁).mono fun k hk ↦ by simpa only [Real.norm_eq_abs] using hη_b k hk)
    (by simpa [Function.comp_def, Real.zero_rpow hβ.ne'] using
      (((Real.continuous_rpow_const hβ.le).tendsto 0).comp hd_tend).const_mul C₁))
  let ε := (1 - α) / 2; have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hαε_lt : α + ε < 1 := by dsimp [ε]; linarith
  have hαε_pos : 0 < α + ε := by linarith
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hη_t (min (1 / 2) (ε / α))
    (lt_min (by norm_num) (div_pos hε_pos hα_pos))
  let N := max N₁ N₂
  have hN_η : ∀ k ≥ N, |η k| ≤ 1 / 2 ∧ |η k| ≤ ε / α := fun k hk ↦ by
    have hlt : |η k| < min (1 / 2) (ε / α) := by
      simpa only [Real.dist_eq, sub_zero] using hN₂ k (le_trans (le_max_right N₁ N₂) hk)
    exact ⟨hlt.le.trans (min_le_left _ _), hlt.le.trans (min_le_right _ _)⟩
  have hd_geom : ∀ m : ℕ, d (N + m) ≤ d N * (α + ε) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, pow_succ]
      have hmul := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hN_η (N + m)
        (Nat.le_add_right N m)).2).2] : 1 + η (N + m) ≤ 1 + ε / α)
        (mul_pos hα_pos (hd_pos (N + m))).le
      have h1 : α * d (N + m) * (1 + η (N + m)) = d (N + m + 1) := by
        dsimp [η]; field_simp [hα_pos.ne', (hd_pos (N + m)).ne']; ring
      have h2 : α * d (N + m) * (1 + ε / α) = (α + ε) * d (N + m) := by field_simp [hα_pos.ne']
      exact (by linarith : d (N + m + 1) ≤ (α + ε) * d (N + m)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left ih hαε_pos.le])
  let q := (α + ε) ^ β; have hq_pos := Real.rpow_pos_of_pos hαε_pos β
  have hq_lt := Real.rpow_lt_one hαε_pos.le hαε_lt hβ
  have hη_geom : ∀ m : ℕ, |η (N + m)| ≤ (C₁ * (d N) ^ β) * q ^ m := fun m ↦ by
    have h1 := Real.rpow_le_rpow (hd_pos _).le (hd_geom m) hβ.le
    have h2 : (d N * (α + ε) ^ m) ^ β = (d N) ^ β * q ^ m := by
      rw [Real.mul_rpow (hd_pos N).le (pow_nonneg hαε_pos.le m), ← Real.rpow_natCast,
        ← Real.rpow_mul hαε_pos.le, mul_comm (m : ℝ) β, Real.rpow_mul hαε_pos.le,
        Real.rpow_natCast]
    exact (hη_b (N + m) (le_trans (le_max_left N₁ N₂) (Nat.le_add_right N m))).trans
      (by nlinarith [h1.trans_eq h2])
  have hsum_η := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hη_geom
    ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _)
  have hsum_log := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦
    ((abs_log_one_add_le_two_mul_abs (hN_η (N + m) (Nat.le_add_right N m)).1).trans
      (mul_le_mul_of_nonneg_left (hη_geom m) zero_le_two)).trans_eq (by ring))
    ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (2 * C₁ * (d N) ^ β))
  let S_log := ∑' m : ℕ, |Real.log (1 + η (N + m))|
  have hlog_tele : ∀ m : ℕ, Real.log (d (N + m)) =
      Real.log (d N) + m * Real.log α + ∑ j ∈ Finset.range m, Real.log (1 + η (N + j)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have h1p : 0 < 1 + η (N + m) := by
        rw [show 1 + η (N + m) = d (N + m + 1) / (α * d (N + m)) by dsimp [η]; ring]
        exact div_pos (hd_pos _) (mul_pos hα_pos (hd_pos _))
      have hmul : d (N + m + 1) = α * d (N + m) * (1 + η (N + m)) := by
        dsimp [η]; field_simp [hα_pos.ne', (hd_pos (N + m)).ne']; ring
      have hstep : Real.log (d (N + m + 1)) - Real.log (d (N + m)) =
          Real.log α + Real.log (1 + η (N + m)) := by
        conv_lhs => rw [hmul]
        rw [Real.log_mul (mul_pos hα_pos (hd_pos _)).ne' h1p.ne',
          Real.log_mul hα_pos.ne' (hd_pos _).ne']; ring
      rw [← add_assoc, Finset.sum_range_succ, Nat.cast_succ]; linarith
  let C_tail := |Real.log (d N)| + (N : ℝ) * |Real.log (1 / α)| + S_log
  let P_pre := ∑ k ∈ Finset.range N, |Real.log (1 / d k) - k * Real.log (1 / α)|
  refine ⟨(summable_nat_add_iff N).mp (by simpa only [add_comm] using hsum_η),
    (summable_nat_add_iff N).mp (by simpa only [add_comm] using hsum_log),
    max C_tail P_pre, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hdiff : Real.log (1 / d (N + m)) - ((N + m : ℕ) : ℝ) * Real.log (1 / α) =
        -Real.log (d N) - (N : ℝ) * Real.log (1 / α) -
          ∑ j ∈ Finset.range m, Real.log (1 + η (N + j)) := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv, hlog_tele m, Nat.cast_add]; ring
    have hsum_le : |∑ j ∈ Finset.range m, Real.log (1 + η (N + j))| ≤ S_log :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hsum_log.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
    have htri1 := abs_sub_le (-Real.log (d N) - (N : ℝ) * Real.log (1 / α)) 0
      (∑ j ∈ Finset.range m, Real.log (1 + η (N + j)))
    have htri2 := abs_sub_le (-Real.log (d N)) 0 ((N : ℝ) * Real.log (1 / α))
    have hN_abs : |(N : ℝ) * Real.log (1 / α)| = (N : ℝ) * |Real.log (1 / α)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    simp only [sub_zero, zero_sub, abs_neg] at htri1 htri2
    exact (by rw [hdiff]; dsimp [C_tail]; linarith : _ ≤ C_tail).trans (le_max_left C_tail P_pre)
  · exact (Finset.single_le_sum (f := fun j ↦ |Real.log (1 / d j) - j * Real.log (1 / α)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))).trans
      (le_max_right C_tail P_pre)

private lemma abs_sub_prefix_bound (a : ℕ → ℝ) (α : ℝ) (N₀ : ℕ) (C₀ : ℝ)
    (htail : ∀ k : ℕ, N₀ ≤ k → |a k - k * Real.log (1 / α)| ≤ C₀) :
    ∃ C : ℝ, ∀ k : ℕ, |a k - k * Real.log (1 / α)| ≤ C := by
  let P := ∑ k ∈ Finset.range N₀, |a k - k * Real.log (1 / α)|
  refine ⟨max C₀ P, fun k ↦ ?_⟩
  by_cases hk : N₀ ≤ k
  · exact (htail k hk).trans (le_max_left C₀ P)
  · exact (Finset.single_le_sum (f := fun j ↦ |a j - j * Real.log (1 / α)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))).trans
      (le_max_right C₀ P)

/-- **Extremal hyperbolic rate for Sobolev $K$-quasiconformal self-maps of $\mathbb{B}^n$**: if
$f : \mathbb{B}^n \to \mathbb{B}^n$ is a Sobolev $K$-quasiconformal homeomorphism onto
$\mathbb{B}^n$ whose forward orbits approach $\tau \in \partial\mathbb{B}^n$ non-tangentially
(which automatically forces $f$ to be fixed-point-free on $\mathbb{B}^n$ via
`ball_nofix_of_tendsto_sphere`) and which satisfies $\|1 - \langle f(z), \tau\rangle\| /
\|1 - \langle z, \tau\rangle\| = \alpha (1 + O(\|1 - \langle z, \tau\rangle\|^\beta))$ in every
Korányi region for $\alpha \in (0, 1)$ and $\beta > 0$, then
$\rho_{\mathbb{B}^n}(f^{\circ k}(z_0), w) = k \log(1/\alpha) + O(1)$ for all
$z_0, w \in \mathbb{B}^n$. -/
theorem qc_ball_extremal_hyperbolic_rate {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {K : ℝ}
    (hf_qc : IsSobolevQCHomeoOn K f (ball 0 1) (ball 0 1))
    {τ : EuclideanSpace ℂ (Fin n)} (hτ : τ ∈ sphere 0 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {β : ℝ} (hβ : 0 < β)
    (hi : ∀ z ∈ ball 0 1, Tendsto (fun k ↦ f^[k] z) atTop (𝓝 τ) ∧
      ∃ M > 1, ∀ᶠ k in atTop, f^[k] z ∈ koranyiRegion τ M)
    (hii : ∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[koranyiRegion τ M] τ,
      |‖1 - ⟪τ, f z⟫_ℂ‖ / ‖1 - ⟪τ, z⟫_ℂ‖ - α| ≤ α * C * ‖1 - ⟪τ, z⟫_ℂ‖ ^ β) :
    ∀ z₀ ∈ ball 0 1, ∀ w ∈ ball 0 1,
      ∃ C : ℝ, ∀ k : ℕ, |ballHyperbolicDist (f^[k] z₀) w - k * Real.log (1 / α)| ≤ C := by
  have hf_maps := hf_qc.mapsTo; intro z₀ hz₀ w hw
  have horb_mem : ∀ k : ℕ, f^[k] z₀ ∈ ball 0 1 := fun k ↦ hf_maps.iterate k hz₀
  let d : ℕ → ℝ := fun k ↦ ‖1 - ⟪τ, f^[k] z₀⟫_ℂ‖
  obtain ⟨htend, M, hM, hkor_ev⟩ := hi z₀ hz₀
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    have hcont : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ ‖1 - ⟪τ, z⟫_ℂ‖ :=
      (continuous_const.sub (continuous_const.inner continuous_id)).norm
    have hzero : ‖1 - ⟪τ, τ⟫_ℂ‖ = 0 := by
      rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp hτ]; simp
    simpa only [Function.comp_def, hzero] using (hcont.tendsto τ).comp htend
  obtain ⟨C₁, hC₁, hcon⟩ := hii M hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hkor_ev.and ((tendsto_nhdsWithin_iff.mpr ⟨htend, hkor_ev⟩).eventually hcon))
  obtain ⟨_, _, C_rate, hrate⟩ := asymptotic_geometric_log_rate
    (fun k ↦ norm_one_sub_inner_pos hτ (horb_mem k)) hd_tend hα hβ hC₁
    fun k hk ↦ by simpa only [d, Function.iterate_succ_apply'] using (hN₀ k hk).2
  obtain ⟨C_ball, _, hball_bound⟩ := ballHyperbolicDist_sub_log_one_sub_inner_bounded hτ hw hM
  exact ballHyperbolicDist_prefix_bound (fun k ↦ f^[k] z₀) w α N₀ (C_ball + C_rate) fun k hk ↦
    (abs_sub_le _ _ _).trans (add_le_add (hball_bound _ (hN₀ k hk).1) (hrate k))

end BallQuasiconformalRate

/-! ### Section 3: Non-degenerate $n = 2$ intended-domain witness for `thm:qc` -/

section WitnessFinTwoQC

private abbrev E₂ := EuclideanSpace ℂ (Fin 2)
private noncomputable abbrev proj₂ (i : Fin 2) : E₂ →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) i

private noncomputable def bDeriv (r : ℝ) (z : E₂) : E₂ →L[ℂ] E₂ :=
  let D := ballAutomorphFinTwoDenom r (z 0)
  ((((4 * r : ℝ) : ℂ) / D ^ 2) • proj₂ 0).smulRight !₂[1, 0] +
    ((-((2 * Real.sqrt r * (1 - r) : ℝ) : ℂ) * z 1 / D ^ 2) • proj₂ 0 +
      (((2 * Real.sqrt r : ℝ) : ℂ) / D) • proj₂ 1).smulRight !₂[0, 1]

private lemma bDeriv_apply (r : ℝ) (z v : E₂) :
    bDeriv r z v 0 = (((4 * r : ℝ) : ℂ) / ballAutomorphFinTwoDenom r (z 0) ^ 2) * v 0 ∧
    bDeriv r z v 1 =
      (-((2 * Real.sqrt r * (1 - r) : ℝ) : ℂ) * z 1 /
          ballAutomorphFinTwoDenom r (z 0) ^ 2) * v 0 +
        (((2 * Real.sqrt r : ℝ) : ℂ) / ballAutomorphFinTwoDenom r (z 0)) * v 1 := by
  simp [bDeriv, smul_eq_mul]

private lemma bAut_hasFDerivAt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : E₂} (hz : z ∈ ball 0 1) :
    HasFDerivAt (ballAutomorphFinTwo r) (bDeriv r z) z := by
  have hD := ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i; rw [hasFDerivWithinAt_univ]
  fin_cases i
  · dsimp only
    let φ : ℂ → ℂ := fun u ↦
      (((1 + r : ℝ) : ℂ) * u + ((1 - r : ℝ) : ℂ)) / ballAutomorphFinTwoDenom r u
    have hnum : HasDerivAt (fun u : ℂ ↦ ((1 + r : ℝ) : ℂ) * u + ((1 - r : ℝ) : ℂ))
        ((1 + r : ℝ) : ℂ) (z 0) := by
      simpa using ((hasDerivAt_id (z 0)).const_mul ((1 + r : ℝ) : ℂ)).add_const ((1 - r : ℝ) : ℂ)
    have hden : HasDerivAt (ballAutomorphFinTwoDenom r) ((1 - r : ℝ) : ℂ) (z 0) := by
      convert ((hasDerivAt_id (z 0)).const_mul ((1 - r : ℝ) : ℂ)).add_const ((1 + r : ℝ) : ℂ)
        using 1 <;> [ext u; skip] <;> simp [ballAutomorphFinTwoDenom_def]
    have hφ : HasDerivAt φ (((4 * r : ℝ) : ℂ) / ballAutomorphFinTwoDenom r (z 0) ^ 2) (z 0) := by
      convert hnum.div hden hD using 1; simp only [ballAutomorphFinTwoDenom_def]; push_cast; ring
    refine ((hφ.hasFDerivAt.comp z (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.proj_apply, smul_eq_mul]; change _ = bDeriv r z v 0; rw [(bDeriv_apply r z v).1]; ring
  · dsimp only
    have h1 := (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z 1).const_mul ((2 * Real.sqrt r : ℝ) : ℂ)
    have hD_f := ((PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z 0).const_mul ((1 - r : ℝ) : ℂ)).add_const
      ((1 + r : ℝ) : ℂ)
    refine ((h1.mul ((hasFDerivAt_inv hD).comp z hD_f)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ show ballAutomorphFinTwo r x 1 = _ by
        simp [ballAutomorphFinTwo_apply1, ballAutomorphFinTwoDenom_def,
          div_eq_mul_inv])).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul, Function.comp_apply]
    change _ = bDeriv r z v 1; rw [(bDeriv_apply r z v).2]
    simp only [ballAutomorphFinTwoDenom_def]; push_cast; field_simp [hD]

private lemma bDeriv_continuousOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ContinuousOn (bDeriv r) (ball 0 1) := by
  have smR : ∀ (e : E₂) (f : E₂ → E₂ →L[ℂ] ℂ), ContinuousOn f (ball 0 1) →
      ContinuousOn (fun z ↦ (f z).smulRight e) (ball 0 1) := fun e _ hf ↦
    ((ContinuousLinearMap.smulRightL ℂ E₂ E₂).flip e).continuous.comp_continuousOn hf
  have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0
  have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1
  have hcD : Continuous fun z : E₂ ↦ ballAutomorphFinTwoDenom r (z 0) :=
    (continuous_const.mul hc0).add continuous_const
  have ha : ContinuousOn (fun z : E₂ ↦
      ((4 * r : ℝ) : ℂ) / ballAutomorphFinTwoDenom r (z 0) ^ 2) (ball 0 1) :=
    continuousOn_const.div (hcD.pow 2).continuousOn fun _ hz ↦
      pow_ne_zero 2 (ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz)
  have hb : ContinuousOn (fun z : E₂ ↦
      -((2 * Real.sqrt r * (1 - r) : ℝ) : ℂ) * z 1 /
        ballAutomorphFinTwoDenom r (z 0) ^ 2) (ball 0 1) :=
    (continuous_const.mul hc1).continuousOn.div (hcD.pow 2).continuousOn fun _ hz ↦
      pow_ne_zero 2 (ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz)
  have hc : ContinuousOn (fun z : E₂ ↦
      ((2 * Real.sqrt r : ℝ) : ℂ) / ballAutomorphFinTwoDenom r (z 0)) (ball 0 1) :=
    continuousOn_const.div hcD.continuousOn fun _ hz ↦
      ballAutomorphFinTwo_denom_ne_zero hr0 hr1 hz
  exact (smR !₂[1, 0] _ (ha.smul (continuousOn_const : ContinuousOn (fun _ : E₂ ↦ proj₂ 0) _))).add
    (smR !₂[0, 1] _ ((hb.smul (continuousOn_const : ContinuousOn (fun _ : E₂ ↦ proj₂ 0) _)).add
      (hc.smul (continuousOn_const : ContinuousOn (fun _ : E₂ ↦ proj₂ 1) _))))

private lemma bDeriv_real_det_ge {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {z : E₂} (hz : z ∈ ball 0 1) :
    α ^ 3 ≤ ((bDeriv α z).restrictScalars ℝ).det := by
  obtain ⟨hα0, hα1⟩ := hα
  have hz0_lt : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
  have hbnds := ballAutomorphFinTwo_denom_bounds hα0.le hα1.le hz0_lt
  have hD_pos : 0 < ‖ballAutomorphFinTwoDenom α (z 0)‖ := norm_pos_iff.mpr hbnds.2.2.2
  have hmul_lt : (1 - α) * ‖z 0‖ < 1 - α := mul_lt_of_lt_one_right (by linarith) hz0_lt
  have hD_lt : ‖ballAutomorphFinTwoDenom α (z 0)‖ < 2 := by linarith [hbnds.2.2.1]
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hdet_c : ((bDeriv α z : E₂ →L[ℂ] E₂).toLinearMap).det =
      ((8 * α * Real.sqrt α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0) ^ 3 := by
    rw [← LinearMap.det_toMatrix b₂, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b₂, EuclideanSpace.basisFun_toBasis]
    rw [show (PiLp.basisFun 2 ℂ (Fin 2)) 0 = EuclideanSpace.single 0 1 from
        EuclideanSpace.basisFun_apply (Fin 2) ℂ 0,
      show (PiLp.basisFun 2 ℂ (Fin 2)) 1 = EuclideanSpace.single 1 1 from
        EuclideanSpace.basisFun_apply (Fin 2) ℂ 1]
    change bDeriv α z (EuclideanSpace.single 0 1) 0 * bDeriv α z (EuclideanSpace.single 1 1) 1 -
      bDeriv α z (EuclideanSpace.single 1 1) 0 * bDeriv α z (EuclideanSpace.single 0 1) 1 = _
    rw [(bDeriv_apply α z _).1, (bDeriv_apply α z _).1, (bDeriv_apply α z _).2]; simp; ring
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq, hdet_c, norm_div,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum_sq : (8 * α * Real.sqrt α) ^ 2 = 64 * α ^ 3 := by
    calc (8 * α * Real.sqrt α) ^ 2 = 64 * α ^ 2 * Real.sqrt α ^ 2 := by ring
      _ = 64 * α ^ 3 := by rw [Real.sq_sqrt hα0.le]; ring
  have hD6 : ‖ballAutomorphFinTwoDenom α (z 0)‖ ^ 6 ≤ 64 :=
    (pow_le_pow_left₀ hD_pos.le hD_lt.le 6).trans_eq (by norm_num)
  rw [div_pow, hnum_sq, ← pow_mul, le_div_iff₀ (pow_pos hD_pos 6)]; nlinarith [pow_pos hα0 3]

private lemma bDeriv_opNorm_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {z : E₂} (hz : z ∈ ball 0 1) :
    ‖(bDeriv α z).restrictScalars ℝ‖ ≤ 2 / α ^ 2 := by
  obtain ⟨hα0, hα1⟩ := hα; rw [ContinuousLinearMap.norm_restrictScalars]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hz_lt := mem_ball_zero_iff.mp hz
  have hz0_lt : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt hz_lt
  have hz1_lt : ‖z 1‖ < 1 := (PiLp.norm_apply_le z 1).trans_lt hz_lt
  have hD_ge := (ballAutomorphFinTwo_denom_bounds hα0.le hα1.le hz0_lt).2.1
  have hD2 : 4 * α ^ 2 ≤ ‖ballAutomorphFinTwoDenom α (z 0)‖ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1.le
  have hinv : 1 / α ≤ 1 / α ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hα0) (by nlinarith)
  have ha_le : ‖((4 * α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0) ^ 2‖ ≤ 1 / α ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * α) (by positivity) hD2
    rw [show 4 * α / (4 * α ^ 2) = 1 / α by field_simp [hα0.ne']] at this; linarith
  have hb_le :
      ‖-((2 * Real.sqrt α * (1 - α) : ℝ) : ℂ) * z 1 /
        ballAutomorphFinTwoDenom α (z 0) ^ 2‖ ≤ 1 / α ^ 2 := by
    rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hnum : 2 * Real.sqrt α * (1 - α) * ‖z 1‖ ≤ 2 := by
      have : 2 * Real.sqrt α * (1 - α) ≤ 2 := by nlinarith [Real.sqrt_nonneg α]
      nlinarith [norm_nonneg (z 1)]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hD2).trans
      (by rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hα0)]; nlinarith [sq_pos_of_pos hα0])
  have hc_le : ‖((2 * Real.sqrt α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0)‖ ≤ 1 / α ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := div_le_div₀ (by positivity) (by linarith : 2 * Real.sqrt α ≤ 2) (by positivity) hD_ge
    rw [show 2 / (2 * α) = 1 / α by field_simp [hα0.ne']] at this; linarith
  have hsq_v : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    (bDeriv_apply α z v).1, (bDeriv_apply α z v).2]
  have h0 : ‖(((4 * α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0) ^ 2) * v 0‖ ^ 2 ≤
      (1 / α ^ 2) ^ 2 * ‖v 0‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha_le 2) (sq_nonneg _)
  have htri : ‖(-((2 * Real.sqrt α * (1 - α) : ℝ) : ℂ) * z 1 /
        ballAutomorphFinTwoDenom α (z 0) ^ 2) * v 0 +
      (((2 * Real.sqrt α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0)) * v 1‖ ≤
      (1 / α ^ 2) * (‖v 0‖ + ‖v 1‖) := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    linarith [mul_le_mul_of_nonneg_right hb_le (norm_nonneg (v 0)),
      mul_le_mul_of_nonneg_right hc_le (norm_nonneg (v 1))]
  have h1 : ‖(-((2 * Real.sqrt α * (1 - α) : ℝ) : ℂ) * z 1 /
        ballAutomorphFinTwoDenom α (z 0) ^ 2) * v 0 +
      (((2 * Real.sqrt α : ℝ) : ℂ) / ballAutomorphFinTwoDenom α (z 0)) * v 1‖ ^ 2 ≤
      (1 / α ^ 2) ^ 2 * (2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by rw [mul_pow]; gcongr; nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)])
  calc _ ≤ (1 / α ^ 2) ^ 2 * ‖v 0‖ ^ 2 + (1 / α ^ 2) ^ 2 * (2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) :=
        add_le_add h0 h1
    _ ≤ (1 / α ^ 2) ^ 2 * (4 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := by
        nlinarith [sq_nonneg (1 / α ^ 2), sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
    _ = (2 / α ^ 2 * ‖v‖) ^ 2 := by rw [← hsq_v]; ring

/-- For every $\alpha \in (0, 1)$, `ballAutomorphFinTwo α` is a Sobolev $(16 / \alpha^{11})$-
quasiconformal self-homeomorphism of the open unit ball $\mathbb{B}^2$. -/
theorem ballAutomorphFinTwo_isSobolevQCHomeoOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsSobolevQCHomeoOn (16 / α ^ 11) (ballAutomorphFinTwo α) (ball 0 1) (ball 0 1) := by
  have hα0 := hα.1; have hα1 := hα.2; have hg_maps := ballAutomorphFinTwo_mapsTo hα0 hα1.le
  have hK_ge : 1 ≤ 16 / α ^ 11 := by
    rw [le_div_iff₀ (pow_pos hα0 11)]; have : α ^ 11 ≤ 1 := pow_le_one₀ hα0.le hα1.le; linarith
  have hinv_maps : MapsTo (fun w : E₂ ↦ -ballAutomorphFinTwo α (-w)) (ball 0 1) (ball 0 1) :=
    fun w hw ↦ by
      have hw' : -w ∈ ball (0 : E₂) 1 := by
        simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp hw
      simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp (hg_maps hw')
  let B := (ball (0 : E₂) 1 : Set _)
  let e : B ≃ₜ B :=
    { toFun := fun z ↦ ⟨ballAutomorphFinTwo α z.1, hg_maps z.2⟩
      invFun := fun w ↦ ⟨-ballAutomorphFinTwo α (-w.1), hinv_maps w.2⟩
      left_inv := fun z ↦ Subtype.ext (ballAutomorphFinTwo_inv hα z.2)
      right_inv := fun w ↦ Subtype.ext (by
        have hw' : -w.1 ∈ ball (0 : E₂) 1 := by
          simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp w.2
        simpa using neg_inj.mp (ballAutomorphFinTwo_inv hα hw'))
      continuous_toFun := Continuous.subtype_mk
        ((ballAutomorphFinTwo_continuousOn hα0.le hα1.le).comp_continuous
          continuous_subtype_val fun z ↦ z.2) _
      continuous_invFun := Continuous.subtype_mk (Continuous.neg
        ((ballAutomorphFinTwo_continuousOn hα0.le hα1.le).comp_continuous
          continuous_subtype_val.neg fun w ↦
            show -w.1 ∈ ball (0 : E₂) 1 by
              simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp w.2)) _ }
  let Df : E₂ → E₂ →L[ℝ] E₂ := fun z ↦ (fderiv ℂ (ballAutomorphFinTwo α) z).restrictScalars ℝ
  have hDf_eq : ∀ z ∈ ball (0 : E₂) 1, Df z = (bDeriv α z).restrictScalars ℝ := fun z hz ↦ by
    dsimp [Df]; rw [(bAut_hasFDerivAt hα0.le hα1.le hz).fderiv]
  have hfderiv_real_eq : ∀ z ∈ ball (0 : E₂) 1, fderiv ℝ (ballAutomorphFinTwo α) z = Df z :=
    fun z hz ↦ ((bAut_hasFDerivAt hα0.le hα1.le hz).differentiableAt).fderiv_restrictScalars ℝ
  have hcont_D := (ContinuousLinearMap.restrictScalarsIsometry ℂ E₂ E₂ ℝ
    ℝ).continuous.comp_continuousOn (bDeriv_continuousOn hα0.le hα1.le)
  have hweak := (TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume)
    (Ω := (⟨ball (0 : E₂) 1, isOpen_ball⟩ : Opens E₂))
    ((hcont_D.congr fun z hz ↦ by rw [hfderiv_real_eq z hz, hDf_eq z hz]; rfl).locallyIntegrableOn
      isOpen_ball.measurableSet)
    fun z hz ↦ ((bAut_hasFDerivAt hα0.le hα1.le hz).restrictScalars
      ℝ).differentiableAt).congr_ae_deriv (by
      rw [Filter.EventuallyEq, ae_restrict_iff' (⟨ball (0 : E₂) 1,
        isOpen_ball⟩ : Opens E₂).isOpen.measurableSet]
      exact Filter.Eventually.of_forall hfderiv_real_eq)
  have hfinrank : Module.finrank ℝ E₂ = 4 := by
    have hfc : Module.finrank ℝ ℂ = 2 := by
      rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
    rw [← Module.finrank_mul_finrank ℝ ℂ E₂, hfc, finrank_euclideanSpace_fin]
  have hloc_norm : LocallyIntegrableOn (fun z ↦ ‖Df z‖ ^ Module.finrank ℝ E₂) (ball 0 1) volume :=
    ((continuous_norm.comp_continuousOn (hcont_D.congr fun z hz ↦ by
      rw [hDf_eq z hz]; rfl)).pow (Module.finrank ℝ E₂)).locallyIntegrableOn
        isOpen_ball.measurableSet
  have hae_qc : ∀ᵐ z ∂volume.restrict (ball (0 : E₂) 1),
      0 ≤ (Df z).det ∧ ‖Df z‖ ^ Module.finrank ℝ E₂ ≤ (16 / α ^ 11) * (Df z).det := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    rw [hDf_eq z hz, hfinrank]; have hdet_ge := bDeriv_real_det_ge hα hz
    have hnorm_pow : ‖(bDeriv α z).restrictScalars ℝ‖ ^ 4 ≤ 16 / α ^ 8 :=
      (pow_le_pow_left₀ (norm_nonneg _) (bDeriv_opNorm_le hα hz) 4).trans_eq (by ring)
    have hK_eq : (16 / α ^ 11) * α ^ 3 = 16 / α ^ 8 := by field_simp [hα0.ne']
    exact ⟨le_trans (pow_nonneg hα0.le 3) hdet_ge,
      hnorm_pow.trans (hK_eq ▸ mul_le_mul_of_nonneg_left hdet_ge (by positivity))⟩
  exact ⟨hK_ge, isOpen_ball, ⟨e, fun _ ↦ rfl⟩, Df, hweak, hloc_norm, hae_qc⟩

/-- Hölder boundary normal-distance contraction (with exponent $\beta = 1$) for
`ballAutomorphFinTwo α` inside every Korányi region at $\tau = (1, 0)$. -/
theorem ballAutomorphFinTwo_boundary_contraction {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[koranyiRegion !₂[1, 0] M] !₂[1, 0],
      |‖1 - ⟪(!₂[1, 0] : EuclideanSpace ℂ (Fin 2)), ballAutomorphFinTwo α z⟫_ℂ‖ /
        ‖1 - ⟪(!₂[1, 0] : EuclideanSpace ℂ (Fin 2)), z⟫_ℂ‖ - α| ≤
        α * C * ‖1 - ⟪(!₂[1, 0] : EuclideanSpace ℂ (Fin 2)), z⟫_ℂ‖ ^ (1 : ℝ) := by
  obtain ⟨hα0, hα1⟩ := hα; intro M _; refine ⟨1 - α, sub_pos.mpr hα1, ?_⟩
  let τ : E₂ := !₂[1, 0]
  have hτ : τ ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [τ]
  have hinner : ∀ z : E₂, ⟪τ, z⟫_ℂ = z 0 := fun z ↦ by
    rw [inner_eq_sum_mul_conj, Fin.sum_univ_two]; simp [τ]
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds τ zero_lt_one),
    (self_mem_nhdsWithin : koranyiRegion τ M ∈ _)] with z hz_τ hz_kor
  have hd_pos : 0 < ‖1 - z 0‖ := by simpa [hinner] using norm_one_sub_inner_pos hτ hz_kor.1
  have hd_lt1 : ‖1 - z 0‖ < 1 := by
    have hsub := PiLp.norm_apply_le (z - τ) 0
    rw [PiLp.sub_apply, norm_sub_rev] at hsub; exact hsub.trans_lt (mem_ball_iff_norm.mp hz_τ)
  have hD_eq : ballAutomorphFinTwoDenom α (z 0) = (2 : ℂ) - ((1 - α : ℝ) : ℂ) * (1 - z 0) := by
    rw [ballAutomorphFinTwoDenom_def]; push_cast; ring
  have hnorm_u : ‖((1 - α : ℝ) : ℂ) * (1 - z 0)‖ = (1 - α) * ‖1 - z 0‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hD_ge1 : 1 < ‖ballAutomorphFinTwoDenom α (z 0)‖ := by
    have htri := norm_add_le (ballAutomorphFinTwoDenom α (z 0)) (((1 - α : ℝ) : ℂ) * (1 - z 0))
    rw [show ballAutomorphFinTwoDenom α (z 0) + ((1 - α : ℝ) : ℂ) * (1 - z 0) = 2 by
        rw [hD_eq]; ring,
      (by norm_num : ‖(2 : ℂ)‖ = 2)] at htri
    have : (1 - α) * ‖1 - z 0‖ < 1 := by nlinarith
    linarith
  have hD_pos : 0 < ‖ballAutomorphFinTwoDenom α (z 0)‖ := by linarith
  have hratio : ‖1 - ⟪τ, ballAutomorphFinTwo α z⟫_ℂ‖ / ‖1 - ⟪τ, z⟫_ℂ‖ =
      2 * α / ‖ballAutomorphFinTwoDenom α (z 0)‖ := by
    rw [hinner, hinner, ballAutomorphFinTwo_one_sub_apply0 hα0.le hα1.le hz_kor.1, norm_div,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    field_simp [hd_pos.ne']
  have h2mD : |2 - ‖ballAutomorphFinTwoDenom α (z 0)‖| ≤ (1 - α) * ‖1 - z 0‖ := by
    have htri := abs_norm_sub_norm_le (2 : ℂ) (ballAutomorphFinTwoDenom α (z 0))
    rw [(by norm_num : ‖(2 : ℂ)‖ = 2), show (2 : ℂ) - ballAutomorphFinTwoDenom α (z 0) =
      ((1 - α : ℝ) : ℂ) * (1 - z 0) by rw [hD_eq]; ring] at htri; linarith
  rw [hratio, hinner, Real.rpow_one,
    show 2 * α / ‖ballAutomorphFinTwoDenom α (z 0)‖ - α =
      α * (2 - ‖ballAutomorphFinTwoDenom α (z 0)‖) / ‖ballAutomorphFinTwoDenom α (z 0)‖ by
        field_simp [hD_pos.ne'], abs_div, abs_mul, abs_of_pos hα0, abs_of_pos hD_pos]
  calc α * |2 - ‖ballAutomorphFinTwoDenom α (z 0)‖| / ‖ballAutomorphFinTwoDenom α (z 0)‖
      ≤ α * ((1 - α) * ‖1 - z 0‖) / 1 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2mD hα0.le) zero_lt_one hD_ge1.le
    _ = α * (1 - α) * ‖1 - z 0‖ := by ring

/-- **Joint intended-domain witness on $\mathbb{B}^2$**: for every $\alpha \in (0, 1)$,
`ballAutomorphFinTwo α` with boundary point $\tau = (1, 0)$, dilatation $K = 16 / \alpha^{11}$,
and Hölder exponent $\beta = 1$ simultaneously satisfies every hypothesis and conclusion of
`qc_ball_extremal_hyperbolic_rate`. -/
theorem witness_qc_fin_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let τ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let g := ballAutomorphFinTwo α
    let K : ℝ := 16 / α ^ 11
    τ ∈ sphere 0 1 ∧ IsSobolevQCHomeoOn K g (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball 0 1, g z ≠ z) ∧
      (∀ z₀ ∈ ball 0 1, Tendsto (fun k ↦ g^[k] z₀) atTop (𝓝 τ) ∧
        ∃ M > 1, ∀ᶠ k in atTop, g^[k] z₀ ∈ koranyiRegion τ M) ∧
      (∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[koranyiRegion τ M] τ,
        |‖1 - ⟪τ, g z⟫_ℂ‖ / ‖1 - ⟪τ, z⟫_ℂ‖ - α| ≤ α * C * ‖1 - ⟪τ, z⟫_ℂ‖ ^ (1 : ℝ)) ∧
      (∀ z₀ ∈ ball 0 1, ∀ w ∈ ball 0 1,
        ∃ C : ℝ, ∀ k : ℕ, |ballHyperbolicDist (g^[k] z₀) w - k * Real.log (1 / α)| ≤ C) := by
  have hτ : (!₂[(1 : ℂ), 0] : E₂) ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hqc := ballAutomorphFinTwo_isSobolevQCHomeoOn hα
  have horb := ballAutomorphFinTwo_koranyi_orbit hα
  have hcon := ballAutomorphFinTwo_boundary_contraction hα
  exact ⟨hτ, hqc, ballAutomorphFinTwo_nofix hα, horb, hcon,
    qc_ball_extremal_hyperbolic_rate hqc hτ hα zero_lt_one horb hcon⟩

end WitnessFinTwoQC

/-! ### Section 4: Multiply connected domains -/

section MultiplyConnectedQC

private lemma norm_one_sub_conj_mul_eq_norm_sub {τ : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1) (z : ℂ) :
    ‖1 - conj τ * z‖ = ‖τ - z‖ := by
  have hτ1 : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hconj_mul : conj τ * τ = 1 := by rw [Complex.conj_mul', hτ1]; norm_num
  have hfac : 1 - conj τ * z = conj τ * (τ - z) := by rw [mul_sub, hconj_mul]
  rw [hfac, norm_mul, RCLike.norm_conj, hτ1, one_mul]

private lemma diskHyperbolicDist_sub_log_one_sub_conj_mul_bounded {τ w : ℂ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) {M : ℝ} (hM : 1 < M) :
    ∃ C > 0, ∀ z ∈ Complex.stolzRegion τ M,
      |diskHyperbolicDist z w - Real.log (1 / ‖1 - conj τ * z‖)| ≤ C := by
  have hτ1 : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let C : ℝ := Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) + Real.log (max 2 M)
  have hC_pos : 0 < C := by
    have h4 : 1 < 4 * (1 + ‖w‖) / (1 - ‖w‖) := by
      rw [one_lt_div (sub_pos.mpr hw_lt)]; linarith [norm_nonneg w]
    linarith [Real.log_pos h4, Real.log_pos (lt_max_of_lt_left one_lt_two : 1 < max 2 M)]
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  obtain ⟨hzb, hst⟩ := Complex.mem_stolzRegion_iff.mp hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd_eq : ‖1 - conj τ * z‖ = ‖τ - z‖ := norm_one_sub_conj_mul_eq_norm_sub hτ z
  have h1z_le_d : 1 - ‖z‖ ≤ ‖1 - conj τ * z‖ := by
    rw [hd_eq]; have := norm_sub_norm_le τ z; rwa [hτ1] at this
  have hd_pos : 0 < ‖1 - conj τ * z‖ := lt_of_lt_of_le h1z_pos h1z_le_d
  have h1z2_le : 1 - ‖z‖ ^ 2 ≤ 2 * ‖1 - conj τ * z‖ := by
    have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    rw [hfac]; nlinarith [norm_nonneg z]
  have hd_le : ‖1 - conj τ * z‖ ≤ M * (1 - ‖z‖ ^ 2) := by
    rw [hd_eq]
    have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    exact hst.le.trans (mul_le_mul_of_nonneg_left
      (by rw [hfac]; nlinarith [norm_nonneg z]) (by linarith))
  have hratio_ge : (max 2 M)⁻¹ ≤ ‖1 - conj τ * z‖ / (1 - ‖z‖ ^ 2) :=
    (inv_anti₀ zero_lt_two (le_max_left 2 M)).trans
      (by rw [inv_eq_one_div, div_le_div_iff₀ zero_lt_two h1z2_pos]; linarith)
  have hratio_le : ‖1 - conj τ * z‖ / (1 - ‖z‖ ^ 2) ≤ max 2 M :=
    ((div_le_iff₀ h1z2_pos).mpr hd_le).trans (le_max_right 2 M)
  have hlog_comp :
      |Real.log (1 / (1 - ‖z‖ ^ 2)) - Real.log (1 / ‖1 - conj τ * z‖)| ≤ Real.log (max 2 M) := by
    rw [show Real.log (1 / (1 - ‖z‖ ^ 2)) - Real.log (1 / ‖1 - conj τ * z‖) =
      Real.log (‖1 - conj τ * z‖ / (1 - ‖z‖ ^ 2)) by
        rw [one_div, one_div, Real.log_inv, Real.log_inv,
          Real.log_div hd_pos.ne' h1z2_pos.ne']; ring, abs_le]
    exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hratio_ge,
      Real.log_le_log (div_pos hd_pos h1z2_pos) hratio_le⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_diskHyperbolicDist_sub_log_le hzb hw) hlog_comp)

/-- **Repaired extremal hyperbolic rate on multiply connected hyperbolic domains**: let
$\Omega \subseteq \mathbb{C}$ be a hyperbolic domain with holomorphic universal covering
$p : \mathbb{D} \to \Omega$, let $F : \Omega \to \Omega$ admit a (not necessarily injective)
self-map lift $\widetilde{F} : \mathbb{D} \to \mathbb{D}$ satisfying $p \circ \widetilde{F} =
F \circ p$ on $\mathbb{D}$, and let $\tau \in \partial\mathbb{D} \setminus \Lambda(\Gamma)$ be an
ordinary boundary point of the deck group. If every forward orbit $\widetilde{F}^{\circ n}(z)$
converges non-tangentially to $\tau$ in some Stolz region and satisfies the Hölder boundary
contraction $\|1 - \overline{\tau}\,\widetilde{F}(z)\| / \|1 - \overline{\tau}\,z\| =
\alpha (1 + O(\|1 - \overline{\tau}\,z\|^\beta))$ in every Stolz region for $\alpha \in (0, 1)$
and $\beta > 0$, then $F$ has extremal hyperbolic rate $\alpha$ in $\Omega$ if and only if
$\widetilde{F}$ has extremal hyperbolic rate $\alpha$ in $\mathbb{D}$, and both hold with
explicit $n \log(1 / \alpha) + O(1)$ bounds for all basepoints. -/
theorem qc_multiply_connected_extremal_rate_general
    {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {F Ftilde : ℂ → ℂ} (hFtilde_maps : MapsTo Ftilde (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hsemi : ∀ z ∈ ball (0 : ℂ) 1, p (Ftilde z) = F (p z))
    {z₀ : ball (0 : ℂ) 1} {τ : ℂ} (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (hτ_notMem : τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {β : ℝ} (hβ : 0 < β)
    (hi : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ftilde^[n] z) atTop (𝓝 τ) ∧
      ∃ M > 1, ∀ᶠ n in atTop, Ftilde^[n] z ∈ Complex.stolzRegion τ M)
    (hii : ∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
      |‖1 - conj τ * Ftilde z‖ / ‖1 - conj τ * z‖ - α| ≤ α * C * ‖1 - conj τ * z‖ ^ β) :
    (Complex.HasExtremalHyperbolicRateOn Ω F α ↔ Complex.HasExtremalHyperbolicRate Ftilde α) ∧
      Complex.HasExtremalHyperbolicRateOn Ω F α ∧
      Complex.HasExtremalHyperbolicRate Ftilde α ∧
      (∀ z' ∈ Ω, ∀ w' ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
        |(Complex.domainHyperbolicDist Ω (F^[n] z') w').toReal - n * Real.log (1 / α)| ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ∃ C : ℝ, ∀ n : ℕ,
        |diskHyperbolicDist (Ftilde^[n] z) w - n * Real.log (1 / α)| ≤ C) := by
  have hτ1 : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ_sphere
  have hdisk_all : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ∃ C : ℝ, ∀ n : ℕ,
      |diskHyperbolicDist (Ftilde^[n] z) w - n * Real.log (1 / α)| ≤ C := by
    intro z hz w hw
    have horb_mem : ∀ n : ℕ, Ftilde^[n] z ∈ ball (0 : ℂ) 1 := fun n ↦ hFtilde_maps.iterate n hz
    let d : ℕ → ℝ := fun n ↦ ‖1 - conj τ * Ftilde^[n] z‖
    have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ by
      dsimp only [d]; rw [norm_one_sub_conj_mul_eq_norm_sub hτ_sphere]
      have htri := norm_sub_norm_le τ (Ftilde^[n] z)
      rw [hτ1] at htri; linarith [mem_ball_zero_iff.mp (horb_mem n)]
    obtain ⟨htend, M, hM, hstolz_ev⟩ := hi z hz
    have hd_tend : Tendsto d atTop (𝓝 0) := by
      have hcont : Continuous fun u : ℂ ↦ ‖1 - conj τ * u‖ :=
        (continuous_const.sub (continuous_const.mul continuous_id)).norm
      have hzero : ‖1 - conj τ * τ‖ = 0 := by
        rw [norm_one_sub_conj_mul_eq_norm_sub hτ_sphere, sub_self, norm_zero]
      simpa only [Function.comp_def, hzero] using (hcont.tendsto τ).comp htend
    obtain ⟨C₁, hC₁, hcon⟩ := hii M hM
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hstolz_ev.and ((tendsto_nhdsWithin_iff.mpr ⟨htend, hstolz_ev⟩).eventually hcon))
    obtain ⟨_, _, C_rate, hrate⟩ := asymptotic_geometric_log_rate hd_pos hd_tend hα hβ hC₁
      fun k hk ↦ by simpa only [d, Function.iterate_succ_apply'] using (hN₀ k hk).2
    obtain ⟨C_disk, _, hdisk_b⟩ :=
      diskHyperbolicDist_sub_log_one_sub_conj_mul_bounded hτ_sphere hw hM
    exact abs_sub_prefix_bound (fun n ↦ diskHyperbolicDist (Ftilde^[n] z) w) α N₀
      (C_disk + C_rate) fun n hn ↦
        (abs_sub_le _ _ _).trans (add_le_add (hdisk_b _ (hN₀ n hn).1) (hrate n))
  have hsemi_iter : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1, p (Ftilde^[n] z) = F^[n] (p z) := by
    intro n; induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hsemi _ (hFtilde_maps.iterate n hz), ih z hz]
  have hdom_all : ∀ z' ∈ Ω, ∀ w' ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
      |(Complex.domainHyperbolicDist Ω (F^[n] z') w').toReal - n * Real.log (1 / α)| ≤ C := by
    intro z' hz' w' hw'
    obtain ⟨z, hz, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov z' hz'
    obtain ⟨w, hw, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov w' hw'
    let z_seq : ℕ → ball (0 : ℂ) 1 := fun n ↦ ⟨Ftilde^[n] z, hFtilde_maps.iterate n hz⟩
    obtain ⟨C_cov, _, hcov_ev⟩ :=
      Complex.abs_domainHyperbolicDist_sub_hyperbolicDist_le_of_notMem_deckLimitSet
        hΩ hp_diff hp_cov hτ_sphere hτ_notMem ⟨w, hw⟩ (z := z_seq) (hi z hz).1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hcov_ev
    obtain ⟨C_disk, hC_disk⟩ := hdisk_all z hz w hw
    exact abs_sub_prefix_bound
      (fun n ↦ (Complex.domainHyperbolicDist Ω (F^[n] (p z)) (p w)).toReal) α N₁
      (C_cov + C_disk) fun n hn ↦ by
        have hstep := hN₁ n hn
        dsimp only [z_seq] at hstep
        rw [hsemi_iter n z hz, ← diskHyperbolicDist_def] at hstep
        exact (abs_sub_le _ _ _).trans (add_le_add hstep (hC_disk n))
  have hrate_disk : Complex.HasExtremalHyperbolicRate Ftilde α := by
    rw [Complex.hasExtremalHyperbolicRate_iff, Complex.hasExtremalHyperbolicRateOn_iff]
    obtain ⟨C, hC⟩ := hdisk_all 0 (mem_ball_self one_pos) 0 (mem_ball_self one_pos)
    refine ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos, C, fun n ↦ ?_⟩
    rw [← diskHyperbolicDist_eq_domainHyperbolicDist_toReal
      (hFtilde_maps.iterate n (mem_ball_self one_pos)) (mem_ball_self one_pos)]
    exact hC n
  have hrate_dom : Complex.HasExtremalHyperbolicRateOn Ω F α := by
    rw [Complex.hasExtremalHyperbolicRateOn_iff]
    have hp0 : p 0 ∈ Ω := hmaps (mem_ball_self one_pos)
    obtain ⟨C, hC⟩ := hdom_all (p 0) hp0 (p 0) hp0
    exact ⟨p 0, hp0, p 0, hp0, C, hC⟩
  exact ⟨⟨fun _ ↦ hrate_disk, fun _ ↦ hrate_dom⟩, hrate_dom, hrate_disk, hdom_all, hdisk_all⟩

/-- **Sobolev $K$-quasiconformal extremal hyperbolic rate on hyperbolic domains**: specialization
of `qc_multiply_connected_extremal_rate_general` to Sobolev $K$-quasiconformal homeomorphisms
$F : \Omega \to \Omega$ and $\widetilde{F} : \mathbb{D} \to \mathbb{D}$ satisfying
$p \circ \widetilde{F} = F \circ p$. Openness of $\Omega$ follows from `hF_qc.isOpen`, which
together with connectedness `hΩ_conn` and the holomorphic universal covering `p` certifies
`Complex.IsHyperbolicDomain Ω`. -/
theorem qc_multiply_connected_extremal_rate
    {Ω : Set ℂ} (hΩ_conn : IsConnected Ω)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {K : ℝ} {F Ftilde : ℂ → ℂ}
    (hF_qc : IsSobolevQCHomeoOn K F Ω Ω)
    (hFtilde_qc : IsSobolevQCHomeoOn K Ftilde (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hsemi : ∀ z ∈ ball (0 : ℂ) 1, p (Ftilde z) = F (p z))
    {z₀ : ball (0 : ℂ) 1} {τ : ℂ} (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (hτ_notMem : τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {β : ℝ} (hβ : 0 < β)
    (hi : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ftilde^[n] z) atTop (𝓝 τ) ∧
      ∃ M > 1, ∀ᶠ n in atTop, Ftilde^[n] z ∈ Complex.stolzRegion τ M)
    (hii : ∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
      |‖1 - conj τ * Ftilde z‖ / ‖1 - conj τ * z‖ - α| ≤ α * C * ‖1 - conj τ * z‖ ^ β) :
    (Complex.HasExtremalHyperbolicRateOn Ω F α ↔ Complex.HasExtremalHyperbolicRate Ftilde α) ∧
      Complex.HasExtremalHyperbolicRateOn Ω F α ∧
      Complex.HasExtremalHyperbolicRate Ftilde α ∧
      (∀ z' ∈ Ω, ∀ w' ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
        |(Complex.domainHyperbolicDist Ω (F^[n] z') w').toReal - n * Real.log (1 / α)| ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ∃ C : ℝ, ∀ n : ℕ,
        |diskHyperbolicDist (Ftilde^[n] z) w - n * Real.log (1 / α)| ≤ C) :=
  qc_multiply_connected_extremal_rate_general
    (Complex.isHyperbolicDomain_iff.mpr ⟨hF_qc.isOpen, hΩ_conn, p, hmaps, hp_diff, hp_cov⟩)
    hp_diff hp_cov hFtilde_qc.mapsTo hsemi hτ_sphere hτ_notMem hα hβ hi hii

/-- **Simply connected intended-domain witness for `qc_multiply_connected_extremal_rate`**: on
$\Omega = \mathbb{D}$ with universal covering $p = \mathrm{id}$, the hyperbolic automorphism
`sharpnessAutomorph α` ($\alpha \in (0, 1)$) with dilatation $K = 1$, ordinary point $\tau = 1$,
and Hölder exponent $\beta = 1$ satisfies every hypothesis and conclusion of
`qc_multiply_connected_extremal_rate`. -/
theorem witness_qc_multiply_disk {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let Ω : Set ℂ := ball (0 : ℂ) 1
    let p : ℂ → ℂ := id
    let hmaps : MapsTo p Ω Ω := mapsTo_id Ω
    let F : ℂ → ℂ := sharpnessAutomorph α
    let τ : ℂ := 1
    let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
    Complex.IsHyperbolicDomain Ω ∧ DifferentiableOn ℂ p (ball (0 : ℂ) 1) ∧
      IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ∧
      IsSobolevQCHomeoOn 1 F Ω Ω ∧
      (∀ z ∈ ball (0 : ℂ) 1, p (F z) = F (p z)) ∧
      τ ∈ sphere (0 : ℂ) 1 ∧
      τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀ ∧
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F^[n] z) atTop (𝓝 τ) ∧
        ∃ M > 1, ∀ᶠ n in atTop, F^[n] z ∈ Complex.stolzRegion τ M) ∧
      (∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
        |‖1 - conj τ * F z‖ / ‖1 - conj τ * z‖ - α| ≤ α * C * ‖1 - conj τ * z‖ ^ (1 : ℝ)) ∧
      (Complex.HasExtremalHyperbolicRateOn Ω F α ↔ Complex.HasExtremalHyperbolicRate F α) ∧
      Complex.HasExtremalHyperbolicRateOn Ω F α := by
  obtain ⟨hα0, hα1⟩ := hα
  have hhyp := isHyperbolicDiskMap_sharpnessAutomorph ⟨hα0, hα1⟩
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, ((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ) ≠ 0 :=
    fun z hz ↦ by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have htri := norm_sub_le (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) (((1 - α : ℝ) : ℂ) * z)
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
      exact norm_pos_iff.mp (by nlinarith [norm_nonneg z])
  have hinv_eq : ∀ z ∈ ball (0 : ℂ) 1,
      -sharpnessAutomorph α (-sharpnessAutomorph α z) = z := fun z hz ↦ by
    have hD := hden_ne z hz
    have h4α : ((4 * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hD' : ((1 - α : ℝ) : ℂ) * (-sharpnessAutomorph α z) + ((1 + α : ℝ) : ℂ) =
        ((4 * α : ℝ) : ℂ) / (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) := by
      rw [sharpnessAutomorph_def, mul_neg, ← neg_mul, mul_div_assoc', div_add' _ _ _ hD]
      congr 1; push_cast; ring
    rw [sharpnessAutomorph_def, hD', sharpnessAutomorph_def, mul_neg, ← neg_mul, mul_div_assoc',
      div_add' _ _ _ hD, div_div_div_cancel_right₀ hD, ← neg_div,
      show -(-((1 + α : ℝ) : ℂ) * (((1 + α : ℝ) : ℂ) * z + ((1 - α : ℝ) : ℂ)) +
          ((1 - α : ℝ) : ℂ) * (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ))) =
        ((4 * α : ℝ) : ℂ) * z by push_cast; ring,
      mul_div_cancel_left₀ _ h4α]
  have hF_maps := hhyp.mapsTo
  have hinv_maps : MapsTo (fun w : ℂ ↦ -sharpnessAutomorph α (-w)) (ball 0 1) (ball 0 1) :=
    fun w hw ↦ by
      have hw' : -w ∈ ball (0 : ℂ) 1 := by
        simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp hw
      simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp (hF_maps hw')
  let B := (ball (0 : ℂ) 1 : Set ℂ)
  let e : B ≃ₜ B :=
    { toFun := fun z ↦ ⟨sharpnessAutomorph α z.1, hF_maps z.2⟩
      invFun := fun w ↦ ⟨-sharpnessAutomorph α (-w.1), hinv_maps w.2⟩
      left_inv := fun z ↦ Subtype.ext (hinv_eq z.1 z.2)
      right_inv := fun w ↦ Subtype.ext (by
        have hw' : -w.1 ∈ ball (0 : ℂ) 1 := by
          simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp w.2
        simpa using neg_inj.mp (hinv_eq (-w.1) hw'))
      continuous_toFun := Continuous.subtype_mk
        (hhyp.differentiableOn.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2) _
      continuous_invFun := Continuous.subtype_mk (Continuous.neg
        (hhyp.differentiableOn.continuousOn.comp_continuous continuous_subtype_val.neg fun w ↦
          show -w.1 ∈ ball (0 : ℂ) 1 by
            simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.mp w.2)) _ }
  have hqc : IsSobolevQCHomeoOn 1 (sharpnessAutomorph α) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    isSobolevQCHomeoOn_of_differentiableOn_homeomorph le_rfl isOpen_ball hhyp.differentiableOn
      ⟨e, fun _ ↦ rfl⟩
  have hcov : IsCoveringMap ((mapsTo_id (ball (0 : ℂ) 1)).restrict id (ball (0 : ℂ) 1)
      (ball (0 : ℂ) 1)) := IsCoveringMap.id
  have hnotMem : (1 : ℂ) ∉ Complex.deckLimitSet
      ((mapsTo_id (ball (0 : ℂ) 1)).restrict id (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
      ⟨0, mem_ball_self one_pos⟩ := by
    change (1 : ℂ) ∉ Complex.deckLimitSet (id : ball (0 : ℂ) 1 → ball (0 : ℂ) 1) _
    rw [Complex.deckLimitSet_id]; exact Set.notMem_empty 1
  have hi : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ (sharpnessAutomorph α)^[n] z) atTop (𝓝 1) ∧
      ∃ M > 1, ∀ᶠ n in atTop, (sharpnessAutomorph α)^[n] z ∈ Complex.stolzRegion 1 M :=
    fun z hz ↦ ⟨hhyp.tendsto_iterate hz, by
      obtain ⟨M, hM, hst⟩ := hhyp.exists_stolzRegion_iterate hz
      exact ⟨M, hM, Filter.Eventually.of_forall hst⟩⟩
  have hii : ∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion 1 M] (1 : ℂ),
      |‖1 - conj (1 : ℂ) * sharpnessAutomorph α z‖ / ‖1 - conj (1 : ℂ) * z‖ - α| ≤
        α * C * ‖1 - conj (1 : ℂ) * z‖ ^ (1 : ℝ) := by
    intro M _; refine ⟨1 - α, sub_pos.mpr hα1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) zero_lt_one),
      (self_mem_nhdsWithin : Complex.stolzRegion 1 M ∈ _)] with z hz_1 hz_st
    have hzb : z ∈ ball (0 : ℂ) 1 := (Complex.mem_stolzRegion_iff.mp hz_st).1
    have hD := hden_ne z hzb
    have hd_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := mem_ball_zero_iff.mp hzb; rw [← h, norm_one] at this; exact lt_irrefl 1 this)
    have hd_lt1 : ‖1 - z‖ < 1 := by
      rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hz_1
    set D : ℂ := ((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)
    have hD_eq : D = (2 : ℂ) - ((1 - α : ℝ) : ℂ) * (1 - z) := by dsimp only [D]; push_cast; ring
    have hnorm_u : ‖((1 - α : ℝ) : ℂ) * (1 - z)‖ = (1 - α) * ‖1 - z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hD_ge1 : 1 < ‖D‖ := by
      have htri := norm_add_le D (((1 - α : ℝ) : ℂ) * (1 - z))
      rw [show D + ((1 - α : ℝ) : ℂ) * (1 - z) = 2 by rw [hD_eq]; ring,
        (by norm_num : ‖(2 : ℂ)‖ = 2)] at htri
      have : (1 - α) * ‖1 - z‖ < 1 := by nlinarith
      linarith
    have hD_pos : 0 < ‖D‖ := by linarith
    have h1mF : 1 - sharpnessAutomorph α z = ((2 * α : ℝ) : ℂ) * (1 - z) / D := by
      rw [sharpnessAutomorph_def, one_sub_div hD]; congr 1; dsimp only [D]; push_cast; ring
    have h2mD : |2 - ‖D‖| ≤ (1 - α) * ‖1 - z‖ := by
      have htri := abs_norm_sub_norm_le (2 : ℂ) D
      rw [(by norm_num : ‖(2 : ℂ)‖ = 2), show (2 : ℂ) - D = ((1 - α : ℝ) : ℂ) * (1 - z) by
        rw [hD_eq]; ring] at htri
      linarith
    simp only [map_one, one_mul, Real.rpow_one]
    rw [h1mF, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      show 2 * α * ‖1 - z‖ / ‖D‖ / ‖1 - z‖ = 2 * α / ‖D‖ by field_simp [hd_pos.ne'],
      show 2 * α / ‖D‖ - α = α * (2 - ‖D‖) / ‖D‖ by field_simp [hD_pos.ne'],
      abs_div, abs_mul, abs_of_pos hα0, abs_of_pos hD_pos]
    calc α * |2 - ‖D‖| / ‖D‖
        ≤ α * ((1 - α) * ‖1 - z‖) / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2mD hα0.le) zero_lt_one hD_ge1.le
      _ = α * (1 - α) * ‖1 - z‖ := by ring
  have hmain := qc_multiply_connected_extremal_rate
    Complex.isHyperbolicDomain_ball_zero_one.isConnected differentiableOn_id hcov hqc hqc
    (fun _ _ ↦ rfl) (by simp) hnotMem ⟨hα0, hα1⟩ zero_lt_one hi hii
  exact ⟨Complex.isHyperbolicDomain_ball_zero_one, differentiableOn_id, hcov, hqc,
    fun _ _ ↦ rfl, by simp, hnotMem, hi, hii, hmain.1, hmain.2.1⟩

end MultiplyConnectedQC

/-! ### Section 5: Punctured-disk counterexamples and repaired multiply-connected witness -/

section PuncturedDiskCounterexamples

/-- **Counterexample to homeomorphic lifts converging to an ordinary point on a multiply
connected domain**: on `puncturedUnitDisk` (a hyperbolic domain with two boundary components) with
universal covering `puncturedDiskCover`, no Sobolev $K$-quasiconformal self-homeomorphism
$\widetilde{F} : \mathbb{D} \to \mathbb{D}$ semiconjugating `puncturedDiskCover` to a map $F$ can
send every forward orbit in $\mathbb{D}$ to an ordinary boundary point
$\tau \in \partial\mathbb{D} \setminus \Lambda(\Gamma)$. -/
theorem erratum_qc_multiply_no_homeomorph_lift_puncturedUnitDisk {K : ℝ} {F Ftilde : ℂ → ℂ}
    (hFtilde_qc : IsSobolevQCHomeoOn K Ftilde (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hsemi : ∀ z ∈ ball (0 : ℂ) 1, puncturedDiskCover (Ftilde z) = F (puncturedDiskCover z))
    {τ : ℂ} (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (hτ_notMem : τ ∉ Complex.deckLimitSet
      (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1) puncturedUnitDisk)
      ⟨0, mem_ball_self one_pos⟩) :
    ¬ (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ftilde^[n] z) atTop (𝓝 τ)) := fun htend ↦ by
  obtain ⟨γ, hγ, _⟩ := puncturedDiskCover_exists_nontrivial_deck
  exact hτ_notMem (Complex.no_homeomorph_lift_tendsto_notMem_deckLimitSet
    puncturedDiskCover_differentiableOn puncturedDiskCover_isCoveringMap ⟨γ, hγ⟩
    hFtilde_qc.injOn hFtilde_qc.mapsTo hsemi hτ_sphere htend ⟨0, mem_ball_self one_pos⟩)

/-- **Counterexample to exact eventual covering-distance equality on a multiply connected domain**:
on `puncturedUnitDisk` with universal covering `puncturedDiskCover`, ordinary boundary point
$\tau = -1$, basepoint lift $w_1 = i \pi / (-1 + i \pi) \in \mathbb{D}$ with
`puncturedDiskCover w₁ = puncturedDiskCover 0`, and forward orbit $z_n = \widetilde{F}^{\circ n}(0)$
of `puncturedDiskLift`, the domain hyperbolic distance is strictly smaller than the lifted disk
hyperbolic distance to $w_1$ for all sufficiently large $n$. -/
theorem erratum_qc_multiply_exact_distance_false_puncturedUnitDisk :
    let w₁ : ℂ := (Complex.I * Real.pi) / (-1 + Complex.I * Real.pi)
    w₁ ∈ ball (0 : ℂ) 1 ∧
      puncturedDiskCover w₁ = puncturedDiskCover 0 ∧
      (-1 : ℂ) ∈ sphere (0 : ℂ) 1 ∧
      (-1 : ℂ) ∉ Complex.deckLimitSet
        (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1) puncturedUnitDisk)
        ⟨0, mem_ball_self one_pos⟩ ∧
      Tendsto (fun n ↦ puncturedDiskLift^[n] 0) atTop (𝓝 (-1)) ∧
      (∃ M > 1, ∀ᶠ n in atTop, puncturedDiskLift^[n] 0 ∈ Complex.stolzRegion (-1) M) ∧
      ∀ᶠ n in atTop,
        (Complex.domainHyperbolicDist puncturedUnitDisk
          (puncturedDiskMap^[n] (puncturedDiskCover 0)) (puncturedDiskCover w₁)).toReal <
        diskHyperbolicDist (puncturedDiskLift^[n] 0) w₁ := by
  let w₁ : ℂ := (Complex.I * Real.pi) / (-1 + Complex.I * Real.pi)
  let e₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  obtain ⟨γ, _, hγ_val⟩ := puncturedDiskCover_exists_nontrivial_deck
  have hw₁_mem : w₁ ∈ ball (0 : ℂ) 1 := by
    change (Complex.I * Real.pi) / (-1 + Complex.I * Real.pi) ∈ ball (0 : ℂ) 1
    rw [← hγ_val]; exact (γ • e₀).2
  have hp_w₁ : puncturedDiskCover w₁ = puncturedDiskCover 0 := by
    have hproj : puncturedDiskCover ((γ • e₀ : ball (0 : ℂ) 1) : ℂ) = puncturedDiskCover 0 :=
      congrArg Subtype.val (deck.proj_smul γ e₀)
    change puncturedDiskCover ((Complex.I * Real.pi) / (-1 + Complex.I * Real.pi)) = _
    rwa [← hγ_val]
  have hτ_sphere : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have htend : Tendsto (fun n ↦ puncturedDiskLift^[n] 0) atTop (𝓝 (-1)) :=
    isHyperbolicDiskMap_puncturedDiskLift.tendsto_iterate (mem_ball_self one_pos)
  obtain ⟨M, hM, hst⟩ :=
    isHyperbolicDiskMap_puncturedDiskLift.exists_stolzRegion_iterate (mem_ball_self one_pos)
  have hsemi_it : ∀ n : ℕ,
      puncturedDiskCover (puncturedDiskLift^[n] 0) =
        puncturedDiskMap^[n] (puncturedDiskCover 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        puncturedDiskCover_comp_puncturedDiskLift
          (puncturedDiskLift_mapsTo.iterate n (mem_ball_self one_pos)), ih]
  have hdom_le : ∀ n : ℕ,
      (Complex.domainHyperbolicDist puncturedUnitDisk
        (puncturedDiskMap^[n] (puncturedDiskCover 0)) (puncturedDiskCover w₁)).toReal ≤
        diskHyperbolicDist (puncturedDiskLift^[n] 0) 0 := fun n ↦ by
    rw [← hsemi_it n, hp_w₁]
    let zn : ball (0 : ℂ) 1 := ⟨puncturedDiskLift^[n] 0,
      puncturedDiskLift_mapsTo.iterate n (mem_ball_self one_pos)⟩
    have hle : Complex.domainHyperbolicDist puncturedUnitDisk
        (puncturedDiskCover zn.1) (puncturedDiskCover e₀.1) ≤
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist zn.1 e₀.1) := by
      rw [Complex.domainHyperbolicDist_eq_iInf_deck isHyperbolicDomain_puncturedUnitDisk
        puncturedDiskCover_differentiableOn puncturedDiskCover_isCoveringMap zn e₀]
      simpa using iInf_le (fun δ : deck (puncturedDiskCover_mapsTo.restrict puncturedDiskCover
        (ball (0 : ℂ) 1) puncturedUnitDisk) ↦
          ENNReal.ofReal (2 * TauCeti.hyperbolicDist zn.1 ((δ • e₀ : ball (0 : ℂ) 1) : ℂ))) 1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (by rw [← diskHyperbolicDist_def, ENNReal.toReal_ofReal (diskHyperbolicDist_nonneg _ _)])
  have hzn_within : Tendsto (fun n ↦ puncturedDiskLift^[n] 0) atTop (𝓝[ball (0 : ℂ) 1] (-1)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htend, Filter.Eventually.of_forall fun n ↦
        puncturedDiskLift_mapsTo.iterate n (mem_ball_self one_pos)⟩
  have hlim_diff : Tendsto (fun n ↦
      diskHyperbolicDist (puncturedDiskLift^[n] 0) w₁ -
        diskHyperbolicDist (puncturedDiskLift^[n] 0) 0) atTop
      (𝓝 (Real.log (4 * ‖1 - conj w₁ * (-1)‖ ^ 2 / (1 - ‖w₁‖ ^ 2)) - Real.log 4)) := by
    have h1 := (tendsto_diskHyperbolicDist_sub_log hw₁_mem hτ_sphere).comp hzn_within
    have h0 := (tendsto_diskHyperbolicDist_sub_log (mem_ball_self one_pos)
      hτ_sphere).comp hzn_within
    have hsub := h1.sub h0
    have hval0 : Real.log (4 * ‖1 - conj (0 : ℂ) * (-1)‖ ^ 2 / (1 - ‖(0 : ℂ)‖ ^ 2)) =
        Real.log 4 := by simp
    rw [hval0] at hsub
    exact hsub.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  have hden_ne : (-1 : ℂ) + Complex.I * Real.pi ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hden_sq : ‖(-1 : ℂ) + Complex.I * Real.pi‖ ^ 2 = 1 + Real.pi ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have h1w_sq : 1 - ‖w₁‖ ^ 2 = 1 / (1 + Real.pi ^ 2) := by
    have hnum_sq : ‖Complex.I * (Real.pi : ℂ)‖ ^ 2 = Real.pi ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    dsimp only [w₁]; rw [norm_div, div_pow, hnum_sq, hden_sq]
    field_simp [show (1 : ℝ) + Real.pi ^ 2 ≠ 0 by positivity]; ring
  have h1pw_sq : ‖1 - conj w₁ * (-1)‖ ^ 2 = (1 + 4 * Real.pi ^ 2) / (1 + Real.pi ^ 2) := by
    have heq : ‖1 - conj w₁ * (-1)‖ = ‖1 + w₁‖ := by
      rw [mul_neg_one, sub_neg_eq_add, ← Complex.norm_conj, map_add, map_one,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hadd : (1 : ℂ) + w₁ = (-1 + 2 * Complex.I * Real.pi) / (-1 + Complex.I * Real.pi) := by
      dsimp only [w₁]; rw [one_add_div hden_ne]; congr 1; ring
    have hnum_sq : ‖(-1 : ℂ) + 2 * Complex.I * Real.pi‖ ^ 2 = 1 + 4 * Real.pi ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq, hadd, norm_div, div_pow, hnum_sq, hden_sq]
  have hlim_pos : 0 < Real.log (4 * ‖1 - conj w₁ * (-1)‖ ^ 2 / (1 - ‖w₁‖ ^ 2)) - Real.log 4 := by
    rw [h1pw_sq, h1w_sq,
      show 4 * ((1 + 4 * Real.pi ^ 2) / (1 + Real.pi ^ 2)) / (1 / (1 + Real.pi ^ 2)) =
        4 * (1 + 4 * Real.pi ^ 2) by field_simp [show (1 : ℝ) + Real.pi ^ 2 ≠ 0 by positivity]]
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hgt : (4 : ℝ) < 4 * (1 + 4 * Real.pi ^ 2) := by linarith
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 4) hgt]
  refine ⟨hw₁_mem, hp_w₁, hτ_sphere, neg_one_notMem_deckLimitSet_puncturedDiskCover, htend,
    ⟨M, hM, Filter.Eventually.of_forall hst⟩, ?_⟩
  filter_upwards [hlim_diff.eventually (Ioi_mem_nhds hlim_pos)] with n hn
  linarith [hdom_le n]

private lemma puncturedDiskLift_differentiableOn_nhds_neg_one :
    ∃ r > 0, DifferentiableOn ℂ puncturedDiskLift (ball (-1 : ℂ) r) := by
  have hp_eq : puncturedDiskCover = fun z : ℂ ↦ Complex.exp (-(1 + z) / (1 - z)) :=
    funext puncturedDiskCover_def
  have hmp_eq : (fun z : ℂ ↦ puncturedDiskMap (puncturedDiskCover z)) =
      fun z ↦ (1 + puncturedDiskCover z) / 2 := funext fun z ↦ puncturedDiskMap_def _
  have hlift_eq : puncturedDiskLift = fun z : ℂ ↦
      (Complex.log (puncturedDiskMap (puncturedDiskCover z)) + 1) /
        (Complex.log (puncturedDiskMap (puncturedDiskCover z)) - 1) :=
    funext puncturedDiskLift_def
  have hu_at : ContinuousAt (fun z : ℂ ↦ -(1 + z) / (1 - z)) (-1) :=
    ((continuousAt_const.add continuousAt_id).neg).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)
  have hp_at : ContinuousAt puncturedDiskCover (-1) := by
    rw [hp_eq]; exact Complex.continuous_exp.continuousAt.comp hu_at
  have hmp_at : ContinuousAt (fun z : ℂ ↦ puncturedDiskMap (puncturedDiskCover z)) (-1) := by
    rw [hmp_eq]; exact (continuousAt_const.add hp_at).div_const 2
  have hmp_val : puncturedDiskMap (puncturedDiskCover (-1)) = 1 := by
    rw [puncturedDiskCover_def, puncturedDiskMap_def]; norm_num
  have hlog_at : ContinuousAt (fun z : ℂ ↦
      Complex.log (puncturedDiskMap (puncturedDiskCover z))) (-1) := by
    have hclog : ContinuousAt Complex.log (puncturedDiskMap (puncturedDiskCover (-1))) :=
      (differentiableAt_id.clog (by rw [hmp_val]; exact Or.inl zero_lt_one)).continuousAt
    exact ContinuousAt.comp (f := fun z ↦ puncturedDiskMap (puncturedDiskCover z)) hclog hmp_at
  have hev1 : ∀ᶠ z : ℂ in 𝓝 (-1), 1 - z ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (by norm_num)
  have hre_pos : 0 < (puncturedDiskMap (puncturedDiskCover (-1))).re := by
    rw [hmp_val]; simp
  have hev2 : ∀ᶠ z : ℂ in 𝓝 (-1), 0 < (puncturedDiskMap (puncturedDiskCover z)).re :=
    (Complex.continuous_re.continuousAt.comp hmp_at).eventually (Ioi_mem_nhds hre_pos)
  have hev3 : ∀ᶠ z : ℂ in 𝓝 (-1),
      Complex.log (puncturedDiskMap (puncturedDiskCover z)) - 1 ≠ 0 :=
    (hlog_at.sub continuousAt_const).eventually_ne
      (by dsimp only [Pi.sub_apply]; rw [hmp_val, Complex.log_one]; norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3))
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  obtain ⟨h1z, hre, hden⟩ := hball (mem_ball.mp hz)
  have harg : DifferentiableAt ℂ (fun ζ : ℂ ↦ -(1 + ζ) / (1 - ζ)) z :=
    (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).neg).div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1z
  have hp_z : DifferentiableAt ℂ puncturedDiskCover z := by
    rw [hp_eq]; exact Complex.differentiable_exp.differentiableAt.comp z harg
  have hmp_z : DifferentiableAt ℂ (fun ζ ↦ puncturedDiskMap (puncturedDiskCover ζ)) z := by
    rw [hmp_eq]; exact ((differentiableAt_const (1 : ℂ)).add hp_z).div_const 2
  have hlog_z : DifferentiableAt ℂ
      (fun ζ ↦ Complex.log (puncturedDiskMap (puncturedDiskCover ζ))) z :=
    hmp_z.clog (Or.inl hre)
  rw [hlift_eq]
  exact ((hlog_z.add (differentiableAt_const 1)).div (hlog_z.sub (differentiableAt_const 1))
    hden).differentiableWithinAt

private lemma puncturedDiskLift_boundary_contraction :
    ∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion (-1) M] (-1 : ℂ),
      |‖1 - conj (-1 : ℂ) * puncturedDiskLift z‖ / ‖1 - conj (-1 : ℂ) * z‖ - (1 / 2)| ≤
        (1 / 2) * C * ‖1 - conj (-1 : ℂ) * z‖ ^ (1 : ℝ) := by
  obtain ⟨r, hr, hdiff_U⟩ := puncturedDiskLift_differentiableOn_nhds_neg_one
  have hdiff1 : DifferentiableOn ℂ (deriv puncturedDiskLift) (ball (-1 : ℂ) r) :=
    hdiff_U.deriv isOpen_ball
  have hdiff2 : DifferentiableOn ℂ (deriv (deriv puncturedDiskLift)) (ball (-1 : ℂ) r) :=
    hdiff1.deriv isOpen_ball
  let K : ℝ := ‖deriv (deriv puncturedDiskLift) (-1)‖ + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hcont2 : ContinuousAt (fun z ↦ ‖deriv (deriv puncturedDiskLift) z‖) (-1) :=
    (hdiff2.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).norm
  have hev_K : ∀ᶠ z in 𝓝 (-1 : ℂ),
      z ∈ ball (-1 : ℂ) r ∧ ‖deriv (deriv puncturedDiskLift) z‖ < K :=
    Filter.Eventually.and (isOpen_ball.mem_nhds (mem_ball_self hr))
      (hcont2.eventually (Iio_mem_nhds (by dsimp only [K]; linarith)))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev_K
  intro M _; refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (-1 : ℂ) hδ),
    (self_mem_nhdsWithin : Complex.stolzRegion (-1) M ∈ _)] with z hz_δ hz_st
  have hzb : z ∈ ball (0 : ℂ) 1 := (Complex.mem_stolzRegion_iff.mp hz_st).1
  have hd_pos : 0 < ‖1 + z‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hz1 : z = -1 := by linear_combination h0
    have := mem_ball_zero_iff.mp hzb; rw [hz1, norm_neg, norm_one] at this; exact lt_irrefl 1 this
  have hsub : closedBall (-1 : ℂ) ‖z - (-1)‖ ⊆ ball (-1 : ℂ) r ∧
      ∀ x ∈ closedBall (-1 : ℂ) ‖z - (-1)‖, ‖deriv (deriv puncturedDiskLift) x‖ ≤ K := by
    have hdist_lt : ‖z - (-1)‖ < δ := by
      simpa only [Complex.dist_eq] using mem_ball.mp hz_δ
    refine ⟨fun x hx ↦ (hδ_prop (lt_of_le_of_lt (mem_closedBall.mp hx) hdist_lt)).1,
      fun x hx ↦ (hδ_prop (lt_of_le_of_lt (mem_closedBall.mp hx) hdist_lt)).2.le⟩
  have hderiv_sub : ∀ x ∈ closedBall (-1 : ℂ) ‖z - (-1)‖,
      ‖deriv puncturedDiskLift x - 1 / 2‖ ≤ K * ‖z - (-1)‖ := fun x hx ↦ by
    have hmv := (convex_closedBall (-1 : ℂ) ‖z - (-1)‖).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ hdiff1.differentiableAt (isOpen_ball.mem_nhds (hsub.1 hu)))
      hsub.2 (mem_closedBall_self (norm_nonneg _)) hx
    rw [hasDerivAt_puncturedDiskLift_neg_one.deriv] at hmv
    have hx_le : ‖x - (-1)‖ ≤ ‖z - (-1)‖ := by
      simpa only [Complex.dist_eq] using mem_closedBall.mp hx
    exact hmv.trans (mul_le_mul_of_nonneg_left hx_le hK_pos.le)
  let g : ℂ → ℂ := fun x ↦ puncturedDiskLift x - (1 / 2 : ℂ) * x
  have hg_diff : ∀ x ∈ closedBall (-1 : ℂ) ‖z - (-1)‖, DifferentiableAt ℂ g x := fun x hx ↦
    (hdiff_U.differentiableAt (isOpen_ball.mem_nhds (hsub.1 hx))).sub
      (differentiableAt_id.const_mul _)
  have hg_deriv : ∀ x ∈ closedBall (-1 : ℂ) ‖z - (-1)‖, ‖deriv g x‖ ≤ K * ‖z - (-1)‖ :=
    fun x hx ↦ by
    have hd_x : HasDerivAt g (deriv puncturedDiskLift x - 1 / 2) x := by
      have h1 := (hdiff_U.differentiableAt (isOpen_ball.mem_nhds (hsub.1 hx))).hasDerivAt
      have h2 : HasDerivAt (fun y : ℂ ↦ (1 / 2 : ℂ) * y) (1 / 2 : ℂ) x := by
        simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℂ)
      exact h1.sub h2
    rw [hd_x.deriv]; exact hderiv_sub x hx
  have hmv_g := (convex_closedBall (-1 : ℂ) ‖z - (-1)‖).norm_image_sub_le_of_norm_deriv_le
    hg_diff hg_deriv (mem_closedBall_self (norm_nonneg _))
    (by simpa only [mem_closedBall, Complex.dist_eq] using le_rfl)
  have hgw : g z - g (-1) = (1 + puncturedDiskLift z) - (1 / 2 : ℂ) * (1 + z) := by
    dsimp only [g]; rw [puncturedDiskLift_neg_one]; ring
  rw [hgw, sub_neg_eq_add, add_comm z 1] at hmv_g
  have htri : |‖1 + puncturedDiskLift z‖ - (1 / 2) * ‖1 + z‖| ≤ K * ‖1 + z‖ * ‖1 + z‖ := by
    have h1 := abs_norm_sub_norm_le (1 + puncturedDiskLift z) ((1 / 2 : ℂ) * (1 + z))
    rw [norm_mul, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)] at h1
    exact h1.trans hmv_g
  have h1conj : ∀ u : ℂ, 1 - conj (-1 : ℂ) * u = 1 + u := fun u ↦ by simp
  rw [h1conj, h1conj, Real.rpow_one,
    show ‖1 + puncturedDiskLift z‖ / ‖1 + z‖ - 1 / 2 =
      (‖1 + puncturedDiskLift z‖ - 1 / 2 * ‖1 + z‖) / ‖1 + z‖ by field_simp [hd_pos.ne'],
    abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  linarith

/-- **Repaired multiply-connected intended-domain witness**: on `puncturedUnitDisk` with universal
covering `puncturedDiskCover`, the concrete conformal embedding `puncturedDiskMap` (which is a
Sobolev $1$-quasiconformal homeomorphism onto its image) and its non-injective holomorphic lift
`puncturedDiskLift` satisfy every hypothesis and conclusion of
`qc_multiply_connected_extremal_rate_general` with $\tau = -1$, $\alpha = 1 / 2$, and $\beta = 1$.
-/
theorem witness_repaired_qc_multiply_puncturedUnitDisk :
    let Ω : Set ℂ := puncturedUnitDisk
    let p : ℂ → ℂ := puncturedDiskCover
    let hmaps : MapsTo p (ball (0 : ℂ) 1) Ω := puncturedDiskCover_mapsTo
    let F : ℂ → ℂ := puncturedDiskMap
    let Ftilde : ℂ → ℂ := puncturedDiskLift
    let τ : ℂ := -1
    let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
    Complex.IsHyperbolicDomain Ω ∧ DifferentiableOn ℂ p (ball (0 : ℂ) 1) ∧
      IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ∧
      IsSobolevQCHomeoOn 1 F Ω (F '' Ω) ∧
      MapsTo Ftilde (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, p (Ftilde z) = F (p z)) ∧
      τ ∈ sphere (0 : ℂ) 1 ∧
      τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀ ∧
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ftilde^[n] z) atTop (𝓝 τ) ∧
        ∃ M > 1, ∀ᶠ n in atTop, Ftilde^[n] z ∈ Complex.stolzRegion τ M) ∧
      (∀ M > 1, ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
        |‖1 - conj τ * Ftilde z‖ / ‖1 - conj τ * z‖ - (1 / 2)| ≤
          (1 / 2) * C * ‖1 - conj τ * z‖ ^ (1 : ℝ)) ∧
      (Complex.HasExtremalHyperbolicRateOn Ω F (1 / 2) ↔
        Complex.HasExtremalHyperbolicRate Ftilde (1 / 2)) ∧
      Complex.HasExtremalHyperbolicRateOn Ω F (1 / 2) ∧
      Complex.HasExtremalHyperbolicRate Ftilde (1 / 2) := by
  let e : puncturedUnitDisk ≃ₜ (puncturedDiskMap '' puncturedUnitDisk : Set ℂ) :=
    { toFun := fun w ↦ ⟨puncturedDiskMap w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun v ↦ ⟨2 * v.1 - 1, by
        obtain ⟨w, hw, hvw⟩ := v.2
        have hEq : 2 * v.1 - 1 = w := by rw [← hvw, puncturedDiskMap_def]; ring
        rwa [hEq]⟩
      left_inv := fun w ↦ Subtype.ext (by dsimp only; rw [puncturedDiskMap_def]; ring)
      right_inv := fun v ↦ Subtype.ext (by dsimp only; rw [puncturedDiskMap_def]; ring)
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.add continuous_subtype_val).div_const 2).congr fun _ ↦
          (puncturedDiskMap_def _).symm) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).sub continuous_const) fun v ↦ by
          obtain ⟨w, hw, hvw⟩ := v.2
          have hEq : 2 * v.1 - 1 = w := by rw [← hvw, puncturedDiskMap_def]; ring
          simpa only [Pi.sub_apply, Pi.mul_apply, hEq] using hw }
  have hF_qc : IsSobolevQCHomeoOn 1 puncturedDiskMap puncturedUnitDisk
      (puncturedDiskMap '' puncturedUnitDisk) :=
    isSobolevQCHomeoOn_of_differentiableOn_homeomorph le_rfl isOpen_puncturedUnitDisk
      puncturedDiskMap_differentiableOn ⟨e, fun _ ↦ rfl⟩
  have hsemi : ∀ z ∈ ball (0 : ℂ) 1,
      puncturedDiskCover (puncturedDiskLift z) = puncturedDiskMap (puncturedDiskCover z) :=
    fun _ hz ↦ puncturedDiskCover_comp_puncturedDiskLift hz
  have hτ_sphere : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hi : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ puncturedDiskLift^[n] z) atTop (𝓝 (-1)) ∧
      ∃ M > 1, ∀ᶠ n in atTop, puncturedDiskLift^[n] z ∈ Complex.stolzRegion (-1) M :=
    fun z hz ↦ ⟨isHyperbolicDiskMap_puncturedDiskLift.tendsto_iterate hz, by
      obtain ⟨M, hM, hst⟩ := isHyperbolicDiskMap_puncturedDiskLift.exists_stolzRegion_iterate hz
      exact ⟨M, hM, Filter.Eventually.of_forall hst⟩⟩
  have hii := puncturedDiskLift_boundary_contraction
  have hmain := qc_multiply_connected_extremal_rate_general isHyperbolicDomain_puncturedUnitDisk
    puncturedDiskCover_differentiableOn puncturedDiskCover_isCoveringMap
    puncturedDiskLift_mapsTo hsemi hτ_sphere neg_one_notMem_deckLimitSet_puncturedDiskCover
    ⟨by norm_num, by norm_num⟩ zero_lt_one hi hii
  exact ⟨isHyperbolicDomain_puncturedUnitDisk, puncturedDiskCover_differentiableOn,
    puncturedDiskCover_isCoveringMap, hF_qc, puncturedDiskLift_mapsTo, hsemi, hτ_sphere,
    neg_one_notMem_deckLimitSet_puncturedDiskCover, hi, hii, hmain.1, hmain.2.1, hmain.2.2.1⟩

end PuncturedDiskCounterexamples

end Papers.arxiv_2608_18781
