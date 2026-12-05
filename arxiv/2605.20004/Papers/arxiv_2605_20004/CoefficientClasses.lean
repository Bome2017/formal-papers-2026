module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_20004.SmoothOnClosure
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
/-!
# Smooth Coefficient Classes and Expectations of Random Smooth Fields

Deterministic and random smooth coefficient spaces in Lean with standard axioms for Cătălin I.
Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`): $\mathcal{Q}_+^\infty(\Omega)$, $\mathcal{G}_+^\infty(\Omega)$, their Polish
and standard Borel structures, and derivative-commuting expectations of uniformly
$C^N(\overline{\Omega})$-bounded random smooth fields.

## Main declarations

* `Papers.arxiv_2605_20004.SmoothNonnegPotential`, `SmoothPosConductivity`:
  $\mathcal{Q}_+^\infty(\Omega)$ and $\mathcal{G}_+^\infty(\Omega)$ with Polish/Borel structures.
* `Papers.arxiv_2605_20004.IsUniformlyCNBounded`, `meanSmoothOnClosure`,
  `iteratedCoordDeriv_meanSmoothOnClosure`, `coordinateDeriv_meanSmoothOnClosure_eval`: uniformly
  $C^N$-bounded random smooth fields and derivative-commuting expectations.
* `Papers.arxiv_2605_20004.IsUniformlyCNBoundedPotential`, `meanSmoothNonnegPotential`,
  `IsUniformlyBoundedConductivity`, `meanInvConductivity`, `harmonicMeanConductivity`:
  $\overline{q} = \mathbb{E} q$, $m = \mathbb{E}(\gamma^{-1})$, and $\gamma_h = m^{-1}$.

## Source correspondence

* `\label{sec:Schrodinger-setup}`: `SmoothNonnegPotential`, `isClosedEmbedding_toSmooth`,
  `polishSpace_of_isBounded`, `standardBorelSpace_of_isBounded`, `memLp_top_eval_of_isBounded`.
* `\label{sec:Green-potential}`: `SmoothOnClosure.stronglyMeasurable_iff_measurable`,
  `IsUniformlyCNBounded`, `meanSmoothOnClosure`, `iteratedCoordDeriv_meanSmoothOnClosure`,
  `coordinateDeriv_meanSmoothOnClosure_eval`, `meanSmoothNonnegPotential`.
* `\label{app:conductivity-DN-counterexamples}`: `SmoothPosConductivity`, `invOfIsBounded`,
  `isOpenEmbedding_toSmooth_of_isBounded`, `polishSpace_of_isBounded`, `ae_lower_eval`.
* `\label{sec:conductivity-Green}`: `IsUniformlyBoundedConductivity`, `meanInvConductivity`,
  `coordinateDeriv_meanInvConductivity_eval`, `harmonicMeanConductivity`.

## Formalization Notes

None.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_20004
open Bornology Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Nat
local notation:max "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Ωs " Ω:max => SetLike.coe Ω
local notation:max "cl " Ω:max => closure (SetLike.coe Ω)
local notation:max "Bd " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "SOC " Ω:max => SmoothOnClosure Ω
/-! ### Smooth Nonnegative Potentials $\mathcal{Q}_+^\infty(\Omega)$ -/
/-- Smooth nonnegative potentials $\mathcal{Q}_+^\infty(\Omega) = \{q \in C^\infty : q \ge 0\}$. -/
structure SmoothNonnegPotential {n : ℕ} (Ω : Opens (Euc n)) where
  /-- Underlying smooth function on `closure Ω`. -/ toSmooth : SOC Ω
  /-- Pointwise nonnegativity on `closure Ω`. -/ nonneg' : ∀ x : cl Ω, 0 ≤ toSmooth x
local notation:max "SNP " Ω:max => SmoothNonnegPotential Ω
namespace SmoothNonnegPotential
open scoped ContDiff
variable {n : ℕ} {Ω : Opens (Euc n)}
instance instFunLike : FunLike (SNP Ω) (cl Ω) ℝ :=
  ⟨fun q ↦ q.toSmooth, fun q₁ q₂ h ↦ by cases q₁; cases q₂; congr; exact DFunLike.coe_injective h⟩
@[simp, grind =] theorem toSmooth_apply (q : SNP Ω) (x : cl Ω) : q.toSmooth x = q x := by rfl
@[ext] theorem ext {q₁ q₂ : SNP Ω} (h : ∀ x : cl Ω, q₁ x = q₂ x) : q₁ = q₂ := DFunLike.ext q₁ q₂ h
theorem ext_of_eqOn_open {q₁ q₂ : SNP Ω}
    (h : ∀ x (hx : x ∈ Ω), q₁ ⟨x, subset_closure hx⟩ = q₂ ⟨x, subset_closure hx⟩) : q₁ = q₂ := by
  cases q₁; cases q₂; congr; exact SmoothOnClosure.ext_of_eqOn_open h
theorem apply_nonneg (q : SNP Ω) (x : cl Ω) : 0 ≤ q x := q.nonneg' x
/-- Ambient zero-extended evaluation of `q : SmoothNonnegPotential Ω` on `ℝ^n`. -/
def eval (q : SNP Ω) : Euc n → ℝ := q.toSmooth.eval
@[simp, grind =] theorem eval_eq_toSmooth_eval (q : SNP Ω) : q.eval = q.toSmooth.eval := by rfl
theorem eval_nonneg (q : SNP Ω) (y : Euc n) : 0 ≤ q.eval y := by
  by_cases hy : y ∈ cl Ω
  · simpa [eval, SmoothOnClosure.eval_of_mem_closure _ hy] using q.apply_nonneg ⟨y, hy⟩
  · simp [eval, SmoothOnClosure.eval_of_notMem_closure _ hy]
instance instZero : Zero (SNP Ω) := ⟨⟨0, fun _ ↦ by simp⟩⟩
instance instAdd : Add (SNP Ω) := ⟨fun p r ↦ ⟨p.1 + r.1, fun z ↦ add_nonneg (p.2 z) (r.2 z)⟩⟩
instance instSMulNNReal : SMul ℝ≥0 (SNP Ω) :=
  ⟨fun c p ↦ ⟨(c : ℝ) • p.1, fun z ↦ mul_nonneg c.coe_nonneg (p.2 z)⟩⟩
@[simp, grind =] theorem zero_toSmooth : (0 : SNP Ω).toSmooth = 0 := by rfl
@[simp, grind =] theorem zero_apply (x : cl Ω) : (0 : SNP Ω) x = 0 := by
  rw [← toSmooth_apply, zero_toSmooth, SmoothOnClosure.zero_apply]
@[simp, grind =] theorem add_toSmooth (q₁ q₂ : SNP Ω) :
    (q₁ + q₂).toSmooth = q₁.toSmooth + q₂.toSmooth := by rfl
@[simp, grind =] theorem add_apply (q₁ q₂ : SNP Ω) (x : cl Ω) : (q₁ + q₂) x = q₁ x + q₂ x := by rfl
@[simp, grind =] theorem smul_toSmooth (c : ℝ≥0) (q : SNP Ω) :
    (c • q).toSmooth = (c : ℝ) • q.toSmooth := by rfl
@[simp, grind =] theorem smul_apply (c : ℝ≥0) (q : SNP Ω) (x : cl Ω) : (c • q) x = c * q x := by rfl
/-- Constant nonnegative smooth potential on `closure Ω`. -/
def const (c : ℝ) (hc : 0 ≤ c) : SNP Ω := ⟨.const c, fun _ ↦ by simp [hc]⟩
@[simp, grind =] theorem const_toSmooth (c : ℝ) (hc : 0 ≤ c) :
    (const (Ω := Ω) c hc).toSmooth = .const c := by rfl
@[simp, grind =] theorem const_apply (c : ℝ) (hc : 0 ≤ c) (x : cl Ω) : const c hc x = c := by
  rw [← toSmooth_apply, const_toSmooth, SmoothOnClosure.const_apply]
/-- Restrict a nonnegative function that is `C^∞` on an open neighborhood `U` of `closure Ω`. -/
def ofContDiffOn {U : Set (Euc n)} (hU : IsOpen U) (hsub : cl Ω ⊆ U) (f : Euc n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hnonneg : ∀ x ∈ cl Ω, 0 ≤ f x) : SNP Ω :=
  ⟨.ofContDiffOn hU hsub f hf, fun x ↦ by simpa using hnonneg x.1 x.2⟩
@[simp, grind =] theorem ofContDiffOn_apply {U : Set (Euc n)} (hU : IsOpen U) (hsub : cl Ω ⊆ U)
    (f : Euc n → ℝ) (hf : ContDiffOn ℝ ∞ f U) (hnonneg : ∀ x ∈ cl Ω, 0 ≤ f x) (x : cl Ω) :
    ofContDiffOn hU hsub f hf hnonneg x = f x.1 := by
  change SmoothOnClosure.ofContDiffOn hU hsub f hf x = f x.1; simp
instance instTopologicalSpace : TopologicalSpace (SNP Ω) := induced toSmooth inferInstance
instance instMeasurableSpace : MeasurableSpace (SNP Ω) := borel (SNP Ω)
instance instBorelSpace : BorelSpace (SNP Ω) := ⟨rfl⟩
/-- `toSmooth` embeds `SmoothNonnegPotential Ω` as a closed cone in `SmoothOnClosure Ω`. -/
theorem isClosedEmbedding_toSmooth : IsClosedEmbedding (toSmooth (Ω := Ω)) :=
  ⟨⟨⟨rfl⟩, fun q₁ q₂ h ↦ by cases q₁; cases q₂; cases h; rfl⟩, by
    have hr : range (toSmooth (Ω := Ω)) = ⋂ x : cl Ω, {q : SOC Ω | 0 ≤ q x} := by
      ext q; simp only [mem_range, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨p, hp⟩ x ↦ hp ▸ p.apply_nonneg x, fun h ↦ ⟨⟨q, h⟩, rfl⟩⟩
    exact hr ▸ isClosed_iInter fun x ↦
      isClosed_le continuous_const (SmoothOnClosure.continuous_apply_pt x)⟩
instance instT2Space : T2Space (SNP Ω) := isClosedEmbedding_toSmooth.1.t2Space
theorem continuous_toSmooth : Continuous (toSmooth (Ω := Ω)) :=
  isClosedEmbedding_toSmooth.continuous
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothNonnegPotential Ω` is a Polish space. -/
theorem polishSpace_of_isBounded (hΩ : Bd Ω) : PolishSpace (SNP Ω) := by
  have := SmoothOnClosure.polishSpace_of_isBounded hΩ; exact isClosedEmbedding_toSmooth.polishSpace
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothNonnegPotential Ω` is a standard Borel space. -/
theorem standardBorelSpace_of_isBounded (hΩ : Bd Ω) : StandardBorelSpace (SNP Ω) := by
  have := polishSpace_of_isBounded hΩ; infer_instance
theorem secondCountableTopology_of_isBounded (hΩ : Bd Ω) : SecondCountableTopology (SNP Ω) :=
  (polishSpace_of_isBounded hΩ).toSecondCountableTopology
/-- On a bounded open set `Ω`, `q.eval` belongs to $L^\infty(\Omega, \mu)$ for every measure `μ`. -/
theorem memLp_top_eval_of_isBounded (hΩ : Bd Ω) (q : SNP Ω) (μ : Measure (Euc n) := by volume_tac) :
    MemLp q.eval ⊤ (μ.restrict (Ωs Ω)) := q.toSmooth.memLp_top_eval hΩ μ
end SmoothNonnegPotential
/-! ### Smooth Strictly Positive Conductivities $\mathcal{G}_+^\infty(\Omega)$ -/
/-- Smooth positive conductivities $\mathcal{G}_+^\infty(\Omega) = \{\gamma : \inf \gamma > 0\}$. -/
structure SmoothPosConductivity {n : ℕ} (Ω : Opens (Euc n)) where
  /-- Underlying smooth function on `closure Ω`. -/ toSmooth : SOC Ω
  /-- Uniform positive lower bound on `closure Ω`. -/
  exists_pos_lower' : ∃ c > (0 : ℝ), ∀ x : cl Ω, c ≤ toSmooth x
local notation:max "SPC " Ω:max => SmoothPosConductivity Ω
namespace SmoothPosConductivity
open scoped ContDiff
variable {n : ℕ} {Ω : Opens (Euc n)}
instance instFunLike : FunLike (SPC Ω) (cl Ω) ℝ :=
  ⟨fun γ ↦ γ.toSmooth, fun γ₁ γ₂ h ↦ by cases γ₁; cases γ₂; congr; exact DFunLike.coe_injective h⟩
@[simp, grind =] theorem toSmooth_apply (γ : SPC Ω) (x : cl Ω) : γ.toSmooth x = γ x := by rfl
@[ext] theorem ext {γ₁ γ₂ : SPC Ω} (h : ∀ x : cl Ω, γ₁ x = γ₂ x) : γ₁ = γ₂ := DFunLike.ext γ₁ γ₂ h
theorem ext_of_eqOn_open {γ₁ γ₂ : SPC Ω}
    (h : ∀ x (hx : x ∈ Ω), γ₁ ⟨x, subset_closure hx⟩ = γ₂ ⟨x, subset_closure hx⟩) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr; exact SmoothOnClosure.ext_of_eqOn_open h
theorem exists_pos_lower (γ : SPC Ω) : ∃ c > (0 : ℝ), ∀ y : cl Ω, c ≤ γ y := γ.2
theorem apply_pos (γ : SPC Ω) (x : cl Ω) : 0 < γ x :=
  let ⟨_, hc, hle⟩ := γ.exists_pos_lower; lt_of_lt_of_le hc (hle x)
theorem apply_ne_zero (γ : SPC Ω) (x : cl Ω) : γ x ≠ 0 := (γ.apply_pos x).ne'
/-- Ambient evaluation of `γ : SmoothPosConductivity Ω`, extended by `1` outside `closure Ω`. -/
def eval (γ : SPC Ω) (y : Euc n) : ℝ := extend Subtype.val γ.toSmooth.toContinuousMap 1 y
@[simp, grind =] theorem eval_of_mem_closure (γ : SPC Ω) {y : Euc n} (hy : y ∈ cl Ω) :
    γ.eval y = γ ⟨y, hy⟩ := by
  simpa [eval] using Subtype.val_injective.extend_apply γ.1.1 (1 : Euc n → ℝ) ⟨y, hy⟩
@[simp] theorem eval_of_mem (γ : SPC Ω) {y : Euc n} (hy : y ∈ Ω) :
    γ.eval y = γ ⟨y, subset_closure hy⟩ := γ.eval_of_mem_closure (subset_closure hy)
theorem eval_pos (γ : SPC Ω) (y : Euc n) : 0 < γ.eval y := by
  by_cases hy : y ∈ cl Ω
  · simpa [eval_of_mem_closure _ hy] using γ.apply_pos ⟨y, hy⟩
  · exact (show γ.eval y = 1 from extend_apply' _ _ _ fun ⟨⟨_, hz⟩, h⟩ ↦ hy (h ▸ hz)) ▸ one_pos
theorem eval_eq_toSmooth_eval_on (γ : SPC Ω) {y : Euc n} (hy : y ∈ cl Ω) :
    γ.eval y = γ.toSmooth.eval y := by simp [hy]
theorem continuousOn_eval (γ : SPC Ω) : ContinuousOn γ.eval (cl Ω) :=
  γ.toSmooth.continuousOn_eval.congr fun _ hy ↦ γ.eval_eq_toSmooth_eval_on hy
theorem contDiffOn_eval (γ : SPC Ω) : ContDiffOn ℝ ∞ γ.eval (Ωs Ω) :=
  γ.toSmooth.contDiffOn_eval.congr fun _ hy ↦ γ.eval_eq_toSmooth_eval_on (subset_closure hy)
/-- Almost everywhere uniform positive lower bound for `γ.eval` on `Ω` with respect to `μ`. -/
theorem ae_lower_eval (γ : SPC Ω) (μ : Measure (Euc n) := by volume_tac) :
    ∀ᵐ y ∂μ.restrict (Ωs Ω), γ.exists_pos_lower.choose ≤ γ.eval y := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  simpa [eval_of_mem _ hy] using γ.exists_pos_lower.choose_spec.2 ⟨y, subset_closure hy⟩
instance instOne : One (SPC Ω) := ⟨⟨1, 1, one_pos, fun _ ↦ by simp⟩⟩
@[simp, grind =] theorem one_toSmooth : (1 : SPC Ω).toSmooth = 1 := by rfl
@[simp, grind =] theorem one_apply (x : cl Ω) : (1 : SPC Ω) x = 1 := by
  rw [← toSmooth_apply, one_toSmooth, SmoothOnClosure.one_apply]
/-- Constant strictly positive smooth conductivity on `closure Ω`. -/
def const (c : ℝ) (hc : 0 < c) : SPC Ω := ⟨.const c, c, hc, fun _ ↦ by simp⟩
@[simp, grind =] theorem const_toSmooth (c : ℝ) (hc : 0 < c) :
    (const (Ω := Ω) c hc).toSmooth = .const c := by rfl
@[simp, grind =] theorem const_apply (c : ℝ) (hc : 0 < c) (x : cl Ω) : const c hc x = c := by
  rw [← toSmooth_apply, const_toSmooth, SmoothOnClosure.const_apply]
/-- Positive scalar multiple $\alpha \gamma \in \mathcal{G}_+^\infty(\Omega)$ for $\alpha > 0$. -/
def posSMul {α : ℝ} (hα : 0 < α) (γ : SPC Ω) : SPC Ω := ⟨α • γ.1, let ⟨c, hc, h⟩ := γ.2
  ⟨α * c, mul_pos hα hc, fun z ↦ mul_le_mul_of_nonneg_left (h z) hα.le⟩⟩
@[simp, grind =] theorem posSMul_apply {α : ℝ} (hα : 0 < α) (γ : SPC Ω) (x : cl Ω) :
    γ.posSMul hα x = α * γ x := by rfl
instance instTopologicalSpace : TopologicalSpace (SPC Ω) := induced toSmooth inferInstance
instance instMeasurableSpace : MeasurableSpace (SPC Ω) := borel (SPC Ω)
instance instBorelSpace : BorelSpace (SPC Ω) := ⟨rfl⟩
theorem isEmbedding_toSmooth : IsEmbedding (toSmooth (Ω := Ω)) :=
  ⟨⟨rfl⟩, fun γ₁ γ₂ h ↦ by cases γ₁; cases γ₂; cases h; rfl⟩
instance instT2Space : T2Space (SPC Ω) := isEmbedding_toSmooth.t2Space
theorem continuous_toSmooth : Continuous (toSmooth (Ω := Ω)) := isEmbedding_toSmooth.continuous
/-- Construct `SmoothPosConductivity Ω` on bounded `Ω` from pointwise positivity on `closure Ω`. -/
def ofPointwisePos (hΩ : Bd Ω) (q : SOC Ω) (hq : ∀ x : cl Ω, 0 < q x) : SPC Ω := ⟨q, by
  by_cases hne : (cl Ω).Nonempty
  · have := hne.to_subtype; have := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty q.1.continuous.continuousOn
    exact ⟨q x₀, hq x₀, fun x ↦ hx₀ (mem_univ x)⟩
  · exact ⟨1, one_pos, fun x ↦ False.elim (hne ⟨x.1, x.2⟩)⟩⟩
@[simp, grind =] theorem ofPointwisePos_apply (hΩ : Bd Ω) (q : SOC Ω) (hq : ∀ x : cl Ω, 0 < q x)
    (x : cl Ω) : ofPointwisePos hΩ q hq x = q x := by rfl
/-- Pointwise reciprocal $\gamma^{-1} \in \mathcal{G}_+^\infty(\Omega)$ on a bounded domain. -/
def invOfIsBounded (hΩ : Bd Ω) (γ : SPC Ω) : SPC Ω :=
  ofPointwisePos hΩ (γ.1.invOfNeZero γ.apply_ne_zero) fun x ↦ by simp [inv_pos.mpr (γ.apply_pos x)]
@[simp, grind =] theorem invOfIsBounded_toSmooth (hΩ : Bd Ω) (γ : SPC Ω) :
    (γ.invOfIsBounded hΩ).toSmooth = γ.toSmooth.invOfNeZero γ.apply_ne_zero := by rfl
@[simp, grind =] theorem invOfIsBounded_apply (hΩ : Bd Ω) (γ : SPC Ω) (x : cl Ω) :
    γ.invOfIsBounded hΩ x = (γ x)⁻¹ := by
  change (γ.toSmooth.invOfNeZero γ.apply_ne_zero) x = (γ x)⁻¹; simp
@[simp] theorem invOfIsBounded_invOfIsBounded (hΩ : Bd Ω) (γ : SPC Ω) :
    (γ.invOfIsBounded hΩ).invOfIsBounded hΩ = γ := by ext x; simp
/-- On bounded `Ω`, `toSmooth` embeds `SmoothPosConductivity Ω` as an open subset. -/
theorem isOpenEmbedding_toSmooth_of_isBounded (hΩ : Bd Ω) : IsOpenEmbedding (toSmooth (Ω := Ω)) :=
  ⟨isEmbedding_toSmooth, by
    have := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
    have hr : range (toSmooth (Ω := Ω)) = SmoothOnClosure.toContinuousMap ⁻¹'
        {f : C(cl Ω, ℝ) | ∀ x, 0 < f x} := by
      ext q; simp only [mem_range, mem_preimage, mem_ofPred_eq,
        SmoothOnClosure.toContinuousMap_apply]
      exact ⟨fun ⟨γ, hγ⟩ x ↦ hγ ▸ γ.apply_pos x, fun h ↦ ⟨ofPointwisePos hΩ q h, rfl⟩⟩
    rw [hr]; refine IsOpen.preimage SmoothOnClosure.continuous_toContinuousMap
      (Metric.isOpen_iff.mpr fun f hf ↦ ?_); by_cases hne : (cl Ω).Nonempty
    · have := hne.to_subtype
      obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
      refine ⟨f x₀ / 2, half_pos (hf x₀), fun g hg x ↦ ?_⟩
      have hd : |g x - f x| < f x₀ / 2 := by
        simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist x).trans_lt hg
      have hmin : f x₀ ≤ f x := hx₀ (mem_univ x); linarith [(abs_lt.mp hd).1, hf x₀]
    · exact ⟨1, one_pos, fun _ _ x ↦ False.elim (hne ⟨x.1, x.2⟩)⟩⟩
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothPosConductivity Ω` is a Polish space. -/
theorem polishSpace_of_isBounded (hΩ : Bd Ω) : PolishSpace (SPC Ω) := by
  have := SmoothOnClosure.polishSpace_of_isBounded hΩ
  have := (isOpenEmbedding_toSmooth_of_isBounded hΩ).isOpen_range.polishSpace
  exact isEmbedding_toSmooth.toHomeomorph.isClosedEmbedding.polishSpace
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothPosConductivity Ω` is a standard Borel space. -/
theorem standardBorelSpace_of_isBounded (hΩ : Bd Ω) : StandardBorelSpace (SPC Ω) := by
  have := polishSpace_of_isBounded hΩ; infer_instance
theorem secondCountableTopology_of_isBounded (hΩ : Bd Ω) : SecondCountableTopology (SPC Ω) :=
  (polishSpace_of_isBounded hΩ).toSecondCountableTopology
/-- On a bounded open set `Ω`, `γ.eval` belongs to $L^\infty(\Omega, \mu)$ for every measure `μ`. -/
theorem memLp_top_eval_of_isBounded (hΩ : Bd Ω) (γ : SPC Ω)
    (μ : Measure (Euc n) := by volume_tac) : MemLp γ.eval ⊤ (μ.restrict (Ωs Ω)) :=
  γ.continuousOn_eval.memLp_top_restrict_of_subset_isCompact hΩ.isCompact_closure
    Ω.isOpen.measurableSet subset_closure
end SmoothPosConductivity
/-! ### Borel Measurability and $C^N(\overline{\Omega})$ Bounds on `SmoothOnClosure Ω` -/
private def evalZeroJet (n : ℕ) : C(JetSpace n 0, ℝ) :=
  ⟨fun M ↦ M 0, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Euc n) ℝ 0).continuous⟩
section SmoothBounds
open SmoothOnClosure
open scoped ContDiff
local notation:max "JS " n:max k:max => JetSpace n k
variable {n : ℕ} {Ω : Opens (Euc n)}
private local instance instSecondCountableJetSpace' : ∀ k, SecondCountableTopology (JS n k)
  | 0 => (continuousMultilinearCurryFin0 ℝ (Euc n) ℝ).toHomeomorph.secondCountableTopology
  | k + 1 => have := instSecondCountableJetSpace' k; (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ Euc n) ℝ).toHomeomorph.secondCountableTopology
private local instance instCompleteSpaceJetSpace' : ∀ k, CompleteSpace (JS n k)
  | 0 => let e := continuousMultilinearCurryFin0 ℝ (Euc n) ℝ
      (e.toIsometryEquiv.isometry.isUniformInducing.completeSpace_congr e.surjective).2
        inferInstance
  | k + 1 => have := instCompleteSpaceJetSpace' k
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Euc n) ℝ
      (e.toIsometryEquiv.isometry.isUniformInducing.completeSpace_congr e.surjective).2
        inferInstance
private lemma jet_norm_le_of_eqOn {q : SOC Ω} {g : Euc n → ℝ} (hg : ∀ x ∈ Ω, q.eval x = g x)
    {k : ℕ} {B : ℝ} (h : ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ k g (Ωs Ω) x‖ ≤ B) (y : cl Ω) :
    ‖q.jet k y‖ ≤ B := by
  let ι : Ω → cl Ω := fun x ↦ ⟨x.1, subset_closure x.2⟩
  refine (isClosed_le (q.jet k).continuous.norm continuous_const).closure_subset_iff
    (s := range ι) |>.mpr (range_subset_iff.mpr fun x ↦ ?_) (mem_closure_iff.mpr fun V hV hyV ↦ ?_)
  · change ‖q.jet k ⟨x.1, subset_closure x.2⟩‖ ≤ B
    have heq : q.eval =ᶠ[𝓝 x.1] g := eventually_of_mem (Ω.isOpen.mem_nhds x.2) hg
    rw [q.jet_eq_iteratedFDeriv k x.2, (heq.iteratedFDeriv ℝ k).self_of_nhds,
      ← iteratedFDerivWithin_of_isOpen k Ω.isOpen x.2]; exact h x.1 x.2
  · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨z, hzW, hzΩ⟩ := mem_closure_iff.mp y.2 W hW hyV
    exact ⟨⟨z, subset_closure hzΩ⟩, hzW, ⟨⟨z, hzΩ⟩, rfl⟩⟩
private lemma norm_fderivWithin_eval_le (hΩ : Bd Ω) {q : SOC Ω} {i M : ℕ} (hi : i ≤ M)
    {x : Euc n} (hx : x ∈ Ω) : ‖iteratedFDerivWithin ℝ i q.eval (Ωs Ω) x‖ ≤ q.cNorm hΩ M := by
  rw [iteratedFDerivWithin_of_isOpen i Ω.isOpen hx, ← q.jet_eq_iteratedFDeriv i hx]
  exact q.norm_jet_apply_le_cNorm hΩ hi ⟨x, subset_closure hx⟩
private lemma isClosed_range_jet (hΩ : Bd Ω) : IsClosed (range fun q : SOC Ω ↦ q.jet) := by
  have := isCompact_iff_compactSpace.mp hΩ.isCompact_closure; rw [← isSeqClosed_iff_isClosed]
  intro J q_lim hJ_mem hJ_lim; choose q hq using hJ_mem
  have hconv (k : ℕ) : Tendsto (fun m ↦ (q m).jet k) atTop (𝓝 (q_lim k)) := by
    simpa [← hq _] using tendsto_pi_nhds.mp hJ_lim k
  let f₀ : C(cl Ω, ℝ) := (evalZeroJet n).comp (q_lim 0)
  let pLim : Euc n → FormalMultilinearSeries ℝ (Euc n) ℝ :=
    fun x k ↦ extend Subtype.val (q_lim k) 0 x
  have hpLim (k : ℕ) {x : Euc n} (hx : x ∈ Ω) : pLim x k = q_lim k ⟨x, subset_closure hx⟩ :=
    Subtype.val_injective.extend_apply (q_lim k) (0 : Euc n → JS n k) ⟨x, subset_closure hx⟩
  have hunif (k : ℕ) : TendstoLocallyUniformlyOn
      (fun m x ↦ ftaylorSeriesWithin ℝ (q m).eval (Ωs Ω) x k) (fun x ↦ pLim x k) atTop (Ωs Ω) :=
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp (hconv k)) ε hε] with m hm x hx
      rw [show ftaylorSeriesWithin ℝ (q m).eval (Ωs Ω) x k = (q m).jet k ⟨x, subset_closure hx⟩ by
        change iteratedFDerivWithin ℝ k (q m).eval (Ωs Ω) x = _
        rw [iteratedFDerivWithin_of_isOpen k Ω.isOpen hx, (q m).jet_eq_iteratedFDeriv k hx],
        hpLim k hx]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by simpa [dist_comm] using hm)
    ).tendstoLocallyUniformlyOn
  have hpt (x : Euc n) (hx : x ∈ Ωs Ω) :
      Tendsto (fun m ↦ (q m).eval x) atTop (𝓝 (extend Subtype.val f₀ 0 x)) := by
    let x₀ : cl Ω := ⟨x, subset_closure hx⟩
    have hev := ((evalZeroJet n).continuous.tendsto (q_lim 0 x₀)).comp <|
      ((continuous_eval_const x₀).tendsto (q_lim 0)).comp (hconv 0)
    exact (Subtype.val_injective.extend_apply f₀ (0 : Euc n → ℝ) x₀) ▸
      hev.congr fun m ↦ ((q m).jet_zero_apply x₀ 0).trans ((q m).eval_of_mem hx).symm
  have hLim := HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn Ω.isOpen
    (fun m ↦ ((q m).contDiffOn_eval.of_le (m := (⊤ : ℕ∞)) (by simp)).ftaylorSeriesWithin
      Ω.isOpen.uniqueDiffOn) (fun k _ ↦ hunif k) hpt
  refine ⟨{ toContinuousMap := f₀, jet := q_lim, jet_zero_apply' := fun _ ↦ rfl
            contDiffOn_extend' := contDiffOn_infty.mpr fun _ ↦ (hLim.of_le (by simp)).contDiffOn
            jet_eq_iteratedFDeriv' := fun k x hx ↦ ?_ }, rfl⟩
  rw [← hpLim k hx, hLim.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
    Ω.isOpen.uniqueDiffOn hx, iteratedFDerivWithin_of_isOpen k Ω.isOpen hx]
private lemma exists_cNorm_le_sup_jet (hΩ : Bd Ω) (N : ℕ) :
    ∃ (M : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (q : SOC Ω) {B : ℝ}, 0 < B →
      (∀ k ≤ M, ∀ x : cl Ω, ‖q.jet k x‖ ≤ B) → q.cNorm hΩ N ≤ K * B := by
  have := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  have := standardBorelSpace_of_isBounded hΩ
  have hpol (k : ℕ) : PolishSpace C(cl Ω, JS n k) :=
    let e := ContinuousMap.isometryEquivBoundedOfCompact (cl Ω) (JS n k)
    { toSecondCountableTopology := ContinuousMap.instSecondCountableTopology
      toIsCompletelyMetrizableSpace := @MetricSpace.toIsCompletelyMetrizableSpace _
        (ContinuousMap.instMetricSpace _) <|
        (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance }
  have := fun k ↦ (hpol k).1; have := fun k ↦ (hpol k).2
  have : PolishSpace (∀ k : ℕ, C(cl Ω, JS n k)) := ⟨⟩
  let X : AddSubgroup (∀ k : ℕ, C(cl Ω, JS n k)) :=
    { carrier := range fun q : SOC Ω ↦ q.jet, zero_mem' := ⟨0, funext zero_jet⟩
      add_mem' := by rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, funext (q₁.add_jet q₂)⟩
      neg_mem' := by rintro _ ⟨q, rfl⟩; exact ⟨-q, funext q.neg_jet⟩ }
  have : PolishSpace X := (isClosed_range_jet hΩ).polishSpace
  let mX : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  let Φ : SOC Ω → X := fun q ↦ ⟨q.jet, ⟨q, rfl⟩⟩
  have hΦ_inj : Injective Φ := fun q₁ q₂ h ↦ SmoothOnClosure.ext fun x ↦
    (q₁.jet_zero_apply x 0).symm.trans <| (congrArg (fun f : ∀ k, C(cl Ω, JS n k) ↦ f 0 x 0)
      (congrArg Subtype.val h)).trans (q₂.jet_zero_apply x 0)
  have hΦ_emb : MeasurableEmbedding Φ := (Continuous.subtype_mk
    (continuous_pi continuous_jet) _).measurable.measurableEmbedding hΦ_inj
  let S : ℕ → Set X := fun m ↦ Φ '' {q : SOC Ω | q.cNorm hΩ N ≤ m}
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℕ, ¬ (S m)ᶜ ∈ residual X := by
    by_contra! hall; have hi : (⋂ m : ℕ, (S m)ᶜ) ∈ residual X := countable_iInter_mem.mpr hall
    have hcov : (⋃ m : ℕ, S m) = univ := eq_univ_iff_forall.mpr fun ⟨_, ⟨q, rfl⟩⟩ ↦
      mem_iUnion.mpr ⟨⌈q.cNorm hΩ N⌉₊, q, show q.cNorm hΩ N ≤ _ from Nat.le_ceil _, rfl⟩
    rw [← compl_iUnion, hcov, compl_univ] at hi
    rcases (dense_of_mem_residual hi).inter_open_nonempty univ isOpen_univ ⟨0, mem_univ 0⟩ with
      ⟨_, _, h⟩; exact h
  rcases (hΦ_emb.measurableSet_image.mpr (isClosed_le (continuous_cNorm hΩ N)
    continuous_const).measurableSet : MeasurableSet (S m₀)).residualEq_isOpen with ⟨U, hU, hSU⟩
  have hr : {y : X | y ∈ S m₀ ↔ y ∈ U} ∈ residual X := eventuallyEqSet_iff.mp hSU
  obtain ⟨u₀, hu₀⟩ : U.Nonempty := by
    by_contra! h0; exact hm₀ (mem_of_superset hr fun _ hy hS ↦ notMem_empty _ (h0 ▸ hy.mp hS))
  have hsubU_nhds : (Homeomorph.subRight u₀) '' U ∈ 𝓝 (0 : X) :=
    ((Homeomorph.subRight u₀).image_eq_preimage_symm U) ▸ (hU.preimage
      (Homeomorph.subRight u₀).symm.continuous).mem_nhds (by simp [Homeomorph.subRight, hu₀])
  have hsub_le : (Homeomorph.subRight u₀) '' U ⊆
      Φ '' {q : SOC Ω | q.cNorm hΩ N ≤ 2 * (m₀ : ℝ) + 1} := by
    rintro _ ⟨u, huU, rfl⟩; let τ : X ≃ₜ X := Homeomorph.subRight (u - u₀)
    rcases (dense_of_mem_residual (inter_mem hr
      (tendsto_residual_of_isOpenMap τ.continuous τ.isOpenMap hr))).inter_open_nonempty
      (U ∩ τ ⁻¹' U) (hU.inter (hU.preimage τ.continuous))
      ⟨u, huU, by simp [τ, Homeomorph.subRight, hu₀]⟩ with ⟨y, ⟨hyU, hyτU⟩, hyR, hyτR⟩
    rcases hyR.mpr hyU with ⟨q₁, hq₁, hΦ₁⟩; rcases hyτR.mpr hyτU with ⟨q₂, hq₂, hΦ₂⟩
    refine ⟨q₁ - q₂, ?_, ?_⟩
    · have h1 : q₁.cNorm hΩ N ≤ m₀ := hq₁; have h2 : ((-1 : ℝ) • q₂).cNorm hΩ N ≤ m₀ := by
        rw [cNorm_smul, abs_neg, abs_one, one_mul]; exact hq₂
      have h3 := (by rw [sub_eq_add_neg, ← neg_one_smul ℝ q₂] : q₁ - q₂ = _) ▸
        q₁.cNorm_add_le hΩ N ((-1 : ℝ) • q₂)
      change (q₁ - q₂).cNorm hΩ N ≤ 2 * (m₀ : ℝ) + 1; linarith
    · rw [show Φ (q₁ - q₂) = Φ q₁ - Φ q₂ from Subtype.ext (funext (q₁.sub_jet q₂)), hΦ₁, hΦ₂]
      exact sub_sub_cancel y (u - u₀)
  rw [nhds_induced, mem_comap] at hsubU_nhds; rcases hsubU_nhds with ⟨V, hV, hpre⟩
  rw [show ((0 : X) : ∀ k : ℕ, C(cl Ω, JS n k)) = 0 from rfl, nhds_pi, Filter.mem_pi] at hV
  rcases hV with ⟨I, hI_fin, t, ht, hpi⟩; let I' : Finset ℕ := insert 0 hI_fin.toFinset
  choose ε hε hball using fun k ↦ Metric.mem_nhds_iff.mp (ht k); let M : ℕ := I'.sup id
  let δ : ℝ := I'.inf' (Finset.insert_nonempty 0 _) ε
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hε k
  refine ⟨M, (2 * (m₀ : ℝ) + 1) * (2 / δ), by positivity, fun q {B} hB_pos hjet ↦ ?_⟩
  let c : ℝ := δ / (2 * B); have hc : 0 < c := by positivity
  have hmemV : (c • q).jet ∈ V := hpi fun k hk ↦ hball k <| by
    rw [Metric.mem_ball, Pi.zero_apply, dist_zero_right, smul_jet, norm_smul,
      Real.norm_of_nonneg hc.le]
    have hk' : k ∈ I' := Finset.mem_insert_of_mem (hI_fin.mem_toFinset.mpr hk)
    exact ((mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hB_pos.le).mpr
      (hjet k (Finset.le_sup (f := id) hk'))) hc.le).trans_eq (by dsimp [c]; field_simp)).trans_lt
      ((half_lt_self hδ).trans_le (Finset.inf'_le ε hk'))
  rcases hsub_le (hpre (show Φ (c • q) ∈ Subtype.val ⁻¹' V from hmemV)) with ⟨q', hq', hΦ'⟩
  have hcq : (c • q).cNorm hΩ N ≤ 2 * (m₀ : ℝ) + 1 := hΦ_inj hΦ' ▸ hq'
  rw [cNorm_smul, abs_of_pos hc] at hcq
  exact ((by field_simp : q.cNorm hΩ N = c⁻¹ * (c * q.cNorm hΩ N)).trans_le
    (mul_le_mul_of_nonneg_left hcq (inv_nonneg.mpr hc.le))).trans_eq (by dsimp [c]; field_simp)
private lemma exists_cNorm_mul_bound (hΩ : Bd Ω) (N : ℕ) (C₁ C₂ : ℝ) :
    ∃ C : ℝ, ∀ q₁ q₂ : SOC Ω, q₁.cNorm hΩ (exists_cNorm_le_sup_jet hΩ N).choose ≤ C₁ →
      q₂.cNorm hΩ (exists_cNorm_le_sup_jet hΩ N).choose ≤ C₂ → (q₁ * q₂).cNorm hΩ N ≤ C := by
  let M := (exists_cNorm_le_sup_jet hΩ N).choose; let B₁ := max 1 C₁; let B₂ := max 1 C₂
  rcases (exists_cNorm_le_sup_jet hΩ N).choose_spec with ⟨K, _, hbound⟩
  refine ⟨K * ((2 : ℝ) ^ M * B₁ * B₂), fun q₁ q₂ hq₁ hq₂ ↦ hbound (q₁ * q₂) (by positivity)
    fun k hk ↦ jet_norm_le_of_eqOn (fun y hy ↦ by simp [eval_of_mem _ hy]) fun x hx ↦
      ((norm_iteratedFDerivWithin_mul_le q₁.contDiffOn_eval q₂.contDiffOn_eval
        Ω.isOpen.uniqueDiffOn hx (by simp)).trans
        (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) * B₁ * B₂) fun i hi ↦ ?_)).trans ?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_fderivWithin_eval_le hΩ
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk) hx).trans
      (hq₁.trans (le_max_right 1 C₁))) (Nat.cast_nonneg _)) ((norm_fderivWithin_eval_le hΩ
      ((Nat.sub_le k i).trans hk) hx).trans (hq₂.trans (le_max_right 1 C₂))) (norm_nonneg _)
      (by positivity)
  · rw [show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B₁ * B₂) = (2 : ℝ) ^ k * B₁ * B₂ by
      simp_rw [mul_assoc, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num]; gcongr; norm_num
private lemma exists_cNorm_inv_bound (hΩ : Bd Ω) (N : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) (C₀ : ℝ) :
    ∃ C : ℝ, ∀ (q : SOC Ω) (hq_ne : ∀ x : cl Ω, q x ≠ 0), (∀ x : cl Ω, c₀ ≤ q x) →
      q.cNorm hΩ (exists_cNorm_le_sup_jet hΩ N).choose ≤ C₀ →
      (q.invOfNeZero hq_ne).cNorm hΩ N ≤ C := by
  let M := (exists_cNorm_le_sup_jet hΩ N).choose; let U : Set ℝ := Ioi (c₀ / 2)
  let S : Set ℝ := Icc c₀ (max c₀ C₀); let D : ℝ := max 1 C₀; have hD1 : 1 ≤ D := le_max_left 1 C₀
  rcases (exists_cNorm_le_sup_jet hΩ N).choose_spec with ⟨K, _, hbound⟩
  have hgU : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) U :=
    (contDiffOn_inv ℝ).mono fun y (hy : c₀ / 2 < y) ↦ (lt_trans (half_pos hc₀) hy).ne'
  have hex_inv (i : ℕ) :
      ∃ Bi : ℝ, ∀ y ∈ S, ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) U y‖ ≤ Bi := by
    rcases isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn
      ((hgU.continuousOn_iteratedFDerivWithin (by simp) isOpen_Ioi.uniqueDiffOn).mono
        fun y hy ↦ lt_of_lt_of_le (half_lt_self hc₀) hy.1)) with ⟨Bi, hBi⟩
    exact ⟨Bi, fun y hy ↦ hBi (mem_image_of_mem _ hy)⟩
  choose B_inv hB_inv using hex_inv; let C_inv := 1 + ∑ i ∈ Finset.range (M + 1), max 0 (B_inv i)
  have hC_pos : 0 < C_inv :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
  refine ⟨K * ((M ! : ℝ) * C_inv * D ^ M), fun q hq_ne hq_lo hq_norm ↦ hbound (q.invOfNeZero hq_ne)
    (by positivity) fun k hk ↦ jet_norm_le_of_eqOn (g := (Inv.inv : ℝ → ℝ) ∘ q.eval)
      (fun y hy ↦ by simp [eval_of_mem _ hy]) fun x hx ↦ ?_⟩
  have hmaps : MapsTo q.eval (Ωs Ω) U := fun y hy ↦ by
    rw [eval_of_mem _ hy]; exact lt_of_lt_of_le (half_lt_self hc₀) (hq_lo ⟨y, subset_closure hy⟩)
  have hxS : q.eval x ∈ S := by
    rw [eval_of_mem _ hx]; exact ⟨hq_lo _, ((le_abs_self _).trans (q.abs_apply_le_cNorm hΩ M
      _)).trans (hq_norm.trans (le_max_right c₀ C₀))⟩
  have hC_b (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) U (q.eval x)‖ ≤ C_inv :=
    ((hB_inv i (q.eval x) hxS).trans ((le_max_right 0 _).trans (Finset.single_le_sum
      (fun _ _ ↦ le_max_left 0 _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hk)))))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hD_b (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i q.eval (Ωs Ω) x‖ ≤ D ^ i :=
    ((norm_fderivWithin_eval_le hΩ (hik.trans hk) hx).trans (hq_norm.trans (le_max_right 1 C₀))
      ).trans ((pow_one D).symm.le.trans (pow_le_pow_right₀ hD1 hi1))
  exact (norm_iteratedFDerivWithin_comp_le hgU q.contDiffOn_eval (by simp) isOpen_Ioi.uniqueDiffOn
    Ω.isOpen.uniqueDiffOn hmaps hx hC_b hD_b).trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le hk) hC_pos.le) (pow_le_pow_right₀ hD1 hk)
      (by positivity) (by positivity))
end SmoothBounds
/-! ### Uniformly $C^N(\overline{\Omega})$-Bounded Random Smooth Fields and Expectations -/
/-- On bounded `Ω`, strong measurability into `SmoothOnClosure Ω` equals Borel measurability. -/
theorem SmoothOnClosure.stronglyMeasurable_iff_measurable {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {q : 𝒳 → SOC Ω} : StronglyMeasurable q ↔ Measurable q := by
  have := SmoothOnClosure.polishSpace_of_isBounded hΩ
  exact _root_.stronglyMeasurable_iff_measurable
private lemma measurable_into_smoothOnClosure_iff {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {q : 𝒳 → SOC Ω} :
    Measurable q ↔ ∀ x : cl Ω, Measurable (fun ω ↦ q ω x) := by
  refine ⟨fun hq x ↦ (SmoothOnClosure.continuous_apply_pt x).measurable.comp hq, fun hpt ↦ ?_⟩
  by_cases hne : (cl Ω).Nonempty
  · have := hne.to_subtype; have := SmoothOnClosure.standardBorelSpace_of_isBounded hΩ
    obtain ⟨d, hd⟩ := exists_dense_seq (cl Ω)
    have hE_inj : Injective (fun (p : SOC Ω) m ↦ p (d m)) := fun p₁ p₂ h ↦
      SmoothOnClosure.ext <| congrFun <| hd.equalizer p₁.toContinuousMap.continuous
        p₂.toContinuousMap.continuous (funext fun m ↦ congrFun h m)
    exact ((continuous_pi fun m ↦ SmoothOnClosure.continuous_apply_pt
      (d m)).measurable.measurableEmbedding hE_inj).measurable_comp_iff.mp
        (measurable_pi_iff.mpr fun m ↦ hpt (d m))
  · have : Subsingleton (SOC Ω) :=
      ⟨fun p r ↦ SmoothOnClosure.ext fun x ↦ False.elim (hne ⟨x.1, x.2⟩)⟩
    exact (funext fun ω ↦ Subsingleton.elim (q ω) 0) ▸ measurable_const
/-- Borel measurable random field `q` on bounded `Ω` with a.e. uniform $C^N$ bounds for all `N`. -/
@[expose] def IsUniformlyCNBounded {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) (q : 𝒳 → SOC Ω) : Prop :=
  Measurable q ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, (q ω).cNorm hΩ N ≤ C
local notation:max "UCNB " hΩ:max μ:max q:max => IsUniformlyCNBounded hΩ μ q
section ClosureProps
open SmoothOnClosure
variable {n : ℕ} {Ω : Opens (Euc n)} {hΩ : Bd Ω} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  {q q₁ q₂ : 𝒳 → SOC Ω}
theorem isUniformlyCNBounded_iff (hΩ : Bd Ω) :
    UCNB hΩ μ q ↔ Measurable q ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, (q ω).cNorm hΩ N ≤ C := Iff.rfl
/-- Deterministic constant fields are uniformly $C^N$-bounded. -/
theorem IsUniformlyCNBounded.const (hΩ : Bd Ω) (μ : Measure 𝒳) (q₀ : SOC Ω) :
    UCNB hΩ μ (fun _ ↦ q₀) :=
  ⟨measurable_const, fun N ↦ ⟨q₀.cNorm hΩ N, Eventually.of_forall fun _ ↦ le_rfl⟩⟩
/-- Pointwise sum of uniformly $C^N$-bounded random smooth fields. -/
theorem IsUniformlyCNBounded.add (hq₁ : UCNB hΩ μ q₁) (hq₂ : UCNB hΩ μ q₂) :
    UCNB hΩ μ (fun ω ↦ q₁ ω + q₂ ω) := by
  have := secondCountableTopology_of_isBounded hΩ
  refine ⟨continuous_add.measurable.comp (hq₁.1.prodMk hq₂.1), fun N ↦ ?_⟩
  rcases hq₁.2 N with ⟨C₁, hC₁⟩; rcases hq₂.2 N with ⟨C₂, hC₂⟩
  exact ⟨C₁ + C₂, by filter_upwards [hC₁, hC₂] with ω h1 h2 using
    ((q₁ ω).cNorm_add_le hΩ N (q₂ ω)).trans (add_le_add h1 h2)⟩
/-- Scalar multiple of a uniformly $C^N$-bounded random smooth field. -/
theorem IsUniformlyCNBounded.smul (c : ℝ) (hq : UCNB hΩ μ q) : UCNB hΩ μ (fun ω ↦ c • q ω) := by
  refine ⟨(continuous_const_smul c).measurable.comp hq.1, fun N ↦ ?_⟩
  rcases hq.2 N with ⟨C, hC⟩; refine ⟨|c| * C, ?_⟩; filter_upwards [hC] with ω hω
  exact (cNorm_smul hΩ N c (q ω)).trans_le (mul_le_mul_of_nonneg_left hω (abs_nonneg c))
/-- Pointwise difference of uniformly $C^N$-bounded random smooth fields. -/
theorem IsUniformlyCNBounded.sub (hq₁ : UCNB hΩ μ q₁) (hq₂ : UCNB hΩ μ q₂) :
    UCNB hΩ μ (fun ω ↦ q₁ ω - q₂ ω) := by simpa [sub_eq_add_neg] using hq₁.add (hq₂.smul (-1 : ℝ))
/-- Pointwise product of uniformly $C^N$-bounded random smooth fields. -/
theorem IsUniformlyCNBounded.mul (hq₁ : UCNB hΩ μ q₁) (hq₂ : UCNB hΩ μ q₂) :
    UCNB hΩ μ (fun ω ↦ q₁ ω * q₂ ω) := by
  refine ⟨(measurable_into_smoothOnClosure_iff hΩ).mpr fun x ↦
    (funext fun ω ↦ mul_apply _ _ x) ▸ ((continuous_apply_pt x).measurable.comp hq₁.1).mul
      ((continuous_apply_pt x).measurable.comp hq₂.1), fun N ↦ ?_⟩
  rcases hq₁.2 (exists_cNorm_le_sup_jet hΩ N).choose with ⟨C₁, hC₁⟩
  rcases hq₂.2 _ with ⟨C₂, hC₂⟩; rcases exists_cNorm_mul_bound hΩ N C₁ C₂ with ⟨C, hC⟩
  exact ⟨C, by filter_upwards [hC₁, hC₂] with ω h1 h2 using hC (q₁ ω) (q₂ ω) h1 h2⟩
/-- Iterated coordinate derivative of a uniformly $C^N$-bounded random smooth field. -/
theorem IsUniformlyCNBounded.iteratedCoordDeriv (hq : UCNB hΩ μ q) (w : List (Fin n)) :
    UCNB hΩ μ (fun ω ↦ (q ω).iteratedCoordDeriv w) := by
  refine ⟨(continuous_iteratedCoordDeriv w).measurable.comp hq.1, fun N ↦ ?_⟩
  rcases hq.2 (N + w.length) with ⟨C, hC⟩; exact ⟨C, by
    filter_upwards [hC] with ω hω using ((q ω).cNorm_iteratedCoordDeriv_le hΩ N w).trans hω⟩
/-- Pointwise reciprocal of a uniformly $C^N$-bounded field with an a.e. positive lower bound. -/
theorem IsUniformlyCNBounded.invOfLowerBound (hq : UCNB hΩ μ q) (hq_ne : ∀ ω (x : cl Ω), q ω x ≠ 0)
    (hlo : ∃ c₀ > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ x : cl Ω, c₀ ≤ q ω x) :
    UCNB hΩ μ (fun ω ↦ (q ω).invOfNeZero (hq_ne ω)) := by
  refine ⟨(measurable_into_smoothOnClosure_iff hΩ).mpr fun x ↦ (funext fun ω ↦ invOfNeZero_apply _ _
    x) ▸ ((continuous_apply_pt x).measurable.comp hq.1).inv, fun N ↦ ?_⟩
  rcases hq.2 (exists_cNorm_le_sup_jet hΩ N).choose with ⟨C₀, hC₀⟩; rcases hlo with ⟨c₀, hc₀, hlo'⟩
  rcases exists_cNorm_inv_bound hΩ N hc₀ C₀ with ⟨C, hC⟩
  exact ⟨C, by filter_upwards [hlo', hC₀] with ω h1 h2 using hC (q ω) (hq_ne ω) h1 h2⟩
end ClosureProps
section MeanSmooth
open SmoothOnClosure
variable {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  [IsFiniteMeasure μ] {q : 𝒳 → SOC Ω}
private lemma integrable_jet_apply (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (k : ℕ) (x : cl Ω) :
    Integrable (fun ω ↦ (q ω).jet k x) μ := by
  rcases hq.2 k with ⟨C, hC⟩; refine (integrable_const C).mono' (((continuous_eval_const x).comp
    (continuous_jet k)).comp_stronglyMeasurable
      ((stronglyMeasurable_iff_measurable hΩ).mpr hq.1)).aestronglyMeasurable ?_
  filter_upwards [hC] with ω hω using ((q ω).norm_jet_apply_le_cNorm hΩ le_rfl x).trans hω
private lemma integrable_pt_apply (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (x : cl Ω) :
    Integrable (fun ω ↦ q ω x) μ := by
  rcases hq.2 0 with ⟨C, hC⟩; refine (integrable_const C).mono'
    ((continuous_apply_pt x).measurable.comp hq.1).aestronglyMeasurable ?_
  filter_upwards [hC] with ω hω
  exact (Real.norm_eq_abs _).trans_le (((q ω).abs_apply_le_cNorm hΩ 0 x).trans hω)
private def meanJetMap (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (k : ℕ) : C(cl Ω, JetSpace n k) :=
  ⟨fun x ↦ ∫ ω, (q ω).jet k x ∂μ, by
    rcases hq.2 k with ⟨C, hC⟩
    refine continuous_of_dominated (fun x ↦ (integrable_jet_apply hΩ hq k x).aestronglyMeasurable)
      (fun x ↦ ?_) (integrable_const C) (Eventually.of_forall fun ω ↦ ((q ω).jet k).continuous)
    filter_upwards [hC] with ω hω using ((q ω).norm_jet_apply_le_cNorm hΩ le_rfl x).trans hω⟩
private lemma meanJet_zero_apply (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (x : cl Ω) :
    (∫ ω, (q ω).jet 0 x ∂μ) 0 = ∫ ω, q ω x ∂μ := by
  rw [ContinuousMultilinearMap.integral_apply (integrable_jet_apply hΩ hq 0 x)]; simp
private def meanSmoothMap (hΩ : Bd Ω) (hq : UCNB hΩ μ q) : C(cl Ω, ℝ) :=
  ⟨fun x ↦ ∫ ω, q ω x ∂μ,
    ((evalZeroJet n).comp (meanJetMap hΩ hq 0)).continuous.congr (meanJet_zero_apply hΩ hq)⟩
/-- Smooth Bochner expectation $\overline{q}(x) = \int q(\omega, x)\,d\mu(\omega)$. -/
def meanSmoothOnClosure (hΩ : Bd Ω) (hq : UCNB hΩ μ q) : SOC Ω :=
  let hTaylor : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x ↦ ∫ ω, (q ω).eval x ∂μ)
      (fun x k ↦ ∫ ω, ftaylorSeriesWithin ℝ (q ω).eval (Ωs Ω) x k ∂μ) (Ωs Ω) := by
    choose C hC using hq.2
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound Ω.isOpen (bound := fun k _ ↦ C k) ?_ ?_
      (fun k _ ↦ integrable_const (C k)) (Eventually.of_forall fun ω ↦
        ((q ω).contDiffOn_eval.of_le (m := (⊤ : ℕ∞)) (by simp)).ftaylorSeriesWithin
          Ω.isOpen.uniqueDiffOn)
    · intro x hx k _; exact (integrable_jet_apply hΩ hq k ⟨x,
        subset_closure hx⟩).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ by
          change (q ω).jet k _ = iteratedFDerivWithin ℝ k (q ω).eval (Ωs Ω) x
          rw [iteratedFDerivWithin_of_isOpen k Ω.isOpen hx, (q ω).jet_eq_iteratedFDeriv k hx])
    · filter_upwards [ae_all_iff.mpr hC] with ω hω x hx k _
      exact (norm_fderivWithin_eval_le hΩ le_rfl hx).trans (hω k)
  let hext {y : Euc n} (hy : y ∈ Ω) :
      extend Subtype.val (meanSmoothMap hΩ hq) 0 y = ∫ ω, (q ω).eval y ∂μ := by
    rw [Subtype.val_injective.extend_apply (meanSmoothMap hΩ hq) 0 ⟨y, subset_closure hy⟩]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ ((q ω).eval_of_mem hy).symm)
  { toContinuousMap := meanSmoothMap hΩ hq, jet := meanJetMap hΩ hq
    jet_zero_apply' x := meanJet_zero_apply hΩ hq x
    contDiffOn_extend' := (contDiffOn_infty.mpr fun _ ↦
      (hTaylor.of_le (by simp)).contDiffOn).congr fun _ hx ↦ hext hx
    jet_eq_iteratedFDeriv' k x hx := by
      have hnhds : extend Subtype.val (meanSmoothMap hΩ hq) 0 =ᶠ[𝓝 x]
          fun y ↦ ∫ ω, (q ω).eval y ∂μ :=
        eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ hext hy
      rw [(hnhds.iteratedFDeriv ℝ k).self_of_nhds, ← iteratedFDerivWithin_of_isOpen k Ω.isOpen hx,
        ← hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
          Ω.isOpen.uniqueDiffOn hx]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        change (q ω).jet k _ = iteratedFDerivWithin ℝ k (q ω).eval (Ωs Ω) x
        rw [iteratedFDerivWithin_of_isOpen k Ω.isOpen hx, (q ω).jet_eq_iteratedFDeriv k hx]) }
@[simp, grind =] theorem meanSmoothOnClosure_apply (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (x : cl Ω) :
    meanSmoothOnClosure hΩ hq x = ∫ ω, q ω x ∂μ := by rfl
@[simp, grind =] theorem meanSmoothOnClosure_jet (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (k : ℕ)
    (x : cl Ω) : (meanSmoothOnClosure hΩ hq).jet k x = ∫ ω, (q ω).jet k x ∂μ := by rfl
@[simp, grind =] theorem meanSmoothOnClosure_eval (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (x : Euc n) :
    (meanSmoothOnClosure hΩ hq).eval x = ∫ ω, (q ω).eval x ∂μ := by
  by_cases hx : x ∈ cl Ω <;> simp [hx, eval_of_mem_closure, eval_of_notMem_closure]
/-- Iterated coordinate differentiation of every order `w` commutes with `meanSmoothOnClosure`. -/
theorem iteratedCoordDeriv_meanSmoothOnClosure (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (w : List (Fin n)) :
    (meanSmoothOnClosure hΩ hq).iteratedCoordDeriv w =
      meanSmoothOnClosure hΩ (hq.iteratedCoordDeriv w) := by
  induction w with | nil => ext x; simp | cons i w ih =>
  ext x; rw [iteratedCoordDeriv_cons, ih, coordDeriv_apply, meanSmoothOnClosure_jet,
    ContinuousMultilinearMap.integral_apply
      (integrable_jet_apply hΩ (hq.iteratedCoordDeriv w) 1 x), meanSmoothOnClosure_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  change (((q ω).iteratedCoordDeriv w).jet 1 x) (fun _ ↦ EuclideanSpace.single i 1) = _
  rw [iteratedCoordDeriv_cons, coordDeriv_apply]
/-- On `Ω`, `TauCeti.coordinateDeriv w` commutes with `meanSmoothOnClosure`. -/
theorem coordinateDeriv_meanSmoothOnClosure_eval (hΩ : Bd Ω) (hq : UCNB hΩ μ q) (w : List (Fin n))
    {x : Euc n} (hx : x ∈ Ω) : TauCeti.coordinateDeriv w (meanSmoothOnClosure hΩ hq).eval x =
      ∫ ω, TauCeti.coordinateDeriv w (q ω).eval x ∂μ := by
  rw [← iteratedCoordDeriv_eval_of_mem w _ hx, iteratedCoordDeriv_meanSmoothOnClosure,
    meanSmoothOnClosure_eval]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ iteratedCoordDeriv_eval_of_mem w (q ω) hx)
end MeanSmooth
/-! ### Random Smooth Nonnegative Potentials and Random Smooth Positive Conductivities -/
/-- Borel measurable random potential `q` with a.e. uniform $C^N(\overline{\Omega})$ bounds. -/
@[expose] def IsUniformlyCNBoundedPotential {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) (q : 𝒳 → SNP Ω) : Prop :=
  Measurable q ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, (q ω).toSmooth.cNorm hΩ N ≤ C
local notation:max "UCNBP " hΩ:max μ:max q:max => IsUniformlyCNBoundedPotential hΩ μ q
section RandomPotential
variable {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {q : 𝒳 → SNP Ω}
theorem isUniformlyCNBoundedPotential_iff (hΩ : Bd Ω) :
    UCNBP hΩ μ q ↔ UCNB hΩ μ (fun ω ↦ (q ω).toSmooth) := and_congr_left'
  SmoothNonnegPotential.isClosedEmbedding_toSmooth.measurableEmbedding.measurable_comp_iff.symm
theorem IsUniformlyCNBoundedPotential.toSmooth {hΩ : Bd Ω} (hq : UCNBP hΩ μ q) :
    UCNB hΩ μ (fun ω ↦ (q ω).toSmooth) := (isUniformlyCNBoundedPotential_iff hΩ).mp hq
/-- Deterministic nonnegative smooth potentials are uniformly $C^N$-bounded. -/
theorem IsUniformlyCNBoundedPotential.const (hΩ : Bd Ω) (μ : Measure 𝒳) (q₀ : SNP Ω) :
    UCNBP hΩ μ (fun _ ↦ q₀) := (isUniformlyCNBoundedPotential_iff hΩ).mpr (.const hΩ μ q₀.toSmooth)
/-- Smooth expectation $\overline{q} = \mathbb{E} q \in \mathcal{Q}_+^\infty(\Omega)$. -/
def meanSmoothNonnegPotential [IsProbabilityMeasure μ] (hΩ : Bd Ω) (hq : UCNBP hΩ μ q) : SNP Ω :=
  ⟨meanSmoothOnClosure hΩ hq.toSmooth, fun x ↦ integral_nonneg fun ω ↦ (q ω).apply_nonneg x⟩
@[simp, grind =] theorem meanSmoothNonnegPotential_toSmooth [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hq : UCNBP hΩ μ q) :
    (meanSmoothNonnegPotential hΩ hq).toSmooth = meanSmoothOnClosure hΩ hq.toSmooth := by rfl
@[simp, grind =] theorem meanSmoothNonnegPotential_apply [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hq : UCNBP hΩ μ q) (x : cl Ω) : meanSmoothNonnegPotential hΩ hq x = ∫ ω, q ω x ∂μ := by rfl
theorem meanSmoothNonnegPotential_eval [IsProbabilityMeasure μ] (hΩ : Bd Ω) (hq : UCNBP hΩ μ q)
    (x : Euc n) : (meanSmoothNonnegPotential hΩ hq).eval x = ∫ ω, (q ω).eval x ∂μ :=
  meanSmoothOnClosure_eval hΩ hq.toSmooth x
/-- Spatial differentiation of arbitrary order commutes with `meanSmoothNonnegPotential` on `Ω`. -/
theorem coordinateDeriv_meanSmoothNonnegPotential_eval [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hq : UCNBP hΩ μ q) (w : List (Fin n)) {x : Euc n} (hx : x ∈ Ω) :
    TauCeti.coordinateDeriv w (meanSmoothNonnegPotential hΩ hq).eval x =
      ∫ ω, TauCeti.coordinateDeriv w (q ω).eval x ∂μ :=
  coordinateDeriv_meanSmoothOnClosure_eval hΩ hq.toSmooth w hx
end RandomPotential
/-- Borel measurable random conductivity `γ` with a.e. uniform $C^N$ and positive lower bounds. -/
@[expose] def IsUniformlyBoundedConductivity {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) (γ : 𝒳 → SPC Ω) : Prop :=
  Measurable γ ∧ (∀ N : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, (γ ω).toSmooth.cNorm hΩ N ≤ C) ∧
    ∃ c₀ > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ x : cl Ω, c₀ ≤ γ ω x
local notation:max "UBC " hΩ:max μ:max γ:max => IsUniformlyBoundedConductivity hΩ μ γ
section RandomConductivity
variable {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {γ : 𝒳 → SPC Ω}
theorem isUniformlyBoundedConductivity_iff (hΩ : Bd Ω) : UBC hΩ μ γ ↔ Measurable γ ∧
    (∀ N : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, (γ ω).toSmooth.cNorm hΩ N ≤ C) ∧
    ∃ c₀ > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ x : cl Ω, c₀ ≤ γ ω x := Iff.rfl
theorem IsUniformlyBoundedConductivity.toSmooth {hΩ : Bd Ω} (hγ : UBC hΩ μ γ) :
    UCNB hΩ μ (fun ω ↦ (γ ω).toSmooth) :=
  ⟨SmoothPosConductivity.continuous_toSmooth.measurable.comp hγ.1, hγ.2.1⟩
/-- Deterministic smooth positive conductivities satisfy `IsUniformlyBoundedConductivity`. -/
theorem IsUniformlyBoundedConductivity.const (hΩ : Bd Ω) (μ : Measure 𝒳) (γ₀ : SPC Ω) :
    UBC hΩ μ (fun _ ↦ γ₀) := let ⟨c₀, hc₀, hle⟩ := γ₀.exists_pos_lower
  ⟨measurable_const, fun N ↦ ⟨γ₀.toSmooth.cNorm hΩ N, Eventually.of_forall fun _ ↦ le_rfl⟩,
    c₀, hc₀, Eventually.of_forall fun _ ↦ hle⟩
/-- Pointwise reciprocal $a(\omega) = \gamma(\omega)^{-1}$ preserves uniform conductivity bounds. -/
theorem IsUniformlyBoundedConductivity.invOfIsBounded {hΩ : Bd Ω} (hγ : UBC hΩ μ γ) :
    UBC hΩ μ (fun ω ↦ (γ ω).invOfIsBounded hΩ) := by
  have hinv_cn := hγ.toSmooth.invOfLowerBound (fun ω ↦ (γ ω).apply_ne_zero) hγ.2.2
  have hm := (SmoothPosConductivity.isOpenEmbedding_toSmooth_of_isBounded
    hΩ).measurableEmbedding.measurable_comp_iff.mp <|
      (funext fun ω ↦ (SmoothPosConductivity.invOfIsBounded_toSmooth hΩ (γ ω)).symm) ▸ hinv_cn.1
  rcases hγ.2.1 0 with ⟨C, hC⟩; refine ⟨hm, hinv_cn.2, (max 1 C)⁻¹, by positivity, ?_⟩
  filter_upwards [hC] with ω hω x; rw [SmoothPosConductivity.invOfIsBounded_apply]
  exact inv_anti₀ ((γ ω).apply_pos x) <| ((le_abs_self _).trans
    ((γ ω).toSmooth.abs_apply_le_cNorm hΩ 0 x)).trans (hω.trans (le_max_right 1 C))
/-- Expected reciprocal conductivity $m = \mathbb{E}(\gamma^{-1}) \in \mathcal{G}_+^\infty$. -/
def meanInvConductivity [IsProbabilityMeasure μ] (hΩ : Bd Ω) (hγ : UBC hΩ μ γ) : SPC Ω :=
  ⟨meanSmoothOnClosure hΩ hγ.invOfIsBounded.toSmooth, by
    rcases hγ.invOfIsBounded.2.2 with ⟨c₀, hc₀, hlo⟩; refine ⟨c₀, hc₀, fun x ↦ ?_⟩
    rw [← (by simp : ∫ _ : 𝒳, c₀ ∂μ = c₀), meanSmoothOnClosure_apply]
    exact integral_mono_ae (integrable_const c₀)
      (integrable_pt_apply hΩ hγ.invOfIsBounded.toSmooth x)
      (by filter_upwards [hlo] with ω hω using hω x)⟩
@[simp, grind =] theorem meanInvConductivity_toSmooth [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hγ : UBC hΩ μ γ) : (meanInvConductivity hΩ hγ).toSmooth =
      meanSmoothOnClosure hΩ hγ.invOfIsBounded.toSmooth := by rfl
@[simp, grind =] theorem meanInvConductivity_apply [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hγ : UBC hΩ μ γ) (x : cl Ω) : meanInvConductivity hΩ hγ x = ∫ ω, (γ ω x)⁻¹ ∂μ := by
  change meanSmoothOnClosure hΩ hγ.invOfIsBounded.toSmooth x = _; simp
theorem meanInvConductivity_eval_of_mem [IsProbabilityMeasure μ] (hΩ : Bd Ω) (hγ : UBC hΩ μ γ)
    {x : Euc n} (hx : x ∈ Ω) : (meanInvConductivity hΩ hγ).eval x = ∫ ω, ((γ ω).eval x)⁻¹ ∂μ := by
  rw [SmoothPosConductivity.eval_of_mem _ hx, meanInvConductivity_apply]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    congrArg Inv.inv (SmoothPosConductivity.eval_of_mem (γ ω) hx).symm)
/-- Spatial differentiation of arbitrary order commutes with `meanInvConductivity` on `Ω`. -/
theorem coordinateDeriv_meanInvConductivity_eval [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hγ : UBC hΩ μ γ) (w : List (Fin n)) {x : Euc n} (hx : x ∈ Ω) :
    TauCeti.coordinateDeriv w (meanInvConductivity hΩ hγ).eval x =
      ∫ ω, TauCeti.coordinateDeriv w ((γ ω).invOfIsBounded hΩ).eval x ∂μ := by
  have heqL : (meanInvConductivity hΩ hγ).eval =ᶠ[𝓝 x] (meanInvConductivity hΩ hγ).toSmooth.eval :=
    eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦
      (meanInvConductivity hΩ hγ).eval_eq_toSmooth_eval_on (subset_closure hy)
  rw [(heqL.coordinateDeriv w).self_of_nhds, meanInvConductivity_toSmooth,
    coordinateDeriv_meanSmoothOnClosure_eval hΩ hγ.invOfIsBounded.toSmooth w hx]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have heqR : ((γ ω).invOfIsBounded hΩ).toSmooth.eval =ᶠ[𝓝 x] ((γ ω).invOfIsBounded hΩ).eval :=
    eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦
      (((γ ω).invOfIsBounded hΩ).eval_eq_toSmooth_eval_on (subset_closure hy)).symm
  exact (heqR.coordinateDeriv w).self_of_nhds
/-- Harmonic-mean conductivity $\gamma_h = m^{-1} \in \mathcal{G}_+^\infty(\Omega)$. -/
@[expose] def harmonicMeanConductivity [IsProbabilityMeasure μ] (hΩ : Bd Ω) (hγ : UBC hΩ μ γ) :
    SPC Ω := (meanInvConductivity hΩ hγ).invOfIsBounded hΩ
theorem harmonicMeanConductivity_def [IsProbabilityMeasure μ] (hΩ : Bd Ω) (hγ : UBC hΩ μ γ) :
    harmonicMeanConductivity hΩ hγ = (meanInvConductivity hΩ hγ).invOfIsBounded hΩ := by rfl
@[simp, grind =] theorem harmonicMeanConductivity_apply [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hγ : UBC hΩ μ γ) (x : cl Ω) : harmonicMeanConductivity hΩ hγ x = (∫ ω, (γ ω x)⁻¹ ∂μ)⁻¹ := by
  simp [harmonicMeanConductivity]
@[simp] theorem invOfIsBounded_harmonicMeanConductivity [IsProbabilityMeasure μ] (hΩ : Bd Ω)
    (hγ : UBC hΩ μ γ) :
    (harmonicMeanConductivity hΩ hγ).invOfIsBounded hΩ = meanInvConductivity hΩ hγ :=
  SmoothPosConductivity.invOfIsBounded_invOfIsBounded hΩ (meanInvConductivity hΩ hγ)
end RandomConductivity
end Papers.arxiv_2605_20004
