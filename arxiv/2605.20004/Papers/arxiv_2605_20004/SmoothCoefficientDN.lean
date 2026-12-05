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
public import Papers.arxiv_2605_20004.CoefficientClasses
public import Papers.arxiv_2605_20004.DirichletToNeumann
/-!
# Smooth-Coefficient Dirichlet-to-Neumann Maps and Fréchet Continuity

Dirichlet-to-Neumann maps $\Lambda_q$ on $\mathcal{Q}_+^\infty(\Omega)$ and $\Lambda_\gamma$ on
$\mathcal{G}_+^\infty(\Omega)$, positive homogeneity, Alessandrini's identities, variational energy
identities, and operator-norm Fréchet continuity in Lean with standard axioms for Cătălin I.
Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`).

## Main declarations
* `SmoothNonnegPotential.{stronglyMeasurable_iff_measurable, harmonicLift, dnMap,
  dnMap_apply_eq_energy, dnMap_symm, dnMap_self_nonneg, dnMap_sub_apply, continuous_dnMap,
  continuous_dnMap_apply}`.
* `SmoothPosConductivity.{stronglyMeasurable_iff_measurable, harmonicLift, dnMap,
  dnMap_apply_eq_energy, dnMap_symm, dnMap_self_nonneg, harmonicLift_posSMul, dnMap_posSMul,
  dnMap_sub_apply, continuous_dnMap, continuous_dnMap_apply}`.

## Source correspondence
* `\label{sec:Schrodinger-setup}`, `\label{eq:Alessandrini-q}`: `SmoothNonnegPotential.dnMap`,
  `SmoothNonnegPotential.dnMap_sub_apply`, `SmoothNonnegPotential.continuous_dnMap`.
* `\label{app:conductivity-DN-counterexamples}`, `\label{eq:Alessandrini-gamma}`:
  `SmoothPosConductivity.dnMap`, `SmoothPosConductivity.dnMap_posSMul`,
  `SmoothPosConductivity.dnMap_sub_apply`, `SmoothPosConductivity.continuous_dnMap`.

## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric
open Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal Topology
local notation:max "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Bd " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "cl " Ω:max => closure (SetLike.coe Ω)

private lemma toReal_eLpNorm_top_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ x ∂μ, |f x| ≤ B) :
    (eLpNorm f ⊤ μ).toReal ≤ B := by
  have he : eLpNorm f ⊤ μ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hf]; exact eLpNormEssSup_le_of_ae_eNorm_bound (h.mono fun _ hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hB)
private lemma toReal_eLpNorm_eval_le_cNorm {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    (r : SmoothOnClosure Ω) : (eLpNorm r.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ r.cNorm hΩ 0 :=
  toReal_eLpNorm_top_le_of_ae_abs_le (r.memLp_top_eval hΩ volume).aestronglyMeasurable
    (r.cNorm_nonneg hΩ 0) ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      rw [r.eval_of_mem hx]; exact r.abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩)
private lemma toReal_eLpNorm_sub_eval_le {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    (r₁ r₂ : SmoothOnClosure Ω) :
    (eLpNorm (r₁.eval - r₂.eval) ⊤ (volume.restrict ↑Ω)).toReal ≤ (r₁ - r₂).cNorm hΩ 0 :=
  toReal_eLpNorm_top_le_of_ae_abs_le ((r₁.memLp_top_eval hΩ volume).sub
    (r₂.memLp_top_eval hΩ volume)).aestronglyMeasurable ((r₁ - r₂).cNorm_nonneg hΩ 0)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      change |r₁.eval x - r₂.eval x| ≤ _; rw [r₁.eval_of_mem hx, r₂.eval_of_mem hx, ← r₁.sub_apply]
      exact (r₁ - r₂).abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩)
private lemma continuousAt_of_nonneg_dist {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] (x₀ : X) (d : X → ℝ) (K : ℝ) {F : X → E} (hd_cont : Continuous d)
    (hd0 : d x₀ = 0) (hd_nn : ∀ x, 0 ≤ d x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ x, d x ≤ r₀ → ‖F x - F x₀‖ ≤ d x * K) : ContinuousAt F x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hK1 : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right K 1)
  let δ : ℝ := min r₀ (ε / (2 * max K 1))
  have hδ : 0 < δ := lt_min hr₀ (div_pos hε (by positivity))
  filter_upwards [(isOpen_lt hd_cont continuous_const).mem_nhds
    (show d x₀ < δ by rw [hd0]; exact hδ)] with x hdx
  rw [dist_eq_norm]
  calc ‖F x - F x₀‖ ≤ d x * max K 1 := (hbound x (hdx.le.trans (min_le_left _ _))).trans
          (mul_le_mul_of_nonneg_left (le_max_left K 1) (hd_nn x))
    _ < (ε / (2 * max K 1)) * max K 1 :=
        mul_lt_mul_of_pos_right (hdx.trans_le (min_le_right _ _)) hK1
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε
private lemma opNorm₂_le_of_abs_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] StrongDual ℝ X) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f g : X, |B f g| ≤ M * ‖f‖ * ‖g‖) : ‖B‖ ≤ M :=
  opNorm_le_bound B hM fun f ↦ opNorm_le_bound (B f) (mul_nonneg hM (norm_nonneg f)) fun g ↦
    (Real.norm_eq_abs _).trans_le (h f g)

namespace SmoothNonnegPotential
/-- Strong and Borel measurability into `SmoothNonnegPotential Ω` agree on bounded `Ω`. -/
theorem stronglyMeasurable_iff_measurable {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω) {𝒳 : Type*}
    [MeasurableSpace 𝒳] {q : 𝒳 → SmoothNonnegPotential Ω} : StronglyMeasurable q ↔ Measurable q :=
  let _ := polishSpace_of_isBounded hΩ; _root_.stronglyMeasurable_iff_measurable
section DN
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
/-- Smooth-potential Schrödinger harmonic lift $u_{q, f} \in W^{1,2}(\Omega)$. -/
def harmonicLift (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω) :
    BoundaryTraceSpace Ω →L[ℝ] W1p volume Ω 2 :=
  schrodingerHarmonicLift hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q.eval_nonneg)
@[simp, grind =] theorem boundaryTraceL_harmonicLift (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω)
    (f : BoundaryTraceSpace Ω) : boundaryTraceL Ω (q.harmonicLift hΩ f) = f :=
  boundaryTraceL_schrodingerHarmonicLift hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q.eval_nonneg) f
/-- Weak Schrödinger orthogonality $\mathcal{E}_q(u_{q, f}, v) = 0$ on $W_0^{1,2}(\Omega)$. -/
theorem harmonicLift_weak_eq_zero (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω)
    (f : BoundaryTraceSpace Ω) (v : W1p0 volume Ω 2) : schrodingerEnergyFormL (Ω := Ω)
      (q.memLp_top_eval_of_isBounded hΩ volume) (q.harmonicLift hΩ f) (v : W1p volume Ω 2) = 0 :=
  schrodingerHarmonicLift_weak_eq_zero hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q.eval_nonneg) f v
/-- Smooth-potential Schrödinger Dirichlet-to-Neumann map $\Lambda_q$. -/
def dnMap (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω) :
    BoundaryTraceSpace Ω →L[ℝ] StrongDual ℝ (BoundaryTraceSpace Ω) :=
  schrodingerDN hΩ (q.memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall q.eval_nonneg)
theorem dnMap_eq_schrodingerDN (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω) : q.dnMap hΩ =
    schrodingerDN hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
      (Eventually.of_forall q.eval_nonneg) := by rfl
/-- Energy evaluation $\langle \Lambda_q f, g \rangle = \mathcal{E}_q(u_{q, f}, u_{q, g})$. -/
theorem dnMap_apply_eq_energy (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω)
    (f g : BoundaryTraceSpace Ω) : q.dnMap hΩ f g = schrodingerEnergyFormL (Ω := Ω)
      (q.memLp_top_eval_of_isBounded hΩ volume) (q.harmonicLift hΩ f) (q.harmonicLift hΩ g) :=
  schrodingerDN_apply_eq_energy hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q.eval_nonneg) f g
/-- Symmetry $\langle \Lambda_q f, g \rangle = \langle \Lambda_q g, f \rangle$. -/
theorem dnMap_symm (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω) (f g : BoundaryTraceSpace Ω) :
    q.dnMap hΩ f g = q.dnMap hΩ g f := schrodingerDN_symm hΩ
      (q.memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall q.eval_nonneg) f g
/-- Nonnegativity $\langle \Lambda_q f, f \rangle \ge 0$ on $\mathcal{Q}_+^\infty(\Omega)$. -/
theorem dnMap_self_nonneg (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω) (f : BoundaryTraceSpace Ω) :
    0 ≤ q.dnMap hΩ f f := schrodingerDN_self_nonneg hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
      (Eventually.of_forall q.eval_nonneg) f
/-- **Alessandrini's identity on $\mathcal{Q}_+^\infty(\Omega)$**. -/
theorem dnMap_sub_apply (hΩ : Bd Ω) (q₁ q₂ : SmoothNonnegPotential Ω)
    (f g : BoundaryTraceSpace Ω) : (q₁.dnMap hΩ - q₂.dnMap hΩ) f g =
      ∫ x in Ω, (q₁.eval x - q₂.eval x) * W1p.value (q₁.harmonicLift hΩ f) x *
        W1p.value (q₂.harmonicLift hΩ g) x :=
  schrodingerDN_sub_apply hΩ (q₁.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q₁.eval_nonneg) (q₂.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q₂.eval_nonneg) f g
/-- Variational energy defect identity for `SmoothNonnegPotential.dnMap`. -/
theorem energy_self_sub_dnMap_eq (hΩ : Bd Ω) (q : SmoothNonnegPotential Ω)
    {u : W1p volume Ω 2} {f : BoundaryTraceSpace Ω} (htr : boundaryTraceL Ω u = f) :
    schrodingerEnergyFormL (Ω := Ω) (q.memLp_top_eval_of_isBounded hΩ volume) u u -
      q.dnMap hΩ f f = schrodingerEnergyFormL (Ω := Ω) (q.memLp_top_eval_of_isBounded hΩ volume)
        (u - q.harmonicLift hΩ f) (u - q.harmonicLift hΩ f) := by
  rw [dnMap_apply_eq_energy]; exact schrodingerEnergyFormL_self_sub_harmonicLift_eq hΩ
    (q.memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall q.eval_nonneg) htr
private lemma norm_dnMap_sub_le (hΩ : Bd Ω)
    (q q₀ : SmoothNonnegPotential Ω) {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hsub : (eLpNorm (q.eval - q₀.eval) ⊤ (volume.restrict ↑Ω)).toReal ≤ D)
    (hlift : ∀ f : BoundaryTraceSpace Ω, ‖q.harmonicLift hΩ f‖ ≤ L * ‖f‖) :
    ‖q.dnMap hΩ - q₀.dnMap hΩ‖ ≤ D * L * ‖q₀.harmonicLift hΩ‖ := by
  refine opNorm₂_le_of_abs_le _ (mul_nonneg (mul_nonneg hD hL) (norm_nonneg _)) fun f g ↦ ?_
  have h1 := abs_schrodingerDN_sub_apply_le hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q.eval_nonneg) (q₀.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q₀.eval_nonneg) f g
  exact h1.trans <| (mul_le_mul (mul_le_mul hsub (hlift f) (norm_nonneg _) hD)
    ((q₀.harmonicLift hΩ).le_opNorm g) (norm_nonneg _)
    (mul_nonneg hD (mul_nonneg hL (norm_nonneg f)))).trans_eq (by ring)

/-- Uniform operator-norm bound on `SmoothNonnegPotential.dnMap` under a fixed $L^\infty$ bound.
-/
theorem exists_norm_dnMap_le_of_eLpNorm_le (hΩ : Bd Ω) (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ q : SmoothNonnegPotential Ω, (eLpNorm q.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C →
      ‖q.dnMap hΩ‖ ≤ K := by
  obtain ⟨c, hc, hlift⟩ := norm_schrodingerHarmonicLift_le hΩ
  let q₀ : SmoothNonnegPotential Ω := 0
  let C₀ := max 0 C
  have hC₀_nn : 0 ≤ C₀ := le_max_left 0 C
  have hL_nn : 0 ≤ 1 + (1 + C₀) / c := by positivity
  refine ⟨‖q₀.dnMap hΩ‖ + C₀ * (1 + (1 + C₀) / c) * ‖q₀.harmonicLift hΩ‖,
    add_nonneg (norm_nonneg (q₀.dnMap hΩ)) (by positivity), fun q hC ↦ ?_⟩
  have hC0 : (eLpNorm q.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C₀ := hC.trans (le_max_right 0 C)
  have h0ev : q₀.eval = fun _ ↦ 0 := funext fun x ↦ by
    rw [eval_eq_toSmooth_eval, zero_toSmooth]
    by_cases hx : x ∈ cl Ω
    · simp [hx]
    · exact SmoothOnClosure.eval_of_notMem_closure _ hx
  have hsub : (eLpNorm (q.eval - q₀.eval) ⊤ (volume.restrict ↑Ω)).toReal ≤ C₀ := by
    rwa [show q.eval - q₀.eval = q.eval from funext fun x ↦ by rw [Pi.sub_apply, h0ev, sub_zero]]
  have hd : ‖q.dnMap hΩ - q₀.dnMap hΩ‖ ≤ C₀ * (1 + (1 + C₀) / c) * ‖q₀.harmonicLift hΩ‖ :=
    norm_dnMap_sub_le hΩ q q₀ hC₀_nn hL_nn hsub fun f ↦
      (hlift (q.memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall q.eval_nonneg)
        f).trans <| mul_le_mul_of_nonneg_right
          (add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right hC0 1) hc.le) 1)
          (norm_nonneg f)
  calc ‖q.dnMap hΩ‖
      = ‖q₀.dnMap hΩ + (q.dnMap hΩ - q₀.dnMap hΩ)‖ := by rw [add_sub_cancel]
    _ ≤ ‖q₀.dnMap hΩ‖ + ‖q.dnMap hΩ - q₀.dnMap hΩ‖ :=
        norm_add_le (q₀.dnMap hΩ) (q.dnMap hΩ - q₀.dnMap hΩ)
    _ ≤ ‖q₀.dnMap hΩ‖ + C₀ * (1 + (1 + C₀) / c) * ‖q₀.harmonicLift hΩ‖ :=
        add_le_add_right hd _
/-- Operator-norm Fréchet continuity of $q \mapsto \Lambda_q$ on $\mathcal{Q}_+^\infty(\Omega)$. -/
theorem continuous_dnMap (hΩ : Bd Ω) : Continuous (dnMap (Ω := Ω) hΩ) := by
  rw [continuous_iff_continuousAt]; intro q₀
  obtain ⟨c, hc, hlift⟩ := norm_schrodingerHarmonicLift_le hΩ
  have h0_nn := q₀.toSmooth.cNorm_nonneg hΩ 0
  let d : SmoothNonnegPotential Ω → ℝ := fun q ↦ (q.toSmooth - q₀.toSmooth).cNorm hΩ 0
  let L₁ : ℝ := 1 + (1 + (q₀.toSmooth.cNorm hΩ 0 + 1)) / c; have hL₁ : 0 ≤ L₁ := by positivity
  refine continuousAt_of_nonneg_dist (F := dnMap hΩ) q₀ d (L₁ * ‖q₀.harmonicLift hΩ‖)
    ((SmoothOnClosure.continuous_cNorm hΩ 0).comp (continuous_toSmooth.sub continuous_const))
    (by simpa [d, sub_self] using SmoothOnClosure.cNorm_smul hΩ 0 (0 : ℝ) q₀.toSmooth)
    (fun q ↦ (q.toSmooth - q₀.toSmooth).cNorm_nonneg hΩ 0) one_pos fun q hdq1 ↦ ?_
  have hd_nn : 0 ≤ d q := (q.toSmooth - q₀.toSmooth).cNorm_nonneg hΩ 0
  refine opNorm₂_le_of_abs_le _ (mul_nonneg hd_nn (mul_nonneg hL₁ (norm_nonneg _))) fun f g ↦ ?_
  have hq_linf : (eLpNorm q.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ q₀.toSmooth.cNorm hΩ 0 + 1 := by
    have h1 := (by abel : q₀.toSmooth + (q.toSmooth - q₀.toSmooth) = q.toSmooth) ▸
      q₀.toSmooth.cNorm_add_le hΩ 0 (q.toSmooth - q₀.toSmooth)
    rw [eval_eq_toSmooth_eval]
    exact (toReal_eLpNorm_eval_le_cNorm hΩ q.toSmooth).trans (by dsimp [d] at hdq1; linarith)
  have hsub : (eLpNorm (q.eval - q₀.eval) ⊤ (volume.restrict ↑Ω)).toReal ≤ d q := by
    simpa [eval_eq_toSmooth_eval] using toReal_eLpNorm_sub_eval_le hΩ q.toSmooth q₀.toSmooth
  have hl_f : ‖q.harmonicLift hΩ f‖ ≤ L₁ * ‖f‖ :=
    (hlift (q.memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall q.eval_nonneg) f).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right hq_linf 1) hc.le) 1)
        (norm_nonneg f))
  exact (abs_schrodingerDN_sub_apply_le hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q.eval_nonneg) (q₀.memLp_top_eval_of_isBounded hΩ volume)
    (Eventually.of_forall q₀.eval_nonneg) f g).trans <|
      (mul_le_mul (mul_le_mul hsub hl_f (norm_nonneg _) hd_nn)
        ((q₀.harmonicLift hΩ).le_opNorm g) (norm_nonneg _)
        (mul_nonneg hd_nn (mul_nonneg hL₁ (norm_nonneg f)))).trans_eq (by ring)
/-- Fréchet continuity of $q \mapsto \langle \Lambda_q f, g \rangle$. -/
theorem continuous_dnMap_apply (hΩ : Bd Ω) (f g : BoundaryTraceSpace Ω) :
    Continuous fun q : SmoothNonnegPotential Ω ↦ q.dnMap hΩ f g :=
  (((ContinuousLinearMap.apply ℝ ℝ g).comp (ContinuousLinearMap.apply ℝ _ f)).continuous).comp
    (continuous_dnMap hΩ)
end DN
end SmoothNonnegPotential

namespace SmoothPosConductivity
/-- Strong and Borel measurability into `SmoothPosConductivity Ω` agree on bounded `Ω`. -/
theorem stronglyMeasurable_iff_measurable {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω) {𝒳 : Type*}
    [MeasurableSpace 𝒳] {γ : 𝒳 → SmoothPosConductivity Ω} : StronglyMeasurable γ ↔ Measurable γ :=
  let _ := polishSpace_of_isBounded hΩ; _root_.stronglyMeasurable_iff_measurable
private lemma energy_posSMul_eq {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω) {α : ℝ} (hα : 0 < α)
    (γ : SmoothPosConductivity Ω) (u v : W1p volume Ω 2) :
    conductivityEnergyFormL (Ω := Ω) ((γ.posSMul hα).memLp_top_eval_of_isBounded hΩ volume) u v =
      α * conductivityEnergyFormL (Ω := Ω) (γ.memLp_top_eval_of_isBounded hΩ volume) u v := by
  rw [conductivityEnergyFormL_apply, conductivityEnergyFormL_apply, ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
    dsimp only; rw [(γ.posSMul hα).eval_of_mem hx, γ.eval_of_mem hx, posSMul_apply, mul_assoc])
section DN
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
/-- Smooth-conductivity harmonic lift $u_{\gamma, f} \in W^{1,2}(\Omega)$. -/
def harmonicLift (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω) :
    BoundaryTraceSpace Ω →L[ℝ] W1p volume Ω 2 :=
  conductivityHarmonicLift hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
    γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume)
@[simp, grind =] theorem boundaryTraceL_harmonicLift (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω)
    (f : BoundaryTraceSpace Ω) : boundaryTraceL Ω (γ.harmonicLift hΩ f) = f :=
  boundaryTraceL_conductivityHarmonicLift hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
    γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume) f
/-- Weak conductivity orthogonality $\mathcal{E}_\gamma(u_{\gamma, f}, v) = 0$ on
$W_0^{1,2}(\Omega)$. -/
theorem harmonicLift_weak_eq_zero (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω)
    (f : BoundaryTraceSpace Ω) (v : W1p0 volume Ω 2) : conductivityEnergyFormL (Ω := Ω)
      (γ.memLp_top_eval_of_isBounded hΩ volume) (γ.harmonicLift hΩ f) (v : W1p volume Ω 2) = 0 :=
  conductivityHarmonicLift_weak_eq_zero hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
    γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume) f v
private lemma harmonicLift_eq_of_lower (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hlo : ∀ᵐ x ∂volume.restrict ↑Ω, c₀ ≤ γ.eval x) (f : BoundaryTraceSpace Ω) :
    γ.harmonicLift hΩ f =
      conductivityHarmonicLift hΩ (γ.memLp_top_eval_of_isBounded hΩ volume) hc₀ hlo f :=
  eq_conductivityHarmonicLift_of_weak_eq_zero hΩ (γ.memLp_top_eval_of_isBounded hΩ volume) hc₀ hlo
    (γ.boundaryTraceL_harmonicLift hΩ f) (γ.harmonicLift_weak_eq_zero hΩ f)
/-- Smooth-conductivity Dirichlet-to-Neumann map $\Lambda_\gamma$. -/
def dnMap (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω) :
    BoundaryTraceSpace Ω →L[ℝ] StrongDual ℝ (BoundaryTraceSpace Ω) :=
  conductivityDN hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
    γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume)
/-- Energy evaluation $\langle \Lambda_\gamma f, g \rangle =
\mathcal{E}_\gamma(u_{\gamma, f}, u_{\gamma, g})$. -/
theorem dnMap_apply_eq_energy (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω)
    (f g : BoundaryTraceSpace Ω) : γ.dnMap hΩ f g = conductivityEnergyFormL (Ω := Ω)
      (γ.memLp_top_eval_of_isBounded hΩ volume) (γ.harmonicLift hΩ f) (γ.harmonicLift hΩ g) :=
  conductivityDN_apply_eq_energy hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
    γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume) f g
/-- Symmetry $\langle \Lambda_\gamma f, g \rangle = \langle \Lambda_\gamma g, f \rangle$. -/
theorem dnMap_symm (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω) (f g : BoundaryTraceSpace Ω) :
    γ.dnMap hΩ f g = γ.dnMap hΩ g f := conductivityDN_symm hΩ
      (γ.memLp_top_eval_of_isBounded hΩ volume) γ.exists_pos_lower.choose_spec.1
      (γ.ae_lower_eval volume) f g
/-- Nonnegativity $\langle \Lambda_\gamma f, f \rangle \ge 0$ on $\mathcal{G}_+^\infty(\Omega)$. -/
theorem dnMap_self_nonneg (hΩ : Bd Ω) (γ : SmoothPosConductivity Ω) (f : BoundaryTraceSpace Ω) :
    0 ≤ γ.dnMap hΩ f f := conductivityDN_self_nonneg hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
      γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume) f
/-- Positive scalar invariance $u_{\alpha \gamma, f} = u_{\gamma, f}$ of `harmonicLift`. -/
@[simp] theorem harmonicLift_posSMul (hΩ : Bd Ω) {α : ℝ} (hα : 0 < α)
    (γ : SmoothPosConductivity Ω) : (γ.posSMul hα).harmonicLift hΩ = γ.harmonicLift hΩ := by
  ext1 f; symm; refine eq_conductivityHarmonicLift_of_weak_eq_zero hΩ
    ((γ.posSMul hα).memLp_top_eval_of_isBounded hΩ volume)
    (γ.posSMul hα).exists_pos_lower.choose_spec.1 ((γ.posSMul hα).ae_lower_eval volume)
    (γ.boundaryTraceL_harmonicLift hΩ f) fun v ↦ ?_
  rw [energy_posSMul_eq hΩ hα γ, γ.harmonicLift_weak_eq_zero hΩ f v, mul_zero]
/-- Positive scalar homogeneity $\Lambda_{\alpha \gamma} = \alpha \Lambda_\gamma$ for
$\alpha > 0$. -/
theorem dnMap_posSMul (hΩ : Bd Ω) {α : ℝ} (hα : 0 < α) (γ : SmoothPosConductivity Ω) :
    (γ.posSMul hα).dnMap hΩ = α • γ.dnMap hΩ := by
  ext f g; simp only [dnMap_apply_eq_energy, smul_apply, smul_eq_mul, harmonicLift_posSMul hΩ hα γ,
    energy_posSMul_eq hΩ hα γ]
/-- **Alessandrini's identity on $\mathcal{G}_+^\infty(\Omega)$**. -/
theorem dnMap_sub_apply (hΩ : Bd Ω) (γ₁ γ₂ : SmoothPosConductivity Ω)
    (f g : BoundaryTraceSpace Ω) : (γ₁.dnMap hΩ - γ₂.dnMap hΩ) f g =
      ∫ x in Ω, (γ₁.eval x - γ₂.eval x) *
        (W1p.gradient (γ₁.harmonicLift hΩ f) x ⬝ᵥ W1p.gradient (γ₂.harmonicLift hΩ g) x) :=
  conductivityDN_sub_apply hΩ (γ₁.memLp_top_eval_of_isBounded hΩ volume)
    γ₁.exists_pos_lower.choose_spec.1 (γ₁.ae_lower_eval volume)
    (γ₂.memLp_top_eval_of_isBounded hΩ volume) γ₂.exists_pos_lower.choose_spec.1
    (γ₂.ae_lower_eval volume) f g
/-- Operator-norm Fréchet continuity of $\gamma \mapsto \Lambda_\gamma$ on
$\mathcal{G}_+^\infty(\Omega)$. -/
theorem continuous_dnMap (hΩ : Bd Ω) : Continuous (dnMap (Ω := Ω) hΩ) := by
  rw [continuous_iff_continuousAt]; intro γ₀
  obtain ⟨c, hc, hlift⟩ := norm_conductivityHarmonicLift_le hΩ
  let c₀ : ℝ := γ₀.exists_pos_lower.choose; have hc₀ : 0 < c₀ := γ₀.exists_pos_lower.choose_spec.1
  have hγ₀_lo : ∀ y : cl Ω, c₀ ≤ γ₀ y := γ₀.exists_pos_lower.choose_spec.2
  have h0_nn := γ₀.toSmooth.cNorm_nonneg hΩ 0
  let d : SmoothPosConductivity Ω → ℝ := fun γ ↦ (γ.toSmooth - γ₀.toSmooth).cNorm hΩ 0
  let M₀ : ℝ := γ₀.toSmooth.cNorm hΩ 0 + c₀ / 2
  let L₁ : ℝ := 1 + M₀ / ((c₀ / 2) * c); have hL₁ : 0 ≤ L₁ := by positivity
  refine continuousAt_of_nonneg_dist (F := dnMap hΩ) γ₀ d (L₁ * ‖γ₀.harmonicLift hΩ‖)
    ((SmoothOnClosure.continuous_cNorm hΩ 0).comp (continuous_toSmooth.sub continuous_const))
    (by simpa [d, sub_self] using SmoothOnClosure.cNorm_smul hΩ 0 (0 : ℝ) γ₀.toSmooth)
    (fun γ ↦ (γ.toSmooth - γ₀.toSmooth).cNorm_nonneg hΩ 0) (half_pos hc₀) fun γ hdγ_c ↦ ?_
  have hd_nn : 0 ≤ d γ := (γ.toSmooth - γ₀.toSmooth).cNorm_nonneg hΩ 0
  have hγ_lo : ∀ᵐ x ∂volume.restrict ↑Ω, c₀ / 2 ≤ γ.eval x :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      have habs : |γ ⟨x, subset_closure hx⟩ - γ₀ ⟨x, subset_closure hx⟩| ≤ d γ := by
        simpa only [← toSmooth_apply, ← SmoothOnClosure.sub_apply] using
          (γ.toSmooth - γ₀.toSmooth).abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩
      rw [γ.eval_of_mem hx]; linarith [(abs_le.mp habs).1, hγ₀_lo ⟨x, subset_closure hx⟩, hdγ_c]
  have hγ_ev : γ.eval =ᵐ[volume.restrict ↑Ω] γ.toSmooth.eval :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦
      γ.eval_eq_toSmooth_eval_on (subset_closure hx)
  have hγ₀_ev : γ₀.eval =ᵐ[volume.restrict ↑Ω] γ₀.toSmooth.eval :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦
      γ₀.eval_eq_toSmooth_eval_on (subset_closure hx)
  have hγ_linf : (eLpNorm γ.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ M₀ := by
    have h1 := (by abel : γ₀.toSmooth + (γ.toSmooth - γ₀.toSmooth) = γ.toSmooth) ▸
      γ₀.toSmooth.cNorm_add_le hΩ 0 (γ.toSmooth - γ₀.toSmooth)
    rw [eLpNorm_congr_ae hγ_ev]; exact (toReal_eLpNorm_eval_le_cNorm hΩ γ.toSmooth).trans
      (by dsimp only [M₀, d] at hdγ_c ⊢; linarith)
  have hsub : (eLpNorm (γ.eval - γ₀.eval) ⊤ (volume.restrict ↑Ω)).toReal ≤ d γ := by
    rw [eLpNorm_congr_ae (hγ_ev.sub hγ₀_ev)]
    exact toReal_eLpNorm_sub_eval_le hΩ γ.toSmooth γ₀.toSmooth
  refine opNorm₂_le_of_abs_le _ (mul_nonneg hd_nn (mul_nonneg hL₁ (norm_nonneg _))) fun f g ↦ ?_
  have hl_f : ‖γ.harmonicLift hΩ f‖ ≤ L₁ * ‖f‖ := by
    rw [γ.harmonicLift_eq_of_lower hΩ (half_pos hc₀) hγ_lo f]
    exact (hlift (γ.memLp_top_eval_of_isBounded hΩ volume) (half_pos hc₀) hγ_lo f).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add_right (div_le_div_of_nonneg_right hγ_linf (by positivity)) 1) (norm_nonneg f))
  exact (abs_conductivityDN_sub_apply_le hΩ (γ.memLp_top_eval_of_isBounded hΩ volume)
    γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume)
    (γ₀.memLp_top_eval_of_isBounded hΩ volume) γ₀.exists_pos_lower.choose_spec.1
    (γ₀.ae_lower_eval volume) f g).trans <|
      (mul_le_mul (mul_le_mul hsub hl_f (norm_nonneg _) hd_nn)
        ((γ₀.harmonicLift hΩ).le_opNorm g) (norm_nonneg _)
        (mul_nonneg hd_nn (mul_nonneg hL₁ (norm_nonneg f)))).trans_eq (by ring)
/-- Fréchet continuity of $\gamma \mapsto \langle \Lambda_\gamma f, g \rangle$. -/
theorem continuous_dnMap_apply (hΩ : Bd Ω) (f g : BoundaryTraceSpace Ω) :
    Continuous fun γ : SmoothPosConductivity Ω ↦ γ.dnMap hΩ f g :=
  (((ContinuousLinearMap.apply ℝ ℝ g).comp (ContinuousLinearMap.apply ℝ _ f)).continuous).comp
    (continuous_dnMap hΩ)
end DN
end SmoothPosConductivity
end Papers.arxiv_2605_20004
