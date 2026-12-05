module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.ImplicitEulerSplitting
public import Papers.arxiv_2608_19688.LieTrotterSplitting
public import Papers.arxiv_2608_19688.OneStepErrorBounds

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parametric Euler, Lie-Trotter Splitting, Symplecticity, and Global $C^r(K)$ Convergence

Formalization of parameter-dependent symplectic Euler (`paramSymplecticEulerStep`), explicit
forcing Euler kick (`paramForcingEulerStep`), general Lagrange-d'Alembert-Euler scheme
(`paramGeneralLdeStep`), and Lie-Trotter splitting (`paramLieTrotterStep`) on
`PhaseSpace n × ConfigSpace l`, together with:
- Augmented LDE-map representation `augOneStep (paramForcingEulerStep f) t₁ t₀ ∈ ParamLdeMapSet`
  (Section 4.3, parametric analog of Eq. 3.10);
- Lifting of `(H, f)` to `(H_ext, f_ext)` on `PhaseSpace (n + l)` via a smooth cutoff `χ` on
  `ConfigSpace l` to deduce local $C^{r+1}$ regularity, step displacement, $O(\Delta t^2)$
  $C^r(S)$ consistency, and $1 + L_S |\Delta t|$ Jacobian stability
  (`exists_paramGeneralLdeStep_local_bounds`).

## Main declarations

- **Parametric one-step integrators**: `paramGeneralLdeStep`, `paramGeneralLdeStep_def`,
  `paramGeneralLdeStep_self`, `paramSymplecticEulerStep`, `paramSymplecticEulerStep_def`,
  `paramSymplecticEulerStep_self`, `paramForcingEulerStep`, `paramForcingEulerStep_def`,
  `paramForcingEulerStep_fst`, `paramForcingEulerStep_snd`, `paramForcingEulerStep_self`,
  `augOneStep_paramForcingEulerStep_eq_augLdeMap`,
  `augOneStep_paramForcingEulerStep_mem_paramLdeMapSet`, `paramLieTrotterStep`,
  `paramLieTrotterStep_def`, `paramLieTrotterStep_self`.
- **Augmented lifting local bounds**: `exists_paramGeneralLdeStep_local_bounds`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 4.3 and Section 2.5
  (`main.tex` lines 615–646, 970–972): `paramGeneralLdeStep`, `paramSymplecticEulerStep`,
  `paramForcingEulerStep`, `augOneStep_paramForcingEulerStep_eq_augLdeMap`,
  `augOneStep_paramForcingEulerStep_mem_paramLdeMapSet`, `paramLieTrotterStep`,
  `exists_paramGeneralLdeStep_local_bounds`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. Parametric Euler and Lie-Trotter Splitting Integrators -/

section ParametricIntegrators

/-- Parametric general Lagrange-d'Alembert-Euler step `Φ^{H, f}_{t₁, t₀}(z, μ)` evaluating
`generalLdeStep` at fixed parameter `x.2`. -/
@[expose] noncomputable def paramGeneralLdeStep {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n :=
  generalLdeStep (fun p ↦ H (p.1, p.2, x.2)) (fun p ↦ f (p.1, p.2, x.2)) t₁ t₀ x.1

theorem paramGeneralLdeStep_def {n l : ℕ} (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramGeneralLdeStep H f t₁ t₀ x =
      generalLdeStep (fun p ↦ H (p.1, p.2, x.2)) (fun p ↦ f (p.1, p.2, x.2)) t₁ t₀ x.1 := rfl

@[simp, grind =] theorem paramGeneralLdeStep_self {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramGeneralLdeStep H f t₀ t₀ x = x.1 :=
  generalLdeStep_self _ _ t₀ x.1

/-- Parametric symplectic Euler step `Φ^H_{t₁, t₀}(z, μ) := paramGeneralLdeStep H 0 t₁ t₀ (z, μ)`.
-/
@[expose] noncomputable def paramSymplecticEulerStep {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n :=
  paramGeneralLdeStep H 0 t₁ t₀ x

theorem paramSymplecticEulerStep_def {n l : ℕ} (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramSymplecticEulerStep H t₁ t₀ x =
      symplecticEulerStep (fun p ↦ H (p.1, p.2, x.2)) t₁ t₀ x.1 := rfl

@[simp, grind =] theorem paramSymplecticEulerStep_self {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramSymplecticEulerStep H t₀ t₀ x = x.1 :=
  paramGeneralLdeStep_self H 0 t₀ x

/-- Parametric explicit forcing Euler kick `Φ^f_{t₁, t₀}(z, μ)` at fixed parameter `x.2`. -/
@[expose] noncomputable def paramForcingEulerStep {n l : ℕ}
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n :=
  forcingEulerStep (fun p ↦ f (p.1, p.2, x.2)) t₁ t₀ x.1

theorem paramForcingEulerStep_def {n l : ℕ} (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramForcingEulerStep f t₁ t₀ x = forcingEulerStep (fun p ↦ f (p.1, p.2, x.2)) t₁ t₀ x.1 :=
  rfl

@[simp, grind =] theorem paramForcingEulerStep_fst {n l : ℕ}
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    (paramForcingEulerStep f t₁ t₀ x).1 = x.1.1 := rfl

@[simp, grind =] theorem paramForcingEulerStep_snd {n l : ℕ}
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    (paramForcingEulerStep f t₁ t₀ x).2 = x.1.2 + (t₁ - t₀) • f (x.1, t₀, x.2) := rfl

@[simp, grind =] theorem paramForcingEulerStep_self {n l : ℕ}
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramForcingEulerStep f t₀ t₀ x = x.1 := by
  ext <;> simp

/-- Augmented forcing Euler kick equals `augLdeMap 0 0 ((t₁ - t₀) • f(·, t₀, ·))`
(Section 4.3, parametric analog of Eq. 3.10). -/
theorem augOneStep_paramForcingEulerStep_eq_augLdeMap {n l : ℕ}
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n) (t₁ t₀ : ℝ) :
    augOneStep (paramForcingEulerStep f) t₁ t₀ =
      augLdeMap 0 0 (fun x ↦ (t₁ - t₀) • f (x.1, t₀, x.2)) := by
  funext x; ext <;> simp [augOneStep_def, augLdeMap_def, ldeMap_def]

/-- Whenever `(z, μ) ↦ f (z, t₀, μ)` is $C^r$ on `Set.univ ×ˢ I`, the augmented forcing Euler
kick `augOneStep (paramForcingEulerStep f) t₁ t₀` belongs to `ParamLdeMapSet n l r I`. -/
theorem augOneStep_paramForcingEulerStep_mem_paramLdeMapSet {n l r : ℕ}
    {I : Set (ConfigSpace l)} {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (t₁ t₀ : ℝ)
    (hf : ContDiffOn ℝ (r : ℕ∞) (fun x : PhaseSpace n × ConfigSpace l ↦ f (x.1, t₀, x.2))
      (Set.univ ×ˢ I)) :
    augOneStep (paramForcingEulerStep f) t₁ t₀ ∈ ParamLdeMapSet n l r I := by
  rw [augOneStep_paramForcingEulerStep_eq_augLdeMap]
  exact ⟨0, 0, fun x ↦ (t₁ - t₀) • f (x.1, t₀, x.2), contDiffOn_const, contDiffOn_const,
    hf.const_smul (t₁ - t₀), rfl⟩

/-- Parametric Lie-Trotter splitting integrator `Φ^{LT}_{t₁, t₀}(z, μ)`. -/
@[expose] noncomputable def paramLieTrotterStep {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n :=
  paramForcingEulerStep f t₁ t₀ (paramSymplecticEulerStep H t₁ t₀ x, x.2)

theorem paramLieTrotterStep_def {n l : ℕ} (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₁ t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramLieTrotterStep H f t₁ t₀ x =
      paramForcingEulerStep f t₁ t₀ (paramSymplecticEulerStep H t₁ t₀ x, x.2) := rfl

@[simp, grind =] theorem paramLieTrotterStep_self {n l : ℕ}
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramLieTrotterStep H f t₀ t₀ x = x.1 := by
  simp [paramLieTrotterStep]

end ParametricIntegrators

/-! ### 2. Smooth Cutoff Lifting and Local Regularity, Consistency, and Stability -/

section AugmentedLifting

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

private lemma crNormOn_clm_comp_left_le_of_eqOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℕ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {q : E → F} (hq : ContDiffOn ℝ (r : ℕ∞) q U)
    {p : E → G} (hp : Set.EqOn p (⇑L ∘ q) U) :
    crNormOn r K p ≤ crNormOn r K q := by
  have hp_sm : ContDiffOn ℝ (r : ℕ∞) p U := (L.contDiff.comp_contDiffOn hq).congr hp
  rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hU hKU hp_sm hm)
    (crNormOn_nonneg r K q)]
  intro m hm x hx
  have hev : p =ᶠ[𝓝 x] ⇑L ∘ q := Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) hp
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m,
    L.iteratedFDeriv_comp_left (hq.contDiffAt (hU.mem_nhds (hKU hx))) (by exact_mod_cast hm)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul hL (norm_iteratedFDeriv_le_crNormOn hK hU hKU hq hm hx)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma crNormOn_clm_comp_right_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} {K U_K : Set E} {K' U' : Set F} (hK : IsCompact K) (hUK : IsOpen U_K)
    (hK_UK : K ⊆ U_K) (hK' : IsCompact K') (hU' : IsOpen U') (hK'U' : K' ⊆ U')
    (A : E →L[ℝ] F) (hA_maps : Set.MapsTo A K K') {h : F → G}
    (hh : ContDiffOn ℝ (r : ℕ∞) h U') :
    crNormOn r K (h ∘ ⇑A) ≤ (max 1 (‖A‖ ^ r)) * crNormOn r K' h := by
  let C : ℝ := max 1 (‖A‖ ^ r)
  have hC_nn : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hpow_le : ∀ m ≤ r, ‖A‖ ^ m ≤ C := fun m hm ↦ by
    rcases le_or_gt ‖A‖ 1 with hA1 | hA1
    · exact (pow_le_one₀ (norm_nonneg _) hA1).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ hA1.le hm).trans (le_max_right _ _)
  let U_pre : Set E := U_K ∩ ⇑A ⁻¹' U'
  have hU_pre : IsOpen U_pre := hUK.inter (hU'.preimage A.continuous)
  have hK_pre : K ⊆ U_pre := Set.subset_inter hK_UK (fun x hx ↦ hK'U' (hA_maps hx))
  have hcomp_sm : ContDiffOn ℝ (r : ℕ∞) (h ∘ ⇑A) U_pre :=
    hh.comp A.contDiff.contDiffOn (fun _ hx ↦ hx.2)
  rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hU_pre hK_pre hcomp_sm hm)
    (mul_nonneg hC_nn (crNormOn_nonneg r K' h))]
  intro m hm x hx
  have hcm := ContinuousLinearMap.iteratedFDerivWithin_comp_right A hh hU'.uniqueDiffOn
    (hU'.preimage A.continuous).uniqueDiffOn (hK'U' (hA_maps hx)) (by exact_mod_cast hm)
  rw [← iteratedFDerivWithin_of_isOpen m (hU'.preimage A.continuous) (hK'U' (hA_maps hx)), hcm,
    iteratedFDerivWithin_of_isOpen m hU' (hK'U' (hA_maps hx))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]
  exact mul_le_mul (hpow_le m hm)
    (norm_iteratedFDeriv_le_crNormOn hK' hU' hK'U' hh hm (hA_maps hx))
    (norm_nonneg _) hC_nn

private lemma exists_compact_cutoff_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ (δ : ℝ) (ψ : E → ℝ) (K_out : Set E),
      0 < δ ∧ Metric.thickening δ S ⊆ Ω ∧ IsCompact K_out ∧ K_out ⊆ Ω ∧
      ContDiff ℝ ∞ ψ ∧ (∀ z ∈ Metric.thickening (δ / 3) S, ψ z = 1) ∧
      (∀ z ∉ K_out, ψ z = 0) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open hΩ hSΩ
  let K_in : Set E := Metric.cthickening (δ / 3) S
  obtain ⟨t_fin, hcov⟩ := hS.cthickening.elim_finite_subcover
    (fun y : K_in ↦ Metric.ball (y : E) (δ / 6)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (by positivity)⟩)
  let b : K_in → ContDiffBump (0 : E) := fun _ ↦ ⟨δ / 6, δ / 3, by positivity, by linarith⟩
  let ψ : E → ℝ := fun z ↦ 1 - ∏ y ∈ t_fin, (1 - b y (z - (y : E)))
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    classical
    have hprod : ∀ s : Finset K_in,
        ContDiff ℝ ∞ (fun z : E ↦ ∏ y ∈ s, (1 - b y (z - (y : E)))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert a s ha ih =>
        simpa [Finset.prod_insert ha] using
          (contDiff_const.sub ((b a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
    exact contDiff_const.sub (hprod t_fin)
  let K_out : Set E := ⋃ y ∈ t_fin, Metric.closedBall (y : E) (δ / 3)
  refine ⟨δ, ψ, K_out, hδ, hthick, t_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _,
    fun z hz ↦ ?_, hψ_smooth, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, _, hy_ball⟩ := Set.mem_iUnion₂.mp hz
    refine hthick (Metric.mem_thickening_iff_infEDist_lt.mpr ?_)
    have hed : edist z (y : E) ≤ ENNReal.ofReal (δ / 3) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy_ball)
    calc Metric.infEDist z S ≤ edist z (y : E) + Metric.infEDist (y : E) S :=
          Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
          add_le_add hed (Metric.mem_cthickening_iff.mp y.2)
      _ < ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  · obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp
      (hcov (Metric.thickening_subset_cthickening (δ / 3) S hz))
    have hby : b y (z - (y : E)) = 1 := (b y).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
          exact (Metric.mem_ball.mp hy_ball).le)
    have hzero : (∏ w ∈ t_fin, (1 - b w (z - (w : E)))) = 0 :=
      Finset.prod_eq_zero hy_mem (by rw [hby, sub_self])
    dsimp only [ψ]; rw [hzero, sub_zero]
  · have hprod1 : (∏ y ∈ t_fin, (1 - b y (z - (y : E)))) = 1 := Finset.prod_eq_one fun y hy ↦ by
      have hnot : z ∉ Metric.closedBall (y : E) (δ / 3) :=
        fun hmem ↦ hz (Set.mem_iUnion₂.mpr ⟨y, hy, hmem⟩)
      have hgt : δ / 3 < dist z (y : E) := lt_of_not_ge (mt Metric.mem_closedBall.mpr hnot)
      have hby0 : b y (z - (y : E)) = 0 := (b y).zero_of_le_dist (by
        rw [dist_zero_right, ← dist_eq_norm]; exact hgt.le)
      rw [hby0, sub_zero]
    dsimp only [ψ]; rw [hprod1, sub_self]

private def liftEmbed (n l : ℕ) : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace (n + l) :=
  ((concatConfigEquiv n l).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).comp
      (ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)) |>.prod
      (ContinuousLinearMap.snd ℝ (PhaseSpace n) (ConfigSpace l)))).prod
    ((concatConfigEquiv n l).toContinuousLinearMap.comp
      (((ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).comp
        (ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l))).prod 0))

private def liftProj (n l : ℕ) : PhaseSpace (n + l) →L[ℝ] PhaseSpace n :=
  ((ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace l)).comp
    (concatConfigEquiv n l).symm.toContinuousLinearMap |>.comp
      (ContinuousLinearMap.fst ℝ (ConfigSpace (n + l)) (ConfigSpace (n + l)))).prod
    ((ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace l)).comp
      (concatConfigEquiv n l).symm.toContinuousLinearMap |>.comp
        (ContinuousLinearMap.snd ℝ (ConfigSpace (n + l)) (ConfigSpace (n + l))))

private lemma liftEmbed_apply {n l : ℕ} (x : PhaseSpace n × ConfigSpace l) :
    liftEmbed n l x = (concatConfigEquiv n l (x.1.1, x.2), concatConfigEquiv n l (x.1.2, 0)) := rfl

private lemma liftProj_apply {n l : ℕ} (z : PhaseSpace (n + l)) :
    liftProj n l z =
      (((concatConfigEquiv n l).symm z.1).1, ((concatConfigEquiv n l).symm z.2).1) := rfl

private lemma liftProj_liftEmbed {n l : ℕ} (x : PhaseSpace n × ConfigSpace l) :
    liftProj n l (liftEmbed n l x) = x.1 := by
  simp [liftProj_apply, liftEmbed_apply]

private lemma norm_liftProj_le_one (n l : ℕ) : ‖liftProj n l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, liftProj_apply, Prod.norm_def]
  have h1 : ‖((concatConfigEquiv n l).symm z.1).1‖ ≤ ‖z.1‖ := by
    have hsq : ‖((concatConfigEquiv n l).symm z.1).1‖ ^ 2 ≤ ‖z.1‖ ^ 2 := by
      have h := norm_sq_concatConfigEquiv ((concatConfigEquiv n l).symm z.1)
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h
      linarith [sq_nonneg ‖((concatConfigEquiv n l).symm z.1).2‖]
    nlinarith [norm_nonneg ((concatConfigEquiv n l).symm z.1).1, norm_nonneg z.1]
  have h2 : ‖((concatConfigEquiv n l).symm z.2).1‖ ≤ ‖z.2‖ := by
    have hsq : ‖((concatConfigEquiv n l).symm z.2).1‖ ^ 2 ≤ ‖z.2‖ ^ 2 := by
      have h := norm_sq_concatConfigEquiv ((concatConfigEquiv n l).symm z.2)
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h
      linarith [sq_nonneg ‖((concatConfigEquiv n l).symm z.2).2‖]
    nlinarith [norm_nonneg ((concatConfigEquiv n l).symm z.2).1, norm_nonneg z.2]
  exact max_le (h1.trans (norm_fst_le z)) (h2.trans (norm_snd_le z))

private lemma inner_concatConfigEquiv_left {m l : ℕ}
    (w : ConfigSpace (m + l)) (p : ConfigSpace m × ConfigSpace l) :
    ⟪w, concatConfigEquiv m l p⟫_ℝ =
      ⟪((concatConfigEquiv m l).symm w).1, p.1⟫_ℝ +
        ⟪((concatConfigEquiv m l).symm w).2, p.2⟫_ℝ := by
  simp only [PiLp.inner_apply]
  rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [concatConfigEquiv_apply_castAdd, concatConfigEquiv_symm_apply_fst]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [concatConfigEquiv_apply_natAdd, concatConfigEquiv_symm_apply_snd]

private lemma concat_gradVec_indep_snd {n l : ℕ} {ψ : ConfigSpace n → ℝ}
    {Q' : ConfigSpace (n + l)} (hψ : DifferentiableAt ℝ ψ ((concatConfigEquiv n l).symm Q').1) :
    ((concatConfigEquiv n l).symm
      (gradVec (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) Q')).2 = 0 := by
  apply ext_inner_right ℝ; intro v
  rw [inner_zero_left]
  let c := gradVec (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) Q'
  have h1 : ⟪c, concatConfigEquiv n l (0, v)⟫_ℝ = ⟪((concatConfigEquiv n l).symm c).2, v⟫_ℝ := by
    rw [inner_concatConfigEquiv_left, inner_zero_right, zero_add]
  rw [← h1, inner_gradVec_left]
  let L : ConfigSpace (n + l) →L[ℝ] ConfigSpace n :=
    (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace l)).comp
      (concatConfigEquiv n l).symm.toContinuousLinearMap
  have hlin : (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) = ψ ∘ ⇑L := rfl
  have hf := (hψ.hasFDerivAt.comp Q' L.hasFDerivAt).fderiv
  change fderiv ℝ (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) Q'
    (concatConfigEquiv n l (0, v)) = 0
  rw [hlin, hf]
  simp [L]

private lemma concat_gradVec_proj_fst {n l : ℕ} {ψ : ConfigSpace n → ℝ}
    {Q' : ConfigSpace (n + l)} (hψ : DifferentiableAt ℝ ψ ((concatConfigEquiv n l).symm Q').1) :
    ((concatConfigEquiv n l).symm
      (gradVec (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) Q')).1 =
      gradVec ψ ((concatConfigEquiv n l).symm Q').1 := by
  apply ext_inner_right ℝ; intro u
  let c := gradVec (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) Q'
  have h1 : ⟪c, concatConfigEquiv n l (u, 0)⟫_ℝ = ⟪((concatConfigEquiv n l).symm c).1, u⟫_ℝ := by
    rw [inner_concatConfigEquiv_left, inner_zero_right, add_zero]
  rw [← h1, inner_gradVec_left, inner_gradVec_left]
  let L : ConfigSpace (n + l) →L[ℝ] ConfigSpace n :=
    (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace l)).comp
      (concatConfigEquiv n l).symm.toContinuousLinearMap
  have hlin : (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) = ψ ∘ ⇑L := rfl
  have hf := (hψ.hasFDerivAt.comp Q' L.hasFDerivAt).fderiv
  change fderiv ℝ (fun Q ↦ ψ ((concatConfigEquiv n l).symm Q).1) Q'
    (concatConfigEquiv n l (u, 0)) = fderiv ℝ ψ ((concatConfigEquiv n l).symm Q').1 u
  rw [hlin, hf]
  simp [L]

private lemma prod_gradVec_indep_eta {n l : ℕ} {φ : ConfigSpace n → ℝ}
    {P' : ConfigSpace (n + l)} (hφ : DifferentiableAt ℝ φ ((concatConfigEquiv n l).symm P').1) :
    ((concatConfigEquiv n l).symm
      (gradVec (fun P ↦ φ ((concatConfigEquiv n l).symm P).1) P')).2 = 0 :=
  concat_gradVec_indep_snd hφ

private lemma contDiffOn_lift_cutoff_mul {n l k : ℕ} {T : ℝ} {I K_out : Set (ConfigSpace l)}
    (hI : IsOpen I) (hK_comp : IsCompact K_out) (hKI : K_out ⊆ I)
    {χ : ConfigSpace l → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ μ ∉ K_out, χ μ = 0)
    {G : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    (hG : ContDiffOn ℝ (k : ℕ∞) G (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I))) :
    ContDiffOn ℝ (k : ℕ∞) (fun p : PhaseSpace (n + l) × ℝ ↦
      let qμ := (concatConfigEquiv n l).symm p.1.1
      let pη := (concatConfigEquiv n l).symm p.1.2
      χ qμ.2 * G ((qμ.1, pη.1), p.2, qμ.2)) (Set.univ ×ˢ Set.Icc 0 T) := by
  let extFn : PhaseSpace (n + l) × ℝ → ℝ := fun p ↦
    let qμ := (concatConfigEquiv n l).symm p.1.1
    let pη := (concatConfigEquiv n l).symm p.1.2
    χ qμ.2 * G ((qμ.1, pη.1), p.2, qμ.2)
  let q_of : PhaseSpace (n + l) × ℝ → ConfigSpace n :=
    fun p ↦ ((concatConfigEquiv n l).symm p.1.1).1
  let μ_of : PhaseSpace (n + l) × ℝ → ConfigSpace l :=
    fun p ↦ ((concatConfigEquiv n l).symm p.1.1).2
  let p_of : PhaseSpace (n + l) × ℝ → ConfigSpace n :=
    fun p ↦ ((concatConfigEquiv n l).symm p.1.2).1
  have hq_cd : ContDiff ℝ (k : ℕ∞) q_of :=
    contDiff_fst.comp ((concatConfigEquiv n l).symm.contDiff.comp (contDiff_fst.comp contDiff_fst))
  have hμ_cd : ContDiff ℝ (k : ℕ∞) μ_of :=
    contDiff_snd.comp ((concatConfigEquiv n l).symm.contDiff.comp (contDiff_fst.comp contDiff_fst))
  have hp_cd : ContDiff ℝ (k : ℕ∞) p_of :=
    contDiff_fst.comp ((concatConfigEquiv n l).symm.contDiff.comp (contDiff_snd.comp contDiff_fst))
  have hχ_cd : ContDiff ℝ (k : ℕ∞) (fun p ↦ χ (μ_of p)) :=
    (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).comp hμ_cd
  have hμ_cont : Continuous μ_of := hμ_cd.continuous
  intro z hz
  by_cases hμI : μ_of z ∈ I
  · let U₁ : Set (PhaseSpace (n + l) × ℝ) := μ_of ⁻¹' I
    have hU₁_open : IsOpen U₁ := hI.preimage hμ_cont
    have hG_U₁ : ContDiffOn ℝ (k : ℕ∞) extFn (U₁ ∩ (Set.univ ×ˢ Set.Icc 0 T)) := by
      have hcomp : ContDiffOn ℝ (k : ℕ∞)
          (fun p : PhaseSpace (n + l) × ℝ ↦ G ((q_of p, p_of p), p.2, μ_of p))
          (U₁ ∩ (Set.univ ×ˢ Set.Icc 0 T)) :=
        hG.comp ((hq_cd.prodMk hp_cd).prodMk (contDiff_snd.prodMk hμ_cd)).contDiffOn
          (fun p hp ↦ ⟨trivial, hp.2.2, hp.1⟩)
      exact hχ_cd.contDiffOn.mul hcomp
    have hmem : U₁ ∩ (Set.univ ×ˢ Set.Icc 0 T) ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 T] z :=
      Filter.inter_mem (nhdsWithin_le_nhds (hU₁_open.mem_nhds hμI)) self_mem_nhdsWithin
    exact (hG_U₁.contDiffWithinAt ⟨hμI, hz⟩).mono_of_mem_nhdsWithin hmem
  · let U₂ : Set (PhaseSpace (n + l) × ℝ) := μ_of ⁻¹' K_outᶜ
    have hU₂_open : IsOpen U₂ := hK_comp.isClosed.isOpen_compl.preimage hμ_cont
    have hz_U₂ : z ∈ U₂ := fun hmem ↦ hμI (hKI hmem)
    have heq_zero : Set.EqOn extFn 0 (U₂ ∩ (Set.univ ×ˢ Set.Icc 0 T)) := fun p hp ↦ by
      simp [extFn, hχ0 (μ_of p) hp.1, μ_of]
    have hmem : U₂ ∩ (Set.univ ×ˢ Set.Icc 0 T) ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 T] z :=
      Filter.inter_mem (nhdsWithin_le_nhds (hU₂_open.mem_nhds hz_U₂)) self_mem_nhdsWithin
    exact ((contDiffOn_const (c := (0 : ℝ))).congr heq_zero).contDiffWithinAt
      ⟨hz_U₂, hz⟩ |>.mono_of_mem_nhdsWithin hmem

private lemma contDiffOn_lift_cutoff_smul {n l k : ℕ} {T : ℝ} {I K_out : Set (ConfigSpace l)}
    (hI : IsOpen I) (hK_comp : IsCompact K_out) (hKI : K_out ⊆ I)
    {χ : ConfigSpace l → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ μ ∉ K_out, χ μ = 0)
    {F : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hF : ContDiffOn ℝ (k : ℕ∞) F (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I))) :
    ContDiffOn ℝ (k : ℕ∞) (fun p : PhaseSpace (n + l) × ℝ ↦
      let qμ := (concatConfigEquiv n l).symm p.1.1
      let pη := (concatConfigEquiv n l).symm p.1.2
      concatConfigEquiv n l (χ qμ.2 • F ((qμ.1, pη.1), p.2, qμ.2), 0))
      (Set.univ ×ˢ Set.Icc 0 T) := by
  let extFn : PhaseSpace (n + l) × ℝ → ConfigSpace (n + l) := fun p ↦
    let qμ := (concatConfigEquiv n l).symm p.1.1
    let pη := (concatConfigEquiv n l).symm p.1.2
    concatConfigEquiv n l (χ qμ.2 • F ((qμ.1, pη.1), p.2, qμ.2), 0)
  let q_of : PhaseSpace (n + l) × ℝ → ConfigSpace n :=
    fun p ↦ ((concatConfigEquiv n l).symm p.1.1).1
  let μ_of : PhaseSpace (n + l) × ℝ → ConfigSpace l :=
    fun p ↦ ((concatConfigEquiv n l).symm p.1.1).2
  let p_of : PhaseSpace (n + l) × ℝ → ConfigSpace n :=
    fun p ↦ ((concatConfigEquiv n l).symm p.1.2).1
  have hq_cd : ContDiff ℝ (k : ℕ∞) q_of :=
    contDiff_fst.comp ((concatConfigEquiv n l).symm.contDiff.comp (contDiff_fst.comp contDiff_fst))
  have hμ_cd : ContDiff ℝ (k : ℕ∞) μ_of :=
    contDiff_snd.comp ((concatConfigEquiv n l).symm.contDiff.comp (contDiff_fst.comp contDiff_fst))
  have hp_cd : ContDiff ℝ (k : ℕ∞) p_of :=
    contDiff_fst.comp ((concatConfigEquiv n l).symm.contDiff.comp (contDiff_snd.comp contDiff_fst))
  have hχ_cd : ContDiff ℝ (k : ℕ∞) (fun p ↦ χ (μ_of p)) :=
    (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).comp hμ_cd
  have hμ_cont : Continuous μ_of := hμ_cd.continuous
  intro z hz
  by_cases hμI : μ_of z ∈ I
  · let U₁ : Set (PhaseSpace (n + l) × ℝ) := μ_of ⁻¹' I
    have hU₁_open : IsOpen U₁ := hI.preimage hμ_cont
    have hF_U₁ : ContDiffOn ℝ (k : ℕ∞) extFn (U₁ ∩ (Set.univ ×ˢ Set.Icc 0 T)) := by
      have hcomp : ContDiffOn ℝ (k : ℕ∞)
          (fun p : PhaseSpace (n + l) × ℝ ↦ F ((q_of p, p_of p), p.2, μ_of p))
          (U₁ ∩ (Set.univ ×ˢ Set.Icc 0 T)) :=
        hF.comp ((hq_cd.prodMk hp_cd).prodMk (contDiff_snd.prodMk hμ_cd)).contDiffOn
          (fun p hp ↦ ⟨trivial, hp.2.2, hp.1⟩)
      exact (concatConfigEquiv n l).contDiff.comp_contDiffOn
        ((hχ_cd.contDiffOn.smul hcomp).prodMk contDiffOn_const)
    have hmem : U₁ ∩ (Set.univ ×ˢ Set.Icc 0 T) ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 T] z :=
      Filter.inter_mem (nhdsWithin_le_nhds (hU₁_open.mem_nhds hμI)) self_mem_nhdsWithin
    exact (hF_U₁.contDiffWithinAt ⟨hμI, hz⟩).mono_of_mem_nhdsWithin hmem
  · let U₂ : Set (PhaseSpace (n + l) × ℝ) := μ_of ⁻¹' K_outᶜ
    have hU₂_open : IsOpen U₂ := hK_comp.isClosed.isOpen_compl.preimage hμ_cont
    have hz_U₂ : z ∈ U₂ := fun hmem ↦ hμI (hKI hmem)
    have heq_zero : Set.EqOn extFn 0 (U₂ ∩ (Set.univ ×ˢ Set.Icc 0 T)) := fun p hp ↦ by
      simp [extFn, hχ0 (μ_of p) hp.1, μ_of]
    have hmem : U₂ ∩ (Set.univ ×ˢ Set.Icc 0 T) ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 T] z :=
      Filter.inter_mem (nhdsWithin_le_nhds (hU₂_open.mem_nhds hz_U₂)) self_mem_nhdsWithin
    exact ((contDiffOn_const (c := (0 : ConfigSpace (n + l)))).congr heq_zero).contDiffWithinAt
      ⟨hz_U₂, hz⟩ |>.mono_of_mem_nhdsWithin hmem

private def liftCutHam {n l : ℕ} (χ : ConfigSpace l → ℝ)
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ) (p : PhaseSpace (n + l) × ℝ) : ℝ :=
  let qμ := (concatConfigEquiv n l).symm p.1.1
  let pη := (concatConfigEquiv n l).symm p.1.2
  χ qμ.2 * H ((qμ.1, pη.1), p.2, qμ.2)

private def liftCutForce {n l : ℕ} (χ : ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (p : PhaseSpace (n + l) × ℝ) : ConfigSpace (n + l) :=
  let qμ := (concatConfigEquiv n l).symm p.1.1
  let pη := (concatConfigEquiv n l).symm p.1.2
  concatConfigEquiv n l (χ qμ.2 • f ((qμ.1, pη.1), p.2, qμ.2), 0)

private lemma differentiableAt_liftCutHam_P {n l r : ℕ} {T : ℝ} (χ : ConfigSpace l → ℝ)
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (hH_ext : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) (liftCutHam χ H) (Set.univ ×ˢ Set.Icc 0 T))
    (Q₁ P₀ : ConfigSpace (n + l)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    DifferentiableAt ℝ (fun P ↦ liftCutHam χ H ((Q₁, P), t₀)) P₀ := by
  have hle : ((2 : ℕ) : ℕ∞ω) ≤ ((r + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ r + 2)
  have hcd : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (fun P ↦ liftCutHam χ H ((Q₁, P), t₀)) Set.univ :=
    (hH_ext.of_le hle).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
      fun _ _ ↦ ⟨trivial, ht₀⟩
  exact (hcd.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt two_ne_zero

private lemma differentiableAt_liftCutHam_Q {n l r : ℕ} {T : ℝ} (χ : ConfigSpace l → ℝ)
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (hH_ext : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) (liftCutHam χ H) (Set.univ ×ˢ Set.Icc 0 T))
    (Q₁ P₀ : ConfigSpace (n + l)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    DifferentiableAt ℝ (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Q₁ := by
  have hle : ((2 : ℕ) : ℕ∞ω) ≤ ((r + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ r + 2)
  have hcd : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Set.univ :=
    (hH_ext.of_le hle).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      fun _ _ ↦ ⟨trivial, ht₀⟩
  exact (hcd.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt two_ne_zero

private lemma differentiableAt_paramH_p {n l r : ℕ} {T : ℝ} {I : Set (ConfigSpace l)}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    (q p : ConfigSpace n) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {μ : ConfigSpace l} (hμ : μ ∈ I) :
    DifferentiableAt ℝ (fun p' ↦ H ((q, p'), t₀, μ)) p := by
  have hle : ((2 : ℕ) : ℕ∞ω) ≤ ((r + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ r + 2)
  have hcd : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (fun p' ↦ H ((q, p'), t₀, μ)) Set.univ :=
    (hH.of_le hle).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
      fun _ _ ↦ ⟨trivial, ht₀, hμ⟩
  exact (hcd.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt two_ne_zero

private lemma differentiableAt_paramH_q {n l r : ℕ} {T : ℝ} {I : Set (ConfigSpace l)}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    (q p : ConfigSpace n) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {μ : ConfigSpace l} (hμ : μ ∈ I) :
    DifferentiableAt ℝ (fun q' ↦ H ((q', p), t₀, μ)) q := by
  have hle : ((2 : ℕ) : ℕ∞ω) ≤ ((r + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ r + 2)
  have hcd : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (fun q' ↦ H ((q', p), t₀, μ)) Set.univ :=
    (hH.of_le hle).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      fun _ _ ↦ ⟨trivial, ht₀, hμ⟩
  exact (hcd.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt two_ne_zero

private lemma liftCutHam_gradP_indep {n l r : ℕ} {T : ℝ} {I : Set (ConfigSpace l)}
    {χ : ConfigSpace l → ℝ} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {K_out : Set (ConfigSpace l)} (hKI : K_out ⊆ I)
    (hχ0 : ∀ μ ∉ K_out, χ μ = 0)
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    (Q₁ P₀ : ConfigSpace (n + l)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    ((concatConfigEquiv n l).symm (gradVec (fun P ↦ liftCutHam χ H ((Q₁, P), t₀)) P₀)).2 = 0 := by
  let qμ := (concatConfigEquiv n l).symm Q₁
  let p₀ := ((concatConfigEquiv n l).symm P₀).1
  by_cases hμ : qμ.2 ∈ I
  · have hHp := differentiableAt_paramH_p hH qμ.1 p₀ ht₀ hμ
    have hdiff : DifferentiableAt ℝ (fun p ↦ χ qμ.2 * H ((qμ.1, p), t₀, qμ.2)) p₀ :=
      hHp.const_mul (χ qμ.2)
    simpa [liftCutHam, qμ, p₀] using concat_gradVec_indep_snd (n := n) (l := l) (Q' := P₀) hdiff
  · have hχq : χ qμ.2 = 0 := hχ0 qμ.2 (fun hm ↦ hμ (hKI hm))
    have hdiff : DifferentiableAt ℝ (fun p ↦ χ qμ.2 * H ((qμ.1, p), t₀, qμ.2)) p₀ := by
      simp [hχq]
    simpa [liftCutHam, qμ, p₀] using concat_gradVec_indep_snd (n := n) (l := l) (Q' := P₀) hdiff

private lemma liftCutHam_gradP_proj_fst {n l : ℕ} {χ : ConfigSpace l → ℝ}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ} {Q₁ P₀ : ConfigSpace (n + l)}
    {q₁ p₀ : ConfigSpace n} {μ : ConfigSpace l} {t₀ : ℝ}
    (hQ₁ : Q₁ = concatConfigEquiv n l (q₁, μ)) (hp₀ : ((concatConfigEquiv n l).symm P₀).1 = p₀)
    (hχ : χ μ = 1) (hH_p_diff : DifferentiableAt ℝ (fun p ↦ H ((q₁, p), t₀, μ)) p₀) :
    ((concatConfigEquiv n l).symm (gradVec (fun P ↦ liftCutHam χ H ((Q₁, P), t₀)) P₀)).1 =
      gradVec (fun p ↦ H ((q₁, p), t₀, μ)) p₀ := by
  have heq : (fun P ↦ liftCutHam χ H ((Q₁, P), t₀)) =
      fun P ↦ H ((q₁, ((concatConfigEquiv n l).symm P).1), t₀, μ) := funext fun P ↦ by
    simp [liftCutHam, hQ₁, hχ]
  rw [heq]
  have h1 := concat_gradVec_proj_fst (n := n) (l := l) (Q' := P₀)
    (ψ := fun p ↦ H ((q₁, p), t₀, μ)) (by rwa [hp₀])
  rwa [hp₀] at h1

private lemma liftCutHam_gradQ_proj_fst {n l : ℕ} {χ : ConfigSpace l → ℝ}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ} {Q₁ P₀ : ConfigSpace (n + l)}
    {q₁ p₀ : ConfigSpace n} {μ : ConfigSpace l} {t₀ : ℝ}
    (hQ₁ : Q₁ = concatConfigEquiv n l (q₁, μ)) (hp₀ : ((concatConfigEquiv n l).symm P₀).1 = p₀)
    (hχ : χ μ = 1) (hQ_diff : DifferentiableAt ℝ (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Q₁)
    (hH_q_diff : DifferentiableAt ℝ (fun q ↦ H ((q, p₀), t₀, μ)) q₁) :
    ((concatConfigEquiv n l).symm (gradVec (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Q₁)).1 =
      gradVec (fun q ↦ H ((q, p₀), t₀, μ)) q₁ := by
  apply ext_inner_right ℝ; intro u
  let c := gradVec (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Q₁
  have h1 : ⟪c, concatConfigEquiv n l (u, 0)⟫_ℝ = ⟪((concatConfigEquiv n l).symm c).1, u⟫_ℝ := by
    rw [inner_concatConfigEquiv_left, inner_zero_right, add_zero]
  rw [← h1, inner_gradVec_left, inner_gradVec_left]
  let embQ : ConfigSpace n → ConfigSpace (n + l) := fun q ↦ concatConfigEquiv n l (q, μ)
  have hembQ_fderiv : HasFDerivAt embQ
      ((concatConfigEquiv n l).toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace l))) q₁ := by
    have heq : embQ = fun q ↦ concatConfigEquiv n l (q, 0) + concatConfigEquiv n l (0, μ) :=
      funext fun q ↦ by rw [← map_add]; ext; simp [embQ]
    rw [heq]
    exact ((concatConfigEquiv n l).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace l))).hasFDerivAt.add_const _
  have hQ_at : HasFDerivAt (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀))
      (fderiv ℝ (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Q₁) (embQ q₁) := by
    simpa only [embQ, ← hQ₁] using hQ_diff.hasFDerivAt
  have hcomp : HasFDerivAt ((fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) ∘ embQ)
      ((fderiv ℝ (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) Q₁).comp
        ((concatConfigEquiv n l).toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace l)))) q₁ :=
    hQ_at.comp q₁ hembQ_fderiv
  have heq_fn : (fun Q ↦ liftCutHam χ H ((Q, P₀), t₀)) ∘ embQ =
      fun q ↦ H ((q, p₀), t₀, μ) := funext fun q ↦ by
    simp [embQ, liftCutHam, hχ, hp₀]
  rw [heq_fn] at hcomp
  have heq_fd := congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L u) (hcomp.unique hH_q_diff.hasFDerivAt)
  simpa using heq_fd

private lemma norm_gradP_sub_le_of_closedBall {n l r : ℕ} {T ρ B_G : ℝ}
    {K_box V_box : Set (PhaseSpace n × ConfigSpace l)}
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ} (hρ : 0 < ρ) (hBG : 0 ≤ B_G)
    (hKV_box : K_box ⊆ V_box) {gradP_fun : (PhaseSpace n × ConfigSpace l) × ℝ → ConfigSpace n}
    (hgradP_eq : ∀ p, gradP_fun p = gradVec (fun p' ↦ H ((p.1.1.1, p'), p.2, p.1.2)) p.1.1.2)
    (hgradP_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) gradP_fun (V_box ×ˢ Set.Icc 0 T))
    (hB1_le : ∀ p ∈ K_box ×ˢ Set.Icc 0 T,
      ‖fderivWithin ℝ gradP_fun (V_box ×ˢ Set.Icc 0 T) p‖ ≤ B_G)
    {x : PhaseSpace n × ConfigSpace l} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    (hball_box : ∀ q ∈ Metric.closedBall x.1.1 ρ, ((q, x.1.2), x.2) ∈ K_box)
    {q₁ q₂ : ConfigSpace n} (hq₁ : q₁ ∈ Metric.closedBall x.1.1 ρ)
    (hq₂ : q₂ ∈ Metric.closedBall x.1.1 ρ) :
    ‖gradVec (fun p ↦ H ((q₁, p), t₀, x.2)) x.1.2 -
      gradVec (fun p ↦ H ((q₂, p), t₀, x.2)) x.1.2‖ ≤ B_G * ‖q₁ - q₂‖ := by
  let sliceQ : ConfigSpace n → (PhaseSpace n × ConfigSpace l) × ℝ :=
    fun q' ↦ (((q', x.1.2), x.2), t₀)
  let L_q : ConfigSpace n →L[ℝ] (PhaseSpace n × ConfigSpace l) × ℝ :=
    (((ContinuousLinearMap.id ℝ (ConfigSpace n)).prod 0).prod 0).prod 0
  have hLq_norm : ‖L_q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [L_q, Prod.norm_def]
  have hslice_fd : ∀ q : ConfigSpace n, HasFDerivAt sliceQ L_q q := fun q ↦
    (((hasFDerivAt_id q).prodMk (hasFDerivAt_const x.1.2 q)).prodMk
      (hasFDerivAt_const x.2 q)).prodMk (hasFDerivAt_const t₀ q)
  have hmaps_s : Set.MapsTo sliceQ (Metric.closedBall x.1.1 ρ) (V_box ×ˢ Set.Icc 0 T) :=
    fun q' hq' ↦ ⟨hKV_box (hball_box q' hq'), ht₀⟩
  have hdiff_s : DifferentiableOn ℝ (fun q' ↦ gradP_fun (sliceQ q'))
      (Metric.closedBall x.1.1 ρ) := fun q hq ↦
    ((hgradP_cd.differentiableOn (by norm_cast)) _ (hmaps_s hq)).comp q
      (hslice_fd q).differentiableAt.differentiableWithinAt hmaps_s
  have h_ud_ball : UniqueDiffOn ℝ (Metric.closedBall x.1.1 ρ) :=
    uniqueDiffOn_convex (convex_closedBall x.1.1 ρ)
      ⟨x.1.1, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ)⟩
  have hder_s : ∀ q ∈ Metric.closedBall x.1.1 ρ,
      ‖fderivWithin ℝ (fun q' ↦ gradP_fun (sliceQ q')) (Metric.closedBall x.1.1 ρ) q‖ ≤ B_G := by
    intro q hq
    have hg_d : DifferentiableWithinAt ℝ gradP_fun (V_box ×ˢ Set.Icc 0 T) (sliceQ q) :=
      (hgradP_cd.differentiableOn (by norm_cast)) _ (hmaps_s hq)
    have hcomp_fd : HasFDerivWithinAt (fun q' ↦ gradP_fun (sliceQ q'))
        ((fderivWithin ℝ gradP_fun (V_box ×ˢ Set.Icc 0 T) (sliceQ q)).comp L_q)
        (Metric.closedBall x.1.1 ρ) q :=
      hg_d.hasFDerivWithinAt.comp q (hslice_fd q).hasFDerivWithinAt hmaps_s
    rw [hcomp_fd.fderivWithin (h_ud_ball q hq)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hB1_le _ ⟨hball_box q hq, ht₀⟩) hLq_norm (norm_nonneg _) hBG).trans_eq
        (mul_one _))
  have hmvt := (convex_closedBall x.1.1 ρ).norm_image_sub_le_of_norm_fderivWithin_le
    hdiff_s hder_s hq₂ hq₁
  simpa only [sliceQ, hgradP_eq] using hmvt

/-- Local contraction, smoothness, step displacement, $C^r(S)$ Euler consistency, and Jacobian
stability bounds for `paramGeneralLdeStep H f (t₀ + Δt) t₀` on an open neighborhood `U_S` of
any compact `S ⊆ Set.univ ×ˢ I`. -/
theorem exists_paramGeneralLdeStep_local_bounds {n l r : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Set (ConfigSpace l)} (hI : IsOpen I)
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ (U_S : Set (PhaseSpace n × ConfigSpace l)) (δ_S M_S L_S C_step : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ U_S ⊆ Set.univ ×ˢ I ∧
      0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧ 0 < C_step ∧
      ∀ Δt ∈ Set.Ioo (-δ_S) δ_S, ∀ t₀ ∈ Set.Icc 0 T,
        (∀ x ∈ U_S, IsGeneralLdeEulerStep (fun p ↦ H (p.1, p.2, x.2))
          (fun p ↦ f (p.1, p.2, x.2)) t₀ Δt x.1 (paramGeneralLdeStep H f (t₀ + Δt) t₀ x)) ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramGeneralLdeStep H f (t₀ + Δt) t₀) U_S ∧
        crNormOn (r + 1) S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x - x.1) ≤
          C_step * |Δt| ∧
        crNormOn r S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x -
          (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) ≤ M_S * Δt ^ 2 ∧
        (∀ x ∈ S, ‖fderiv ℝ (paramGeneralLdeStep H f (t₀ + Δt) t₀) x‖ ≤ 1 + L_S * |Δt|) := by
  let S_μ : Set (ConfigSpace l) := Prod.snd '' S
  have hS_μ : IsCompact S_μ := hS.image continuous_snd
  have hS_μI : S_μ ⊆ I := by rintro _ ⟨x, hx, rfl⟩; exact (hSI hx).2
  obtain ⟨δ_μ, χ, K_out, hδμ, hthick_I, hK_comp, hKI, hχ_sm, hχ1, hχ0⟩ :=
    exists_compact_cutoff_on_open hI hS_μ hS_μI
  let H_ext := liftCutHam χ H
  let f_ext := liftCutForce χ f
  have hH_ext : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H_ext (Set.univ ×ˢ Set.Icc 0 T) :=
    contDiffOn_lift_cutoff_mul hI hK_comp hKI hχ_sm hχ0 hH
  have hf_ext : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f_ext (Set.univ ×ˢ Set.Icc 0 T) :=
    contDiffOn_lift_cutoff_smul hI hK_comp hKI hχ_sm hχ0 hf
  let emb := liftEmbed n l
  let prj := liftProj n l
  have hprj_norm : ‖prj‖ ≤ 1 := norm_liftProj_le_one n l
  let S_ext : Set (PhaseSpace (n + l)) := emb '' S
  have hS_ext : IsCompact S_ext := hS.image emb.continuous
  obtain ⟨U_ext, δ_ext, M_ext, L_ext, C_ext, hU_ext_open, hS_U_ext, hδ_ext, hM_ext, hL_ext,
      hC_ext, h_ext⟩ := exists_generalLdeStep_local_bounds hT hH_ext hf_ext hS_ext
  let U_S : Set (PhaseSpace n × ConfigSpace l) :=
    (⇑emb ⁻¹' U_ext) ∩ (Metric.thickening 1 S ∩ (Set.univ ×ˢ Metric.thickening (δ_μ / 3) S_μ))
  have hU_S_open : IsOpen U_S :=
    (hU_ext_open.preimage emb.continuous).inter
      (Metric.isOpen_thickening.inter (isOpen_univ.prod Metric.isOpen_thickening))
  have hSU_S : S ⊆ U_S := fun x hx ↦
    ⟨hS_U_ext ⟨x, hx, rfl⟩, Metric.self_subset_thickening zero_lt_one S hx,
      trivial, Metric.self_subset_thickening (by positivity) S_μ ⟨x, hx, rfl⟩⟩
  have hU_S_I : U_S ⊆ Set.univ ×ˢ I := fun x hx ↦
    ⟨trivial, hthick_I (Metric.thickening_mono (by linarith) S_μ hx.2.2.2)⟩
  let S_fst : Set (PhaseSpace n) := Prod.fst '' S
  have hS_fst_comp : IsCompact S_fst := hS.image continuous_fst
  let K_fst : Set (PhaseSpace n) := Metric.cthickening (2 : ℝ) S_fst
  have hK_fst_comp : IsCompact K_fst := hS_fst_comp.cthickening
  let K_μ : Set (ConfigSpace l) := Metric.cthickening (δ_μ / 2) S_μ
  have hK_μ_comp : IsCompact K_μ := hS_μ.cthickening
  let K_box : Set (PhaseSpace n × ConfigSpace l) := K_fst ×ˢ K_μ
  let V_box : Set (PhaseSpace n × ConfigSpace l) :=
    Metric.thickening 3 S_fst ×ˢ Metric.thickening (2 * δ_μ / 3) S_μ
  have hK_box_comp : IsCompact K_box := hK_fst_comp.prod hK_μ_comp
  have hV_box_open : IsOpen V_box := Metric.isOpen_thickening.prod Metric.isOpen_thickening
  have hKV_box : K_box ⊆ V_box :=
    Set.prod_mono (Metric.cthickening_subset_thickening (δ₁ := ⟨2, by positivity⟩)
      (by change (2 : ℝ) < 3; norm_num) S_fst)
      (Metric.cthickening_subset_thickening (δ₁ := ⟨δ_μ / 2, (half_pos hδμ).le⟩)
        (by change δ_μ / 2 < 2 * δ_μ / 3; linarith) S_μ)
  have hV_box_I : V_box ⊆ Set.univ ×ˢ I := fun x hx ↦
    ⟨trivial, hthick_I (Metric.thickening_mono (by linarith) S_μ hx.2)⟩
  let gradP_fun : (PhaseSpace n × ConfigSpace l) × ℝ → ConfigSpace n := fun p ↦
    gradVec (fun p' ↦ H ((p.1.1.1, p'), p.2, p.1.2)) p.1.1.2
  have hgradP_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) gradP_fun (V_box ×ˢ Set.Icc 0 T) := by
    have hvf := contDiffOn_paramForcedHamiltonianVecField hT hI hH hf
    have h1 : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
        (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
          paramForcedHamiltonianVecField H f p.1.1 p.2 p.1.2)
        (V_box ×ˢ Set.Icc 0 T) :=
      hvf.comp ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn)
        fun p hp ↦ ⟨trivial, hp.2, (hV_box_I hp.1).2⟩
    exact contDiff_fst.comp_contDiffOn h1
  obtain ⟨B_0, hB_0⟩ := (hK_box_comp.prod isCompact_Icc).exists_bound_of_continuousOn
    (hgradP_cd.continuousOn.mono (Set.prod_mono_left hKV_box))
  let B_P : ℝ := max B_0 1
  have hBP_pos : 0 < B_P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBP_le : ∀ p ∈ K_box ×ˢ Set.Icc 0 T, ‖gradP_fun p‖ ≤ B_P := fun p hp ↦
    (hB_0 p hp).trans (le_max_left _ _)
  let dgradP_fun : (PhaseSpace n × ConfigSpace l) × ℝ →
      ((PhaseSpace n × ConfigSpace l) × ℝ →L[ℝ] ConfigSpace n) :=
    fun p ↦ fderivWithin ℝ gradP_fun (V_box ×ˢ Set.Icc 0 T) p
  have hdgradP_cont : ContinuousOn dgradP_fun (K_box ×ˢ Set.Icc 0 T) :=
    (hgradP_cd.continuousOn_fderivWithin
      (UniqueDiffOn.prod hV_box_open.uniqueDiffOn (uniqueDiffOn_Icc hT))
      (by exact_mod_cast (Nat.succ_pos r))).mono (Set.prod_mono_left hKV_box)
  obtain ⟨B_1, hB_1⟩ := (hK_box_comp.prod isCompact_Icc).exists_bound_of_continuousOn hdgradP_cont
  let B_G : ℝ := max B_P (max B_1 1)
  have hBG_pos : 0 < B_G := lt_of_lt_of_le hBP_pos (le_max_left _ _)
  have hB1_le : ∀ p ∈ K_box ×ˢ Set.Icc 0 T, ‖dgradP_fun p‖ ≤ B_G := fun p hp ↦
    (hB_1 p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  let ρ : ℝ := 1 / 2
  have hρ_pos : 0 < ρ := by positivity
  let δ_S : ℝ := min δ_ext (min (ρ / (2 * (C_ext + B_G))) (1 / (2 * B_G)))
  have hδS_pos : 0 < δ_S :=
    lt_min hδ_ext (lt_min (div_pos hρ_pos (by positivity)) (div_pos zero_lt_one (by positivity)))
  let c_emb : ℝ := max 1 (‖emb‖ ^ (r + 1))
  let C_step : ℝ := c_emb * C_ext
  let M_S : ℝ := max 1 (‖emb‖ ^ r) * M_ext
  let L_S : ℝ := C_ext * ‖emb‖ + 1
  have hCstep_pos : 0 < C_step :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hC_ext
  have hMS_pos : 0 < M_S :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hM_ext
  have hLS_pos : 0 < L_S := by positivity
  refine ⟨U_S, δ_S, M_S, L_S, C_step, hU_S_open, hSU_S, hU_S_I, hδS_pos, hMS_pos, hLS_pos,
    hCstep_pos, fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  have hΔt_abs : |Δt| < δ_S := abs_lt.mpr hΔt
  have hΔt_ext : Δt ∈ Set.Ioo (-δ_ext) δ_ext :=
    abs_lt.mp (hΔt_abs.trans_le (min_le_left _ _))
  obtain ⟨h_step_ext, h_cd_ext, h_pt_ext, h_cr_step_ext, h_cr_cons_ext, _⟩ :=
    h_ext Δt hΔt_ext t₀ ht₀
  let Φ_ext : PhaseSpace (n + l) → PhaseSpace (n + l) :=
    generalLdeStep H_ext f_ext (t₀ + Δt) t₀
  have hη_zero : ∀ x ∈ U_S, ((concatConfigEquiv n l).symm (Φ_ext (emb x)).1).2 = x.2 :=
    fun x hx ↦ by
      have hs1 := ((isGeneralLdeEulerStep_iff _ _ _ _ _ _).mp (h_step_ext (emb x) hx.1)).1
      have hgrad_indep := liftCutHam_gradP_indep hKI hχ0 hH
        (Φ_ext (emb x)).1 (emb x).2 ht₀
      have hres := congrArg (fun w ↦ ((concatConfigEquiv n l).symm w).2) hs1
      rw [map_add, map_smul, Prod.snd_add, Prod.smul_snd, hgrad_indep, smul_zero, add_zero] at hres
      simpa [Φ_ext, emb, liftEmbed_apply] using hres
  have h_pt_bound : ∀ x ∈ U_S, ‖prj (Φ_ext (emb x)) - x.1‖ ≤ C_ext * |Δt| := fun x hx ↦ by
    calc ‖prj (Φ_ext (emb x)) - x.1‖
      _ = ‖prj (Φ_ext (emb x) - emb x)‖ := by rw [map_sub, liftProj_liftEmbed]
      _ ≤ ‖prj‖ * ‖Φ_ext (emb x) - emb x‖ := prj.le_opNorm _
      _ ≤ 1 * (C_ext * |Δt|) := mul_le_mul hprj_norm (h_pt_ext (emb x) hx.1) (norm_nonneg _)
          zero_le_one
      _ = C_ext * |Δt| := one_mul _
  have hQ₁_of_US : ∀ x ∈ U_S,
      (Φ_ext (emb x)).1 = concatConfigEquiv n l ((prj (Φ_ext (emb x))).1, x.2) := fun x hx ↦ by
    apply (concatConfigEquiv n l).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext rfl (hη_zero x hx)
  have h_lift_euler : ∀ x ∈ U_S, IsGeneralLdeEulerStep (fun p ↦ H (p.1, p.2, x.2))
      (fun p ↦ f (p.1, p.2, x.2)) t₀ Δt x.1 (prj (Φ_ext (emb x))) := by
    intro x hx
    rw [isGeneralLdeEulerStep_iff]
    have h_ext_step := (isGeneralLdeEulerStep_iff _ _ _ _ _ _).mp (h_step_ext (emb x) hx.1)
    have hμ_mem : x.2 ∈ I := (hU_S_I hx).2
    have hχ_x : χ x.2 = 1 := hχ1 x.2 hx.2.2.2
    let z₁ : PhaseSpace n := prj (Φ_ext (emb x))
    have hQ₁_eq : (Φ_ext (emb x)).1 = concatConfigEquiv n l (z₁.1, x.2) := hQ₁_of_US x hx
    have hp₀ : ((concatConfigEquiv n l).symm (emb x).2).1 = x.1.2 := by
      simp [emb, liftEmbed_apply]
    have hgrad_p := liftCutHam_gradP_proj_fst (H := H) hQ₁_eq hp₀ hχ_x
      (differentiableAt_paramH_p hH z₁.1 x.1.2 ht₀ hμ_mem)
    have hgrad_q := liftCutHam_gradQ_proj_fst (H := H) hQ₁_eq hp₀ hχ_x
      (differentiableAt_liftCutHam_Q χ H hH_ext (Φ_ext (emb x)).1 (emb x).2 ht₀)
      (differentiableAt_paramH_q hH z₁.1 x.1.2 ht₀ hμ_mem)
    refine ⟨?_, ?_⟩
    · have hres := congrArg (fun w ↦ ((concatConfigEquiv n l).symm w).1) h_ext_step.1
      rw [map_add, map_smul, Prod.fst_add, Prod.smul_fst, hgrad_p] at hres
      simpa [z₁, prj, liftProj_apply, emb, liftEmbed_apply] using hres
    · have hres := congrArg (fun w ↦ ((concatConfigEquiv n l).symm w).1) h_ext_step.2
      have hf_eq : ((concatConfigEquiv n l).symm
          (f_ext (((Φ_ext (emb x)).1, (emb x).2), t₀))).1 = f ((z₁.1, x.1.2), t₀, x.2) := by
        dsimp only [f_ext, liftCutForce]
        rw [hQ₁_eq]
        simp [emb, liftEmbed_apply, hχ_x]
      rw [map_add, map_smul, map_add, map_neg, Prod.fst_add, Prod.smul_fst, Prod.fst_add,
        Prod.fst_neg, hgrad_q, hf_eq] at hres
      rw [hp₀] at hres
      simpa only [z₁, prj, liftProj_apply] using hres
  have hΦ_eq_lift : ∀ x ∈ U_S,
      paramGeneralLdeStep H f (t₀ + Δt) t₀ x = prj (Φ_ext (emb x)) := by
    intro x hx
    let z₁ : PhaseSpace n := prj (Φ_ext (emb x))
    have h_euler := (isGeneralLdeEulerStep_iff _ _ _ _ _ _).mp (h_lift_euler x hx)
    have hq₁_dist : dist z₁.1 x.1.1 ≤ ρ := by
      rw [dist_eq_norm]
      have h1 : ‖z₁.1 - x.1.1‖ ≤ C_ext * |Δt| :=
        (norm_fst_le (z₁ - x.1)).trans (h_pt_bound x hx)
      have hle : |Δt| ≤ ρ / (2 * (C_ext + B_G)) :=
        hΔt_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hne : C_ext + B_G ≠ 0 := by positivity
      have h3 : (C_ext + B_G) * |Δt| ≤ ρ / 2 :=
        (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hne])
      have h2 : C_ext * |Δt| ≤ (C_ext + B_G) * |Δt| :=
        mul_le_mul_of_nonneg_right (by linarith [hBG_pos]) (abs_nonneg Δt)
      dsimp only [ρ] at h3 ⊢; linarith
    have hball_box : ∀ q ∈ Metric.closedBall x.1.1 ρ, ((q, x.1.2), x.2) ∈ K_box := by
      intro q hq
      obtain ⟨s, hsS, hxs⟩ := Metric.mem_thickening_iff.mp hx.2.1
      have hd_fst : dist (q, x.1.2) s.1 ≤ 2 := by
        have hq_d : dist (q, x.1.2) x.1 ≤ ρ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact Metric.mem_closedBall.mp hq
        have hx1_d : dist x.1 s.1 < 1 := by
          rw [dist_eq_norm] at hxs ⊢
          exact lt_of_le_of_lt (norm_fst_le (x - s)) hxs
        dsimp only [ρ] at hq_d
        linarith [dist_triangle (q, x.1.2) x.1 s.1]
      have hs1_mem : s.1 ∈ S_fst := ⟨s, hsS, rfl⟩
      have hmem_fst : (q, x.1.2) ∈ K_fst :=
        Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hs1_mem).trans
          (by simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd_fst))
      have hmem_μ : x.2 ∈ K_μ :=
        Metric.thickening_subset_cthickening (δ_μ / 2) S_μ
          (Metric.thickening_mono (by linarith) S_μ hx.2.2.2)
      exact ⟨hmem_fst, hmem_μ⟩
    have h_maps : ∀ q ∈ Metric.closedBall x.1.1 ρ,
        dist (x.1.1 + ((t₀ + Δt) - t₀) • gradVec (fun p ↦ H ((q, p), t₀, x.2)) x.1.2)
          x.1.1 ≤ ρ := fun q hq ↦ by
      rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hbp : ‖gradP_fun (((q, x.1.2), x.2), t₀)‖ ≤ B_P :=
        hBP_le _ ⟨hball_box q hq, ht₀⟩
      have hle : |Δt| ≤ ρ / (2 * (C_ext + B_G)) :=
        hΔt_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hbp_bg : B_P ≤ B_G := le_max_left _ _
      have hne : C_ext + B_G ≠ 0 := by positivity
      calc |Δt| * ‖gradVec (fun p ↦ H ((q, p), t₀, x.2)) x.1.2‖
        _ ≤ |Δt| * B_P := mul_le_mul_of_nonneg_left hbp (abs_nonneg Δt)
        _ ≤ |Δt| * (C_ext + B_G) := mul_le_mul_of_nonneg_left (by linarith [hC_ext]) (abs_nonneg Δt)
        _ ≤ ρ / 2 := (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
            (by field_simp [hne])
        _ ≤ ρ := by linarith
    have h_lip : ∀ q₁ ∈ Metric.closedBall x.1.1 ρ, ∀ q₂ ∈ Metric.closedBall x.1.1 ρ,
        dist (x.1.1 + ((t₀ + Δt) - t₀) • gradVec (fun p ↦ H ((q₁, p), t₀, x.2)) x.1.2)
          (x.1.1 + ((t₀ + Δt) - t₀) • gradVec (fun p ↦ H ((q₂, p), t₀, x.2)) x.1.2) ≤
          (1 / 2 : ℝ) * dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ ↦ by
      simp only [add_sub_cancel_left, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
        norm_smul, Real.norm_eq_abs]
      have hmvt := norm_gradP_sub_le_of_closedBall hρ_pos hBG_pos.le hKV_box (fun _ ↦ rfl)
        hgradP_cd hB1_le ht₀ hball_box hq₁ hq₂
      have hle : |Δt| ≤ 1 / (2 * B_G) :=
        hΔt_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hdt_half : |Δt| * B_G ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hle hBG_pos.le).trans_eq (by field_simp [hBG_pos.ne'])
      exact (mul_le_mul_of_nonneg_left hmvt (abs_nonneg Δt)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdt_half (norm_nonneg _))
    have hsp := generalLdeStep_spec_of_contraction
      (fun p ↦ H (p.1, p.2, x.2)) (fun p ↦ f (p.1, p.2, x.2)) (t₀ + Δt) t₀ x.1 hρ_pos
      h_maps h_lip
    have hq_eq : (paramGeneralLdeStep H f (t₀ + Δt) t₀ x).1 = z₁.1 :=
      (hsp.2.2 z₁.1 (Metric.mem_closedBall.mpr hq₁_dist) (by
        simpa only [add_sub_cancel_left] using h_euler.1)).symm
    have hq_eq' : (generalLdeStep (fun p ↦ H (p.1, p.2, x.2)) (fun p ↦ f (p.1, p.2, x.2))
        (t₀ + Δt) t₀ x.1).1 = z₁.1 := hq_eq
    refine Prod.ext hq_eq ?_
    rw [paramGeneralLdeStep_def, generalLdeStep_snd, hq_eq']
    simpa only [add_sub_cancel_left] using h_euler.2.symm
  have hΦ_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramGeneralLdeStep H f (t₀ + Δt) t₀) U_S :=
    (prj.contDiff.comp_contDiffOn (h_cd_ext.comp (s := U_S) emb.contDiff.contDiffOn
      fun _ hx ↦ hx.1)).congr hΦ_eq_lift
  have hstep_rel : ∀ x ∈ U_S, IsGeneralLdeEulerStep (fun p ↦ H (p.1, p.2, x.2))
      (fun p ↦ f (p.1, p.2, x.2)) t₀ Δt x.1 (paramGeneralLdeStep H f (t₀ + Δt) t₀ x) :=
    fun x hx ↦ (hΦ_eq_lift x hx).symm ▸ h_lift_euler x hx
  have h_step_cr : crNormOn (r + 1) S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x - x.1) ≤
      C_step * |Δt| := by
    have hdiff_ext : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fun z ↦ Φ_ext z - z) U_ext :=
      h_cd_ext.sub contDiffOn_id
    have hdiff_prj : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fun z ↦ prj (Φ_ext z - z)) U_ext :=
      prj.contDiff.comp_contDiffOn hdiff_ext
    have heq_on : Set.EqOn (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x - x.1)
        ((fun z ↦ prj (Φ_ext z - z)) ∘ ⇑emb) U_S := fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [hΦ_eq_lift x hx, map_sub, liftProj_liftEmbed]
    have hcr_eq : crNormOn (r + 1) S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x - x.1) =
        crNormOn (r + 1) S ((fun z ↦ prj (Φ_ext z - z)) ∘ ⇑emb) := by
      rw [crNormOn_def, crNormOn_def]
      refine Finset.sup'_congr _ rfl fun l _ ↦ ?_
      simp only [derivSupOn_def]; congr 1; refine Set.image_congr fun x hx ↦ ?_
      rw [iteratedFDeriv_eq_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_S_open.mem_nhds (hSU_S hx)) heq_on) l]
    rw [hcr_eq]
    have h1 := crNormOn_clm_comp_right_le hS hU_S_open hSU_S hS_ext hU_ext_open hS_U_ext emb
      (fun x hx ↦ ⟨x, hx, rfl⟩) hdiff_prj
    have h2 : crNormOn (r + 1) S_ext (fun z ↦ prj (Φ_ext z - z)) ≤
        crNormOn (r + 1) S_ext (fun z ↦ Φ_ext z - z) :=
      crNormOn_clm_comp_left_le_of_eqOn hS_ext hU_ext_open hS_U_ext prj hprj_norm hdiff_ext
        fun _ _ ↦ rfl
    calc crNormOn (r + 1) S ((fun z ↦ prj (Φ_ext z - z)) ∘ ⇑emb)
      _ ≤ c_emb * crNormOn (r + 1) S_ext (fun z ↦ prj (Φ_ext z - z)) := h1
      _ ≤ c_emb * crNormOn (r + 1) S_ext (fun z ↦ Φ_ext z - z) :=
          mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _))
      _ ≤ c_emb * (C_ext * |Δt|) :=
          mul_le_mul_of_nonneg_left h_cr_step_ext (le_trans zero_le_one (le_max_left _ _))
      _ = C_step * |Δt| := by ring
  have h_cons_cr : crNormOn r S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x -
      (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) ≤ M_S * Δt ^ 2 := by
    have hvf_ext_on : ContDiffOn ℝ (r : ℕ∞)
        (fun z ↦ forcedHamiltonianVecField H_ext f_ext z t₀) U_ext :=
      (((contDiffOn_forcedHamiltonianVecField hT hH_ext hf_ext).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, ht₀⟩).mono (Set.subset_univ U_ext)
    have hdiff_ext : ContDiffOn ℝ (r : ℕ∞)
        (fun z ↦ Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀)) U_ext :=
      (h_cd_ext.of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub
        (contDiffOn_id.add (hvf_ext_on.const_smul Δt))
    have hdiff_prj : ContDiffOn ℝ (r : ℕ∞)
        (fun z ↦ prj (Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀))) U_ext :=
      prj.contDiff.comp_contDiffOn hdiff_ext
    have heq_on : Set.EqOn
        (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x -
          (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2))
        ((fun z ↦ prj (Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀))) ∘
          ⇑emb) U_S := by
      intro x hx
      have hμ_mem : x.2 ∈ I := (hU_S_I hx).2
      have hχ_x : χ x.2 = 1 := hχ1 x.2 hx.2.2.2
      have hp_eq : ((concatConfigEquiv n l).symm (emb x).2).1 = x.1.2 := by
        simp [emb, liftEmbed_apply]
      have hQ_eq : (emb x).1 = concatConfigEquiv n l (x.1.1, x.2) := by
        simp [emb, liftEmbed_apply]
      have hgrad_p := liftCutHam_gradP_proj_fst (H := H) hQ_eq hp_eq hχ_x
        (differentiableAt_paramH_p hH x.1.1 x.1.2 ht₀ hμ_mem)
      have hgrad_q := liftCutHam_gradQ_proj_fst (H := H) hQ_eq hp_eq hχ_x
        (differentiableAt_liftCutHam_Q χ H hH_ext (emb x).1 (emb x).2 ht₀)
        (differentiableAt_paramH_q hH x.1.1 x.1.2 ht₀ hμ_mem)
      have hf_p : ((concatConfigEquiv n l).symm (f_ext (emb x, t₀))).1 = f (x.1, t₀, x.2) := by
        dsimp only [f_ext, liftCutForce]
        simp [emb, liftEmbed_apply, hχ_x]
      have hvf_proj : prj (forcedHamiltonianVecField H_ext f_ext (emb x) t₀) =
          paramForcedHamiltonianVecField H f x.1 t₀ x.2 := by
        refine Prod.ext ?_ ?_
        · change ((concatConfigEquiv n l).symm
            (gradVec (fun p ↦ liftCutHam χ H (((emb x).1, p), t₀)) (emb x).2)).1 = _
          rw [hgrad_p]; rfl
        · change ((concatConfigEquiv n l).symm
            (-gradVec (fun q ↦ liftCutHam χ H ((q, (emb x).2), t₀)) (emb x).1 +
              f_ext (emb x, t₀))).1 = _
          rw [map_add, map_neg, Prod.fst_add, Prod.fst_neg, hgrad_q, hf_p]; rfl
      dsimp only [Function.comp_apply]
      rw [hΦ_eq_lift x hx, map_sub, map_add, map_smul, liftProj_liftEmbed, hvf_proj]
    have hcr_eq : crNormOn r S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x -
          (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) =
        crNormOn r S ((fun z ↦ prj (Φ_ext z -
          (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀))) ∘ ⇑emb) := by
      rw [crNormOn_def, crNormOn_def]
      refine Finset.sup'_congr _ rfl fun l _ ↦ ?_
      simp only [derivSupOn_def]; congr 1; refine Set.image_congr fun x hx ↦ ?_
      rw [iteratedFDeriv_eq_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_S_open.mem_nhds (hSU_S hx)) heq_on) l]
    rw [hcr_eq]
    have h1 := crNormOn_clm_comp_right_le hS hU_S_open hSU_S hS_ext hU_ext_open hS_U_ext emb
      (fun x hx ↦ ⟨x, hx, rfl⟩) hdiff_prj
    have h2 : crNormOn r S_ext
          (fun z ↦ prj (Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀))) ≤
        crNormOn r S_ext
          (fun z ↦ Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀)) :=
      crNormOn_clm_comp_left_le_of_eqOn hS_ext hU_ext_open hS_U_ext prj hprj_norm hdiff_ext
        fun _ _ ↦ rfl
    calc crNormOn r S ((fun z ↦ prj (Φ_ext z -
            (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀))) ∘ ⇑emb)
      _ ≤ max 1 (‖emb‖ ^ r) * crNormOn r S_ext
            (fun z ↦ prj (Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀))) := h1
      _ ≤ max 1 (‖emb‖ ^ r) * crNormOn r S_ext
            (fun z ↦ Φ_ext z - (z + Δt • forcedHamiltonianVecField H_ext f_ext z t₀)) :=
          mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _))
      _ ≤ max 1 (‖emb‖ ^ r) * (M_ext * Δt ^ 2) :=
          mul_le_mul_of_nonneg_left h_cr_cons_ext (le_trans zero_le_one (le_max_left _ _))
      _ = M_S * Δt ^ 2 := by ring
  refine ⟨hstep_rel, hΦ_cd, h_step_cr, h_cons_cr, fun x hx ↦ ?_⟩
  let fstCLM : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hfst_norm : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  let rem : (PhaseSpace n × ConfigSpace l) → PhaseSpace n := fun y ↦ prj (Φ_ext (emb y) - emb y)
  have hev_add : paramGeneralLdeStep H f (t₀ + Δt) t₀ =ᶠ[𝓝 x] ⇑fstCLM + rem := by
    filter_upwards [hU_S_open.mem_nhds (hSU_S hx)] with y hy
    rw [hΦ_eq_lift y hy]
    dsimp only [Pi.add_apply, fstCLM, rem]
    rw [map_sub, liftProj_liftEmbed, ContinuousLinearMap.coe_fst']
    abel
  have hd_ext : DifferentiableAt ℝ (fun z ↦ Φ_ext z - z) (emb x) :=
    (((h_cd_ext.sub contDiffOn_id).of_le
      (Nat.cast_le.mpr (by omega : 1 ≤ r + 1))).contDiffAt
      (hU_ext_open.mem_nhds (hS_U_ext ⟨x, hx, rfl⟩))).differentiableAt one_ne_zero
  have hd_rem : DifferentiableAt ℝ rem x :=
    (prj.differentiableAt.comp _ hd_ext).comp x emb.differentiableAt
  have hfd_rem : fderiv ℝ rem x =
      prj.comp ((fderiv ℝ (fun z ↦ Φ_ext z - z) (emb x)).comp emb) :=
    ((prj.hasFDerivAt.comp (emb x) hd_ext.hasFDerivAt).comp x emb.hasFDerivAt).fderiv
  have hfd_ext_sub : ‖fderiv ℝ (fun z ↦ Φ_ext z - z) (emb x)‖ ≤ C_ext * |Δt| := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact (norm_iteratedFDeriv_le_crNormOn hS_ext hU_ext_open hS_U_ext
      (h_cd_ext.sub contDiffOn_id) (by omega) ⟨x, hx, rfl⟩).trans h_cr_step_ext
  have hrem_norm : ‖fderiv ℝ rem x‖ ≤ (C_ext * ‖emb‖) * |Δt| := by
    rw [hfd_rem]
    calc ‖prj.comp ((fderiv ℝ (fun z ↦ Φ_ext z - z) (emb x)).comp emb)‖
      _ ≤ ‖prj‖ * ‖(fderiv ℝ (fun z ↦ Φ_ext z - z) (emb x)).comp emb‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ (fun z ↦ Φ_ext z - z) (emb x)‖ * ‖emb‖) :=
          mul_le_mul hprj_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (C_ext * |Δt|) * ‖emb‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hfd_ext_sub (norm_nonneg _)
      _ = (C_ext * ‖emb‖) * |Δt| := by ring
  rw [hev_add.fderiv_eq, fderiv_add fstCLM.differentiableAt hd_rem, fstCLM.fderiv]
  calc ‖fstCLM + fderiv ℝ rem x‖
    _ ≤ ‖fstCLM‖ + ‖fderiv ℝ rem x‖ := norm_add_le _ _
    _ ≤ 1 + (C_ext * ‖emb‖) * |Δt| := add_le_add hfst_norm hrem_norm
    _ ≤ 1 + L_S * |Δt| := by dsimp only [L_S]; linarith [abs_nonneg Δt]

end AugmentedLifting

end Papers.arxiv_2608_19688
end
end
