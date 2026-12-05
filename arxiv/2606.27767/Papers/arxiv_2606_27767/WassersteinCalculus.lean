module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v2),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Hessian
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Wasserstein Differential Calculus, Bregman Divergences, and Total Convexity

This module formalizes the foundational Wasserstein differential calculus, $L^2(\mu)$-lifted
chain rule, Wasserstein Bregman divergence, total convexity, relative convexity and smoothness,
and Bregman optimal transport distance from Clément Bonet, Pierre-Cyril Aubin-Frankowski, and
Youssef Mroueh, *Difference of Convex Programming in the Wasserstein Space with Applications to
MMD Optimization* (`arXiv:2606.27767v2`).

## Main declarations

- **Carriers and $L^2(\mu)$-pushforward**: `Papers.arxiv_2606_27767.Euc`,
  `Papers.arxiv_2606_27767.P2`, `Papers.arxiv_2606_27767.P2Ac`,
  `Papers.arxiv_2606_27767.P2Supported`, `Papers.arxiv_2606_27767.diracP2`,
  `Papers.arxiv_2606_27767.idLp`, `Papers.arxiv_2606_27767.pushforwardP2`,
  `Papers.arxiv_2606_27767.compLp`.
- **Wasserstein gradient and tangential uniqueness**: `IsWassersteinGradAt`,
  `IsWassersteinGradAt.unique`, `IsWDifferentiableAt`, `IsWDifferentiable`, `wassersteinGrad`,
  `wassersteinGrad_spec`.
- **$L^2(\mu)$-lifted functional, chain rule, and first-order optimality**: `liftedFunctional`,
  `HasLiftedGradAt`, `eq_of_isMinOn_lifted_sub_inner`.
- **Wasserstein Bregman divergence, total convexity, and Bregman Wasserstein distance**:
  `bregmanDivL2`, `wassersteinBregmanDiv`, `wassersteinBregmanDiv_three_point`,
  `halfSecondMoment`, `wassersteinBregmanDiv_halfSecondMoment`, `IsTotallyConvexCurve`,
  `IsTotallyConvex`, `isTotallyConvex_iff_curve`, `IsRelativelyConvexAlong`,
  `IsRelativelySmoothAlong`, `bregmanWassersteinDist`, `IsBregmanOptimalMap`,
  `bregmanWassersteinDist_le_wassersteinBregmanDiv`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. Carriers, Pushforward, and $L^2(\mu)$-Composition -/

section Carriers

/-- Ambient Euclidean space $\mathbb{R}^d$ equipped with its canonical inner product. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$ of Borel probability measures
with finite second moment. -/
abbrev P2 (d : ℕ) := TauCeti.WassersteinSpace 2 (Euc d)

/-- The subset $\mathcal{P}_{\mathrm{ac}}(\mathbb{R}^d) \subset \mathcal{P}_2(\mathbb{R}^d)$ of
measures absolutely continuous with respect to Lebesgue measure. -/
def P2Ac (d : ℕ) : Set (P2 d) :=
  {μ : P2 d | (μ : Measure (Euc d)) ≪ MeasureTheory.volume}

@[simp]
theorem mem_P2Ac_iff {d : ℕ} {μ : P2 d} :
    μ ∈ P2Ac d ↔ (μ : Measure (Euc d)) ≪ MeasureTheory.volume := Iff.rfl

/-- The subset $\mathcal{P}_2(\Omega) \subset \mathcal{P}_2(\mathbb{R}^d)$ of finite-second-moment
probability measures supported on $\Omega \subseteq \mathbb{R}^d$. -/
def P2Supported {d : ℕ} (Ω : Set (Euc d)) : Set (P2 d) :=
  {μ : P2 d | (μ : Measure (Euc d)) Ωᶜ = 0}

@[simp]
theorem mem_P2Supported_iff {d : ℕ} {Ω : Set (Euc d)} {μ : P2 d} :
    μ ∈ P2Supported Ω ↔ (μ : Measure (Euc d)) Ωᶜ = 0 := Iff.rfl

/-- Dirac mass $\delta_x$ as an element of $\mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def diracP2 {d : ℕ} (x : Euc d) : P2 d :=
  TauCeti.WassersteinSpace.mk (diracProba x) (TauCeti.hasFiniteMoment_dirac 2 x)

@[simp]
theorem coe_diracP2 {d : ℕ} (x : Euc d) :
    ((diracP2 x : ProbabilityMeasure (Euc d)) : Measure (Euc d)) = Measure.dirac x :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk (diracProba x) _)

theorem diracP2_mem_P2Supported {d : ℕ} {Ω : Set (Euc d)} {x : Euc d} (hx : x ∈ Ω) :
    diracP2 x ∈ P2Supported Ω := by
  simp [P2Supported, Measure.dirac_apply x, hx]

/-- The identity map $\mathrm{id} : \mathbb{R}^d \to \mathbb{R}^d$ viewed in $L^2(\mu)$ for
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def idLp {d : ℕ} (μ : P2 d) : Lp (Euc d) 2 (μ : Measure (Euc d)) :=
  (μ.hasFiniteMoment.memLp_id).toLp id

theorem idLp_ae_eq {d : ℕ} (μ : P2 d) :
    (idLp μ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] id :=
  (μ.hasFiniteMoment.memLp_id).coeFn_toLp

private lemma hasFiniteMoment_two_map_Lp {d : ℕ} (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    TauCeti.HasFiniteMoment 2 ((μ : Measure (Euc d)).map T) := by
  have hTm : AEMeasurable T (μ : Measure (Euc d)) := (Lp.aestronglyMeasurable T).aemeasurable
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hTm (0 : Euc d)]
  refine (memLp_congr_eNorm (Lp.aestronglyMeasurable T)
    (measurable_edist_left.comp_aemeasurable hTm).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)).1 (Lp.memLp T)
  simp [eDist_eq_eNorm_sub]

/-- Pushforward $T_\# \mu \in \mathcal{P}_2(\mathbb{R}^d)$ of $\mu \in \mathcal{P}_2(\mathbb{R}^d)$
by a map $T \in L^2(\mu)$. -/
noncomputable def pushforwardP2 {d : ℕ} (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : P2 d :=
  TauCeti.WassersteinSpace.mk ((μ : ProbabilityMeasure (Euc d)).map T) (by
    rw [ProbabilityMeasure.toMeasure_map]
    exact hasFiniteMoment_two_map_Lp μ T)

@[simp]
theorem coe_pushforwardP2 {d : ℕ} (μ : P2 d) (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    ((pushforwardP2 μ T : ProbabilityMeasure (Euc d)) : Measure (Euc d)) =
      (μ : Measure (Euc d)).map T := by
  rw [pushforwardP2, TauCeti.WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map]

theorem pushforwardP2_eq_of_ae_eq {d : ℕ} (μ : P2 d)
    {T S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (h : (T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] S) :
    pushforwardP2 μ T = pushforwardP2 μ S := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardP2, coe_pushforwardP2, Measure.map_congr h]

@[simp]
theorem pushforwardP2_idLp {d : ℕ} (μ : P2 d) : pushforwardP2 μ (idLp μ) = μ := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardP2, Measure.map_congr (idLp_ae_eq μ), Measure.map_id]

theorem dist_pushforwardP2_le {d : ℕ} (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    dist (pushforwardP2 μ T) (pushforwardP2 μ S) ≤ ‖T - S‖ := by
  rw [TauCeti.WassersteinSpace.dist_def, coe_pushforwardP2, coe_pushforwardP2, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (T - S)) ?_
  have hdiag : TauCeti.IsCoupling (TauCeti.graphPlan id (μ : Measure (Euc d)))
      (μ : Measure (Euc d)) (μ : Measure (Euc d)) :=
    TauCeti.isCoupling_graphPlan_id (μ : Measure (Euc d))
  have hW := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) hdiag
    (Lp.aestronglyMeasurable T) (Lp.aestronglyMeasurable S)
  refine hW.trans_eq ?_
  have hpair : AEMeasurable (fun ω : Euc d ↦ (ω, id ω)) (μ : Measure (Euc d)) :=
    (measurable_id.prodMk measurable_id).aemeasurable
  have hed : AEStronglyMeasurable (fun q : Euc d × Euc d ↦ edist (T q.1) (S q.2))
      (TauCeti.graphPlan id (μ : Measure (Euc d))) :=
    continuous_edist.comp_aestronglyMeasurable₂
      ((Lp.aestronglyMeasurable T).comp_quasiMeasurePreserving
        hdiag.measurePreserving_fst.quasiMeasurePreserving)
      ((Lp.aestronglyMeasurable S).comp_quasiMeasurePreserving
        hdiag.measurePreserving_snd.quasiMeasurePreserving)
  rw [TauCeti.graphPlan_def] at hed ⊢
  rw [eLpNorm_map_measure hed hpair]
  refine eLpNorm_congr_eNorm_ae (hed.comp_aemeasurable hpair)
    (Lp.aestronglyMeasurable (T - S)) ?_
  filter_upwards [Lp.coeFn_sub T S] with ω hω
  simp only [Function.comp_apply, id_eq, Pi.sub_apply, eNorm_eq_self, hω, eDist_eq_eNorm_sub]

theorem dist_pushforwardP2_idLp {d : ℕ} (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    dist (pushforwardP2 μ T) μ ≤ ‖T - idLp μ‖ := by
  simpa only [pushforwardP2_idLp] using dist_pushforwardP2_le μ T (idLp μ)

theorem norm_Lp_sq_eq_integral {d : ℕ} {μ : Measure (Euc d)} (f : Lp (Euc d) 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : Euc d → Euc d) x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq _)

theorem norm_toLp_sq_eq_integral {d : ℕ} {μ : Measure (Euc d)} {f : Euc d → Euc d}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_Lp_sq_eq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma memLp_comp_of_pushforward {d : ℕ} {μ : P2 d}
    (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    MemLp ((g : Euc d → Euc d) ∘ S) 2 (μ : Measure (Euc d)) := by
  have hg : MemLp (g : Euc d → Euc d) 2 ((μ : Measure (Euc d)).map S) := by
    simpa only [coe_pushforwardP2] using Lp.memLp g
  exact (memLp_map_measure_iff hg.aestronglyMeasurable
    (Lp.aestronglyMeasurable S).aemeasurable).mp hg

/-- Canonical composition $g \circ S \in L^2(\mu)$ of $S \in L^2(\mu)$ with
$g \in L^2(S_\# \mu)$. -/
noncomputable def compLp {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    Lp (Euc d) 2 (μ : Measure (Euc d)) :=
  (memLp_comp_of_pushforward S g).toLp ((g : Euc d → Euc d) ∘ S)

theorem compLp_ae_eq {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    (compLp S g : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] (g : Euc d → Euc d) ∘ S :=
  (memLp_comp_of_pushforward S g).coeFn_toLp

theorem compLp_congr_right {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    {g₁ g₂ : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))}
    (h : (g₁ : Euc d → Euc d) =ᵐ[(pushforwardP2 μ S : Measure (Euc d))] g₂) :
    compLp S g₁ = compLp S g₂ := by
  ext1
  have hmap : (g₁ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d)).map S] g₂ := by
    simpa only [coe_pushforwardP2] using h
  filter_upwards [compLp_ae_eq S g₁, compLp_ae_eq S g₂,
    ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hmap] with x hx₁ hx₂ hgx
  exact hx₁.trans (hgx.trans hx₂.symm)

theorem compLp_idLp {d : ℕ} (μ : P2 d)
    (g : Lp (Euc d) 2 (pushforwardP2 μ (idLp μ) : Measure (Euc d))) :
    (compLp (idLp μ) g : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] g := by
  filter_upwards [compLp_ae_eq (idLp μ) g, idLp_ae_eq μ] with x hx hid
  rw [hx, Function.comp_apply, hid, id_eq]

@[simp]
theorem norm_compLp {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    ‖compLp S g‖ = ‖g‖ := by
  have hg : MemLp (g : Euc d → Euc d) 2 ((μ : Measure (Euc d)).map S) := by
    simpa only [coe_pushforwardP2] using Lp.memLp g
  rw [compLp, Lp.norm_toLp,
    ← eLpNorm_map_measure hg.aestronglyMeasurable (Lp.aestronglyMeasurable S).aemeasurable,
    ← coe_pushforwardP2, Lp.norm_def]

theorem inner_compLp {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g₁ g₂ : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    inner ℝ (compLp S g₁) (compLp S g₂) = inner ℝ g₁ g₂ := by
  rw [L2.inner_def, L2.inner_def]
  have hae : AEStronglyMeasurable
      (fun y : Euc d ↦ ⟪(g₁ : Euc d → Euc d) y, (g₂ : Euc d → Euc d) y⟫)
      ((μ : Measure (Euc d)).map S) := by
    rw [← coe_pushforwardP2]
    exact (Lp.aestronglyMeasurable g₁).inner (Lp.aestronglyMeasurable g₂)
  have hmap : ∫ y, ⟪(g₁ : Euc d → Euc d) y, (g₂ : Euc d → Euc d) y⟫
      ∂((μ : Measure (Euc d)).map S) =
      ∫ x, ⟪(g₁ : Euc d → Euc d) (S x), (g₂ : Euc d → Euc d) (S x)⟫
        ∂(μ : Measure (Euc d)) :=
    integral_map (Lp.aestronglyMeasurable S).aemeasurable hae
  rw [← coe_pushforwardP2] at hmap
  rw [hmap]
  refine integral_congr_ae ?_
  filter_upwards [compLp_ae_eq S g₁, compLp_ae_eq S g₂] with x hx₁ hx₂
  simp only [hx₁, hx₂, Function.comp_apply]

private lemma compLp_binop {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (op : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d)) →
      Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d)) →
      Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d)))
    (op' : Lp (Euc d) 2 (μ : Measure (Euc d)) → Lp (Euc d) 2 (μ : Measure (Euc d)) →
      Lp (Euc d) 2 (μ : Measure (Euc d)))
    (f : Euc d → Euc d → Euc d)
    (hop : ∀ g₁ g₂, (op g₁ g₂ : Euc d → Euc d) =ᵐ[(pushforwardP2 μ S : Measure (Euc d))]
      fun y ↦ f (g₁ y) (g₂ y))
    (hop' : ∀ h₁ h₂, (op' h₁ h₂ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
      fun x ↦ f (h₁ x) (h₂ x))
    (g₁ g₂ : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    compLp S (op g₁ g₂) = op' (compLp S g₁) (compLp S g₂) := by
  ext1
  have hmap : (op g₁ g₂ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d)).map S]
      fun y ↦ f (g₁ y) (g₂ y) := by simpa only [coe_pushforwardP2] using hop g₁ g₂
  filter_upwards [compLp_ae_eq S (op g₁ g₂), hop' (compLp S g₁) (compLp S g₂),
    compLp_ae_eq S g₁, compLp_ae_eq S g₂,
    ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hmap] with x hx hsum hx₁ hx₂ h12
  rw [hx, Function.comp_apply, h12, hsum, hx₁, hx₂, Function.comp_apply, Function.comp_apply]

theorem compLp_add {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g₁ g₂ : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    compLp S (g₁ + g₂) = compLp S g₁ + compLp S g₂ :=
  compLp_binop S (· + ·) (· + ·) (· + ·) Lp.coeFn_add Lp.coeFn_add g₁ g₂

theorem compLp_sub {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (g₁ g₂ : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    compLp S (g₁ - g₂) = compLp S g₁ - compLp S g₂ :=
  compLp_binop S (· - ·) (· - ·) (· - ·) Lp.coeFn_sub Lp.coeFn_sub g₁ g₂

theorem compLp_smul {d : ℕ} {μ : P2 d} (S : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (c : ℝ) (g : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) :
    compLp S (c • g) = c • compLp S g := by
  ext1
  have hsmul : ∀ᵐ y ∂((μ : Measure (Euc d)).map S),
      ((c • g : Lp (Euc d) 2 (pushforwardP2 μ S : Measure (Euc d))) : Euc d → Euc d) y =
        c • (g : Euc d → Euc d) y := by
    rw [← coe_pushforwardP2]; exact Lp.coeFn_smul c g
  filter_upwards [compLp_ae_eq S (c • g), Lp.coeFn_smul c (compLp S g), compLp_ae_eq S g,
    ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hsmul] with x hx hs hx₁ h1
  rw [hx, Function.comp_apply, h1, hs, Pi.smul_apply, hx₁, Function.comp_apply]

end Carriers

/-! ### 2. Wasserstein Gradient and Tangential Uniqueness -/

section WassersteinGradient

/-- A tangent vector field $g \in T_\mu \mathcal{P}_2(\mathbb{R}^d) \subset L^2(\mu)$ is the
**Wasserstein gradient** of $\mathcal{F} : \mathcal{P}_2(\mathbb{R}^d) \to \mathbb{R}$ at $\mu$
if for all $\nu \in \mathcal{P}_2(\mathbb{R}^d)$ and quadratic optimal couplings
$\gamma \in \Pi_o(\mu, \nu)$,
$\mathcal{F}(\nu) = \mathcal{F}(\mu) + \int \langle g(x), y - x\rangle\,d\gamma(x, y) +
o(W_2(\mu, \nu))$. -/
def IsWassersteinGradAt {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (g : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  g ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ ν : P2 d, dist μ ν < δ →
      ∀ γ : Measure (Euc d × Euc d),
        TauCeti.IsOptimalCoupling (fun z : Euc d × Euc d ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
          (μ : Measure (Euc d)) (ν : Measure (Euc d)) →
        |F ν - F μ - ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ| ≤ ε * dist μ ν

theorem IsWassersteinGradAt.mem_tangentSpace {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {g : Lp (Euc d) 2 (μ : Measure (Euc d))} (hg : IsWassersteinGradAt F μ g) :
    g ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) :=
  hg.1

private lemma exists_opNorm_fderiv_gradient_le_of_compactSupport {d : ℕ} {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc d, ‖fderiv ℝ (∇ φ) x‖ ≤ M := by
  have hgrad_cont : Continuous (fderiv ℝ (∇ φ)) :=
    (hφ.gradient_right (m := 1) (by simp)).continuous_fderiv one_ne_zero
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun x ↦ by
      have hzero : ∇ φ = 0 := funext fun y ↦ TauCeti.gradient_of_notMem_tsupport (by simp [hemp])
      simp [hzero]⟩
  · obtain ⟨x₀, _, hx₀⟩ := hφc.isCompact.exists_isMaxOn hne hgrad_cont.norm.continuousOn
    refine ⟨max ‖fderiv ℝ (∇ φ) x₀‖ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact (hx₀ hx).trans (le_max_left _ _)
    · have hev : ∇ φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        exact TauCeti.gradient_of_notMem_tsupport hy
      rw [Filter.EventuallyEq.fderiv_eq hev]; simp

private lemma isOptimalCoupling_graphPlan_add_smul_gradient {d : ℕ} (μ : P2 d)
    {φ : Euc d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    {M : ℝ} (hbound : ∀ x : Euc d, ‖fderiv ℝ (∇ φ) x‖ ≤ M)
    {t : ℝ} (ht : |t| * M ≤ 1 / 2) :
    ∃ (ν : P2 d) (γ : Measure (Euc d × Euc d))
      (gLp : Lp (Euc d) 2 (μ : Measure (Euc d))),
      ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d)) =
        (μ : Measure (Euc d)).map (fun x ↦ x + t • ∇ φ x) ∧
      γ = TauCeti.graphPlan (fun x ↦ x + t • ∇ φ x) (μ : Measure (Euc d)) ∧
      (gLp : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] ∇ φ ∧
      TauCeti.IsOptimalCoupling (fun z : Euc d × Euc d ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        (μ : Measure (Euc d)) (ν : Measure (Euc d)) ∧
      dist μ ν = |t| * ‖gLp‖ := by
  let f : Euc d → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + t * φ x
  have h1 : ∀ x : Euc d, HasGradientAt (fun y : Euc d ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := fun x ↦ by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x
  have hf_grad : ∀ x : Euc d, HasGradientAt f (x + t • ∇ φ x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (h1 x).hasFDerivAt.add
      ((((hφ.of_le (by simp)).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).const_mul t)
      using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp
  have hf_diff : ∀ x : Euc d, DifferentiableAt ℝ f x := fun x ↦ (hf_grad x).differentiableAt
  have hgrad_eq : ∇ f = fun x ↦ x + t • ∇ φ x := funext fun x ↦ (hf_grad x).gradient
  have hφ_hess_diff : ∀ x : Euc d, DifferentiableAt ℝ (∇ φ) x := fun x ↦
    ((hφ.gradient_right (m := 1) (by simp)).differentiable one_ne_zero x)
  let H : Euc d → Euc d →L[ℝ] Euc d := fun x ↦
    ContinuousLinearMap.id ℝ (Euc d) + t • fderiv ℝ (∇ φ) x
  have hH : ∀ x : Euc d, HasFDerivAt (∇ f) (H x) x := fun x ↦ by
    rw [hgrad_eq]
    exact (hasFDerivAt_id x).add ((hφ_hess_diff x).hasFDerivAt.const_smul t)
  have hH_pos : ∀ x : Euc d, ∀ v : Euc d, 0 ≤ ⟪H x v, v⟫ := fun x v ↦ by
    simp only [H, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hcs : |t * ⟪fderiv ℝ (∇ φ) x v, v⟫| ≤ (|t| * M) * ‖v‖ ^ 2 := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      calc |⟪fderiv ℝ (∇ φ) x v, v⟫|
          ≤ ‖fderiv ℝ (∇ φ) x v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (∇ φ) x‖ * ‖v‖) * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖v‖) * ‖v‖ := by gcongr; exact hbound x
        _ = M * ‖v‖ ^ 2 := by ring
    have hlow := (abs_le.mp hcs).1
    nlinarith [sq_nonneg ‖v‖]
  have hf_conv : ConvexOn ℝ Set.univ f :=
    TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ (H := H)
      (fun x _ ↦ hf_diff x) (fun x _ ↦ hH x) (fun x _ v ↦ hH_pos x v)
  let hm : MemLp (∇ φ) 2 (μ : Measure (Euc d)) :=
    hφc.memLp_gradient (hφ.of_le (by simp))
  let gLp : Lp (Euc d) 2 (μ : Measure (Euc d)) := hm.toLp (∇ φ)
  have hgLp_ae : (gLp : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] ∇ φ := hm.coeFn_toLp
  let TLp : Lp (Euc d) 2 (μ : Measure (Euc d)) := idLp μ + t • gLp
  let ν : P2 d := pushforwardP2 μ TLp
  have hT_ae : (TLp : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] fun x ↦ x + t • ∇ φ x := by
    filter_upwards [Lp.coeFn_add (idLp μ) (t • gLp), idLp_ae_eq μ,
      Lp.coeFn_smul t gLp, hgLp_ae] with x hadd hid hsmul hg
    rw [hadd, Pi.add_apply, hid, id_eq, hsmul, Pi.smul_apply, hg]
  have hν_eq : ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d)) =
      (μ : Measure (Euc d)).map (fun x ↦ x + t • ∇ φ x) := by
    rw [coe_pushforwardP2, Measure.map_congr hT_ae]
  have hT_meas : Measurable (fun x : Euc d ↦ x + t • ∇ φ x) :=
    measurable_id.add ((TauCeti.measurable_gradient φ).const_smul t)
  have hlaw : HasLaw (fun x : Euc d ↦ x + t • ∇ φ x)
      ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d)) (μ : Measure (Euc d)) :=
    ⟨hT_meas.aemeasurable, hν_eq.symm⟩
  let u : Euc d → EReal := fun x ↦ (f x : EReal)
  have hu_conv : Convex ℝ {p : Euc d × ℝ | u p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ (h₁ : (f x₁ : EReal) ≤ (r₁ : EReal))
      ⟨x₂, r₂⟩ (h₂ : (f x₂ : EReal) ≤ (r₂ : EReal)) a b ha hb hab
    rw [EReal.coe_le_coe_iff] at h₁ h₂
    change (f (a • x₁ + b • x₂) : EReal) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    exact (hf_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab).trans (by dsimp; nlinarith)
  have hu_grad : (∇ fun x ↦ (u x).toReal) = fun x ↦ x + t • ∇ φ x := by simpa [u] using hgrad_eq
  have hkot := TauCeti.isKantorovichOptimalTransportMap_gradient
    μ.hasFiniteMoment.memLp_id ν.hasFiniteMoment.memLp_id hu_conv
    (fun _ ↦ EReal.coe_ne_bot _)
    (Filter.Eventually.of_forall fun x ↦ ⟨EReal.coe_ne_top _, by simpa [u] using hf_diff x⟩)
    (by rwa [hu_grad])
  rw [hu_grad] at hkot
  have hopt_half := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hlaw (TauCeti.continuous_ofReal_norm_sub_sq_div_two (F := Euc d)).measurable.aemeasurable).1
    hkot
  have hopt := TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half
  let γ := TauCeti.graphPlan (fun x ↦ x + t • ∇ φ x) (μ : Measure (Euc d))
  have hdist : dist μ ν = |t| * ‖gLp‖ := by
    have hd_sq := TauCeti.WassersteinSpace.dist_sq_eq_integral hopt
    have hgraph_int : ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂γ =
        ∫ x : Euc d, ‖t • ∇ φ x‖ ^ 2 ∂(μ : Measure (Euc d)) := by
      have hmp : Measurable (fun x : Euc d ↦ (x, x + t • ∇ φ x)) :=
        measurable_id.prodMk hT_meas
      dsimp only [γ]
      rw [TauCeti.graphPlan_def, integral_map hmp.aemeasurable
        (by fun_prop : Continuous fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
    have htsq : ∫ x : Euc d, ‖t • ∇ φ x‖ ^ 2 ∂(μ : Measure (Euc d)) = t ^ 2 * ‖gLp‖ ^ 2 := by
      simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [integral_const_mul, norm_toLp_sq_eq_integral hm]
    have hsq_eq : dist μ ν ^ 2 = (|t| * ‖gLp‖) ^ 2 := by
      rw [hd_sq, hgraph_int, htsq, mul_pow, sq_abs]
    have hnonneg : 0 ≤ |t| * ‖gLp‖ := by positivity
    nlinarith [dist_nonneg (x := μ) (y := ν)]
  exact ⟨ν, γ, gLp, hν_eq, rfl, hgLp_ae, hopt, hdist⟩

/-- **Uniqueness of the Wasserstein gradient in the tangent space**: if $g_1, g_2 \in
T_\mu \mathcal{P}_2(\mathbb{R}^d)$ both satisfy the first-order Wasserstein Taylor expansion
at $\mu$, then $g_1 = g_2$ in $L^2(\mu)$. -/
theorem IsWassersteinGradAt.unique {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {g₁ g₂ : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hg₁ : IsWassersteinGradAt F μ g₁) (hg₂ : IsWassersteinGradAt F μ g₂) :
    g₁ = g₂ := by
  let K : Submodule ℝ (Lp (Euc d) 2 (μ : Measure (Euc d))) :=
    { carrier := {f | inner ℝ f (g₁ - g₂) = 0}
      zero_mem' := inner_zero_left _
      add_mem' := fun {a b} (ha : inner ℝ a (g₁ - g₂) = 0) (hb : inner ℝ b (g₁ - g₂) = 0) ↦ by
        rw [Set.mem_ofPred_eq, inner_add_left, ha, hb, add_zero]
      smul_mem' := fun c {a} (ha : inner ℝ a (g₁ - g₂) = 0) ↦ by
        rw [Set.mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real, ha, mul_zero] }
  have hK : IsClosed (K : Set (Lp (Euc d) 2 (μ : Measure (Euc d)))) :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hle : TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) ≤ K := by
    refine (TauCeti.wassersteinTangentSpace_le_iff hK).2 fun φ hφ hφc gLp hgLp ↦ ?_
    change inner ℝ gLp (g₁ - g₂) = 0
    obtain ⟨M, hM, hbound⟩ := exists_opNorm_fderiv_gradient_le_of_compactSupport hφ hφc
    by_cases hgLp0 : ‖gLp‖ = 0
    · rw [norm_eq_zero.mp hgLp0, inner_zero_left]
    have hgLp_pos : 0 < ‖gLp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgLp0)
    suffices hzero : ∀ ε > 0, |inner ℝ gLp (g₁ - g₂)| ≤ ε * ‖gLp‖ by
      by_contra hne
      have habs_pos : 0 < |inner ℝ gLp (g₁ - g₂)| := abs_pos.mpr hne
      have := hzero (|inner ℝ gLp (g₁ - g₂)| / (2 * ‖gLp‖)) (by positivity)
      have hdiv : |inner ℝ gLp (g₁ - g₂)| / (2 * ‖gLp‖) * ‖gLp‖ =
          |inner ℝ gLp (g₁ - g₂)| / 2 := by field_simp
      linarith
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hg₁.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := hg₂.2 (ε / 2) (half_pos hε)
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let t : ℝ := min (1 / (2 * (M + 1))) (δ / (2 * ‖gLp‖))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have htM : |t| * M ≤ 1 / 2 := by
      rw [abs_of_pos ht_pos]
      have h1' : t ≤ 1 / (2 * (M + 1)) := min_le_left _ _
      calc t * M ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1' hM
        _ ≤ (1 / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = 1 / 2 := by field_simp
    obtain ⟨ν, γ, gLp', _, hγ_eq, hgLp', hopt, hdist⟩ :=
      isOptimalCoupling_graphPlan_add_smul_gradient μ hφ hφc hbound htM
    have hgLp_eq : gLp' = gLp := by
      ext1; filter_upwards [hgLp', hgLp] with x hx₁ hx₂; exact hx₁.trans hx₂.symm
    rw [hgLp_eq] at hdist
    have hdist_lt : dist μ ν < δ := by
      rw [hdist, abs_of_pos ht_pos]
      calc t * ‖gLp‖ ≤ (δ / (2 * ‖gLp‖)) * ‖gLp‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hb1 := h1 ν (lt_of_lt_of_le hdist_lt (min_le_left _ _)) γ hopt
    have hb2 := h2 ν (lt_of_lt_of_le hdist_lt (min_le_right _ _)) γ hopt
    have hT_meas : Measurable (fun x : Euc d ↦ x + t • ∇ φ x) :=
      measurable_id.add ((TauCeti.measurable_gradient φ).const_smul t)
    have hpair : ∀ g : Lp (Euc d) 2 (μ : Measure (Euc d)),
        ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ = t * inner ℝ gLp g := fun g ↦ by
      have hmp : Measurable (fun x : Euc d ↦ (x, x + t • ∇ φ x)) :=
        measurable_id.prodMk hT_meas
      have hfst : MeasureTheory.QuasiMeasurePreserving (Prod.fst : Euc d × Euc d → Euc d)
          (TauCeti.graphPlan (fun x ↦ x + t • ∇ φ x) (μ : Measure (Euc d)))
          (μ : Measure (Euc d)) := by
        rw [← hγ_eq]
        exact hopt.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving
      have hg_ae : AEStronglyMeasurable
          (fun z : Euc d × Euc d ↦ ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫)
          (Measure.map (fun x ↦ (x, x + t • ∇ φ x)) (μ : Measure (Euc d))) := by
        rw [← TauCeti.graphPlan_def]
        exact ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hfst).inner
          (continuous_snd.sub continuous_fst).aestronglyMeasurable
      rw [hγ_eq, TauCeti.graphPlan_def, integral_map hmp.aemeasurable hg_ae,
        L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hgLp] with x hx
      simp [hx, inner_smul_right]
    have hdiff : t * inner ℝ gLp (g₁ - g₂) =
        (F ν - F μ - ∫ z, ⟪g₂ z.1, z.2 - z.1⟫ ∂γ) -
          (F ν - F μ - ∫ z, ⟪g₁ z.1, z.2 - z.1⟫ ∂γ) := by
      rw [inner_sub_right, mul_sub, hpair g₁, hpair g₂]; ring
    have hdist' : dist μ ν = t * ‖gLp‖ := hdist.trans (by rw [abs_of_pos ht_pos])
    have habs_le : t * |inner ℝ gLp (g₁ - g₂)| ≤ ε * (t * ‖gLp‖) := by
      rw [← abs_of_pos ht_pos, ← abs_mul, hdiff, abs_of_pos ht_pos, ← hdist']
      exact (abs_sub _ _).trans (by linarith [hb1, hb2])
    exact le_of_mul_le_mul_left (by linarith) ht_pos
  have hzero : inner ℝ (g₁ - g₂) (g₁ - g₂) = 0 :=
    hle (Submodule.sub_mem _ hg₁.1 hg₂.1)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- A functional $\mathcal{F} : \mathcal{P}_2(\mathbb{R}^d) \to \mathbb{R}$ is **W-differentiable**
at $\mu$ if it admits a Wasserstein gradient in $T_\mu \mathcal{P}_2(\mathbb{R}^d)$. -/
def IsWDifferentiableAt {d : ℕ} (F : P2 d → ℝ) (μ : P2 d) : Prop :=
  ∃ g, IsWassersteinGradAt F μ g

/-- A functional $\mathcal{F} : \mathcal{P}_2(\mathbb{R}^d) \to \mathbb{R}$ is **W-differentiable**
if it is W-differentiable at every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
def IsWDifferentiable {d : ℕ} (F : P2 d → ℝ) : Prop :=
  ∀ μ : P2 d, IsWDifferentiableAt F μ

theorem isWassersteinGradAt_iff {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {g : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    IsWassersteinGradAt F μ g ↔
      g ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ ν : P2 d, dist μ ν < δ →
          ∀ γ : Measure (Euc d × Euc d),
            TauCeti.IsOptimalCoupling (fun z : Euc d × Euc d ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
              (μ : Measure (Euc d)) (ν : Measure (Euc d)) →
            |F ν - F μ - ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ| ≤ ε * dist μ ν := Iff.rfl

theorem isWDifferentiableAt_iff {d : ℕ} {F : P2 d → ℝ} {μ : P2 d} :
    IsWDifferentiableAt F μ ↔ ∃ g, IsWassersteinGradAt F μ g := Iff.rfl

theorem isWDifferentiable_iff {d : ℕ} {F : P2 d → ℝ} :
    IsWDifferentiable F ↔ ∀ μ : P2 d, IsWDifferentiableAt F μ := Iff.rfl

/-- The unique Wasserstein gradient $\nabla_{W_2}\mathcal{F}(\mu) \in
T_\mu \mathcal{P}_2(\mathbb{R}^d) \subset L^2(\mu)$ of a W-differentiable functional at $\mu$
(defaulting to $0$ when $\mathcal{F}$ is not W-differentiable at $\mu$). -/
noncomputable def wassersteinGrad {d : ℕ} (F : P2 d → ℝ) (μ : P2 d) :
    Lp (Euc d) 2 (μ : Measure (Euc d)) := by
  classical
  exact if h : IsWDifferentiableAt F μ then Classical.choose h else 0

theorem wassersteinGrad_spec {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    (h : IsWDifferentiableAt F μ) :
    IsWassersteinGradAt F μ (wassersteinGrad F μ) := by
  classical
  rw [wassersteinGrad, dite_eq_left h]
  exact Classical.choose_spec h

theorem wassersteinGrad_mem_tangentSpace {d : ℕ} (F : P2 d → ℝ) (μ : P2 d) :
    wassersteinGrad F μ ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) := by
  classical
  by_cases h : IsWDifferentiableAt F μ
  · exact (wassersteinGrad_spec h).1
  · rw [wassersteinGrad, dite_eq_right h]
    exact Submodule.zero_mem _

theorem isWassersteinGradAt_iff_eq_wassersteinGrad {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    (h : IsWDifferentiableAt F μ) (g : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    IsWassersteinGradAt F μ g ↔ g = wassersteinGrad F μ :=
  ⟨fun hg ↦ hg.unique (wassersteinGrad_spec h), fun heq ↦ heq ▸ wassersteinGrad_spec h⟩

private lemma integrable_inner_of_memLp_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ((hf2.const_mul (1 / 2 : ℝ)).add (hg2.const_mul (1 / 2 : ℝ))).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  have hcs := abs_real_inner_le_norm (f x) (g x)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma integrable_inner_fst_sub_of_isCoupling {d : ℕ} {μ ν : P2 d}
    {γ : Measure (Euc d × Euc d)}
    (hγ : TauCeti.IsCoupling γ (μ : Measure (Euc d)) (ν : Measure (Euc d)))
    (f : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    Integrable (fun z : Euc d × Euc d ↦ ⟪(f : Euc d → Euc d) z.1, z.2 - z.1⟫) γ := by
  have hf : MemLp (fun z : Euc d × Euc d ↦ (f : Euc d → Euc d) z.1) 2 γ :=
    (Lp.memLp f).comp_measurePreserving hγ.measurePreserving_fst
  have hz1 : MemLp (fun z : Euc d × Euc d ↦ z.1) 2 γ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have hz2 : MemLp (fun z : Euc d × Euc d ↦ z.2) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  exact integrable_inner_of_memLp_two hf (hz2.sub hz1)

theorem isWassersteinGradAt_const {d : ℕ} (c : ℝ) (μ : P2 d) :
    IsWassersteinGradAt (fun _ ↦ c) μ 0 := by
  refine ⟨Submodule.zero_mem _, fun ε hε ↦ ⟨1, zero_lt_one, fun ν _ γ hγ ↦ ?_⟩⟩
  have h0 :
      ∫ z : Euc d × Euc d, ⟪(0 : Lp (Euc d) 2 (μ : Measure (Euc d))) z.1, z.2 - z.1⟫ ∂γ = 0 := by
    rw [← integral_zero (Euc d × Euc d) ℝ (μ := γ)]
    refine integral_congr_ae ?_
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      (Lp.coeFn_zero (Euc d) 2 (μ : Measure (Euc d)))] with z hz
    rw [hz, Pi.zero_apply, inner_zero_left]
  rw [h0]
  simp only [sub_self, abs_zero]
  exact mul_nonneg hε.le dist_nonneg

theorem IsWassersteinGradAt.add {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    {f g : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hf : IsWassersteinGradAt F μ f) (hg : IsWassersteinGradAt G μ g) :
    IsWassersteinGradAt (fun ν ↦ F ν + G ν) μ (f + g) := by
  refine ⟨Submodule.add_mem _ hf.1 hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ν hν γ hγ ↦ ?_⟩
  have hlin : ∫ z, ⟪(f + g) z.1, z.2 - z.1⟫ ∂γ =
      ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ + ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ := by
    rw [← integral_add (integrable_inner_fst_sub_of_isCoupling hγ.toIsCoupling f)
      (integrable_inner_fst_sub_of_isCoupling hγ.toIsCoupling g)]
    refine integral_congr_ae ?_
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      (Lp.coeFn_add f g)] with z hz
    rw [hz, Pi.add_apply, inner_add_left]
  rw [hlin]
  have htri : |(F ν + G ν) - (F μ + G μ) - (∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ +
      ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ)| ≤
      |F ν - F μ - ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ| + |G ν - G μ - ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ| := by
    convert abs_add_le (F ν - F μ - ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ)
      (G ν - G μ - ∫ z, ⟪g z.1, z.2 - z.1⟫ ∂γ) using 2
    ring
  linarith [htri, h1 ν (lt_of_lt_of_le hν (min_le_left _ _)) γ hγ,
    h2 ν (lt_of_lt_of_le hν (min_le_right _ _)) γ hγ]

theorem IsWassersteinGradAt.const_mul {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {f : Lp (Euc d) 2 (μ : Measure (Euc d))} (c : ℝ) (hf : IsWassersteinGradAt F μ f) :
    IsWassersteinGradAt (fun ν ↦ c * F ν) μ (c • f) := by
  by_cases hc : c = 0
  · subst hc; simpa using isWassersteinGradAt_const 0 μ
  refine ⟨Submodule.smul_mem _ c hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h1⟩ := hf.2 (ε / |c|) (div_pos hε (abs_pos.mpr hc))
  refine ⟨δ, hδ, fun ν hν γ hγ ↦ ?_⟩
  have hlin : ∫ z, ⟪(c • f) z.1, z.2 - z.1⟫ ∂γ = c * ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      (Lp.coeFn_smul c f)] with z hz
    rw [hz, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real]
  rw [hlin, show c * F ν - c * F μ - c * ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ =
      c * (F ν - F μ - ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ) by ring, abs_mul]
  calc |c| * |F ν - F μ - ∫ z, ⟪f z.1, z.2 - z.1⟫ ∂γ|
      ≤ |c| * ((ε / |c|) * dist μ ν) := mul_le_mul_of_nonneg_left (h1 ν hν γ hγ) (abs_nonneg c)
    _ = ε * dist μ ν := by field_simp

theorem IsWassersteinGradAt.neg {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {f : Lp (Euc d) 2 (μ : Measure (Euc d))} (hf : IsWassersteinGradAt F μ f) :
    IsWassersteinGradAt (fun ν ↦ -F ν) μ (-f) := by simpa using hf.const_mul (-1)

theorem IsWassersteinGradAt.sub {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    {f g : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hf : IsWassersteinGradAt F μ f) (hg : IsWassersteinGradAt G μ g) :
    IsWassersteinGradAt (fun ν ↦ F ν - G ν) μ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsWassersteinGradAt.const_add {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {f : Lp (Euc d) 2 (μ : Measure (Euc d))} (c : ℝ) (hf : IsWassersteinGradAt F μ f) :
    IsWassersteinGradAt (fun ν ↦ F ν + c) μ f := by
  simpa using hf.add (isWassersteinGradAt_const c μ)

private lemma wassersteinGrad_eq_of {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {g : Lp (Euc d) 2 (μ : Measure (Euc d))} (hg : IsWassersteinGradAt F μ g) :
    wassersteinGrad F μ = g :=
  (hg.unique (wassersteinGrad_spec ⟨g, hg⟩)).symm

theorem wassersteinGrad_add {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    (hF : IsWDifferentiableAt F μ) (hG : IsWDifferentiableAt G μ) :
    wassersteinGrad (fun ν ↦ F ν + G ν) μ = wassersteinGrad F μ + wassersteinGrad G μ :=
  wassersteinGrad_eq_of ((wassersteinGrad_spec hF).add (wassersteinGrad_spec hG))

theorem wassersteinGrad_sub {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    (hF : IsWDifferentiableAt F μ) (hG : IsWDifferentiableAt G μ) :
    wassersteinGrad (fun ν ↦ F ν - G ν) μ = wassersteinGrad F μ - wassersteinGrad G μ :=
  wassersteinGrad_eq_of ((wassersteinGrad_spec hF).sub (wassersteinGrad_spec hG))

theorem wassersteinGrad_const_mul {d : ℕ} {F : P2 d → ℝ} {μ : P2 d} (c : ℝ)
    (hF : IsWDifferentiableAt F μ) :
    wassersteinGrad (fun ν ↦ c * F ν) μ = c • wassersteinGrad F μ :=
  wassersteinGrad_eq_of ((wassersteinGrad_spec hF).const_mul c)

theorem wassersteinGrad_const_add {d : ℕ} {F : P2 d → ℝ} {μ : P2 d} (c : ℝ)
    (hF : IsWDifferentiableAt F μ) :
    wassersteinGrad (fun ν ↦ F ν + c) μ = wassersteinGrad F μ :=
  wassersteinGrad_eq_of ((wassersteinGrad_spec hF).const_add c)

end WassersteinGradient

/-! ### 3. $L^2(\mu)$-Lifted Chain Rule and First-Order Optimality -/

section LiftedChainRule

/-- The $L^2(\mu)$-lifted functional $\tilde{\mathcal{F}}_\mu(T) = \mathcal{F}(T_\# \mu)$ for
$T \in L^2(\mu)$. -/
noncomputable def liftedFunctional {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  F (pushforwardP2 μ T)

@[simp]
theorem liftedFunctional_apply {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    liftedFunctional F μ T = F (pushforwardP2 μ T) := by
  rw [liftedFunctional]

/-- Chain-rule Fréchet differentiability of the lifted functional
$\tilde{\mathcal{F}}_\mu : T \mapsto \mathcal{F}(T_\# \mu)$ at $S \in L^2(\mu)$ with gradient
$\nabla_{W_2}\mathcal{F}(S_\# \mu) \circ S \in L^2(\mu)$. -/
def HasLiftedGradAt {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (S : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  IsWDifferentiableAt F (pushforwardP2 μ S) ∧
    HasFDerivAt (liftedFunctional F μ)
      (innerSL ℝ (compLp S (wassersteinGrad F (pushforwardP2 μ S)))) S

theorem hasLiftedGradAt_iff {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    HasLiftedGradAt F μ S ↔
      IsWDifferentiableAt F (pushforwardP2 μ S) ∧
        HasFDerivAt (liftedFunctional F μ)
          (innerSL ℝ (compLp S (wassersteinGrad F (pushforwardP2 μ S)))) S := Iff.rfl

theorem HasLiftedGradAt.add {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : HasLiftedGradAt F μ S) (hG : HasLiftedGradAt G μ S) :
    HasLiftedGradAt (fun ν ↦ F ν + G ν) μ S :=
  ⟨⟨_, (wassersteinGrad_spec hF.1).add (wassersteinGrad_spec hG.1)⟩, by
    rw [wassersteinGrad_add hF.1 hG.1, compLp_add, map_add]; exact hF.2.add hG.2⟩

theorem HasLiftedGradAt.sub {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : HasLiftedGradAt F μ S) (hG : HasLiftedGradAt G μ S) :
    HasLiftedGradAt (fun ν ↦ F ν - G ν) μ S :=
  ⟨⟨_, (wassersteinGrad_spec hF.1).sub (wassersteinGrad_spec hG.1)⟩, by
    rw [wassersteinGrad_sub hF.1 hG.1, compLp_sub, map_sub]; exact hF.2.sub hG.2⟩

theorem HasLiftedGradAt.const_mul {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} (c : ℝ) (hF : HasLiftedGradAt F μ S) :
    HasLiftedGradAt (fun ν ↦ c * F ν) μ S :=
  ⟨⟨_, (wassersteinGrad_spec hF.1).const_mul c⟩, by
    rw [wassersteinGrad_const_mul c hF.1, compLp_smul, map_smul]; exact hF.2.const_mul c⟩

theorem HasLiftedGradAt.const_add {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} (c : ℝ) (hF : HasLiftedGradAt F μ S) :
    HasLiftedGradAt (fun ν ↦ F ν + c) μ S :=
  ⟨⟨_, (wassersteinGrad_spec hF.1).const_add c⟩, by
    rw [wassersteinGrad_const_add c hF.1]; exact hF.2.add_const c⟩

/-- **First-order optimality condition on $L^2(\mu)$**: if $T \in L^2(\mu)$ minimizes
$S \mapsto \mathcal{F}(S_\# \mu) - \langle v, S - S_0\rangle_{L^2(\mu)}$ over $L^2(\mu)$ and
$\tilde{\mathcal{F}}_\mu$ is Fréchet differentiable at $T$ with gradient
$\nabla_{W_2}\mathcal{F}(T_\# \mu) \circ T$, then
$\nabla_{W_2}\mathcal{F}(T_\# \mu) \circ T = v$ in $L^2(\mu)$. -/
theorem eq_of_isMinOn_lifted_sub_inner {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {v S₀ T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hmin : IsMinOn (fun S ↦ liftedFunctional F μ S - inner ℝ v (S - S₀)) Set.univ T)
    (hdiff : HasLiftedGradAt F μ T) :
    compLp T (wassersteinGrad F (pushforwardP2 μ T)) = v := by
  let g := compLp T (wassersteinGrad F (pushforwardP2 μ T))
  have hlin : HasFDerivAt (fun S : Lp (Euc d) 2 (μ : Measure (Euc d)) ↦ inner ℝ v (S - S₀))
      (innerSL ℝ v) T := by
    convert (innerSL ℝ v).hasFDerivAt.sub_const (inner ℝ v S₀) using 1
    ext S; simp [inner_sub_right]
  have hzero : innerSL ℝ g - innerSL ℝ v = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (hmin.isLocalMin Filter.univ_mem) (hdiff.2.sub hlin)
  have hinner_zero : ∀ w : Lp (Euc d) 2 (μ : Measure (Euc d)), inner ℝ (g - v) w = 0 := fun w ↦ by
    simpa [innerSL_apply_apply, inner_sub_left] using DFunLike.congr_fun hzero w
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner_zero (g - v)))

end LiftedChainRule

/-! ### 4. Wasserstein Bregman Divergence, Total Convexity, and $W_\phi$ -/

section BregmanAndConvexity

/-- The Bregman divergence $D_\phi(T, S) = \phi(T) - \phi(S) - \langle \nabla \phi(S), T - S\rangle$
on $L^2(\mu)$ (Eq. (2)). -/
noncomputable def bregmanDivL2 {d : ℕ} {μ : P2 d}
    (φ : Lp (Euc d) 2 (μ : Measure (Euc d)) → ℝ)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  φ T - φ S - fderiv ℝ φ S (T - S)

/-- The Wasserstein Bregman divergence on $L^2(\mu)$ associated to $\mathcal{F}$ (Eq. (3)):
$D_{\mathcal{F}}^\mu(T, S) = \mathcal{F}(T_\# \mu) - \mathcal{F}(S_\# \mu) -
\langle \nabla_{W_2}\mathcal{F}(S_\# \mu) \circ S, T - S\rangle_{L^2(\mu)}$. -/
noncomputable def wassersteinBregmanDiv {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) : ℝ :=
  F (pushforwardP2 μ T) - F (pushforwardP2 μ S) -
    inner ℝ (compLp S (wassersteinGrad F (pushforwardP2 μ S))) (T - S)

theorem wassersteinBregmanDiv_def {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv F μ T S =
      F (pushforwardP2 μ T) - F (pushforwardP2 μ S) -
        inner ℝ (compLp S (wassersteinGrad F (pushforwardP2 μ S))) (T - S) := by
  rw [wassersteinBregmanDiv]

theorem wassersteinBregmanDiv_eq_bregmanDivL2 {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} (hS : HasLiftedGradAt F μ S)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv F μ T S = bregmanDivL2 (liftedFunctional F μ) T S := by
  rw [bregmanDivL2, hS.2.fderiv, wassersteinBregmanDiv, liftedFunctional,
    liftedFunctional, innerSL_apply_apply]

@[simp]
theorem wassersteinBregmanDiv_self {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv F μ S S = 0 := by
  simp [wassersteinBregmanDiv]

private lemma wassersteinGrad_congr_measure {d : ℕ} (F : P2 d → ℝ) {μ₁ μ₂ : P2 d} (h : μ₁ = μ₂) :
    (wassersteinGrad F μ₁ : Euc d → Euc d) = (wassersteinGrad F μ₂ : Euc d → Euc d) := by
  subst h; rfl

theorem wassersteinBregmanDiv_idLp {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv F μ T (idLp μ) =
      F (pushforwardP2 μ T) - F μ - inner ℝ (wassersteinGrad F μ) (T - idLp μ) := by
  dsimp only [wassersteinBregmanDiv]
  refine congrArg₂ (· - ·) (by rw [pushforwardP2_idLp]) ?_
  rw [L2.inner_def, L2.inner_def]
  exact integral_congr_ae ((compLp_idLp μ (wassersteinGrad F (pushforwardP2 μ (idLp μ)))).mono
    fun x hx ↦ by dsimp only; rw [hx, wassersteinGrad_congr_measure F (pushforwardP2_idLp μ)])

theorem wassersteinBregmanDiv_add {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : IsWDifferentiableAt F (pushforwardP2 μ S))
    (hG : IsWDifferentiableAt G (pushforwardP2 μ S))
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv (fun ν ↦ F ν + G ν) μ T S =
      wassersteinBregmanDiv F μ T S + wassersteinBregmanDiv G μ T S := by
  simp only [wassersteinBregmanDiv]
  rw [wassersteinGrad_add hF hG, compLp_add, inner_add_left]; ring

theorem wassersteinBregmanDiv_sub {d : ℕ} {F G : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : IsWDifferentiableAt F (pushforwardP2 μ S))
    (hG : IsWDifferentiableAt G (pushforwardP2 μ S))
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv (fun ν ↦ F ν - G ν) μ T S =
      wassersteinBregmanDiv F μ T S - wassersteinBregmanDiv G μ T S := by
  simp only [wassersteinBregmanDiv]
  rw [wassersteinGrad_sub hF hG, compLp_sub, inner_sub_left]; ring

theorem wassersteinBregmanDiv_const_mul {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} (c : ℝ)
    (hF : IsWDifferentiableAt F (pushforwardP2 μ S))
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv (fun ν ↦ c * F ν) μ T S =
      c * wassersteinBregmanDiv F μ T S := by
  simp only [wassersteinBregmanDiv]
  rw [wassersteinGrad_const_mul c hF, compLp_smul, inner_smul_left, RCLike.conj_to_real]; ring

theorem wassersteinBregmanDiv_const_add {d : ℕ} (F : P2 d → ℝ) (c : ℝ) (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv (fun ν ↦ F ν + c) μ T S = wassersteinBregmanDiv F μ T S := by
  classical
  dsimp only [wassersteinBregmanDiv]
  by_cases hF : IsWDifferentiableAt F (pushforwardP2 μ S)
  · rw [wassersteinGrad_const_add c hF]; ring
  · have hFc : ¬ IsWDifferentiableAt (fun ν ↦ F ν + c) (pushforwardP2 μ S) := by
      rintro ⟨g, hg⟩
      exact hF ⟨g, by simpa using hg.const_add (-c)⟩
    rw [wassersteinGrad, wassersteinGrad, dite_eq_right hFc, dite_eq_right hF]; ring

/-- **Bregman three-point identity** on $L^2(\mu)$ (Eq. (32)):
$\langle \nabla_{W_2}\mathcal{F}(T_\# \mu) \circ T - \nabla_{W_2}\mathcal{F}(U_\# \mu) \circ U,
S - T\rangle_{L^2(\mu)} = D_{\mathcal{F}}^\mu(S, U) - D_{\mathcal{F}}^\mu(S, T) -
D_{\mathcal{F}}^\mu(T, U)$. -/
theorem wassersteinBregmanDiv_three_point {d : ℕ} (F : P2 d → ℝ) (μ : P2 d)
    (T S U : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    inner ℝ (compLp T (wassersteinGrad F (pushforwardP2 μ T)) -
        compLp U (wassersteinGrad F (pushforwardP2 μ U))) (S - T) =
      wassersteinBregmanDiv F μ S U - wassersteinBregmanDiv F μ S T -
        wassersteinBregmanDiv F μ T U := by
  simp only [wassersteinBregmanDiv]
  have hsu : S - U = (S - T) + (T - U) := by abel
  rw [inner_sub_left, hsu, inner_add_right]; ring

/-- The quadratic second-moment functional $\mu \mapsto \frac{1}{2}\int \|x\|_2^2\,d\mu(x)$ on
$\mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def halfSecondMoment {d : ℕ} (μ : P2 d) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (Euc d))

theorem halfSecondMoment_pushforwardP2 {d : ℕ} (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    halfSecondMoment (pushforwardP2 μ T) = (1 / 2 : ℝ) * ‖T‖ ^ 2 := by
  rw [halfSecondMoment, coe_pushforwardP2, norm_Lp_sq_eq_integral,
    integral_map (Lp.aestronglyMeasurable T).aemeasurable
      (by fun_prop : Continuous fun x : Euc d ↦ ‖x‖ ^ 2).aestronglyMeasurable]

private lemma exists_seq_tendsto_idLp {d : ℕ} (μ : P2 d) :
    ∃ (L : ℝ) (fSeq : ℕ → Lp (Euc d) 2 (μ : Measure (Euc d))),
      0 ≤ L ∧
      (∀ n, fSeq n ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d))) ∧
      (∀ n, ∀ᵐ x ∂(μ : Measure (Euc d)), ‖fSeq n x‖ ≤ L * ‖x‖) ∧
      (∀ᵐ x ∂(μ : Measure (Euc d)),
        Tendsto (fun n ↦ fSeq n x) atTop (𝓝 ((idLp μ : Euc d → Euc d) x))) := by
  let b₀ : ContDiffBump (0 : Euc d) := ⟨2, 3, by norm_num, by norm_num⟩
  let ψ : Euc d → ℝ := fun y ↦ b₀ y * ((1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    b₀.contDiff.mul (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hψ_supp : HasCompactSupport ψ := b₀.hasCompactSupport.mul_right
  have hψ_grad0 : ∇ ψ 0 = 0 := by
    have h1 : HasGradientAt (fun y : Euc d ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (0 : Euc d) 0 := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 (0 : Euc d)
    refine (h1.congr_of_eventuallyEq ?_).gradient
    filter_upwards [Metric.closedBall_mem_nhds (0 : Euc d) (by norm_num : (0 : ℝ) < 2)]
      with y hy
    simp [ψ, b₀.one_of_mem_closedBall hy]
  obtain ⟨L, hL, hLbound⟩ := exists_opNorm_fderiv_gradient_le_of_compactSupport hψ_cd hψ_supp
  have hψ_lip : ∀ y : Euc d, ‖∇ ψ y‖ ≤ L * ‖y‖ := fun y ↦ by
    have hdiff : ∀ z : Euc d, DifferentiableAt ℝ (∇ ψ) z := fun z ↦
      (hψ_cd.gradient_right (m := 1) (by simp)).differentiable one_ne_zero z
    simpa [hψ_grad0] using Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
      (fun x _ ↦ hLbound x) convex_univ (mem_univ y) (mem_univ 0)
  let φ : ℕ → Euc d → ℝ := fun n x ↦ ((n : ℝ) + 1) ^ 2 * ψ (((n : ℝ) + 1)⁻¹ • x)
  have hφ_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (φ n) := fun n ↦
    contDiff_const.mul (hψ_cd.comp (contDiff_id.const_smul (((n : ℝ) + 1)⁻¹)))
  have hφ_supp : ∀ n : ℕ, HasCompactSupport (φ n) := fun n ↦
    (hψ_supp.comp_smul (inv_ne_zero (by positivity))).mul_left
  have hφ_grad : ∀ n : ℕ, ∀ x : Euc d,
      ∇ (φ n) x = ((n : ℝ) + 1) • ∇ ψ (((n : ℝ) + 1)⁻¹ • x) := fun n x ↦ by
    let c : ℝ := (n : ℝ) + 1
    have hc : c ≠ 0 := by positivity
    have h1 : HasGradientAt ψ (∇ ψ (c⁻¹ • x)) (c⁻¹ • x) :=
      ((hψ_cd.of_le (by simp)).differentiable one_ne_zero _).hasGradientAt
    have hcomp : HasFDerivAt (fun z : Euc d ↦ c ^ 2 * ψ (c⁻¹ • z))
        (c ^ 2 • ((InnerProductSpace.toDual ℝ (Euc d) (∇ ψ (c⁻¹ • x))).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (Euc d)))) x :=
      (h1.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c⁻¹)).const_mul (c ^ 2)
    have hgrad_at : HasGradientAt (φ n) (c • ∇ ψ (c⁻¹ • x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hcomp using 1
      ext v; simp [sq, mul_assoc, mul_inv_cancel_left₀ hc]
    exact hgrad_at.gradient
  let hm : ∀ n : ℕ, MemLp (∇ (φ n)) 2 (μ : Measure (Euc d)) := fun n ↦
    (hφ_supp n).memLp_gradient ((hφ_cd n).of_le (by simp))
  let fSeq : ℕ → Lp (Euc d) 2 (μ : Measure (Euc d)) := fun n ↦ (hm n).toLp (∇ (φ n))
  refine ⟨L, fSeq, hL,
    fun n ↦ TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hφ_cd n) (hφ_supp n) (hm n),
    fun n ↦ ?_, ?_⟩
  · filter_upwards [(hm n).coeFn_toLp] with x hx
    have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hx, hφ_grad n x, norm_smul, Real.norm_of_nonneg hc.le]
    calc ((n : ℝ) + 1) * ‖∇ ψ (((n : ℝ) + 1)⁻¹ • x)‖
        ≤ ((n : ℝ) + 1) * (L * ‖((n : ℝ) + 1)⁻¹ • x‖) :=
            mul_le_mul_of_nonneg_left (hψ_lip _) hc.le
      _ = L * ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]; field_simp
  · have hae_all : ∀ᵐ x ∂(μ : Measure (Euc d)), ∀ n : ℕ, fSeq n x = ∇ (φ n) x :=
      ae_all_iff.mpr fun n ↦ (hm n).coeFn_toLp
    filter_upwards [hae_all, idLp_ae_eq μ] with x hfn hid
    rw [hid, id_eq]
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [hfn n, hφ_grad n x]
    have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_le_iff₀ hc, mul_one]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have hgrad_ball : ∇ ψ (((n : ℝ) + 1)⁻¹ • x) = ((n : ℝ) + 1)⁻¹ • x := by
      have h1 : HasGradientAt (fun y : Euc d ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
          (((n : ℝ) + 1)⁻¹ • x) (((n : ℝ) + 1)⁻¹ • x) := by
        simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 (((n : ℝ) + 1)⁻¹ • x)
      refine (h1.congr_of_eventuallyEq ?_).gradient
      filter_upwards [Metric.ball_mem_nhds (((n : ℝ) + 1)⁻¹ • x) (by norm_num : (0 : ℝ) < 1)]
        with y hy
      have hy2 : y ∈ Metric.closedBall (0 : Euc d) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have htri := norm_add_le (y - ((n : ℝ) + 1)⁻¹ • x) (((n : ℝ) + 1)⁻¹ • x)
        rw [sub_add_cancel] at htri; linarith
      simp [ψ, b₀.one_of_mem_closedBall hy2]
    rw [hgrad_ball, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

private lemma idLp_mem_wassersteinTangentSpace {d : ℕ} (μ : P2 d) :
    idLp μ ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) := by
  obtain ⟨L, fSeq, hL, hf_mem, hbound, hlim⟩ := exists_seq_tendsto_idLp μ
  let F : ℕ → Euc d → ℝ := fun n x ↦ ‖(fSeq n : Euc d → Euc d) x - x‖ ^ 2
  have hdom_int : Integrable (fun x : Euc d ↦ (L * ‖x‖ + ‖x‖) ^ 2) (μ : Measure (Euc d)) := by
    have hm := (μ.hasFiniteMoment.memLp_id.norm.const_mul L).add μ.hasFiniteMoment.memLp_id.norm
    exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr
      (.of_forall fun x ↦ by simp [Real.norm_of_nonneg (by positivity : 0 ≤ L * ‖x‖ + ‖x‖)])
  have hint_tend : Tendsto (fun n ↦ ∫ x, F n x ∂(μ : Measure (Euc d))) atTop (𝓝 0) := by
    rw [← integral_zero (Euc d) ℝ (μ := (μ : Measure (Euc d)))]
    refine tendsto_integral_of_dominated_convergence (F := F) (fun x ↦ (L * ‖x‖ + ‖x‖) ^ 2)
      (fun n ↦ ((Lp.aestronglyMeasurable (fSeq n)).sub aestronglyMeasurable_id).norm.pow 2)
      hdom_int (fun n ↦ ?_) ?_
    · filter_upwards [hbound n] with x hbx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_sub_le ((fSeq n : Euc d → Euc d) x) x]) 2
    · filter_upwards [hlim, idLp_ae_eq μ] with x hx hid
      rw [hid, id_eq] at hx
      simpa [F] using ((hx.sub (tendsto_const_nhds (x := x))).norm).pow 2
  have hsq : ∀ n, ‖fSeq n - idLp μ‖ ^ 2 = ∫ x, F n x ∂(μ : Measure (Euc d)) := fun n ↦ by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fSeq n) (idLp μ), idLp_ae_eq μ] with x hx hid
    rw [hx, Pi.sub_apply, hid, id_eq]
  have hnorm : ∀ n, ‖fSeq n - idLp μ‖ = Real.sqrt (∫ x, F n x ∂(μ : Measure (Euc d))) :=
    fun n ↦ by rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]
  have htend : Tendsto fSeq atTop (𝓝 (idLp μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Function.comp_def, hnorm] using (Real.continuous_sqrt.tendsto 0).comp hint_tend
  exact (TauCeti.isClosed_wassersteinTangentSpace (μ : Measure (Euc d))).mem_of_tendsto htend
    (Eventually.of_forall hf_mem)

theorem isWassersteinGradAt_halfSecondMoment {d : ℕ} (μ : P2 d) :
    IsWassersteinGradAt halfSecondMoment μ (idLp μ) := by
  refine ⟨idLp_mem_wassersteinTangentSpace μ, fun ε hε ↦ ⟨2 * ε, by positivity, fun ν hν γ hγ ↦ ?_⟩⟩
  have hint2 : ∀ η : P2 d,
      Integrable (fun x : Euc d ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (η : Measure (Euc d)) :=
    fun η ↦ ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      η.hasFiniteMoment.memLp_id).const_mul (1 / 2)
  have hinner_int : Integrable (fun z : Euc d × Euc d ↦ ⟪(idLp μ) z.1, z.2 - z.1⟫) γ :=
    integrable_inner_fst_sub_of_isCoupling hγ.toIsCoupling (idLp μ)
  have hae : (fun z : Euc d × Euc d ↦ ⟪(idLp μ) z.1, z.2 - z.1⟫) =ᵐ[γ]
      fun z : Euc d × Euc d ↦ ⟪z.1, z.2 - z.1⟫ := by
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      (idLp_ae_eq μ)] with z hz
    rw [hz, id_eq]
  have hsub_int : Integrable
      (fun z : Euc d × Euc d ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - (1 / 2 : ℝ) * ‖z.1‖ ^ 2) γ :=
    (hγ.toIsCoupling.integrable_comp_snd (hint2 ν)).sub
      (hγ.toIsCoupling.integrable_comp_fst (hint2 μ))
  have hdiff : halfSecondMoment ν - halfSecondMoment μ - ∫ z, ⟪(idLp μ) z.1, z.2 - z.1⟫ ∂γ =
      (1 / 2 : ℝ) * ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    rw [halfSecondMoment, halfSecondMoment, ← integral_const_mul, ← integral_const_mul,
      ← hγ.toIsCoupling.integral_comp_snd (hint2 ν).aestronglyMeasurable,
      ← hγ.toIsCoupling.integral_comp_fst (hint2 μ).aestronglyMeasurable, integral_congr_ae hae,
      ← integral_sub (hγ.toIsCoupling.integrable_comp_snd (hint2 ν))
        (hγ.toIsCoupling.integrable_comp_fst (hint2 μ)),
      ← integral_sub hsub_int (hinner_int.congr hae), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hnorm : ‖z.1 - z.2‖ ^ 2 = ‖z.1‖ ^ 2 - 2 * ⟪z.1, z.2⟫ + ‖z.2‖ ^ 2 :=
      norm_sub_sq_real z.1 z.2
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm]; ring
  rw [hdiff, ← TauCeti.WassersteinSpace.dist_sq_eq_integral hγ, abs_of_nonneg (by positivity)]
  have hd0 : 0 ≤ dist μ ν := dist_nonneg
  nlinarith

theorem wassersteinGrad_halfSecondMoment {d : ℕ} (μ : P2 d) :
    wassersteinGrad halfSecondMoment μ = idLp μ :=
  wassersteinGrad_eq_of (isWassersteinGradAt_halfSecondMoment μ)

private lemma compLp_wassersteinGrad_halfSecondMoment {d : ℕ} (μ : P2 d)
    (S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    compLp S (wassersteinGrad halfSecondMoment (pushforwardP2 μ S)) = S := by
  rw [wassersteinGrad_halfSecondMoment]
  ext1
  have hid : ∀ᵐ y ∂((μ : Measure (Euc d)).map S),
      (idLp (pushforwardP2 μ S) : Euc d → Euc d) y = id y := by
    rw [← coe_pushforwardP2]; exact idLp_ae_eq (pushforwardP2 μ S)
  filter_upwards [compLp_ae_eq S (idLp (pushforwardP2 μ S)),
    ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hid] with x hx hid_x
  rw [hx, Function.comp_apply, hid_x, id_eq]

theorem hasLiftedGradAt_halfSecondMoment {d : ℕ} (μ : P2 d)
    (S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    HasLiftedGradAt halfSecondMoment μ S := by
  refine ⟨⟨_, isWassersteinGradAt_halfSecondMoment (pushforwardP2 μ S)⟩, ?_⟩
  rw [compLp_wassersteinGrad_halfSecondMoment]
  have hfn : liftedFunctional halfSecondMoment μ =
      fun T : Lp (Euc d) 2 (μ : Measure (Euc d)) ↦ (1 / 2 : ℝ) * ‖T‖ ^ 2 :=
    funext fun T ↦ halfSecondMoment_pushforwardP2 μ T
  rw [hfn]
  refine (((hasFDerivAt_id S).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun H ↦ by simp [innerSL_apply_apply]

/-- For $\mathcal{F}(\mu) = \frac{1}{2}\int \|\cdot\|_2^2\,d\mu$,
$D_{\mathcal{F}}^\mu(T, S) = \frac{1}{2}\|T - S\|_{L^2(\mu)}^2$ (Section 2). -/
theorem wassersteinBregmanDiv_halfSecondMoment {d : ℕ} (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wassersteinBregmanDiv halfSecondMoment μ T S = (1 / 2 : ℝ) * ‖T - S‖ ^ 2 := by
  rw [wassersteinBregmanDiv_def, halfSecondMoment_pushforwardP2, halfSecondMoment_pushforwardP2,
    compLp_wassersteinGrad_halfSecondMoment, norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm S T]; ring

/-- $\alpha$-total convexity along $L^2(\mu)$-lines (Eq. (4)). -/
def IsTotallyConvexCurve {d : ℕ} (α : ℝ) (F : P2 d → ℝ) : Prop :=
  ∀ (μ : P2 d) (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    F (pushforwardP2 μ ((1 - t) • T + t • S)) ≤
      (1 - t) * F (pushforwardP2 μ T) + t * F (pushforwardP2 μ S) -
        α * (t * (1 - t) / 2) * ‖T - S‖ ^ 2
theorem isTotallyConvexCurve_iff {d : ℕ} {α : ℝ} {F : P2 d → ℝ} :
    IsTotallyConvexCurve α F ↔
      ∀ (μ : P2 d) (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        F (pushforwardP2 μ ((1 - t) • T + t • S)) ≤
          (1 - t) * F (pushforwardP2 μ T) + t * F (pushforwardP2 μ S) -
            α * (t * (1 - t) / 2) * ‖T - S‖ ^ 2 := Iff.rfl

/-- $\alpha$-total convexity along $L^2(\mu)$-lines restricted to $S \subseteq \mathcal{P}_2$. -/
def IsTotallyConvexCurveOn {d : ℕ} (S : Set (P2 d)) (α : ℝ) (F : P2 d → ℝ) : Prop :=
  ∀ (μ : P2 d) (T U : Lp (Euc d) 2 (μ : Measure (Euc d))) (t : ℝ),
    μ ∈ S → pushforwardP2 μ T ∈ S → pushforwardP2 μ U ∈ S → t ∈ Set.Icc (0 : ℝ) 1 →
    F (pushforwardP2 μ ((1 - t) • T + t • U)) ≤
      (1 - t) * F (pushforwardP2 μ T) + t * F (pushforwardP2 μ U) -
        α * (t * (1 - t) / 2) * ‖T - U‖ ^ 2
theorem isTotallyConvexCurveOn_iff {d : ℕ} {S : Set (P2 d)} {α : ℝ} {F : P2 d → ℝ} :
    IsTotallyConvexCurveOn S α F ↔
      ∀ (μ : P2 d) (T U : Lp (Euc d) 2 (μ : Measure (Euc d))) (t : ℝ),
        μ ∈ S → pushforwardP2 μ T ∈ S → pushforwardP2 μ U ∈ S → t ∈ Set.Icc (0 : ℝ) 1 →
        F (pushforwardP2 μ ((1 - t) • T + t • U)) ≤
          (1 - t) * F (pushforwardP2 μ T) + t * F (pushforwardP2 μ U) -
            α * (t * (1 - t) / 2) * ‖T - U‖ ^ 2 := Iff.rfl

/-- $\alpha$-total convexity in Bregman form (Section 2):
$D_{\mathcal{F}}^\mu(T, S) \ge \frac{\alpha}{2}\|T - S\|_{L^2(\mu)}^2$. -/
def IsTotallyConvex {d : ℕ} (α : ℝ) (F : P2 d → ℝ) : Prop :=
  ∀ (μ : P2 d) (T S : Lp (Euc d) 2 (μ : Measure (Euc d))),
    (α / 2) * ‖T - S‖ ^ 2 ≤ wassersteinBregmanDiv F μ T S
theorem isTotallyConvex_iff {d : ℕ} {α : ℝ} {F : P2 d → ℝ} :
    IsTotallyConvex α F ↔ ∀ (μ : P2 d) (T S : Lp (Euc d) 2 (μ : Measure (Euc d))),
      (α / 2) * ‖T - S‖ ^ 2 ≤ wassersteinBregmanDiv F μ T S := Iff.rfl

/-- $\alpha$-total convexity in Bregman form restricted to $S \subseteq \mathcal{P}_2$. -/
def IsTotallyConvexOn {d : ℕ} (S : Set (P2 d)) (α : ℝ) (F : P2 d → ℝ) : Prop :=
  ∀ (μ : P2 d) (T U : Lp (Euc d) 2 (μ : Measure (Euc d))),
    μ ∈ S → pushforwardP2 μ T ∈ S → pushforwardP2 μ U ∈ S →
    (α / 2) * ‖T - U‖ ^ 2 ≤ wassersteinBregmanDiv F μ T U
theorem isTotallyConvexOn_iff {d : ℕ} {S : Set (P2 d)} {α : ℝ} {F : P2 d → ℝ} :
    IsTotallyConvexOn S α F ↔ ∀ (μ : P2 d) (T U : Lp (Euc d) 2 (μ : Measure (Euc d))),
      μ ∈ S → pushforwardP2 μ T ∈ S → pushforwardP2 μ U ∈ S →
      (α / 2) * ‖T - U‖ ^ 2 ≤ wassersteinBregmanDiv F μ T U := Iff.rfl
theorem IsTotallyConvex.to_on {d : ℕ} {α : ℝ} {F : P2 d → ℝ} (h : IsTotallyConvex α F)
    (S : Set (P2 d)) : IsTotallyConvexOn S α F := fun μ T U _ _ _ ↦ h μ T U

/-- Equivalence of Bregman $\alpha$-total convexity and Eq. (4) along $L^2(\mu)$-segments. -/
theorem isTotallyConvex_iff_curve {d : ℕ} (α : ℝ) {F : P2 d → ℝ}
    (hdiff : ∀ (μ : P2 d) (S : Lp (Euc d) 2 (μ : Measure (Euc d))), HasLiftedGradAt F μ S) :
    IsTotallyConvex α F ↔ IsTotallyConvexCurve α F := by
  constructor
  · intro htc μ T S t ht
    let U : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • S
    have h1 := htc μ T U; have h2 := htc μ S U
    have hTU : T - U = t • (T - S) := by simp only [U]; module
    have hSU : S - U = -(1 - t) • (T - S) := by simp only [U]; module
    have hnormTU : ‖T - U‖ ^ 2 = t ^ 2 * ‖T - S‖ ^ 2 := by
      rw [hTU, norm_smul, Real.norm_of_nonneg ht.1, mul_pow]
    have hnormSU : ‖S - U‖ ^ 2 = (1 - t) ^ 2 * ‖T - S‖ ^ 2 := by
      rw [hSU, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.2 ht.2), mul_pow]
    simp only [wassersteinBregmanDiv] at h1 h2
    rw [hnormTU, hTU, inner_smul_right] at h1; rw [hnormSU, hSU, inner_smul_right] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left h2 ht.1]
  · intro hcurve μ T S
    have hline : HasDerivAt (fun t : ℝ ↦ S + t • (T - S)) (T - S) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T - S)).const_add S
    have h0 : S + (0 : ℝ) • (T - S) = S := by simp
    have hcomp : HasDerivAt (fun t : ℝ ↦ liftedFunctional F μ (S + t • (T - S)))
        (inner ℝ (compLp S (wassersteinGrad F (pushforwardP2 μ S))) (T - S)) 0 := by
      have hS : HasFDerivAt (liftedFunctional F μ)
          (innerSL ℝ (compLp S (wassersteinGrad F (pushforwardP2 μ S))))
          (S + (0 : ℝ) • (T - S)) := by rw [h0]; exact (hdiff μ S).2
      simpa only [Function.comp_def, innerSL_apply_apply] using hS.comp_hasDerivAt 0 hline
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (liftedFunctional F μ (S + (0 + t) • (T - S)) -
          liftedFunctional F μ (S + (0 : ℝ) • (T - S))) ≤
          liftedFunctional F μ T - liftedFunctional F μ S -
            α * ((1 - t) / 2) * ‖T - S‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt : S + t • (T - S) = (1 - t) • S + t • T := by module
      have hc := hcurve μ S T t ⟨ht.1.le, ht.2.le⟩
      rw [norm_sub_rev] at hc
      rw [zero_add, h0, hpt, smul_eq_mul, inv_mul_le_iff₀ ht.1]
      simp only [liftedFunctional] at hc ⊢; nlinarith [ht.1]
    have hlim_rhs : Tendsto (fun t : ℝ ↦ liftedFunctional F μ T - liftedFunctional F μ S -
        α * ((1 - t) / 2) * ‖T - S‖ ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (liftedFunctional F μ T - liftedFunctional F μ S - (α / 2) * ‖T - S‖ ^ 2)) := by
      have h1 : Continuous (fun t : ℝ ↦ liftedFunctional F μ T - liftedFunctional F μ S -
          α * ((1 - t) / 2) * ‖T - S‖ ^ 2) := by fun_prop
      simpa [sub_zero, div_eq_mul_inv] using
        (h1.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds)
    have hle := le_of_tendsto_of_tendsto hslope hlim_rhs hbound
    rw [wassersteinBregmanDiv_def]; simp only [liftedFunctional] at hle; linarith

/-- $\alpha$-convexity of $\mathcal{F}$ relative to $\mathcal{G}$ along
$t \mapsto ((1 - t)T + t S)_\# \mu$ (Appendix A, line 14). -/
def IsRelativelyConvexAlong {d : ℕ} (α : ℝ) (F G : P2 d → ℝ) (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  α * wassersteinBregmanDiv G μ T S ≤ wassersteinBregmanDiv F μ T S

theorem isRelativelyConvexAlong_iff {d : ℕ} {α : ℝ} {F G : P2 d → ℝ} {μ : P2 d}
    {T S : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    IsRelativelyConvexAlong α F G μ T S ↔
      α * wassersteinBregmanDiv G μ T S ≤ wassersteinBregmanDiv F μ T S := Iff.rfl

/-- $\beta$-smoothness of $\mathcal{F}$ relative to $\mathcal{G}$ along
$t \mapsto ((1 - t)T + t S)_\# \mu$ (Appendix A, line 18). -/
def IsRelativelySmoothAlong {d : ℕ} (β : ℝ) (F G : P2 d → ℝ) (μ : P2 d)
    (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  wassersteinBregmanDiv F μ T S ≤ β * wassersteinBregmanDiv G μ T S

theorem isRelativelySmoothAlong_iff {d : ℕ} {β : ℝ} {F G : P2 d → ℝ} {μ : P2 d}
    {T S : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    IsRelativelySmoothAlong β F G μ T S ↔
      wassersteinBregmanDiv F μ T S ≤ β * wassersteinBregmanDiv G μ T S := Iff.rfl

/-- Equivalence of relative convexity along a segment $[T, S]$ with convexity of
$\mathcal{F} - \alpha \mathcal{G}$ along $t \mapsto ((1 - t)T + t S)_\# \mu$
(Appendix A, line 14). -/
theorem isRelativelyConvex_segment_iff_convexOn {d : ℕ} {α : ℝ} {F G : P2 d → ℝ} {μ : P2 d}
    {T S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasLiftedGradAt F μ ((1 - t) • T + t • S))
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasLiftedGradAt G μ ((1 - t) • T + t • S)) :
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      IsRelativelyConvexAlong α F G μ ((1 - t₁) • T + t₁ • S) ((1 - t₂) • T + t₂ • S)) ↔
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t ↦ (F - α • G) (pushforwardP2 μ ((1 - t) • T + t • S))) := by
  let H : P2 d → ℝ := fun ν ↦ F ν - α * G ν
  let seg : ℝ → Lp (Euc d) 2 (μ : Measure (Euc d)) := fun t ↦ (1 - t) • T + t • S
  let h : ℝ → ℝ := fun t ↦ H (pushforwardP2 μ (seg t))
  have h_eq : (fun t ↦ (F - α • G) (pushforwardP2 μ ((1 - t) • T + t • S))) = h := by
    ext t; simp [H, h, seg]
  rw [h_eq]
  let g : ℝ → Lp (Euc d) 2 (μ : Measure (Euc d)) := fun t ↦
    compLp (seg t) (wassersteinGrad H (pushforwardP2 μ (seg t)))
  have hseg_eq : seg = fun t : ℝ ↦ T + t • (S - T) := funext fun t ↦ by simp only [seg]; module
  have hseg_deriv : ∀ t : ℝ, HasDerivAt seg (S - T) t := fun t ↦ by
    rw [hseg_eq]; simpa using ((hasDerivAt_id t).smul_const (S - T)).const_add T
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (inner ℝ (g t) (S - T)) t := fun t ht ↦ by
    have hH : HasLiftedGradAt H μ (seg t) := (hF t ht).sub ((hG t ht).const_mul α)
    have hcomp := hH.2.comp_hasDerivAt t (hseg_deriv t)
    simpa only [Function.comp_def, liftedFunctional, innerSL_apply_apply] using hcomp
  have hrel_iff : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      IsRelativelyConvexAlong α F G μ (seg t₁) (seg t₂) ↔
        h t₂ + inner ℝ (g t₂) (S - T) * (t₁ - t₂) ≤ h t₁ := fun t₁ _ t₂ ht₂ ↦ by
    have hαG : IsWDifferentiableAt (fun ν ↦ α * G ν) (pushforwardP2 μ (seg t₂)) :=
      ⟨_, (wassersteinGrad_spec (hG t₂ ht₂).1).const_mul α⟩
    have hbreg : wassersteinBregmanDiv H μ (seg t₁) (seg t₂) =
        wassersteinBregmanDiv F μ (seg t₁) (seg t₂) -
          α * wassersteinBregmanDiv G μ (seg t₁) (seg t₂) := by
      have hsub := wassersteinBregmanDiv_sub (hF t₂ ht₂).1 hαG (seg t₁)
      rwa [wassersteinBregmanDiv_const_mul α (hG t₂ ht₂).1 (seg t₁)] at hsub
    have hdiff : seg t₁ - seg t₂ = (t₁ - t₂) • (S - T) := by simp only [seg]; module
    have hlin : inner ℝ (g t₂) (seg t₁ - seg t₂) = inner ℝ (g t₂) (S - T) * (t₁ - t₂) := by
      rw [hdiff, inner_smul_right]; ring
    simp only [IsRelativelyConvexAlong]; rw [← sub_nonneg, ← hbreg, wassersteinBregmanDiv, hlin]
    simp only [h, g]; constructor <;> intro hle <;> linarith
  constructor
  · intro hrel
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set m := a * x + b * y
    have hm : m ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    have hmx := (hrel_iff x hx m hm).mp (hrel x hx m hm)
    have hmy := (hrel_iff y hy m hm).mp (hrel y hy m hm)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hmx ha) (mul_le_mul_of_nonneg_left hmy hb)
    have halg : a * (h m + inner ℝ (g m) (S - T) * (x - m)) +
        b * (h m + inner ℝ (g m) (S - T) * (y - m)) = h m := by
      have hm_eq : m = a * x + b * y := rfl
      calc a * (h m + inner ℝ (g m) (S - T) * (x - m)) +
            b * (h m + inner ℝ (g m) (S - T) * (y - m))
          = (a + b) * h m + inner ℝ (g m) (S - T) * ((a * x + b * y) - (a + b) * m) := by ring
        _ = h m := by rw [hab, hm_eq]; ring
    simp only [smul_eq_mul]; linarith
  · intro hconv t₁ ht₁ t₂ ht₂
    rw [hrel_iff t₁ ht₁ t₂ ht₂]
    have hline : HasDerivAt (fun s : ℝ ↦ t₂ + s * (t₁ - t₂)) (t₁ - t₂) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t₁ - t₂)).const_add t₂
    have h0 : t₂ + (0 : ℝ) * (t₁ - t₂) = t₂ := by ring
    have hcomp : HasDerivAt (fun s : ℝ ↦ h (t₂ + s * (t₁ - t₂)))
        (inner ℝ (g t₂) (S - T) * (t₁ - t₂)) 0 := by
      have hdt₂ : HasDerivAt h (inner ℝ (g t₂) (S - T)) (t₂ + (0 : ℝ) * (t₁ - t₂)) := by
        rw [h0]; exact hh_deriv t₂ ht₂
      exact hdt₂.comp (0 : ℝ) hline
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        s⁻¹ • (h (t₂ + (0 + s) * (t₁ - t₂)) - h (t₂ + (0 : ℝ) * (t₁ - t₂))) ≤ h t₁ - h t₂ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hpt : t₂ + s * (t₁ - t₂) = (1 - s) * t₂ + s * t₁ := by ring
      have hc := hconv.2 ht₂ ht₁ (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel 1 s)
      rw [zero_add, h0, hpt]; simp only [smul_eq_mul] at hc ⊢
      rw [inv_mul_le_iff₀ hs.1]; linarith
    linarith [le_of_tendsto hslope hbound]

/-- Segment inequality implied by convexity of $\mathcal{F} - \alpha \mathcal{G}$ along
$t \mapsto ((1 - t)T + t S)_\# \mu$ (sharp form of Appendix A, Eq. (16)). -/
theorem isRelativelyConvex_segment_le {d : ℕ} {α : ℝ} {F G : P2 d → ℝ} {μ : P2 d}
    {T S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ (F - α • G) (pushforwardP2 μ ((1 - t) • T + t • S))))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (pushforwardP2 μ ((1 - t) • T + t • S)) ≤
      (1 - t) * F (pushforwardP2 μ T) + t * F (pushforwardP2 μ S) -
        α * ((1 - t) * G (pushforwardP2 μ T) + t * G (pushforwardP2 μ S) -
          G (pushforwardP2 μ ((1 - t) • T + t • S))) := by
  have hineq := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  dsimp only at hineq
  rw [show (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t by simp,
    show (1 - (0 : ℝ)) • T + (0 : ℝ) • S = T by simp,
    show (1 - (1 : ℝ)) • T + (1 : ℝ) • S = S by simp] at hineq
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hineq; linarith

/-- For the quadratic generator $\mathcal{G}(\mu) = \frac{1}{2}\int \|\cdot\|_2^2\,d\mu$,
convexity of $\mathcal{F} - \alpha \mathcal{G}$ along $t \mapsto ((1 - t)T + t S)_\# \mu$
yields Appendix A, Eq. (16) verbatim. -/
theorem isRelativelyConvex_segment_le_halfSecondMoment {d : ℕ} {α : ℝ} {F : P2 d → ℝ} {μ : P2 d}
    {T S : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ (F - α • (halfSecondMoment (d := d))) (pushforwardP2 μ ((1 - t) • T + t • S))))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (pushforwardP2 μ ((1 - t) • T + t • S)) ≤
      (1 - t) * F (pushforwardP2 μ T) + t * F (pushforwardP2 μ S) -
        α * t * (1 - t) * wassersteinBregmanDiv halfSecondMoment μ T S := by
  have hbase := isRelativelyConvex_segment_le hconv ht
  have hquad : (1 - t) * halfSecondMoment (pushforwardP2 μ T) +
      t * halfSecondMoment (pushforwardP2 μ S) -
      halfSecondMoment (pushforwardP2 μ ((1 - t) • T + t • S)) =
      t * (1 - t) * wassersteinBregmanDiv halfSecondMoment μ T S := by
    rw [halfSecondMoment_pushforwardP2, halfSecondMoment_pushforwardP2,
      halfSecondMoment_pushforwardP2, wassersteinBregmanDiv_halfSecondMoment,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
      Real.norm_of_nonneg ht.1, inner_smul_left, inner_smul_right, norm_sub_sq_real]
    simp only [RCLike.conj_to_real]; ring
  rw [hquad] at hbase; linarith

/-- The coupling objective inside the Bregman Optimal Transport problem (Appendix A, Eq. (27)):
$\phi(\nu) - \phi(\mu) - \int \langle \nabla_{W_2}\phi(\mu)(y), x - y\rangle\,d\gamma(x, y)$. -/
noncomputable def bregmanCouplingCost {d : ℕ} (φ : P2 d → ℝ) (ν μ : P2 d)
    (γ : Measure (Euc d × Euc d)) : ℝ :=
  φ ν - φ μ -
    ∫ z : Euc d × Euc d, ⟪(wassersteinGrad φ μ : Euc d → Euc d) z.2, z.1 - z.2⟫ ∂γ

private lemma bregmanCouplingCost_integrable {d : ℕ} (φ : P2 d → ℝ) (ν μ : P2 d)
    {γ : Measure (Euc d × Euc d)}
    (hγ : TauCeti.IsCoupling γ (ν : Measure (Euc d)) (μ : Measure (Euc d))) :
    Integrable
      (fun z : Euc d × Euc d ↦ ⟪(wassersteinGrad φ μ : Euc d → Euc d) z.2, z.1 - z.2⟫) γ :=
  integrable_inner_of_memLp_two
    ((Lp.memLp (wassersteinGrad φ μ)).comp_measurePreserving hγ.measurePreserving_snd)
    ((ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst).sub
      (μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_snd))

private lemma bregmanCouplingCost_bddBelow {d : ℕ} (φ : P2 d → ℝ) (ν μ : P2 d) :
    BddBelow (Set.range fun γ : {γ : Measure (Euc d × Euc d) //
        TauCeti.IsCoupling γ (ν : Measure (Euc d)) (μ : Measure (Euc d))} ↦
      bregmanCouplingCost φ ν μ γ.1) := by
  let g := wassersteinGrad φ μ
  have hg_int : Integrable (fun y : Euc d ↦ (1 / 2 : ℝ) * ‖(g : Euc d → Euc d) y‖ ^ 2)
      (μ : Measure (Euc d)) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).const_mul _
  have hsq_int : ∀ η : P2 d, Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (η : Measure (Euc d)) :=
    fun η ↦ (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp η.hasFiniteMoment.memLp_id
  let C : ℝ := (1 / 2 : ℝ) * ∫ y, ‖(g : Euc d → Euc d) y‖ ^ 2 ∂(μ : Measure (Euc d)) +
    ∫ x, ‖x‖ ^ 2 ∂(ν : Measure (Euc d)) + ∫ y, ‖y‖ ^ 2 ∂(μ : Measure (Euc d))
  refine ⟨φ ν - φ μ - C, ?_⟩
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  have h12_int : Integrable
      (fun z : Euc d × Euc d ↦ (1 / 2 : ℝ) * ‖(g : Euc d → Euc d) z.2‖ ^ 2 + ‖z.1‖ ^ 2) γ :=
    (hγ.integrable_comp_snd hg_int).add (hγ.integrable_comp_fst (hsq_int ν))
  have hdom_int : Integrable (fun z : Euc d × Euc d ↦
      (1 / 2 : ℝ) * ‖(g : Euc d → Euc d) z.2‖ ^ 2 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) γ :=
    h12_int.add (hγ.integrable_comp_snd (hsq_int μ))
  have hle : ∫ z : Euc d × Euc d, ⟪(g : Euc d → Euc d) z.2, z.1 - z.2⟫ ∂γ ≤ C := by
    refine (integral_mono (bregmanCouplingCost_integrable φ ν μ hγ) hdom_int fun z ↦ ?_).trans_eq ?_
    · have hcs := real_inner_le_norm ((g : Euc d → Euc d) z.2) (z.1 - z.2)
      have htri := norm_sub_le z.1 z.2
      nlinarith [sq_nonneg (‖(g : Euc d → Euc d) z.2‖ - ‖z.1 - z.2‖),
        sq_nonneg (‖z.1‖ - ‖z.2‖), norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2)]
    · rw [integral_add h12_int (hγ.integrable_comp_snd (hsq_int μ)),
        integral_add (hγ.integrable_comp_snd hg_int) (hγ.integrable_comp_fst (hsq_int ν)),
        hγ.integral_comp_snd hg_int.aestronglyMeasurable,
        hγ.integral_comp_fst (hsq_int ν).aestronglyMeasurable,
        hγ.integral_comp_snd (hsq_int μ).aestronglyMeasurable, integral_const_mul]
  dsimp only [bregmanCouplingCost]; linarith

/-- The **Bregman Wasserstein distance** $\mathcal{W}_\phi(\nu, \mu)$ (Appendix A, Eq. (27)). -/
noncomputable def bregmanWassersteinDist {d : ℕ} (φ : P2 d → ℝ) (ν μ : P2 d) : ℝ :=
  ⨅ (γ : {γ : Measure (Euc d × Euc d) //
    TauCeti.IsCoupling γ (ν : Measure (Euc d)) (μ : Measure (Euc d))}),
    bregmanCouplingCost φ ν μ γ.1

theorem bregmanWassersteinDist_le_of_isCoupling {d : ℕ} (φ : P2 d → ℝ) (ν μ : P2 d)
    {γ : Measure (Euc d × Euc d)}
    (hγ : TauCeti.IsCoupling γ (ν : Measure (Euc d)) (μ : Measure (Euc d))) :
    bregmanWassersteinDist φ ν μ ≤ bregmanCouplingCost φ ν μ γ :=
  ciInf_le (bregmanCouplingCost_bddBelow φ ν μ) ⟨γ, hγ⟩

theorem le_bregmanWassersteinDist {d : ℕ} (φ : P2 d → ℝ) (ν μ : P2 d) {c : ℝ}
    (hc : ∀ γ : Measure (Euc d × Euc d),
      TauCeti.IsCoupling γ (ν : Measure (Euc d)) (μ : Measure (Euc d)) →
        c ≤ bregmanCouplingCost φ ν μ γ) :
    c ≤ bregmanWassersteinDist φ ν μ := by
  have hne : Nonempty {γ : Measure (Euc d × Euc d) //
      TauCeti.IsCoupling γ (ν : Measure (Euc d)) (μ : Measure (Euc d))} :=
    ⟨⟨(ν : Measure (Euc d)).prod (μ : Measure (Euc d)),
      TauCeti.isCoupling_prod (ν : Measure (Euc d)) (μ : Measure (Euc d))⟩⟩
  exact @le_ciInf (α := ℝ) _ _ hne (f := fun γ ↦ bregmanCouplingCost φ ν μ γ.1) (c := c)
    fun ⟨γ, hγ⟩ ↦ hc γ hγ

/-- $(T, S)_\# \eta \in \Pi(T_\# \eta, S_\# \eta)$ yields
$\mathcal{W}_\phi(T_\# \eta, S_\# \eta) \le D_\phi^\eta(T, S)$ (Appendix A). -/
theorem bregmanWassersteinDist_le_wassersteinBregmanDiv {d : ℕ} (φ : P2 d → ℝ) (η : P2 d)
    (T S : Lp (Euc d) 2 (η : Measure (Euc d))) :
    bregmanWassersteinDist φ (pushforwardP2 η T) (pushforwardP2 η S) ≤
      wassersteinBregmanDiv φ η T S := by
  let f : Euc d → Euc d × Euc d := fun ω ↦ (T ω, S ω)
  have hf_meas : AEMeasurable f (η : Measure (Euc d)) :=
    (Lp.aestronglyMeasurable T).aemeasurable.prodMk (Lp.aestronglyMeasurable S).aemeasurable
  let γ : Measure (Euc d × Euc d) := (η : Measure (Euc d)).map f
  have hγ : TauCeti.IsCoupling γ
      (pushforwardP2 η T : Measure (Euc d)) (pushforwardP2 η S : Measure (Euc d)) := by
    have hγ_eq : γ = (η : Measure (Euc d)).map (hf_meas.mk f) := Measure.map_congr hf_meas.ae_eq_mk
    exact ⟨by
      rw [coe_pushforwardP2, Measure.fst, hγ_eq,
        Measure.map_map measurable_fst hf_meas.measurable_mk]
      exact Measure.map_congr (hf_meas.ae_eq_mk.symm.mono fun ω hω ↦ congrArg Prod.fst hω), by
      rw [coe_pushforwardP2, Measure.snd, hγ_eq,
        Measure.map_map measurable_snd hf_meas.measurable_mk]
      exact Measure.map_congr (hf_meas.ae_eq_mk.symm.mono fun ω hω ↦ congrArg Prod.snd hω)⟩
  refine (bregmanWassersteinDist_le_of_isCoupling
    φ (pushforwardP2 η T) (pushforwardP2 η S) hγ).trans_eq ?_
  let g := wassersteinGrad φ (pushforwardP2 η S)
  have hg_ae :
      AEStronglyMeasurable (fun z : Euc d × Euc d ↦ ⟪(g : Euc d → Euc d) z.2, z.1 - z.2⟫) γ :=
    ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
      hγ.measurePreserving_snd.quasiMeasurePreserving).inner (by fun_prop)
  have hint : ∫ z : Euc d × Euc d, ⟪(g : Euc d → Euc d) z.2, z.1 - z.2⟫ ∂γ =
      inner ℝ (compLp S g) (T - S) := by
    rw [integral_map hf_meas hg_ae, L2.inner_def]
    exact integral_congr_ae ((compLp_ae_eq S g).mp ((Lp.coeFn_sub T S).mono
      fun ω hsub hcomp ↦ by dsimp only [f]; rw [hcomp, Function.comp_apply, hsub, Pi.sub_apply]))
  simp only [bregmanCouplingCost, wassersteinBregmanDiv, g, hint]

theorem bregmanWassersteinDist_le_wassersteinBregmanDiv_idLp {d : ℕ} (φ : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    bregmanWassersteinDist φ (pushforwardP2 μ T) μ ≤ wassersteinBregmanDiv φ μ T (idLp μ) := by
  simpa only [pushforwardP2_idLp] using
    bregmanWassersteinDist_le_wassersteinBregmanDiv φ μ T (idLp μ)

/-- $T \in L^2(\mu)$ is a **Bregman optimal transport map** from $\mu$ to $\nu$ for $\phi$ if
$T_\# \mu = \nu$ and $\mathcal{W}_\phi(\nu, \mu) = D_\phi^\mu(T, \mathrm{id})$ (Appendix A). -/
def IsBregmanOptimalMap {d : ℕ} (φ : P2 d → ℝ) (μ ν : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  pushforwardP2 μ T = ν ∧ bregmanWassersteinDist φ ν μ = wassersteinBregmanDiv φ μ T (idLp μ)

theorem isBregmanOptimalMap_iff {d : ℕ} {φ : P2 d → ℝ} {μ ν : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    IsBregmanOptimalMap φ μ ν T ↔
      pushforwardP2 μ T = ν ∧ bregmanWassersteinDist φ ν μ = wassersteinBregmanDiv φ μ T (idLp μ) :=
  Iff.rfl
theorem IsBregmanOptimalMap.pushforward_eq {d : ℕ} {φ : P2 d → ℝ} {μ ν : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} (hT : IsBregmanOptimalMap φ μ ν T) :
    pushforwardP2 μ T = ν := hT.1
theorem IsBregmanOptimalMap.dist_eq {d : ℕ} {φ : P2 d → ℝ} {μ ν : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} (hT : IsBregmanOptimalMap φ μ ν T) :
    bregmanWassersteinDist φ ν μ = wassersteinBregmanDiv φ μ T (idLp μ) := hT.2
theorem IsBregmanOptimalMap.isMinOn_pushforward {d : ℕ} {φ : P2 d → ℝ} {μ ν : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} (hT : IsBregmanOptimalMap φ μ ν T)
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} (hS : pushforwardP2 μ S = ν) :
    wassersteinBregmanDiv φ μ T (idLp μ) ≤ wassersteinBregmanDiv φ μ S (idLp μ) := by
  rw [← hT.2, ← hS]; exact bregmanWassersteinDist_le_wassersteinBregmanDiv_idLp φ μ S
end BregmanAndConvexity
end Papers.arxiv_2606_27767
