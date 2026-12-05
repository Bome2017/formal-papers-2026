module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_27106.Defs
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
/-!
# Section 6.1: The Condat–Vũ Algorithm in Reflexive Banach Spaces
Formalization of Section `\ref{sect:Condat-Vu-general}` (Subsection "Reflexive Banach spaces") of
`arXiv:2608.27106` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Baire-category continuity & interior subdifferentiability for proper convex lsc functionals;
- Banach dual optimality `\eqref{OC1-gen-n-Banach}`, `(A6)`, `(A7')`, `(A10)`/`(A11)`, `(A5)`, and
  formal impossibility disproofs showing conjugate `(A10)`/`(A11)` fails for `p ≠ 2` and `(A4)`
  forces affine `G` for `p > 2`;
- Metric potential `B` (`\eqref{def-B-gen}`), coercivity `\eqref{inq}`/`\eqref{ineq4}`, and Lemma
  `\ref{lem-str-conv}` in the satisfiable regime `p = q = 2`;
- Well-definedness & uniqueness of Algorithm `\ref{Condat-Vu-alg}` via Tonelli's direct method and
  `\eqref{fpi-gen-Banach}` (`2 ≤ p`, `2 ≤ q`);
- Generalized Faulhaber bound (`1 < p`), Theorem `\ref{main-th-gen}` (`\eqref{estim:non-acc-gen}`,
  `p = q = 2`), exact `O(1 / n)` corollary, and `(A5)` variant (see `ReflexiveBanachWitness`).
-/
@[expose] public section
open Filter Finset Function Metric Set Topology
open scoped Pointwise
open ContinuousLinearMap (precomp)
open NormedSpace (inclusionInDoubleDual)
open TauCeti (fenchelConjugate subdifferential mem_subdifferential_iff
  mem_subdifferential_coe_iff)
open VariationalAnalysis (InGamma0 IsSupercoercive)
namespace Papers.arxiv_2608_27106
local notation "DP(" Z ")" => LinearMap.flip (topDualPairing ℝ Z)
local notation "SD(" Z ")" => StrongDual ℝ Z
local notation "Φ(" Z ")" => inclusionInDoubleDual ℝ Z
local notation "Conj(" Z ")" => fenchelConjugate (LinearMap.flip (topDualPairing ℝ Z))
local notation "Sub(" Z ")" => subdifferential (LinearMap.flip (topDualPairing ℝ Z))
/-! ### Banach-space convex continuity and interior subdifferentiability bridge -/
section BanachConvexBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma inGamma0_exists_ball_le_of_mem_interior [CompleteSpace E] {φ : E → EReal}
    (hφ : InGamma0 φ) (hne : (interior {x : E | φ x ≠ ⊤}).Nonempty) :
    ∃ y₁ ∈ interior {x : E | φ x ≠ ⊤}, ∃ r > 0, ∃ M : ℝ, ∀ x ∈ ball y₁ r, φ x ≤ (M : EReal) := by
  let U : Set E := interior {x : E | φ x ≠ ⊤}; obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hcl⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  let F : ℕ → Set E := fun n ↦ {x : E | φ x ≤ (n : EReal)}
  have hF : ∀ n, IsClosed (F n) := fun n ↦
    (lowerSemicontinuous_iff_isClosed_preimage.mp hφ.lowerSemicontinuous) (n : EReal)
  have hcov : U ⊆ ⋃ n : ℕ, F n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (φ x).toReal; refine mem_iUnion.mpr ⟨n, ?_⟩
    change φ x ≤ (n : EReal)
    rw [← EReal.coe_toReal (interior_subset hx) (hφ.ne_bot x)]; exact_mod_cast hn
  have hex : ∃ n : ℕ, (interior (F n) ∩ U).Nonempty := by
    by_contra hnone; push Not at hnone
    have hd := dense_iInter_of_isOpen_nat
      (fun n ↦ (hF n).isOpen_compl.union isClosed_closedBall.isOpen_compl) fun n ↦
      dense_iff_inter_open.mpr fun V hV ⟨z₀, hz₀⟩ ↦ by
        by_cases hsub : V ⊆ closedBall x₀ δ
        · obtain ⟨z, hzV, hzF⟩ := Set.not_subset.mp fun hVF ↦
            (hnone n).subset ⟨mem_interior.mpr ⟨V, hVF, hV, hz₀⟩, hcl (hsub hz₀)⟩
          exact ⟨z, hzV, Or.inl hzF⟩
        · obtain ⟨z, hzV, hzc⟩ := Set.not_subset.mp hsub; exact ⟨z, hzV, Or.inr hzc⟩
    obtain ⟨y, hyb, hyi⟩ := dense_iff_inter_open.mp hd (ball x₀ δ) isOpen_ball
      ⟨x₀, mem_ball_self hδ⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov (hcl (ball_subset_closedBall hyb)))
    exact (mem_iInter.mp hyi n).elim (· hn) (· (ball_subset_closedBall hyb))
  obtain ⟨n, y₁, hy₁, hy₁U⟩ := hex; obtain ⟨r, hr, hb⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) y₁ ⟨hy₁, hy₁U⟩
  exact ⟨y₁, hy₁U, r, hr, (n : ℝ), fun x hx ↦ interior_subset (hb hx).1⟩
/-- On a real Banach space, `x ↦ (φ x).toReal` of a proper convex lsc functional `φ` is
continuous on the interior of its effective domain. -/
theorem inGamma0_continuousOn_toReal_interior [CompleteSpace E] {φ : E → EReal}
    (hφ : InGamma0 φ) : ContinuousOn (fun x ↦ (φ x).toReal) (interior {x : E | φ x ≠ ⊤}) := by
  by_cases hne : (interior {x : E | φ x ≠ ⊤}).Nonempty
  · obtain ⟨y₁, hy₁U, r, hr, M, hM⟩ := inGamma0_exists_ball_le_of_mem_interior hφ hne
    have hconv := (TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot).subset interior_subset
      (TauCeti.convex_setOf_ne_top hφ.convex_epigraph).interior
    refine ((hconv.continuousOn_tfae isOpen_interior hne).out 4 2).mp ?_
    refine ⟨y₁, hy₁U, M, ?_⟩; rw [Filter.eventually_map]
    filter_upwards [Metric.ball_mem_nhds y₁ hr, isOpen_interior.mem_nhds hy₁U] with x hx hxu
    have hle := hM x hx
    rwa [← EReal.coe_toReal (interior_subset hxu) (hφ.ne_bot x), EReal.coe_le_coe_iff] at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty _
/-- On a real Banach space, every point in the interior of the effective domain of a proper
convex lsc functional admits a continuous linear subgradient. -/
theorem inGamma0_interior_effDom_subset_dom_subdifferential [CompleteSpace E] {φ : E → EReal}
    (hφ : InGamma0 φ) : interior {x : E | φ x ≠ ⊤} ⊆ {x : E | (Sub(E) φ x).Nonempty} := by
  intro x₀ hx₀; classical
  have hconv := (TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot).subset interior_subset
    (TauCeti.convex_setOf_ne_top hφ.convex_epigraph).interior
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite hconv (by simpa using hx₀)
    ((inGamma0_continuousOn_toReal_interior hφ).continuousAt (isOpen_interior.mem_nhds hx₀))
  refine ⟨ℓ, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le DP(E)
    hφ.ne_bot (interior_subset hx₀)).mpr fun x' hx' ↦ ?_⟩
  let z : E := x' + (1 / 2 : ℝ) • (x₀ - x')
  have hite := (TauCeti.mem_subdifferential_ite_iff DP(E) hx₀).mp hℓ z
    ((TauCeti.convex_setOf_ne_top hφ.convex_epigraph).add_smul_sub_mem_interior hx' hx₀
      ⟨by norm_num, by norm_num⟩)
  rw [LinearMap.flip_apply, topDualPairing_apply,
    show z - x₀ = (1 / 2 : ℝ) • (x' - x₀) by dsimp [z]; rw [smul_sub]; module,
    map_smul, smul_eq_mul] at hite
  have hc := (TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot).2 hx' (interior_subset hx₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • x₀ = z by dsimp [z]; rw [smul_sub]; module] at hc
  simp only [smul_eq_mul] at hc; rw [LinearMap.flip_apply, topDualPairing_apply]; linarith
/-- Canonical subgradient selector returning an element of `∂φ(x)` when nonempty and `0` else. -/
noncomputable def banachSubgrad (φ : E → EReal) (x : E) : SD(E) := by
  classical exact if h : (Sub(E) φ x).Nonempty then Classical.choose h else 0
theorem banachSubgrad_def (φ : E → EReal) (x : E) : banachSubgrad φ x =
    @dite (SD(E)) (Sub(E) φ x).Nonempty (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by classical rfl
/-- When `∂φ(x)` is nonempty, `banachSubgrad φ x` lies in `∂φ(x)`. -/
theorem banachSubgrad_mem_subdifferential_of_nonempty {φ : E → EReal} {x : E}
    (hne : (Sub(E) φ x).Nonempty) : banachSubgrad φ x ∈ Sub(E) φ x := by classical
  rw [banachSubgrad_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Classical.choose_spec hne
/-- At any interior effective-domain point on a Banach space, `banachSubgrad φ x ∈ ∂φ(x)`. -/
theorem banachSubgrad_mem_subdifferential [CompleteSpace E] {φ : E → EReal} (hφ : InGamma0 φ)
    {x : E} (hx : x ∈ interior {z : E | φ z ≠ ⊤}) : banachSubgrad φ x ∈ Sub(E) φ x :=
  banachSubgrad_mem_subdifferential_of_nonempty
    (inGamma0_interior_effDom_subset_dom_subdifferential hφ hx)
/-- When `∂φ(x)` is a subsingleton, `banachSubgrad φ x` equals any member `ξ ∈ ∂φ(x)`. -/
theorem banachSubgrad_eq_of_mem {φ : E → EReal} {x : E} (hsub : Set.Subsingleton (Sub(E) φ x))
    {ξ : SD(E)} (hξ : ξ ∈ Sub(E) φ x) : banachSubgrad φ x = ξ :=
  hsub (banachSubgrad_mem_subdifferential_of_nonempty ⟨ξ, hξ⟩) hξ
/-- The Fenchel conjugate of any proper convex lsc functional on a real normed space belongs to
`Γ₀(StrongDual ℝ E)`. -/
theorem inGamma0_fenchelConjugate_banach {H : E → EReal} (hH : InGamma0 H) :
    InGamma0 (Conj(E) H) := by
  obtain ⟨y₀, hy₀⟩ := hH.exists_ne_top
  obtain ⟨ℓ, c, haff, -⟩ := TauCeti.exists_affine_le_of_lt hH.convex_epigraph
    hH.lowerSemicontinuous hH.ne_bot (x₀ := y₀) (t := (H y₀).toReal - 1)
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hy₀ (hH.ne_bot y₀)))
  refine ⟨⟨fun v ↦ TauCeti.fenchelConjugate_ne_bot DP(E) hy₀ v, ℓ,
    ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) (TauCeti.fenchelConjugate_le DP(E) fun y ↦ ?_)⟩,
    TauCeti.lowerSemicontinuous_fenchelConjugate DP(E)
      (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ y).continuous) H,
    TauCeti.convex_epigraph_fenchelConjugate DP(E) H⟩
  rw [LinearMap.flip_apply, topDualPairing_apply]; rcases eq_or_ne (H y) ⊤ with htop | hfin
  · rw [htop, EReal.sub_top]; exact bot_le
  · have hle := haff y; rw [← EReal.coe_toReal hfin (hH.ne_bot y), EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_toReal hfin (hH.ne_bot y), ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
/-- For globally Fréchet differentiable convex `G : E → ℝ`, `∂G(u) = {fderiv ℝ G u}`. -/
theorem subdifferential_coe_eq_singleton_fderiv {G : E → ℝ} (hG_diff : Differentiable ℝ G)
    (hG_conv : ConvexOn ℝ Set.univ G) (u : E) :
    Sub(E) (fun z ↦ (G z : EReal)) u = {fderiv ℝ G u} := by
  ext ξ; rw [Set.mem_singleton_iff]
  exact ⟨fun hξ ↦ ContinuousLinearMap.ext fun v ↦
      ((TauCeti.fderiv_apply_eq_of_mem_subdifferential DP(E) hξ
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hG_diff u) v).symm).trans rfl,
    fun h ↦ h ▸ TauCeti.mem_subdifferential_of_hasFDerivAt DP(E)
      (by simpa using hG_conv.convex_epigraph) (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) (hG_diff u).hasFDerivAt fun _ ↦ rfl⟩
end BanachConvexBridge
/-! ### Banach dual optimality, source condition, reference functions, and noise bounds -/
section BanachAssumptions
section SingleSpaceDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Essential smoothness of `φ : E → EReal` in a real normed space. -/
def IsBanachEssentiallySmooth (φ : E → EReal) : Prop :=
  (interior {x : E | φ x ≠ ⊤}).Nonempty ∧ ∀ x : E, Set.Subsingleton (Sub(E) φ x)
theorem isBanachEssentiallySmooth_def (φ : E → EReal) : IsBanachEssentiallySmooth φ =
    ((interior {x : E | φ x ≠ ⊤}).Nonempty ∧ ∀ x : E, Set.Subsingleton (Sub(E) φ x)) := rfl
@[simp, grind =] theorem isBanachEssentiallySmooth_iff {φ : E → EReal} :
    IsBanachEssentiallySmooth φ ↔
      (interior {x : E | φ x ≠ ⊤}).Nonempty ∧ ∀ x : E, Set.Subsingleton (Sub(E) φ x) := Iff.rfl
/-- Essential strict convexity of `φ : E → EReal` via essential smoothness of its conjugate. -/
def IsBanachEssentiallyStrictlyConvex (φ : E → EReal) : Prop :=
  (interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty ∧
    ∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y)
theorem isBanachEssentiallyStrictlyConvex_def (φ : E → EReal) :
    IsBanachEssentiallyStrictlyConvex φ = ((interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty ∧
      ∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y)) := rfl
@[simp, grind =] theorem isBanachEssentiallyStrictlyConvex_iff {φ : E → EReal} :
    IsBanachEssentiallyStrictlyConvex φ ↔ (interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty ∧
      ∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y) := Iff.rfl
/-- `(p, μ)`-uniform convexity of `φ : E → EReal` via its Bregman divergence. -/
def IsUniformlyConvexSubgrad (φ : E → EReal) (p μ : ℝ) : Prop :=
  0 < μ ∧ ∀ u₁ u₂ : E, φ u₁ ≠ ⊤ → ∀ ξ ∈ Sub(E) φ u₂,
    μ / p * ‖u₁ - u₂‖ ^ p ≤ bregmanDiv DP(E) φ ξ u₁ u₂
theorem isUniformlyConvexSubgrad_def (φ : E → EReal) (p μ : ℝ) : IsUniformlyConvexSubgrad φ p μ =
    (0 < μ ∧ ∀ u₁ u₂ : E, φ u₁ ≠ ⊤ → ∀ ξ ∈ Sub(E) φ u₂,
      μ / p * ‖u₁ - u₂‖ ^ p ≤ bregmanDiv DP(E) φ ξ u₁ u₂) := rfl
@[simp, grind =] theorem isUniformlyConvexSubgrad_iff {φ : E → EReal} {p μ : ℝ} :
    IsUniformlyConvexSubgrad φ p μ ↔ 0 < μ ∧ ∀ u₁ u₂ : E, φ u₁ ≠ ⊤ → ∀ ξ ∈ Sub(E) φ u₂,
      μ / p * ‖u₁ - u₂‖ ^ p ≤ bregmanDiv DP(E) φ ξ u₁ u₂ := Iff.rfl
/-- Symmetric Bregman lower bound `2 * μ / p * ‖u₁ - u₂‖ ^ p ≤ D_φ^s(u₁, u₂)`. -/
theorem IsUniformlyConvexSubgrad.symmBregmanDiv_ge {φ : E → EReal} {p μ : ℝ}
    (hφ : IsUniformlyConvexSubgrad φ p μ) {u₁ u₂ : E} {ξ₁ ξ₂ : SD(E)} (hξ₁ : ξ₁ ∈ Sub(E) φ u₁)
    (hξ₂ : ξ₂ ∈ Sub(E) φ u₂) :
    2 * μ / p * ‖u₁ - u₂‖ ^ p ≤ symmBregmanDiv DP(E) φ ξ₁ ξ₂ u₁ u₂ := by
  have h1 := hφ.2 u₁ u₂ (TauCeti.ne_top_of_mem_subdifferential _ hξ₁) ξ₂ hξ₂
  have h2 := hφ.2 u₂ u₁ (TauCeti.ne_top_of_mem_subdifferential _ hξ₂) ξ₁ hξ₁
  rw [norm_sub_rev] at h2; rw [symmBregmanDiv_def]; ring_nf at h1 h2 ⊢; linarith
end SingleSpaceDefs
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Dual subgradient reciprocity in Banach spaces: `v ∈ ∂Hf(y)` iff `Φ(y) ∈ ∂Hf^*(v)`. -/
theorem banachDualInclusion_iff {Hf : Y → EReal} (hHf : InGamma0 Hf) (y : Y) (v : SD(Y)) :
    v ∈ Sub(Y) Hf y ↔ Φ(Y) y ∈ Sub(SD(Y)) (Conj(Y) Hf) v := by
  have hbiconj : fenchelConjugate (topDualPairing ℝ Y) (Conj(Y) Hf) y = Hf y :=
    congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := DP(Y))
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hHf.convex_epigraph hHf.lowerSemicontinuous hHf.ne_bot) y
  refine (TauCeti.mem_subdifferential_fenchelConjugate_iff (B := DP(Y)) (y := v)
    (by simpa only [LinearMap.flip_flip] using hbiconj)).symm.trans ?_
  simp only [mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply]; rfl
/-- Dual optimality inclusion in Banach spaces: `Φ(K u†) ∈ ∂Hf^*(v†)`. -/
theorem banachDualInclusion (K : X →L[ℝ] Y) {Hf : Y → EReal} (hHf : InGamma0 Hf) {uDag : X}
    {vDag : SD(Y)} (hvDag : vDag ∈ Sub(Y) Hf (K uDag)) :
    Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag :=
  (banachDualInclusion_iff hHf (K uDag) vDag).mp hvDag
/-- Dual optimality inclusion specialized to `exactDataFidelity f` when `K u† = f`. -/
theorem banachDualInclusion_exactDataFidelity (K : X →L[ℝ] Y) {f : Y} {uDag : X}
    (hKu : K uDag = f) (vDag : SD(Y)) :
    Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) (exactDataFidelity f)) vDag := by
  refine banachDualInclusion K (VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨⟨f, Set.mem_singleton f⟩, isClosed_singleton, convex_singleton f⟩) ?_
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨hKu, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, hKu, sub_self, map_zero]; rfl⟩
/-- Primal–dual source condition in Banach spaces: `-K^* v† ∈ ∂(R + G)(u†)`. -/
def SourceConditionBanach (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (uDag : X) (vDag : SD(Y)) :
    Prop := -(precomp ℝ K vDag) ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag
theorem sourceConditionBanach_def (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (uDag : X)
    (vDag : SD(Y)) : SourceConditionBanach K R G uDag vDag =
      (-(precomp ℝ K vDag) ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag) := rfl
@[simp, grind =] theorem sourceConditionBanach_iff {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {uDag : X} {vDag : SD(Y)} : SourceConditionBanach K R G uDag vDag ↔
      -(precomp ℝ K vDag) ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag := Iff.rfl
/-- Subgradient decomposition of `SourceConditionBanach`: `-(K^* v† + G'(u†)) ∈ ∂R(u†)`. -/
theorem sourceConditionBanach_decomp {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    (hR : InGamma0 R) (hG_diff : Differentiable ℝ G) (hG_conv : ConvexOn ℝ Set.univ G)
    {uDag : X} {vDag : SD(Y)} (hSC : SourceConditionBanach K R G uDag vDag) :
    -(precomp ℝ K vDag + fderiv ℝ G uDag) ∈ Sub(X) R uDag := by
  obtain ⟨x₀, hx₀⟩ := hR.exists_ne_top
  have hmem := (TauCeti.subdifferential_add_coe_of_continuousAt hR.convex_epigraph hR.ne_bot hx₀
    hG_conv hG_diff.continuous.continuousAt uDag) ▸ sourceConditionBanach_iff.mp hSC
  obtain ⟨ξ, hξ, η, hη, heq⟩ := Set.mem_add.mp hmem
  rw [subdifferential_coe_eq_singleton_fderiv hG_diff hG_conv uDag, Set.mem_singleton_iff] at hη
  subst hη; rwa [show ξ = -(precomp ℝ K vDag + fderiv ℝ G uDag) by
    rw [eq_neg_iff_add_eq_zero, add_left_comm, heq, add_neg_cancel]] at hξ
/-- Primal reference-function assumptions on `φ : X → EReal` relative to `R : X → EReal`. -/
def PrimalReferenceA10 (R φ : X → EReal) (p μ₁ : ℝ) : Prop :=
  InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧ IsBanachEssentiallyStrictlyConvex φ ∧
    {x : X | (Sub(X) R x).Nonempty} ⊆ interior {x : X | φ x ≠ ⊤} ∧
    (IsSupercoercive R ∨ IsSupercoercive φ) ∧ IsUniformlyConvexSubgrad φ p μ₁
theorem primalReferenceA10_def (R φ : X → EReal) (p μ₁ : ℝ) : PrimalReferenceA10 R φ p μ₁ =
    (InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧ IsBanachEssentiallyStrictlyConvex φ ∧
      {x : X | (Sub(X) R x).Nonempty} ⊆ interior {x : X | φ x ≠ ⊤} ∧
      (IsSupercoercive R ∨ IsSupercoercive φ) ∧ IsUniformlyConvexSubgrad φ p μ₁) := rfl
@[simp, grind =] theorem primalReferenceA10_iff {R φ : X → EReal} {p μ₁ : ℝ} :
    PrimalReferenceA10 R φ p μ₁ ↔ InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧
      IsBanachEssentiallyStrictlyConvex φ ∧ {x : X | (Sub(X) R x).Nonempty} ⊆
      interior {x : X | φ x ≠ ⊤} ∧ (IsSupercoercive R ∨ IsSupercoercive φ) ∧
      IsUniformlyConvexSubgrad φ p μ₁ := Iff.rfl
/-- Dual reference-function assumptions on `ψ : StrongDual ℝ Y → EReal` relative to `Hfs_conj`. -/
def DualReferenceA11 (Hfs_conj ψ : SD(Y) → EReal) (q μ₂ : ℝ) : Prop :=
  InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧ IsBanachEssentiallyStrictlyConvex ψ ∧
    {v : SD(Y) | (Sub(SD(Y)) Hfs_conj v).Nonempty} ⊆ interior {v : SD(Y) | ψ v ≠ ⊤} ∧
    (IsSupercoercive Hfs_conj ∨ IsSupercoercive ψ) ∧ IsUniformlyConvexSubgrad ψ q μ₂
theorem dualReferenceA11_def (Hfs_conj ψ : SD(Y) → EReal) (q μ₂ : ℝ) :
    DualReferenceA11 Hfs_conj ψ q μ₂ = (InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧
      IsBanachEssentiallyStrictlyConvex ψ ∧
      {v : SD(Y) | (Sub(SD(Y)) Hfs_conj v).Nonempty} ⊆ interior {v : SD(Y) | ψ v ≠ ⊤} ∧
      (IsSupercoercive Hfs_conj ∨ IsSupercoercive ψ) ∧ IsUniformlyConvexSubgrad ψ q μ₂) := rfl
@[simp, grind =] theorem dualReferenceA11_iff {Hfs_conj ψ : SD(Y) → EReal} {q μ₂ : ℝ} :
    DualReferenceA11 Hfs_conj ψ q μ₂ ↔ InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧
      IsBanachEssentiallyStrictlyConvex ψ ∧
      {v : SD(Y) | (Sub(SD(Y)) Hfs_conj v).Nonempty} ⊆ interior {v : SD(Y) | ψ v ≠ ⊤} ∧
      (IsSupercoercive Hfs_conj ∨ IsSupercoercive ψ) ∧ IsUniformlyConvexSubgrad ψ q μ₂ := Iff.rfl
/-- Unanchored dual subgradient noise bound in Banach spaces along a dual sequence `v`. -/
def SubdiffNoiseBoundBanach (Hf Hfs : Y → EReal) (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) :
    Prop := 0 < C ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
      ∃ ζ ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag, ∀ k : ℕ, (ζd - ζ) (vDag - v k) ≤ C * δ * ‖vDag - v k‖
theorem subdiffNoiseBoundBanach_def (Hf Hfs : Y → EReal) (vDag : SD(Y)) (v : ℕ → SD(Y))
    (C δ : ℝ) : SubdiffNoiseBoundBanach Hf Hfs vDag v C δ = (0 < C ∧
      ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag, ∃ ζ ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag,
        ∀ k : ℕ, (ζd - ζ) (vDag - v k) ≤ C * δ * ‖vDag - v k‖) := rfl
@[simp, grind =] theorem subdiffNoiseBoundBanach_iff {Hf Hfs : Y → EReal} {vDag : SD(Y)}
    {v : ℕ → SD(Y)} {C δ : ℝ} : SubdiffNoiseBoundBanach Hf Hfs vDag v C δ ↔ 0 < C ∧
      ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag, ∃ ζ ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag,
        ∀ k : ℕ, (ζd - ζ) (vDag - v k) ≤ C * δ * ‖vDag - v k‖ := Iff.rfl
/-- Anchored dual subgradient noise bound in Banach spaces pairing `Φ(K u†) ∈ ∂Hf^*(v†)` with
the noise bound at `ζ = Φ(K u†)`. -/
def AnchoredSubdiffNoiseBoundBanach (K : X →L[ℝ] Y) (Hf Hfs : Y → EReal) (uDag : X)
    (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) : Prop :=
  0 < C ∧ Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
    ∀ k : ℕ, (ζd - Φ(Y) (K uDag)) (vDag - v k) ≤ C * δ * ‖vDag - v k‖
theorem anchoredSubdiffNoiseBoundBanach_def (K : X →L[ℝ] Y) (Hf Hfs : Y → EReal) (uDag : X)
    (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) :
    AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag v C δ = (0 < C ∧
      Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
        ∀ k : ℕ, (ζd - Φ(Y) (K uDag)) (vDag - v k) ≤ C * δ * ‖vDag - v k‖) := rfl
@[simp, grind =] theorem anchoredSubdiffNoiseBoundBanach_iff {K : X →L[ℝ] Y} {Hf Hfs : Y → EReal}
    {uDag : X} {vDag : SD(Y)} {v : ℕ → SD(Y)} {C δ : ℝ} :
    AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag v C δ ↔ 0 < C ∧
      Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
        ∀ k : ℕ, (ζd - Φ(Y) (K uDag)) (vDag - v k) ≤ C * δ * ‖vDag - v k‖ := Iff.rfl
/-- An anchored Banach dual subgradient noise bound implies the unanchored bound. -/
theorem AnchoredSubdiffNoiseBoundBanach.toSubdiffNoiseBoundBanach {K : X →L[ℝ] Y}
    {Hf Hfs : Y → EReal} {uDag : X} {vDag : SD(Y)} {v : ℕ → SD(Y)} {C δ : ℝ}
    (h : AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag v C δ) :
    SubdiffNoiseBoundBanach Hf Hfs vDag v C δ :=
  ⟨h.1, let ⟨ζd, hζd, hb⟩ := h.2.2; ⟨ζd, hζd, Φ(Y) (K uDag), h.2.1, hb⟩⟩
/-- Derivation of `SourceConditionBanach` and the dual optimality inclusion from Rockafellar's
qualification condition and first-order optimality at `u†`. -/
theorem sourceConditionBanach_of_A5 {K : X →L[ℝ] Y} {Hf : Y → EReal} {R : X → EReal} {G : X → ℝ}
    {p L : ℝ} (hHf : InGamma0 Hf) (hR : InGamma0 R) (hG : IsExpSmooth G p L)
    (hA5 : ∃ uBar : X, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal))
    (hHf_cont : ∃ x₀ : X, Hf (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ y in 𝓝 (K x₀), Hf y ≤ (M : EReal))
    {uDag : X} (hopt : (0 : SD(X)) ∈ Sub(X) (fun u ↦ Hf (K u) + (R u + (G u : EReal))) uDag) :
    ∃ vDag : SD(Y), SourceConditionBanach K R G uDag vDag ∧
      Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag := by
  have hRG_in := hR.add_of_exists_ne_top hG.inGamma0
    (let ⟨x₀, hx₀⟩ := hR.exists_ne_top; ⟨x₀, hx₀, EReal.coe_ne_top _⟩)
  obtain ⟨uBar, hHK, hR_u, M, hM⟩ := hA5; have hopt' := (TauCeti.subdifferential_add_eq
    (hHf.convex_epigraph.linear_preimage (K.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
    hRG_in.convex_epigraph (fun z ↦ hHf.ne_bot (K z)) hRG_in.ne_bot
    ⟨uBar, hHK, EReal.add_ne_top hR_u (EReal.coe_ne_top _), M, hM⟩ uDag) ▸ hopt
  obtain ⟨ξ, hξ, η, hη, hzero⟩ := Set.mem_add.mp hopt'
  have hneg : -ξ ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag := by
    rwa [show -ξ = η from (eq_neg_of_add_eq_zero_right hzero).symm]
  obtain ⟨x₀, hx₀_top, M', hM'⟩ := hHf_cont
  have h0_in : InGamma0 (fun _ : X ↦ (0 : EReal)) := VariationalAnalysis.inGamma0_const_zero
  have hξ_sum : ξ ∈ Sub(X) (fun z ↦ (0 : EReal) + Hf (K z)) uDag := by
    simpa only [zero_add] using hξ
  rw [TauCeti.subdifferential_add_comp_eq K h0_in.convex_epigraph hHf.convex_epigraph h0_in.ne_bot
    hHf.ne_bot ⟨x₀, EReal.coe_ne_top _, hx₀_top, M', hM'⟩ uDag, Set.mem_add] at hξ_sum
  obtain ⟨η₀, hη₀, _, ⟨vDag, hvDag, rfl⟩, hadd⟩ := hξ_sum
  have hη0_zero : η₀ = 0 := ContinuousLinearMap.ext fun v ↦ by
    have h1 := (mem_subdifferential_coe_iff DP(X) (fun _ : X ↦ (0 : ℝ))).mp hη₀ (uDag + v)
    have h2 := (mem_subdifferential_coe_iff DP(X) (fun _ : X ↦ (0 : ℝ))).mp hη₀ (uDag - v)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, LinearMap.neg_apply,
      LinearMap.flip_apply, topDualPairing_apply, add_le_iff_nonpos_right] at h1 h2
    rw [zero_apply]; linarith
  rw [hη0_zero, zero_add] at hadd; subst hadd
  exact ⟨vDag, by rwa [sourceConditionBanach_iff, show precomp ℝ K vDag = vDag.comp K from rfl],
    banachDualInclusion K hHf hvDag⟩
end BanachAssumptions
section ConjugateImpossibility
private lemma exists_nat_gt_mul_rpow_pos {A C α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ M : ℕ, 1 ≤ M ∧ C < A * (M : ℝ) ^ α := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((max 1 ((C + 1) / A)) ^ (1 / α))
  have hM1 : (1 : ℝ) < M := (Real.one_le_rpow (le_max_left _ _) (div_pos one_pos hα).le).trans_lt hM
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM hα
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hr
  have h2 := mul_lt_mul_of_pos_left ((le_max_right 1 ((C + 1) / A)).trans_lt hr) hA
  rw [mul_div_cancel₀ _ hA.ne'] at h2
  exact ⟨M, by exact_mod_cast hM1.le, by linarith⟩
private lemma cast_mul_inv_rpow {M : ℕ} (hM : (0 : ℝ) < M) (r : ℝ) :
    (M : ℝ) * (M : ℝ)⁻¹ ^ r = (M : ℝ) ^ (1 - r) := by
  rw [Real.rpow_sub hM 1 r, Real.rpow_one, Real.inv_rpow hM.le, div_eq_mul_inv]
/-- No proper convex lsc functional with nonempty domain interior on a nontrivial Banach space
can be `(r, μ)`-uniformly convex for `0 < r < 2`. -/
theorem isUniformlyConvexSubgrad_lt_two_impossible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {χ : E → EReal} {r μ : ℝ}
    (hχ : InGamma0 χ) (hdom : (interior {x : E | χ x ≠ ⊤}).Nonempty)
    (hr0 : 0 < r) (hr2 : r < 2) : ¬ IsUniformlyConvexSubgrad χ r μ := by
  intro huc; have hμ : 0 < μ := huc.1; obtain ⟨x₀, hx₀⟩ := hdom
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨w, hw⟩ := exists_ne (0 : E); have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : E := (ε / (2 * ‖w‖)) • w
  have hv_norm : ‖v‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hw_pos.ne']
  have hv_pos : 0 < ‖v‖ := by linarith
  let A : ℝ := 2 * μ * ‖v‖ ^ r / r; have hA_pos : 0 < A := by positivity
  let C₀ : ℝ := (banachSubgrad χ (x₀ + v) - banachSubgrad χ x₀) v
  obtain ⟨M, hM_nat, hM_lt⟩ := exists_nat_gt_mul_rpow_pos (C := C₀) hA_pos (sub_pos.mpr hr2)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_nat
  let x : ℕ → E := fun i ↦ x₀ + ((i : ℝ) / (M : ℝ)) • v
  have hx_mem : ∀ i ≤ M, x i ∈ interior {x : E | χ x ≠ ⊤} := fun i hi ↦ hball <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg i.cast_nonneg hM_pos.le), hv_norm]
    nlinarith [(div_le_one hM_pos).mpr (Nat.cast_le.mpr hi)]
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range M) ↦ by
    have hξ := huc.symmBregmanDiv_ge
      (banachSubgrad_mem_subdifferential hχ (hx_mem (i + 1) (Finset.mem_range.mp hi)))
      (banachSubgrad_mem_subdifferential hχ (hx_mem i (Finset.mem_range.mp hi).le))
    have hstep : x (i + 1) - x i = (M : ℝ)⁻¹ • v := by
      dsimp only [x]; push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    rw [symmBregmanDiv_eq_pairing DP(E), LinearMap.flip_apply, topDualPairing_apply, hstep,
      map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (norm_nonneg v)] at hξ
    have hmul := mul_le_mul_of_nonneg_left hξ hM_pos.le
    rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul
    exact (le_of_eq_of_le (by rw [← cast_mul_inv_rpow hM_pos r]; ring) hmul :
      2 * μ / r * ‖v‖ ^ r * (M : ℝ) ^ (1 - r) ≤ _)
  simp only [sub_apply] at hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i ↦ banachSubgrad χ (x i) v), show x 0 = x₀ by simp [x],
    show x M = x₀ + v by simp [x, div_self hM_pos.ne']] at hsum
  have hsum_eq : A * (M : ℝ) ^ (2 - r) = (M : ℝ) * (2 * μ / r * ‖v‖ ^ r * (M : ℝ) ^ (1 - r)) := by
    rw [show (2 : ℝ) - r = 1 + (1 - r) by ring, Real.rpow_add hM_pos, Real.rpow_one]
    dsimp only [A]; ring
  dsimp only [C₀] at hM_lt; simp only [sub_apply] at hM_lt; linarith
/-- On a nontrivial complete normed space, `PrimalReferenceA10` cannot hold for `0 < p < 2`. -/
theorem primalReferenceA10_impossible_of_lt_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] {R φ : X → EReal} {p μ₁ : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) : ¬ PrimalReferenceA10 R φ p μ₁ := fun h ↦
  isUniformlyConvexSubgrad_lt_two_impossible h.1 h.2.1.1 hp0 hp2 h.2.2.2.2.2
/-- On the strong dual of a nontrivial normed space, `DualReferenceA11` cannot hold for
`0 < q < 2`. -/
theorem dualReferenceA11_impossible_of_lt_two {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Nontrivial Y] {Hfs_conj ψ : SD(Y) → EReal}
    {q μ₂ : ℝ} (hq0 : 0 < q) (hq2 : q < 2) : ¬ DualReferenceA11 Hfs_conj ψ q μ₂ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr hy)
  have : Nontrivial (SD(Y)) :=
    ⟨⟨ℓ, 0, fun h ↦ norm_ne_zero_iff.mpr hy (by simpa [h] using hℓ.symm)⟩⟩
  exact fun h ↦ isUniformlyConvexSubgrad_lt_two_impossible h.1 h.2.1.1 hq0 hq2 h.2.2.2.2.2
/-- Joint `PrimalReferenceA10` and `DualReferenceA11` with conjugate exponents `1 / p + 1 / q = 1`
is impossible for every `p ≠ 2` on nontrivial reflexive Banach spaces. -/
theorem primalReferenceA10_dualReferenceA11_impossible_of_ne_two {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    (hX_refl : Surjective Φ(X)) (_hY_refl : Surjective Φ(Y))
    {R φ : X → EReal} {Hfs_conj ψ : SD(Y) → EReal} {p q μ₁ μ₂ : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (hne : p ≠ 2)
    (hA10 : PrimalReferenceA10 R φ p μ₁) (hA11 : DualReferenceA11 Hfs_conj ψ q μ₂) : False := by
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hX_refl
  rcases lt_or_gt_of_ne hne with hp2 | hp2
  · exact primalReferenceA10_impossible_of_lt_two (zero_lt_one.trans hp) hp2 hA10
  · have hq2 : q < 2 := (one_div_lt_one_div two_pos (zero_lt_one.trans hq)).mp <| by
      have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp2; linarith
    exact dualReferenceA11_impossible_of_lt_two (zero_lt_one.trans hq) hq2 hA11
/-- Any `(p, L)`-exponent-smooth convex functional with `2 < p` has constant Fréchet
derivative (i.e., is affine). -/
theorem isExpSmooth_gt_two_fderiv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {p L : ℝ} (hp : 2 < p) (hG : IsExpSmooth G p L) (u₁ u₂ : E) :
    fderiv ℝ G u₁ = fderiv ℝ G u₂ := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp; have hp1 : 0 < p - 1 := by linarith
  have hL : 0 ≤ L := hG.1; let v : E := u₁ - u₂
  have h_dir : (fderiv ℝ G u₁ - fderiv ℝ G u₂) v ≤ 0 := by
    by_contra hpos; push Not at hpos; set D : ℝ := (fderiv ℝ G u₁ - fderiv ℝ G u₂) v
    let B : ℝ := 2 * L / p * ‖v‖ ^ p
    obtain ⟨M, hM_nat, hM_lt⟩ := exists_nat_gt_mul_rpow_pos (C := B) hpos hp2
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_nat
    let x : ℕ → E := fun i ↦ u₂ + ((i : ℝ) / (M : ℝ)) • v
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) ↦ by
      have hbd := hG.symmBregmanDiv_fderiv_le (x (i + 1)) (x i)
      have hstep : x (i + 1) - x i = (M : ℝ)⁻¹ • v := by
        dsimp only [x]; push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [hstep, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
        Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (norm_nonneg v)] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd hM_pos.le
      rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul
      exact (hmul.trans_eq (by rw [← cast_mul_inv_rpow hM_pos p]; dsimp only [B]; ring) :
        _ ≤ B * (M : ℝ) ^ (1 - p))
    simp only [sub_apply] at hsum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun i ↦ fderiv ℝ G (x i) v), show x 0 = u₂ by simp [x],
      show x M = u₁ by simp [x, div_self hM_pos.ne', v]] at hsum
    have hsum_eq : (M : ℝ) * (B * (M : ℝ) ^ (1 - p)) = B * (M : ℝ) ^ (2 - p) := by
      rw [show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add hM_pos, Real.rpow_one]; ring
    have hmul_p := mul_le_mul_of_nonneg_right (hsum.trans_eq hsum_eq)
      (Real.rpow_nonneg hM_pos.le (p - 2))
    rw [mul_assoc, ← Real.rpow_add hM_pos, show (2 - p) + (p - 2) = 0 by ring, Real.rpow_zero,
      mul_one] at hmul_p; dsimp only [D] at hM_lt; simp only [sub_apply] at hM_lt; linarith
  have hD_nn : ∀ a b : E, 0 ≤ bregmanDivergence G a b := fun a b ↦ by
    have hb := bregmanDiv_nonneg_of_mem_subdifferential DP(E) (hG.fderiv_mem_subdifferential b)
      (EReal.coe_ne_top (G a))
    rwa [bregmanDiv_topDualPairing_eq_bregmanDivergence] at hb
  have h_breg_zero : bregmanDivergence G u₁ u₂ = 0 := by
    have hsum := symmBregmanDiv_fderiv_eq G u₁ u₂; linarith [hD_nn u₁ u₂, hD_nn u₂ u₁]
  have h_any : ∀ w : E, (fderiv ℝ G u₁ - fderiv ℝ G u₂) w ≤ 0 := fun w ↦ by
    by_contra hpos; push Not at hpos; set d := (fderiv ℝ G u₁ - fderiv ℝ G u₂) w
    let K₀ : ℝ := L / p * ‖w‖ ^ p
    obtain ⟨M, hM_nat, hM_lt⟩ := exists_nat_gt_mul_rpow_pos (C := K₀) hpos hp1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_nat; let t : ℝ := (M : ℝ)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hM_pos
    have hid : bregmanDivergence G (u₁ - t • w) u₂ =
        bregmanDivergence G u₁ u₂ + bregmanDivergence G (u₁ - t • w) u₁ - t * d := by
      simp only [bregmanDivergence_def, d, sub_apply,
        show u₁ - t • w - u₂ = (u₁ - u₂) - t • w by abel,
        show u₁ - t • w - u₁ = -(t • w) by abel, map_sub, map_neg, map_smul, smul_eq_mul]; ring
    have hbd := hG.bregmanDivergence_le (u₁ - t • w) u₁
    rw [show u₁ - t • w - u₁ = -(t • w) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le, Real.mul_rpow ht_pos.le (norm_nonneg w)] at hbd
    have h_td : t * d ≤ K₀ * t ^ p := by linarith [hD_nn (u₁ - t • w) u₂]
    have h_d_le : d * (M : ℝ) ^ (p - 1) ≤ K₀ := by
      have hmul := mul_le_mul_of_nonneg_left h_td hM_pos.le
      rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul
      refine (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hM_pos.le _)).trans_eq ?_
      dsimp only [t]; rw [show (M : ℝ) * (K₀ * (M : ℝ)⁻¹ ^ p) * (M : ℝ) ^ (p - 1) =
          K₀ * (((M : ℝ) * (M : ℝ)⁻¹ ^ p) * (M : ℝ) ^ (p - 1)) by ring,
        cast_mul_inv_rpow hM_pos p, ← Real.rpow_add hM_pos, show (1 - p) + (p - 1) = 0 by ring,
        Real.rpow_zero, mul_one]
    linarith
  ext w; have h1 := h_any w; have h2 := h_any (-w)
  rw [map_neg] at h2; simp only [sub_apply] at h1 h2; linarith
end ConjugateImpossibility
/-! ### Metric potential `B`, coercivity, and strict convexity -/
section BanachMetricPotential
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
section MetricPotentialDefs
variable (K : X →L[ℝ] Y) (G : X → ℝ) (φ : X → EReal) (ψ : SD(Y) → EReal) (τ σ : ℝ)
/-- Banach-space metric potential `B(u, v) = τ⁻¹ φ(u) + σ⁻¹ ψ(v) - ⟨v, K u⟩ - G(u)`. -/
noncomputable def condatVuBanachB (w : X × SD(Y)) : EReal :=
  ((τ⁻¹ : ℝ) : EReal) * φ w.1 + ((σ⁻¹ : ℝ) : EReal) * ψ w.2 - ((w.2 (K w.1) + G w.1 : ℝ) : EReal)
theorem condatVuBanachB_def (w : X × SD(Y)) : condatVuBanachB K G φ ψ τ σ w =
    ((τ⁻¹ : ℝ) : EReal) * φ w.1 + ((σ⁻¹ : ℝ) : EReal) * ψ w.2 -
      ((w.2 (K w.1) + G w.1 : ℝ) : EReal) := rfl
@[simp, grind =] theorem condatVuBanachB_apply (u : X) (v : SD(Y)) :
    condatVuBanachB K G φ ψ τ σ (u, v) =
      ((τ⁻¹ : ℝ) : EReal) * φ u + ((σ⁻¹ : ℝ) : EReal) * ψ v - ((v (K u) + G u : ℝ) : EReal) := rfl
/-- Explicit continuous dual subgradient functional of `condatVuBanachB K G φ ψ τ σ`. -/
noncomputable def condatVuBanachGrad (ξφ : SD(X)) (ξψ : SD(SD(Y))) (u : X) (v : SD(Y)) :
    SD(X × SD(Y)) :=
  (τ⁻¹ • ξφ - precomp ℝ K v - fderiv ℝ G u).comp (ContinuousLinearMap.fst ℝ X SD(Y)) +
    (σ⁻¹ • ξψ - Φ(Y) (K u)).comp (ContinuousLinearMap.snd ℝ X SD(Y))
theorem condatVuBanachGrad_def (ξφ : SD(X)) (ξψ : SD(SD(Y))) (u : X) (v : SD(Y)) :
    condatVuBanachGrad K G τ σ ξφ ξψ u v =
      (τ⁻¹ • ξφ - precomp ℝ K v - fderiv ℝ G u).comp (ContinuousLinearMap.fst ℝ X SD(Y)) +
        (σ⁻¹ • ξψ - Φ(Y) (K u)).comp (ContinuousLinearMap.snd ℝ X SD(Y)) := rfl
@[simp, grind =] theorem condatVuBanachGrad_apply (ξφ : SD(X)) (ξψ : SD(SD(Y))) (u : X)
    (v : SD(Y)) (dw : X × SD(Y)) : condatVuBanachGrad K G τ σ ξφ ξψ u v dw =
      (τ⁻¹ * ξφ dw.1 - v (K dw.1) - fderiv ℝ G u dw.1) + (σ⁻¹ * ξψ dw.2 - dw.2 (K u)) := by
  simp [condatVuBanachGrad_def]
/-- Canonical subgradient selector of `condatVuBanachB` on `X × StrongDual ℝ Y`. -/
noncomputable def condatVuBanachSubgrad (w : X × SD(Y)) : SD(X × SD(Y)) :=
  condatVuBanachGrad K G τ σ (banachSubgrad φ w.1) (banachSubgrad ψ w.2) w.1 w.2
theorem condatVuBanachSubgrad_def (w : X × SD(Y)) : condatVuBanachSubgrad K G φ ψ τ σ w =
    condatVuBanachGrad K G τ σ (banachSubgrad φ w.1) (banachSubgrad ψ w.2) w.1 w.2 := rfl
/-- Canonical Bregman divergence associated with `condatVuBanachB`. -/
noncomputable def condatVuBanachDiv (w₁ w₂ : X × SD(Y)) : ℝ :=
  bregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
    (condatVuBanachSubgrad K G φ ψ τ σ w₂) w₁ w₂
theorem condatVuBanachDiv_def (w₁ w₂ : X × SD(Y)) : condatVuBanachDiv K G φ ψ τ σ w₁ w₂ =
    bregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
      (condatVuBanachSubgrad K G φ ψ τ σ w₂) w₁ w₂ := rfl
@[simp, grind =] theorem condatVuBanachDiv_self (w : X × SD(Y)) :
    condatVuBanachDiv K G φ ψ τ σ w w = 0 := by
  rw [condatVuBanachDiv_def]; exact bregmanDiv_self _ _ _ w
end MetricPotentialDefs
private lemma coe_mul_ne_bot_of_pos {c : ℝ} (hc : 0 < c) {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) * z ≠ ⊥ := by induction z with
  | bot => exact absurd rfl hz | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact top_ne_bot
section MetricPotentialBasic
variable (K : X →L[ℝ] Y) (G : X → ℝ) {φ : X → EReal} {ψ : SD(Y) → EReal} {τ σ : ℝ}
/-- `condatVuBanachB` never takes the value `⊥` when `τ, σ > 0` and `φ, ψ` avoid `⊥`. -/
theorem condatVuBanachB_ne_bot (hτ : 0 < τ) (hσ : 0 < σ)
    (hφ_bot : ∀ u, φ u ≠ ⊥) (hψ_bot : ∀ v, ψ v ≠ ⊥) (w : X × SD(Y)) :
    condatVuBanachB K G φ ψ τ σ w ≠ ⊥ := by
  rw [condatVuBanachB_def, sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff,
    EReal.add_ne_bot_iff]
  exact ⟨⟨coe_mul_ne_bot_of_pos (inv_pos.mpr hτ) (hφ_bot w.1),
    coe_mul_ne_bot_of_pos (inv_pos.mpr hσ) (hψ_bot w.2)⟩, EReal.coe_ne_bot _⟩
/-- Real-value evaluation of `condatVuBanachB` on `dom φ × dom ψ`. -/
theorem toReal_condatVuBanachB (hφ_bot : ∀ u, φ u ≠ ⊥) (hψ_bot : ∀ v, ψ v ≠ ⊥) {w : X × SD(Y)}
    (hu : φ w.1 ≠ ⊤) (hv : ψ w.2 ≠ ⊤) : (condatVuBanachB K G φ ψ τ σ w).toReal =
      τ⁻¹ * (φ w.1).toReal + σ⁻¹ * (ψ w.2).toReal - (w.2 (K w.1) + G w.1) := by
  rw [condatVuBanachB_def]; conv_lhs =>
    rw [← EReal.coe_toReal hu (hφ_bot w.1), ← EReal.coe_toReal hv (hψ_bot w.2)]
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
/-- `condatVuBanachB` is finite on `dom φ × dom ψ`. -/
theorem condatVuBanachB_ne_top (hφ_bot : ∀ u, φ u ≠ ⊥) (hψ_bot : ∀ v, ψ v ≠ ⊥) {w : X × SD(Y)}
    (hu : φ w.1 ≠ ⊤) (hv : ψ w.2 ≠ ⊤) : condatVuBanachB K G φ ψ τ σ w ≠ ⊤ := by
  rw [condatVuBanachB_def, ← EReal.coe_toReal hu (hφ_bot w.1),
    ← EReal.coe_toReal hv (hψ_bot w.2), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_sub]; exact EReal.coe_ne_top _
/-- Exact decomposition of the Bregman divergence of `condatVuBanachB`. -/
theorem bregmanDiv_condatVuBanachB_eq (hφ_bot : ∀ u, φ u ≠ ⊥) (hψ_bot : ∀ v, ψ v ≠ ⊥)
    {w₁ w₂ : X × SD(Y)} (hu₁ : φ w₁.1 ≠ ⊤) (hu₂ : φ w₂.1 ≠ ⊤) (hv₁ : ψ w₁.2 ≠ ⊤)
    (hv₂ : ψ w₂.2 ≠ ⊤) (ξφ : SD(X)) (ξψ : SD(SD(Y))) :
    bregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
        (condatVuBanachGrad K G τ σ ξφ ξψ w₂.1 w₂.2) w₁ w₂ =
      τ⁻¹ * bregmanDiv DP(X) φ ξφ w₁.1 w₂.1 + σ⁻¹ * bregmanDiv DP(SD(Y)) ψ ξψ w₁.2 w₂.2 -
        bregmanDivergence G w₁.1 w₂.1 + (w₂.2 - w₁.2) (K (w₁.1 - w₂.1)) := by
  rw [bregmanDiv_def, toReal_condatVuBanachB K G hφ_bot hψ_bot hu₁ hv₁,
    toReal_condatVuBanachB K G hφ_bot hψ_bot hu₂ hv₂]
  simp only [bregmanDiv_def, bregmanDivergence_def, map_sub, LinearMap.sub_apply,
    LinearMap.flip_apply, topDualPairing_apply, sub_apply, condatVuBanachGrad_apply]; ring
/-- Symmetric Bregman identity for `condatVuBanachB`. -/
theorem symmBregmanDiv_condatVuBanachB_eq (hφ_bot : ∀ u, φ u ≠ ⊥) (hψ_bot : ∀ v, ψ v ≠ ⊥)
    {w₁ w₂ : X × SD(Y)} (hu₁ : φ w₁.1 ≠ ⊤) (hu₂ : φ w₂.1 ≠ ⊤) (hv₁ : ψ w₁.2 ≠ ⊤)
    (hv₂ : ψ w₂.2 ≠ ⊤) (ξφ₁ ξφ₂ : SD(X)) (ξψ₁ ξψ₂ : SD(SD(Y))) :
    symmBregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
        (condatVuBanachGrad K G τ σ ξφ₁ ξψ₁ w₁.1 w₁.2)
        (condatVuBanachGrad K G τ σ ξφ₂ ξψ₂ w₂.1 w₂.2) w₁ w₂ =
      τ⁻¹ * symmBregmanDiv DP(X) φ ξφ₁ ξφ₂ w₁.1 w₂.1 +
        σ⁻¹ * symmBregmanDiv DP(SD(Y)) ψ ξψ₁ ξψ₂ w₁.2 w₂.2 -
        (bregmanDivergence G w₁.1 w₂.1 + bregmanDivergence G w₂.1 w₁.1) +
        2 * (w₂.2 - w₁.2) (K (w₁.1 - w₂.1)) := by
  rw [symmBregmanDiv_def, bregmanDiv_condatVuBanachB_eq K G hφ_bot hψ_bot hu₁ hu₂ hv₁ hv₂ ξφ₂ ξψ₂,
    bregmanDiv_condatVuBanachB_eq K G hφ_bot hψ_bot hu₂ hu₁ hv₂ hv₁ ξφ₁ ξψ₁,
    symmBregmanDiv_def, symmBregmanDiv_def,
    show (w₁.2 - w₂.2) (K (w₂.1 - w₁.1)) = (w₂.2 - w₁.2) (K (w₁.1 - w₂.1)) by
      rw [← neg_sub w₂.2 w₁.2, ← neg_sub w₁.1 w₂.1, map_neg, neg_apply, map_neg, neg_neg]]; ring
end MetricPotentialBasic
section MetricPotentialCoercivity
variable (K : X →L[ℝ] Y) {G : X → ℝ} {φ : X → EReal} {ψ : SD(Y) → EReal}
  {L μ₁ μ₂ τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hφ_bot : ∀ u, φ u ≠ ⊥)
  (hψ_bot : ∀ v, ψ v ≠ ⊥) (hG : IsExpSmooth G 2 L)
  (hφ_uc : IsUniformlyConvexSubgrad φ 2 μ₁) (hψ_uc : IsUniformlyConvexSubgrad ψ 2 μ₂)
include hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc in
/-- Lower bound on the Bregman divergence of `condatVuBanachB` parameterized by `εbar > 0`. -/
theorem bregmanDiv_condatVuBanachB_ge_of_between {εbar : ℝ} (hε : 0 < εbar) {w₁ w₂ : X × SD(Y)}
    (hu₁ : φ w₁.1 ≠ ⊤) (hv₁ : ψ w₁.2 ≠ ⊤) {ξφ : SD(X)} {ξψ : SD(SD(Y))}
    (hξφ : ξφ ∈ Sub(X) φ w₂.1) (hξψ : ξψ ∈ Sub(SD(Y)) ψ w₂.2) :
    (μ₁ / τ - L - εbar * ‖K‖ ^ 2) / 2 * ‖w₁.1 - w₂.1‖ ^ 2 +
        (μ₂ / σ - εbar⁻¹) / 2 * ‖w₁.2 - w₂.2‖ ^ 2 ≤
      bregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
        (condatVuBanachGrad K G τ σ ξφ ξψ w₂.1 w₂.2) w₁ w₂ := by
  rw [bregmanDiv_condatVuBanachB_eq K G hφ_bot hψ_bot hu₁
    (TauCeti.ne_top_of_mem_subdifferential _ hξφ) hv₁
    (TauCeti.ne_top_of_mem_subdifferential _ hξψ) ξφ ξψ]
  have habs : |(w₂.2 - w₁.2) (K (w₁.1 - w₂.1))| ≤ ‖w₁.2 - w₂.2‖ * (‖K‖ * ‖w₁.1 - w₂.1‖) := by
    rw [norm_sub_rev w₁.2 w₂.2]; exact ((w₂.2 - w₁.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
  have hy : ‖w₁.2 - w₂.2‖ * (‖K‖ * ‖w₁.1 - w₂.1‖) ≤
      εbar / 2 * (‖K‖ * ‖w₁.1 - w₂.1‖) ^ 2 + εbar⁻¹ / 2 * ‖w₁.2 - w₂.2‖ ^ 2 := by
    have hsq := sq_nonneg (εbar * (‖K‖ * ‖w₁.1 - w₂.1‖) - ‖w₁.2 - w₂.2‖)
    have hm := mul_le_mul_of_nonneg_left (show 2 * εbar * (‖w₁.2 - w₂.2‖ *
      (‖K‖ * ‖w₁.1 - w₂.1‖)) ≤ εbar ^ 2 * (‖K‖ * ‖w₁.1 - w₂.1‖) ^ 2 + ‖w₁.2 - w₂.2‖ ^ 2 by
        linarith) (inv_pos.mpr (mul_pos two_pos hε)).le
    field_simp [hε.ne'] at hm ⊢; linarith
  have h1 := mul_le_mul_of_nonneg_left (hφ_uc.2 w₁.1 w₂.1 hu₁ ξφ hξφ) (inv_nonneg.mpr hτ.le)
  have h2 := mul_le_mul_of_nonneg_left (hψ_uc.2 w₁.2 w₂.2 hv₁ ξψ hξψ) (inv_nonneg.mpr hσ.le)
  have hG_bd := hG.bregmanDivergence_le w₁.1 w₂.1; rw [Real.rpow_two] at h1 h2 hG_bd
  have hlin : (μ₁ / τ - L - εbar * ‖K‖ ^ 2) / 2 * ‖w₁.1 - w₂.1‖ ^ 2 +
        (μ₂ / σ - εbar⁻¹) / 2 * ‖w₁.2 - w₂.2‖ ^ 2 =
      τ⁻¹ * (μ₁ / 2 * ‖w₁.1 - w₂.1‖ ^ 2) + σ⁻¹ * (μ₂ / 2 * ‖w₁.2 - w₂.2‖ ^ 2) - L / 2 *
        ‖w₁.1 - w₂.1‖ ^ 2 - (εbar / 2 * (‖K‖ * ‖w₁.1 - w₂.1‖) ^ 2 +
          εbar⁻¹ / 2 * ‖w₁.2 - w₂.2‖ ^ 2) := by field_simp [hτ.ne', hσ.ne']; ring
  linarith [(abs_le.mp habs).1]
variable (hstep : τ * (σ * ‖K‖ ^ 2 + μ₂ * L) < μ₁ * μ₂)
include hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc hstep in
/-- Existence of a positive coercive pair `(μ_eff, ν)` for the Bregman divergence of
`condatVuBanachB` under the step-size condition (`p = q = 2`). -/
theorem exists_coercive_pair_condatVuBanachB :
    ∃ μ_eff > 0, ∃ ν > 0, ν < μ₂ / σ ∧ ∀ {w₁ w₂ : X × SD(Y)}, φ w₁.1 ≠ ⊤ → ψ w₁.2 ≠ ⊤ →
      ∀ {ξφ : SD(X)} {ξψ : SD(SD(Y))}, ξφ ∈ Sub(X) φ w₂.1 → ξψ ∈ Sub(SD(Y)) ψ w₂.2 →
        μ_eff / 2 * ‖w₁.1 - w₂.1‖ ^ 2 + ν / 2 * ‖w₁.2 - w₂.2‖ ^ 2 ≤ bregmanDiv DP(X × SD(Y))
          (condatVuBanachB K G φ ψ τ σ) (condatVuBanachGrad K G τ σ ξφ ξψ w₂.1 w₂.2) w₁ w₂ := by
  have hμ₂ : 0 < μ₂ := hψ_uc.1
  obtain ⟨εbar, hε_gt, hμ_eff⟩ : ∃ εbar : ℝ, σ / μ₂ < εbar ∧ 0 < μ₁ / τ - L - εbar * ‖K‖ ^ 2 := by
    by_cases hK : ‖K‖ = 0
    · refine ⟨2 * (σ / μ₂), by linarith [div_pos hσ hμ₂], ?_⟩
      rw [hK]; norm_num; rw [lt_div_iff₀ hτ]; rw [hK] at hstep; norm_num at hstep; nlinarith
    · have hKp : 0 < ‖K‖ ^ 2 := sq_pos_iff.mpr hK
      have hrat_lt : σ / μ₂ < (μ₁ / τ - L) / ‖K‖ ^ 2 := by
        rw [div_lt_div_iff₀ hμ₂ hKp]
        have h2 := mul_lt_mul_of_pos_left hstep (inv_pos.mpr hτ)
        rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at h2
        linarith [show (μ₁ / τ - L) * μ₂ = τ⁻¹ * (μ₁ * μ₂) - μ₂ * L by ring]
      exact ⟨(σ / μ₂ + (μ₁ / τ - L) / ‖K‖ ^ 2) / 2, by linarith,
        by rw [sub_pos, ← lt_div_iff₀ hKp]; linarith⟩
  have hε : 0 < εbar := (div_pos hσ hμ₂).trans hε_gt
  have hinv_lt : εbar⁻¹ < μ₂ / σ := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hε hσ]; linarith [(div_lt_iff₀ hμ₂).mp hε_gt]
  exact ⟨μ₁ / τ - L - εbar * ‖K‖ ^ 2, hμ_eff, μ₂ / σ - εbar⁻¹, sub_pos.mpr hinv_lt,
    sub_lt_self _ (inv_pos.mpr hε), fun hu₁ hv₁ _ _ hξφ hξψ ↦
      bregmanDiv_condatVuBanachB_ge_of_between K hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc
        hε hu₁ hv₁ hξφ hξψ⟩
include hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc hstep in
/-- Symmetric Bregman coercivity lower bound for `condatVuBanachB` (`p = q = 2`). -/
theorem symmBregmanDiv_condatVuBanachB_ge :
    ∃ μ_eff > 0, ∃ ν > 0, ν < μ₂ / σ ∧
      ∀ {w₁ w₂ : X × SD(Y)} {ξφ₁ ξφ₂ : SD(X)} {ξψ₁ ξψ₂ : SD(SD(Y))},
        ξφ₁ ∈ Sub(X) φ w₁.1 → ξφ₂ ∈ Sub(X) φ w₂.1 → ξψ₁ ∈ Sub(SD(Y)) ψ w₁.2 →
        ξψ₂ ∈ Sub(SD(Y)) ψ w₂.2 →
          μ_eff * ‖w₁.1 - w₂.1‖ ^ 2 + ν * ‖w₁.2 - w₂.2‖ ^ 2 ≤
            symmBregmanDiv DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
              (condatVuBanachGrad K G τ σ ξφ₁ ξψ₁ w₁.1 w₁.2)
              (condatVuBanachGrad K G τ σ ξφ₂ ξψ₂ w₂.1 w₂.2) w₁ w₂ := by
  obtain ⟨μ_eff, hμ_eff, ν, hν, hν_lt, hle⟩ := exists_coercive_pair_condatVuBanachB K
    hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc hstep
  refine ⟨μ_eff, hμ_eff, ν, hν, hν_lt, fun {w₁ w₂ _ _ _ _} hξφ₁ hξφ₂ hξψ₁ hξψ₂ ↦ ?_⟩
  have h1 := hle (TauCeti.ne_top_of_mem_subdifferential _ hξφ₁)
    (TauCeti.ne_top_of_mem_subdifferential _ hξψ₁) hξφ₂ hξψ₂
  have h2 := hle (TauCeti.ne_top_of_mem_subdifferential _ hξφ₂)
    (TauCeti.ne_top_of_mem_subdifferential _ hξψ₂) hξφ₁ hξψ₁
  rw [norm_sub_rev w₂.1 w₁.1, norm_sub_rev w₂.2 w₁.2] at h2; rw [symmBregmanDiv_def]
  exact (add_le_add h1 h2).trans_eq' (by ring)
include hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc hstep in
/-- Every `condatVuBanachGrad` built from `ξφ ∈ ∂φ(w.1)` and `ξψ ∈ ∂ψ(w.2)` belongs to `∂B(w)`. -/
theorem condatVuBanachGrad_mem_subdifferential {w : X × SD(Y)} {ξφ : SD(X)} {ξψ : SD(SD(Y))}
    (hξφ : ξφ ∈ Sub(X) φ w.1) (hξψ : ξψ ∈ Sub(SD(Y)) ψ w.2) : condatVuBanachGrad K G τ σ
      ξφ ξψ w.1 w.2 ∈ Sub(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ) w := by
  obtain ⟨μ_eff, hμ_eff, ν, hν, -, hle⟩ := exists_coercive_pair_condatVuBanachB K
    hτ hσ hφ_bot hψ_bot hG hφ_uc hψ_uc hstep
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le DP(X × SD(Y))
    (condatVuBanachB_ne_bot K G hτ hσ hφ_bot hψ_bot)
    (condatVuBanachB_ne_top K G hφ_bot hψ_bot (TauCeti.ne_top_of_mem_subdifferential _ hξφ)
      (TauCeti.ne_top_of_mem_subdifferential _ hξψ))).mpr fun w₁ hw₁ ↦ ?_
  have h1 : φ w₁.1 ≠ ⊤ := fun ht ↦ hw₁ <| by
    rw [condatVuBanachB_def, ht, EReal.coe_mul_top_of_pos (inv_pos.mpr hτ),
      EReal.top_add_of_ne_bot (coe_mul_ne_bot_of_pos (inv_pos.mpr hσ) (hψ_bot w₁.2)),
      sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have h2 : ψ w₁.2 ≠ ⊤ := fun ht ↦ hw₁ <| by
    rw [condatVuBanachB_def, ht, EReal.coe_mul_top_of_pos (inv_pos.mpr hσ),
      EReal.add_top_of_ne_bot (coe_mul_ne_bot_of_pos (inv_pos.mpr hτ) (hφ_bot w₁.1)),
      sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hpos := le_trans (by positivity) (hle h1 h2 hξφ hξψ); rw [bregmanDiv_def] at hpos; linarith
end MetricPotentialCoercivity
section StrictConvexityB
variable (hX_refl : Surjective Φ(X)) (hY_refl : Surjective Φ(Y)) (K : X →L[ℝ] Y)
  {G : X → ℝ} {φ : X → EReal} {ψ : SD(Y) → EReal} {L μ₁ μ₂ τ σ : ℝ}
  (hτ : 0 < τ) (hσ : 0 < σ) (hG : IsExpSmooth G 2 L) {R : X → EReal}
  {Hfs_conj : SD(Y) → EReal} (hA10 : PrimalReferenceA10 R φ 2 μ₁)
  (hA11 : DualReferenceA11 Hfs_conj ψ 2 μ₂) (hstep : τ * (σ * ‖K‖ ^ 2 + μ₂ * L) < μ₁ * μ₂)
include hX_refl hY_refl hτ hσ hG hA10 hA11 hstep
private lemma strictConvex_combo_condatVuBanachB {w₀ w₁ : X × SD(Y)}
    (hw₀ : φ w₀.1 ≠ ⊤ ∧ ψ w₀.2 ≠ ⊤) (hw₁ : φ w₁.1 ≠ ⊤ ∧ ψ w₁.2 ≠ ⊤) (hne : w₀ ≠ w₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hm_int : a • w₀ + b • w₁ ∈ interior {u : X | φ u ≠ ⊤} ×ˢ interior {v : SD(Y) | ψ v ≠ ⊤}) :
    (condatVuBanachB K G φ ψ τ σ (a • w₀ + b • w₁)).toReal <
      a * (condatVuBanachB K G φ ψ τ σ w₀).toReal +
        b * (condatVuBanachB K G φ ψ τ σ w₁).toReal := by
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hX_refl
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hY_refl)
  obtain ⟨μ_eff, hμ_eff, ν, hν, -, hle⟩ := exists_coercive_pair_condatVuBanachB K
    hτ hσ hA10.1.ne_bot hA11.1.ne_bot hG hA10.2.2.2.2.2 hA11.2.2.2.2.2 hstep
  set w₂ := a • w₀ + b • w₁
  obtain ⟨ξφ, hξφ⟩ := inGamma0_interior_effDom_subset_dom_subdifferential hA10.1 hm_int.1
  obtain ⟨ξψ, hξψ⟩ := inGamma0_interior_effDom_subset_dom_subdifferential hA11.1 hm_int.2
  set g := condatVuBanachGrad K G τ σ ξφ ξψ w₂.1 w₂.2
  have hlin : a * g (w₀ - w₂) + b * g (w₁ - w₂) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add,
      show a • (w₀ - w₂) + b • (w₁ - w₂) = 0 by
        calc _ = (a • w₀ + b • w₁) - (a + b) • w₂ := by module
          _ = 0 := by rw [hab, one_smul, sub_self], map_zero]
  have hw₀₂ : w₀ ≠ w₂ := fun heq ↦ hne <| by
    have hdiff : w₀ - w₂ = b • (w₀ - w₁) := by
      calc _ = (a + b) • w₀ - (a • w₀ + b • w₁) := by rw [hab, one_smul]
        _ = b • (w₀ - w₁) := by module
    rw [← heq, sub_self] at hdiff
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hb.ne')
  have hpos0 : 0 < μ_eff / 2 * ‖w₀.1 - w₂.1‖ ^ 2 + ν / 2 * ‖w₀.2 - w₂.2‖ ^ 2 := by
    by_cases hu : w₀.1 = w₂.1
    · have := norm_sub_pos_iff.mpr fun hv ↦ hw₀₂ (Prod.ext hu hv); positivity
    · have := norm_sub_pos_iff.mpr hu; positivity
  have hb0 := lt_of_lt_of_le hpos0 (hle hw₀.1 hw₀.2 hξφ hξψ)
  have hb1 := le_trans (by positivity) (hle hw₁.1 hw₁.2 hξφ hξψ)
  simp only [bregmanDiv_def, LinearMap.flip_apply, topDualPairing_apply] at hb0 hb1
  linarith [add_pos_of_pos_of_nonneg (mul_pos ha hb0) (mul_nonneg hb.le hb1),
    show a * (condatVuBanachB K G φ ψ τ σ w₂).toReal +
      b * (condatVuBanachB K G φ ψ τ σ w₂).toReal = (condatVuBanachB K G φ ψ τ σ w₂).toReal by
        rw [← add_mul, hab, one_mul]]
/-- Strict convexity of the Banach metric potential `B` on `interior (dom φ) ×ˢ interior (dom ψ)`
under the step-size condition (`p = q = 2`). -/
theorem strictConvexOn_condatVuBanachB :
    StrictConvexOn ℝ (interior {u : X | φ u ≠ ⊤} ×ˢ interior {v : SD(Y) | ψ v ≠ ⊤})
      (fun w ↦ (condatVuBanachB K G φ ψ τ σ w).toReal) := by
  have hS := (TauCeti.convex_setOf_ne_top hA10.1.convex_epigraph).interior.prod
    (TauCeti.convex_setOf_ne_top hA11.1.convex_epigraph).interior
  exact ⟨hS, fun w₀ hw₀ w₁ hw₁ hne a b ha hb hab ↦
    strictConvex_combo_condatVuBanachB hX_refl hY_refl K hτ hσ hG hA10 hA11 hstep
      ⟨interior_subset hw₀.1, interior_subset hw₀.2⟩
      ⟨interior_subset hw₁.1, interior_subset hw₁.2⟩ hne ha hb hab (hS hw₀ hw₁ ha.le hb.le hab)⟩
/-- Convexity of the Banach metric potential `B` on `interior (dom φ) ×ˢ interior (dom ψ)`. -/
theorem convexOn_condatVuBanachB :
    ConvexOn ℝ (interior {u : X | φ u ≠ ⊤} ×ˢ interior {v : SD(Y) | ψ v ≠ ⊤})
      (fun w ↦ (condatVuBanachB K G φ ψ τ σ w).toReal) :=
  (strictConvexOn_condatVuBanachB hX_refl hY_refl K hτ hσ hG hA10 hA11 hstep).convexOn
/-- Global strict convexity of `B` on `Set.univ` when `dom φ = univ` and `dom ψ = univ`. -/
theorem strictConvexOn_univ_condatVuBanachB (hφ_full : ∀ u, φ u ≠ ⊤) (hψ_full : ∀ v, ψ v ≠ ⊤) :
    StrictConvexOn ℝ Set.univ (fun w ↦ (condatVuBanachB K G φ ψ τ σ w).toReal) := by
  have huniv : interior {u : X | φ u ≠ ⊤} ×ˢ interior {v : SD(Y) | ψ v ≠ ⊤} = Set.univ := by
    rw [Set.eq_univ_of_forall (s := {u : X | φ u ≠ ⊤}) hφ_full,
      Set.eq_univ_of_forall (s := {v : SD(Y) | ψ v ≠ ⊤}) hψ_full,
      interior_univ, interior_univ, Set.univ_prod_univ]
  simpa only [huniv] using
    strictConvexOn_condatVuBanachB hX_refl hY_refl K hτ hσ hG hA10 hA11 hstep
/-- Strict midpoint convexity of `B` whenever `w₀ ∈ dom φ × dom ψ` and
`w₁ ∈ interior (dom φ) × interior (dom ψ)`. -/
theorem strict_midpoint_condatVuBanachB {w₀ w₁ : X × SD(Y)} (hw₀ : φ w₀.1 ≠ ⊤ ∧ ψ w₀.2 ≠ ⊤)
    (hw₁ : w₁ ∈ interior {u : X | φ u ≠ ⊤} ×ˢ interior {v : SD(Y) | ψ v ≠ ⊤}) (hne : w₀ ≠ w₁) :
    (condatVuBanachB K G φ ψ τ σ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁)).toReal <
      (1 / 2 : ℝ) * (condatVuBanachB K G φ ψ τ σ w₀).toReal +
        (1 / 2 : ℝ) * (condatVuBanachB K G φ ψ τ σ w₁).toReal :=
  strictConvex_combo_condatVuBanachB hX_refl hY_refl K hτ hσ hG hA10 hA11 hstep
    hw₀ ⟨interior_subset hw₁.1, interior_subset hw₁.2⟩ hne (by norm_num) (by norm_num)
    (by norm_num)
    ⟨(TauCeti.convex_setOf_ne_top hA10.1.convex_epigraph).combo_self_interior_mem_interior
        hw₀.1 hw₁.1 (by norm_num) (by norm_num) (by norm_num),
      (TauCeti.convex_setOf_ne_top hA11.1.convex_epigraph).combo_self_interior_mem_interior
        hw₀.2 hw₁.2 (by norm_num) (by norm_num) (by norm_num)⟩
end StrictConvexityB
end BanachMetricPotential
/-! ### Condat–Vũ algorithm in reflexive Banach spaces, well-definedness, and inclusions -/
section BanachCondatVuAlgorithm
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
section AlgorithmDefs
variable (K : X →L[ℝ] Y) (R : X → EReal) (Hfs_conj : SD(Y) → EReal) (G : X → ℝ)
  (φ : X → EReal) (ψ : SD(Y) → EReal) (τ σ : ℝ)

/-- Primal subproblem objective in the Banach-space Condat–Vũ iteration at `(u, v)`. -/
noncomputable def banachPrimalObj (u : X) (v : SD(Y)) (u' : X) : EReal :=
  ((G u + fderiv ℝ G u (u' - u) + v (K u') : ℝ) : EReal) + R u' + ((τ⁻¹ : ℝ) : EReal) *
    (φ u' - (((φ u).toReal : ℝ) : EReal) - ((banachSubgrad φ u (u' - u) : ℝ) : EReal))
theorem banachPrimalObj_def (u : X) (v : SD(Y)) (u' : X) : banachPrimalObj K R G φ τ u v u' =
    ((G u + fderiv ℝ G u (u' - u) + v (K u') : ℝ) : EReal) + R u' + ((τ⁻¹ : ℝ) : EReal) *
      (φ u' - (((φ u).toReal : ℝ) : EReal) - ((banachSubgrad φ u (u' - u) : ℝ) : EReal)) := rfl
/-- Dual subproblem objective in the Banach-space Condat–Vũ iteration at `(u, uNext, v)`. -/
noncomputable def banachDualObj (u uNext : X) (v v' : SD(Y)) : EReal :=
  Hfs_conj v' - ((v' (K ((2 : ℝ) • uNext - u)) : ℝ) : EReal) + ((σ⁻¹ : ℝ) : EReal) *
    (ψ v' - (((ψ v).toReal : ℝ) : EReal) - ((banachSubgrad ψ v (v' - v) : ℝ) : EReal))
theorem banachDualObj_def (u uNext : X) (v v' : SD(Y)) :
    banachDualObj K Hfs_conj ψ σ u uNext v v' =
      Hfs_conj v' - ((v' (K ((2 : ℝ) • uNext - u)) : ℝ) : EReal) + ((σ⁻¹ : ℝ) : EReal) *
        (ψ v' - (((ψ v).toReal : ℝ) : EReal) - ((banachSubgrad ψ v (v' - v) : ℝ) : EReal)) := rfl
/-- Primal update relation characterizing `uNext ∈ argmin banachPrimalObj`. -/
def IsBanachPrimalStep (u : X) (v : SD(Y)) (uNext : X) : Prop :=
  IsMinOn (banachPrimalObj K R G φ τ u v) Set.univ uNext
theorem isBanachPrimalStep_def (u : X) (v : SD(Y)) (uNext : X) :
    IsBanachPrimalStep K R G φ τ u v uNext =
      IsMinOn (banachPrimalObj K R G φ τ u v) Set.univ uNext := rfl
@[simp, grind =] theorem isBanachPrimalStep_iff (u : X) (v : SD(Y)) (uNext : X) :
    IsBanachPrimalStep K R G φ τ u v uNext ↔
      IsMinOn (banachPrimalObj K R G φ τ u v) Set.univ uNext := Iff.rfl
/-- Dual update relation characterizing `vNext ∈ argmin banachDualObj`. -/
def IsBanachDualStep (u uNext : X) (v vNext : SD(Y)) : Prop :=
  IsMinOn (banachDualObj K Hfs_conj ψ σ u uNext v) Set.univ vNext
theorem isBanachDualStep_def (u uNext : X) (v vNext : SD(Y)) :
    IsBanachDualStep K Hfs_conj ψ σ u uNext v vNext =
      IsMinOn (banachDualObj K Hfs_conj ψ σ u uNext v) Set.univ vNext := rfl
@[simp, grind =] theorem isBanachDualStep_iff (u uNext : X) (v vNext : SD(Y)) :
    IsBanachDualStep K Hfs_conj ψ σ u uNext v vNext ↔
      IsMinOn (banachDualObj K Hfs_conj ψ σ u uNext v) Set.univ vNext := Iff.rfl
/-- Primal update map selecting the unique minimizer of `banachPrimalObj` when it exists. -/
noncomputable def banachPrimalStep (u : X) (v : SD(Y)) : X := by
  classical exact if h : ∃! uNext : X, IsBanachPrimalStep K R G φ τ u v uNext
    then Classical.choose h.exists else u
theorem banachPrimalStep_def (u : X) (v : SD(Y)) : banachPrimalStep K R G φ τ u v =
    @dite X (∃! uNext : X, IsBanachPrimalStep K R G φ τ u v uNext) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h.exists) (fun _ ↦ u) := by classical rfl
/-- Dual update map selecting the unique minimizer of `banachDualObj` when it exists. -/
noncomputable def banachDualStep (u uNext : X) (v : SD(Y)) : SD(Y) := by classical
  exact if h : ∃! vNext : SD(Y), IsBanachDualStep K Hfs_conj ψ σ u uNext v vNext
    then Classical.choose h.exists else v
theorem banachDualStep_def (u uNext : X) (v : SD(Y)) : banachDualStep K Hfs_conj ψ σ u uNext v =
    @dite (SD(Y)) (∃! vNext : SD(Y), IsBanachDualStep K Hfs_conj ψ σ u uNext v vNext)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ v) := by
  classical rfl
/-- One full iteration `(u, v) ↦ (uNext, vNext)` of the Banach-space Condat–Vũ algorithm. -/
noncomputable def condatVuBanachStep (w : X × SD(Y)) : X × SD(Y) :=
  (banachPrimalStep K R G φ τ w.1 w.2,
    banachDualStep K Hfs_conj ψ σ w.1 (banachPrimalStep K R G φ τ w.1 w.2) w.2)
theorem condatVuBanachStep_def (w : X × SD(Y)) : condatVuBanachStep K R Hfs_conj G φ ψ τ σ w =
    (banachPrimalStep K R G φ τ w.1 w.2,
      banachDualStep K Hfs_conj ψ σ w.1 (banachPrimalStep K R G φ τ w.1 w.2) w.2) := rfl
/-- Sequence of iterates generated by the Banach-space Condat–Vũ algorithm. -/
noncomputable def condatVuBanachSeq (u₀ : X) (v₀ : SD(Y)) : ℕ → X × SD(Y)
  | 0 => (u₀, v₀)
  | k + 1 => condatVuBanachStep K R Hfs_conj G φ ψ τ σ (condatVuBanachSeq u₀ v₀ k)
@[simp, grind =] theorem condatVuBanachSeq_zero (u₀ : X) (v₀ : SD(Y)) :
    condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀ 0 = (u₀, v₀) := rfl
@[simp, grind =] theorem condatVuBanachSeq_succ (u₀ : X) (v₀ : SD(Y)) (k : ℕ) :
    condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀ (k + 1) = condatVuBanachStep K R Hfs_conj
      G φ ψ τ σ (condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀ k) := rfl
end AlgorithmDefs

private lemma mem_subdifferential_smul_pos_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {c : ℝ} (hc : 0 < c) {x : E} {g : SD(E)} :
    g ∈ Sub(E) (fun z ↦ (c : EReal) * f z) x ↔ c⁻¹ • g ∈ Sub(E) f x := by
  rw [mem_subdifferential_iff, mem_subdifferential_iff]; cases hfx : f x with
  | bot => simp [EReal.coe_mul_bot_of_pos hc] | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe _ =>
    simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
      true_and]
    refine forall_congr' fun x' ↦ ?_; cases hfx' : f x' with
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_add, ← EReal.coe_add]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    | coe _ =>
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
        LinearMap.flip_apply, topDualPairing_apply, smul_apply, smul_eq_mul]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
        field_simp [hc.ne'] at this ⊢; linarith
      · have := mul_le_mul_of_nonneg_left h hc.le; field_simp [hc.ne'] at this ⊢; linarith
private lemma supercoercive_add_inGamma0_lb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → EReal} (hg₁ : IsSupercoercive g₁) (hg₂ : InGamma0 g₂) (ℓ : SD(E)) (c : ℝ) :
    ∃ R₀ b : ℝ, ∀ x : E, R₀ ≤ ‖x‖ →
      ((‖x‖ + b : ℝ) : EReal) ≤ (g₁ x + g₂ x) + ((ℓ x + c : ℝ) : EReal) := by
  obtain ⟨u₀, hu₀⟩ := hg₂.exists_ne_top
  obtain ⟨ℓ₀, c₀, haff, -⟩ := TauCeti.exists_affine_le_of_lt hg₂.convex_epigraph
    hg₂.lowerSemicontinuous hg₂.ne_bot (x₀ := u₀) (t := (g₂ u₀).toReal - 1)
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hu₀ (hg₂.ne_bot u₀)))
  obtain ⟨R₀, hR₀⟩ := hg₁ (‖ℓ‖ + ‖ℓ₀‖ + 1); refine ⟨R₀, c₀ + c, fun x hx ↦ ?_⟩
  rcases eq_or_ne (g₁ x) ⊤ with h1 | h1
  · rw [h1, EReal.top_add_of_ne_bot (hg₂.ne_bot x), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have h1b : g₁ x ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe _) (hb ▸ hR₀ x hx)
  rcases eq_or_ne (g₂ x) ⊤ with h2 | h2
  · rw [h2, EReal.add_top_of_ne_bot h1b, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hb1 := hR₀ x hx; have hb2 := haff x
  rw [← EReal.coe_toReal h1 h1b, EReal.coe_le_coe_iff] at hb1
  rw [← EReal.coe_toReal h2 (hg₂.ne_bot x), EReal.coe_le_coe_iff] at hb2
  have hℓ0 := (abs_le.mp (by simpa [Real.norm_eq_abs] using ℓ₀.le_opNorm x)).1
  have hℓ1 := (abs_le.mp (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm x)).1
  rw [← EReal.coe_toReal h1 h1b, ← EReal.coe_toReal h2 (hg₂.ne_bot x),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
private lemma banach_obj_affine_eq {α : ℝ} (hα : 0 < α) {f' φ' : EReal} (hf' : f' ≠ ⊥)
    (hφ' : φ' ≠ ⊥) (a b c : ℝ) :
    ((a : EReal) + f' + ((α⁻¹ : ℝ) : EReal) * (φ' - (b : EReal) - (c : EReal))) =
      (f' + ((α⁻¹ : ℝ) : EReal) * φ') + (((a - α⁻¹ * b - α⁻¹ * c : ℝ) : EReal)) := by
  rcases eq_or_ne φ' ⊤ with rfl | hφt
  · rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr hα),
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hf'⟩),
      EReal.add_top_of_ne_bot hf', EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · rcases eq_or_ne f' ⊤ with rfl | hft
    · rw [← EReal.coe_toReal hφt hφ', ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
        ← EReal.coe_mul, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · rw [← EReal.coe_toReal hft hf', ← EReal.coe_toReal hφt hφ']
      simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
private lemma existsUnique_banach_bregman_prox {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE_refl : Surjective Φ(E)) {f φ : E → EReal}
    (hf : InGamma0 f) (hφ : InGamma0 φ) (hsm : IsBanachEssentiallySmooth φ)
    (hdom : {x : E | (Sub(E) f x).Nonempty} ⊆ interior {x : E | φ x ≠ ⊤})
    (hcoerc : IsSupercoercive f ∨ IsSupercoercive φ) {r μ α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (huc : IsUniformlyConvexSubgrad φ r μ) (ℓ : SD(E)) (c : ℝ) {u : E}
    (hu_sub : (Sub(E) f u).Nonempty) :
    (∃! x₀ : E, IsMinOn (fun x ↦ (f x + ((α⁻¹ : ℝ) : EReal) * φ x) + ((ℓ x + c : ℝ) : EReal))
        Set.univ x₀) ∧
      ∀ x₀ : E, IsMinOn (fun x ↦ (f x + ((α⁻¹ : ℝ) : EReal) * φ x) + ((ℓ x + c : ℝ) : EReal))
        Set.univ x₀ → ∃ ξf ∈ Sub(E) f x₀,
          x₀ ∈ interior {x : E | φ x ≠ ⊤} ∧ ξf + α⁻¹ • banachSubgrad φ x₀ + ℓ = 0 := by
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE_refl
  let F : E → EReal := fun x ↦ (f x + ((α⁻¹ : ℝ) : EReal) * φ x) + ((ℓ x + c : ℝ) : EReal)
  have hu_int := hdom hu_sub
  have hfu_top : f u ≠ ⊤ := let ⟨_, hξ⟩ := hu_sub; TauCeti.ne_top_of_mem_subdifferential _ hξ
  have hφ_sc : InGamma0 (fun x ↦ ((α⁻¹ : ℝ) : EReal) * φ x) := hφ.smul_pos (inv_pos.mpr hα)
  have hφ_sc_u : ((α⁻¹ : ℝ) : EReal) * φ u ≠ ⊤ := by
    rw [← EReal.coe_toReal (interior_subset hu_int) (hφ.ne_bot u), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hfφ_in := hf.add_of_exists_ne_top hφ_sc ⟨u, hfu_top, hφ_sc_u⟩
  have hF_u_top : F u ≠ ⊤ :=
    EReal.add_ne_top (EReal.add_ne_top hfu_top hφ_sc_u) (EReal.coe_ne_top _)
  have hF_in : InGamma0 F :=
    ⟨⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hfφ_in.ne_bot x, EReal.coe_ne_bot _⟩, u, hF_u_top⟩,
      hfφ_in.lowerSemicontinuous.add'
        (continuous_coe_real_ereal.comp (ℓ.continuous.add continuous_const)).lowerSemicontinuous
        (fun x ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hfφ_in.ne_bot x))),
      (TauCeti.convex_epigraph_add_affine_iff (B := DP(E))
        (f := fun x ↦ f x + ((α⁻¹ : ℝ) : EReal) * φ x) ℓ c).2 hfφ_in.convex_epigraph⟩
  have hF_coerc : TauCeti.IsNormCoerciveOn F Set.univ := by
    obtain ⟨R₀, b, hlb⟩ : ∃ R₀ b : ℝ, ∀ x : E, R₀ ≤ ‖x‖ → ((‖x‖ + b : ℝ) : EReal) ≤ F x := by
      rcases hcoerc with hfc | hφc
      · exact supercoercive_add_inGamma0_lb hfc hφ_sc ℓ c
      · have hsc : IsSupercoercive (fun x ↦ ((α⁻¹ : ℝ) : EReal) * φ x) := fun M ↦ by
          obtain ⟨R₀, hR₀⟩ := hφc (α * M); refine ⟨R₀, fun x hx ↦ ?_⟩
          have h1 := mul_le_mul_of_nonneg_left (hR₀ x hx) (EReal.coe_nonneg.2 (inv_pos.mpr hα).le)
          rwa [← EReal.coe_mul, show α⁻¹ * (α * M * ‖x‖) = M * ‖x‖ by field_simp [hα.ne']] at h1
        obtain ⟨R₀, b, hlb⟩ := supercoercive_add_inGamma0_lb hsc hf ℓ c
        exact ⟨R₀, b, fun x hx ↦ (hlb x hx).trans_eq (by dsimp [F]; rw [add_comm (f x)])⟩
    refine TauCeti.isNormCoerciveOn_iff.mpr fun t ↦ isBounded_iff_forall_norm_le.mpr
      ⟨max R₀ (t - b), fun x hx ↦ (le_or_gt R₀ ‖x‖).elim
        (fun hge ↦ (le_sub_iff_add_le.mpr (EReal.coe_le_coe_iff.mp
          ((hlb x hge).trans hx.2))).trans (le_max_right _ _))
        (fun hlt ↦ hlt.le.trans (le_max_left _ _))⟩
  have hEL : ∀ x₀ : E, IsMinOn F Set.univ x₀ → ∃ ξf ∈ Sub(E) f x₀,
      x₀ ∈ interior {x : E | φ x ≠ ⊤} ∧ ξf + α⁻¹ • banachSubgrad φ x₀ + ℓ = 0 := fun x₀ hx₀ ↦ by
    have h0_mem : (0 : SD(E)) ∈ Sub(E) F x₀ := (mem_subdifferential_iff DP(E)).mpr
      ⟨hF_in.ne_bot x₀, ((hx₀ (mem_univ u)).trans_lt hF_u_top.lt_top).ne,
        fun x' ↦ by simpa using hx₀ (mem_univ x')⟩
    have hsub1 : -ℓ ∈ Sub(E) (fun z ↦ f z + ((α⁻¹ : ℝ) : EReal) * φ z) x₀ := by
      simpa only [zero_sub] using
        (TauCeti.mem_subdifferential_add_affine_iff (B := DP(E)) ℓ c).mp h0_mem
    have hM_ev : ∀ᶠ w in 𝓝 u,
        ((α⁻¹ : ℝ) : EReal) * φ w ≤ ((α⁻¹ * ((φ u).toReal + 1) : ℝ) : EReal) := by
      filter_upwards [isOpen_interior.mem_nhds hu_int, ((inGamma0_continuousOn_toReal_interior
        hφ).continuousAt (isOpen_interior.mem_nhds hu_int)).eventually
        (isOpen_Iio.mem_nhds (lt_add_one (φ u).toReal))] with w hw hlt
      rw [← EReal.coe_toReal (interior_subset hw) (hφ.ne_bot w), ← EReal.coe_mul,
        EReal.coe_le_coe_iff]; exact mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr hα).le
    obtain ⟨ξf, hξf, ξsc, hξsc, hadd⟩ := Set.mem_add.mp <|
      (TauCeti.subdifferential_add_eq hf.convex_epigraph hφ_sc.convex_epigraph hf.ne_bot
        hφ_sc.ne_bot ⟨u, hfu_top, hφ_sc_u, α⁻¹ * ((φ u).toReal + 1), hM_ev⟩ x₀) ▸ hsub1
    have hξφ_mem : α • ξsc ∈ Sub(E) φ x₀ := by
      simpa [inv_inv] using (mem_subdifferential_smul_pos_iff (inv_pos.mpr hα)).mp hξsc
    have hξsc_eq : ξsc = α⁻¹ • banachSubgrad φ x₀ := by
      rw [banachSubgrad_eq_of_mem (hsm.2 x₀) hξφ_mem, inv_smul_smul₀ hα.ne']
    exact ⟨ξf, hξf, hdom ⟨ξf, hξf⟩, by rw [← hξsc_eq, hadd, neg_add_cancel]⟩
  obtain ⟨x₀, -, hx₀_min, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph hE_refl ⟨u, mem_univ u⟩
    isClosed_univ convex_univ hF_in.convex_epigraph hF_in.lowerSemicontinuous (Or.inr hF_coerc)
  refine ⟨⟨x₀, hx₀_min, fun x₁ hx₁_min ↦ ?_⟩, hEL⟩
  obtain ⟨ξf, hξf, hx₀_int, heq⟩ := hEL x₀ hx₀_min
  have hFx_eq : F x₁ = F x₀ := le_antisymm (hx₁_min (mem_univ x₀)) (hx₀_min (mem_univ x₁))
  have hFx₁_top : F x₁ ≠ ⊤ := hFx_eq.symm ▸ ((hx₀_min (mem_univ u)).trans_lt hF_u_top.lt_top).ne
  have hf₁ : f x₁ ≠ ⊤ := fun ht ↦ hFx₁_top <| by
    simp [F, ht, EReal.top_add_of_ne_bot (hφ_sc.ne_bot x₁)]
  have hφ₁ : φ x₁ ≠ ⊤ := fun ht ↦ hFx₁_top <| by
    simp [F, ht, EReal.coe_mul_top_of_pos (inv_pos.mpr hα),
      EReal.add_top_of_ne_bot (hf.ne_bot x₁)]
  have hD₁ := bregmanDiv_nonneg_of_mem_subdifferential DP(E) hξf hf₁
  have hD₂ := mul_le_mul_of_nonneg_left
    (huc.2 x₁ x₀ hφ₁ _ (banachSubgrad_mem_subdifferential hφ hx₀_int)) (inv_pos.mpr hα).le
  simp only [bregmanDiv_def, map_sub, LinearMap.sub_apply, LinearMap.flip_apply,
    topDualPairing_apply] at hD₁ hD₂
  have hF_toReal : ∀ z, f z ≠ ⊤ → φ z ≠ ⊤ →
      (F z).toReal = (f z).toReal + α⁻¹ * (φ z).toReal + ℓ z + c := fun z hfz hφz ↦ by
    dsimp [F]; conv_lhs =>
      rw [← EReal.coe_toReal hfz (hf.ne_bot z), ← EReal.coe_toReal hφz (hφ.ne_bot z)]
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    ring
  have hsum_F : (F x₁).toReal - (F x₀).toReal = 0 := by rw [hFx_eq, sub_self]
  have h0_el : (ξf + α⁻¹ • banachSubgrad φ x₀ + ℓ) (x₁ - x₀) = 0 := by rw [heq, zero_apply]
  rw [hF_toReal x₁ hf₁ hφ₁, hF_toReal x₀ (TauCeti.ne_top_of_mem_subdifferential _ hξf)
    (interior_subset hx₀_int)] at hsum_F
  simp only [add_apply, smul_apply, smul_eq_mul, map_sub] at h0_el; by_contra hne
  nlinarith [hD₁, hD₂, hsum_F, h0_el, mul_pos (inv_pos.mpr hα)
    (mul_pos (div_pos huc.1 hr) (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) r))]
private lemma banachPrimalObj_eq (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (φ : X → EReal)
    {τ : ℝ} (hτ : 0 < τ) (hR_bot : ∀ x, R x ≠ ⊥) (hφ_bot : ∀ x, φ x ≠ ⊥) (u : X) (v : SD(Y)) :
    let ℓ : SD(X) := fderiv ℝ G u + precomp ℝ K v - τ⁻¹ • banachSubgrad φ u
    let c : ℝ := G u - fderiv ℝ G u u - τ⁻¹ * (φ u).toReal + τ⁻¹ * banachSubgrad φ u u
    ∀ u' : X, banachPrimalObj K R G φ τ u v u' =
      (R u' + ((τ⁻¹ : ℝ) : EReal) * φ u') + ((ℓ u' + c : ℝ) : EReal) := fun u' ↦ by
  rw [banachPrimalObj_def]
  refine (banach_obj_affine_eq hτ (hR_bot u') (hφ_bot u') _ _ _).trans ?_
  congr 2; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, map_sub,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]; ring
private lemma banachDualObj_eq (K : X →L[ℝ] Y) (Hfs_conj ψ : SD(Y) → EReal) {σ : ℝ} (hσ : 0 < σ)
    (hHc_bot : ∀ v', Hfs_conj v' ≠ ⊥) (hψ_bot : ∀ v', ψ v' ≠ ⊥) (u uNext : X) (v : SD(Y)) :
    let ℓ : SD(SD(Y)) := -(Φ(Y) (K ((2 : ℝ) • uNext - u))) - σ⁻¹ • banachSubgrad ψ v
    let c : ℝ := -σ⁻¹ * (ψ v).toReal + σ⁻¹ * banachSubgrad ψ v v
    ∀ v' : SD(Y), banachDualObj K Hfs_conj ψ σ u uNext v v' =
      (Hfs_conj v' + ((σ⁻¹ : ℝ) : EReal) * ψ v') + ((ℓ v' + c : ℝ) : EReal) := fun v' ↦ by
  rw [banachDualObj_def, sub_eq_add_neg, ← EReal.coe_neg, add_comm (Hfs_conj v')]
  refine (banach_obj_affine_eq hσ (hHc_bot v') (hψ_bot v') _ _ _).trans ?_
  congr 2; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, map_sub,
    NormedSpace.dual_def]; ring
/-- Well-definedness and uniqueness of the primal subproblem via Tonelli's direct method. -/
theorem existsUnique_banachPrimalStep (hX_refl : Surjective Φ(X)) (K : X →L[ℝ] Y)
    {R φ : X → EReal} {G : X → ℝ} {p μ₁ τ : ℝ} (hp : 2 ≤ p) (hτ : 0 < τ) (hR : InGamma0 R)
    (hA10 : PrimalReferenceA10 R φ p μ₁) {u : X} (hu : (Sub(X) R u).Nonempty) (v : SD(Y)) :
    (∃! uNext : X, IsBanachPrimalStep K R G φ τ u v uNext) ∧
      ∀ uNext : X, IsBanachPrimalStep K R G φ τ u v uNext →
        ∃ ξR ∈ Sub(X) R uNext, uNext ∈ interior {x : X | φ x ≠ ⊤} ∧
          ξR + τ⁻¹ • banachSubgrad φ uNext + fderiv ℝ G u + precomp ℝ K v -
            τ⁻¹ • banachSubgrad φ u = 0 := by
  have hobj := funext (banachPrimalObj_eq K R G φ hτ hR.ne_bot hA10.1.ne_bot u v)
  obtain ⟨huniq, hspec⟩ := existsUnique_banach_bregman_prox hX_refl hR hA10.1 hA10.2.1
    hA10.2.2.2.1 hA10.2.2.2.2.1 (by linarith : (0 : ℝ) < p) hτ hA10.2.2.2.2.2 _ _ hu
  refine ⟨by simpa only [isBanachPrimalStep_iff, hobj] using huniq, fun uNext huN ↦ ?_⟩
  obtain ⟨ξR, hξR, huN_int, heq⟩ :=
    hspec uNext (by simpa only [isBanachPrimalStep_iff, hobj] using huN)
  exact ⟨ξR, hξR, huN_int, by rw [← heq]; abel⟩
/-- Well-definedness and uniqueness of the dual subproblem via Tonelli's direct method. -/
theorem existsUnique_banachDualStep (hY_refl : Surjective Φ(Y)) (K : X →L[ℝ] Y)
    {Hfs_conj ψ : SD(Y) → EReal} {q μ₂ σ : ℝ} (hq : 2 ≤ q) (hσ : 0 < σ) (hHc : InGamma0 Hfs_conj)
    (hA11 : DualReferenceA11 Hfs_conj ψ q μ₂) (u uNext : X) {v : SD(Y)}
    (hv : (Sub(SD(Y)) Hfs_conj v).Nonempty) :
    (∃! vNext : SD(Y), IsBanachDualStep K Hfs_conj ψ σ u uNext v vNext) ∧
      ∀ vNext : SD(Y), IsBanachDualStep K Hfs_conj ψ σ u uNext v vNext →
        ∃ ξH ∈ Sub(SD(Y)) Hfs_conj vNext, vNext ∈ interior {y : SD(Y) | ψ y ≠ ⊤} ∧
          ξH + σ⁻¹ • banachSubgrad ψ vNext - Φ(Y) (K ((2 : ℝ) • uNext - u)) -
            σ⁻¹ • banachSubgrad ψ v = 0 := by
  have hobj := funext (banachDualObj_eq K Hfs_conj ψ hσ hHc.ne_bot hA11.1.ne_bot u uNext v)
  obtain ⟨huniq, hspec⟩ := existsUnique_banach_bregman_prox
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hY_refl) hHc hA11.1 hA11.2.1
    hA11.2.2.2.1 hA11.2.2.2.2.1 (by linarith : (0 : ℝ) < q) hσ hA11.2.2.2.2.2 _ _ hv
  refine ⟨by simpa only [isBanachDualStep_iff, hobj] using huniq, fun vNext hvN ↦ ?_⟩
  obtain ⟨ξH, hξH, hvN_int, heq⟩ :=
    hspec vNext (by simpa only [isBanachDualStep_iff, hobj] using hvN)
  exact ⟨ξH, hξH, hvN_int, by rw [← heq]; abel⟩
/-- Optimality and Euler–Lagrange specification of `banachPrimalStep`. -/
theorem banachPrimalStep_spec (hX_refl : Surjective Φ(X)) (K : X →L[ℝ] Y)
    {R φ : X → EReal} {G : X → ℝ} {p μ₁ τ : ℝ} (hp : 2 ≤ p) (hτ : 0 < τ) (hR : InGamma0 R)
    (hA10 : PrimalReferenceA10 R φ p μ₁) {u : X} (hu : (Sub(X) R u).Nonempty) (v : SD(Y)) :
    IsBanachPrimalStep K R G φ τ u v (banachPrimalStep K R G φ τ u v) ∧
      ∃ ξR ∈ Sub(X) R (banachPrimalStep K R G φ τ u v),
        banachPrimalStep K R G φ τ u v ∈ interior {x : X | φ x ≠ ⊤} ∧
          ξR + τ⁻¹ • banachSubgrad φ (banachPrimalStep K R G φ τ u v) + fderiv ℝ G u +
            precomp ℝ K v - τ⁻¹ • banachSubgrad φ u = 0 := by classical
  have ⟨huniq, hspec⟩ := existsUnique_banachPrimalStep hX_refl K (G := G) hp hτ hR hA10 hu v
  have hmin : IsBanachPrimalStep K R G φ τ u v (banachPrimalStep K R G φ τ u v) := by
    rw [banachPrimalStep_def, dite_eq_left_of_eq_true (eq_true huniq)]
    exact Classical.choose_spec huniq.exists
  exact ⟨hmin, hspec _ hmin⟩
/-- Optimality and Euler–Lagrange specification of `banachDualStep`. -/
theorem banachDualStep_spec (hY_refl : Surjective Φ(Y)) (K : X →L[ℝ] Y)
    {Hfs_conj ψ : SD(Y) → EReal} {q μ₂ σ : ℝ} (hq : 2 ≤ q) (hσ : 0 < σ) (hHc : InGamma0 Hfs_conj)
    (hA11 : DualReferenceA11 Hfs_conj ψ q μ₂) (u uNext : X) {v : SD(Y)}
    (hv : (Sub(SD(Y)) Hfs_conj v).Nonempty) :
    IsBanachDualStep K Hfs_conj ψ σ u uNext v (banachDualStep K Hfs_conj ψ σ u uNext v) ∧
      ∃ ξH ∈ Sub(SD(Y)) Hfs_conj (banachDualStep K Hfs_conj ψ σ u uNext v),
        banachDualStep K Hfs_conj ψ σ u uNext v ∈ interior {y : SD(Y) | ψ y ≠ ⊤} ∧
          ξH + σ⁻¹ • banachSubgrad ψ (banachDualStep K Hfs_conj ψ σ u uNext v) -
            Φ(Y) (K ((2 : ℝ) • uNext - u)) - σ⁻¹ • banachSubgrad ψ v = 0 := by classical
  have ⟨huniq, hspec⟩ := existsUnique_banachDualStep hY_refl K hq hσ hHc hA11 u uNext hv
  have hmin : IsBanachDualStep K Hfs_conj ψ σ u uNext v
      (banachDualStep K Hfs_conj ψ σ u uNext v) := by
    rw [banachDualStep_def, dite_eq_left_of_eq_true (eq_true huniq)]
    exact Classical.choose_spec huniq.exists
  exact ⟨hmin, hspec _ hmin⟩
section SeqProperties
variable (hX_refl : Surjective Φ(X)) (hY_refl : Surjective Φ(Y)) (K : X →L[ℝ] Y)
  {R φ : X → EReal} {Hfs_conj ψ : SD(Y) → EReal} {G : X → ℝ}
  {p q μ₁ μ₂ τ σ : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hτ : 0 < τ) (hσ : 0 < σ)
  (hR : InGamma0 R) (hHc : InGamma0 Hfs_conj)
  (hA10 : PrimalReferenceA10 R φ p μ₁) (hA11 : DualReferenceA11 Hfs_conj ψ q μ₂)
  {u₀ : X} {v₀ : SD(Y)} (hu₀ : (Sub(X) R u₀).Nonempty) (hv₀ : (Sub(SD(Y)) Hfs_conj v₀).Nonempty)
include hX_refl hY_refl hp hq hτ hσ hR hHc hA10 hA11 hu₀ hv₀
/-- Every iterate `(u^k, v^k)` stays in `dom ∂R ×ˢ dom ∂Hfs^*` and
`interior (dom φ) ×ˢ interior (dom ψ)`. -/
theorem condatVuBanachSeq_mem_dom_subdiff (k : ℕ) :
    let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀ k
    (Sub(X) R w.1).Nonempty ∧ w.1 ∈ interior {x : X | φ x ≠ ⊤} ∧
      (Sub(SD(Y)) Hfs_conj w.2).Nonempty ∧ w.2 ∈ interior {y : SD(Y) | ψ y ≠ ⊤} := by
  induction k with
  | zero => exact ⟨hu₀, hA10.2.2.2.1 hu₀, hv₀, hA11.2.2.2.1 hv₀⟩
  | succ k ih =>
    obtain ⟨hu, -, hv, -⟩ := ih
    obtain ⟨-, ξR, hξR, huN_int, -⟩ := banachPrimalStep_spec hX_refl K hp hτ hR hA10 hu _
    obtain ⟨-, ξH, hξH, hvN_int, -⟩ := banachDualStep_spec hY_refl K hq hσ hHc hA11 _ _ hv
    exact ⟨⟨ξR, hξR⟩, huN_int, ⟨ξH, hξH⟩, hvN_int⟩
/-- Fixed-point optimality inclusions for every step `k ↦ k + 1` of the Banach-space Condat–Vũ
algorithm. -/
theorem condatVuBanachSeq_fixedPoint_inclusion (k : ℕ) :
    let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀ k
    let wNext := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀ (k + 1)
    ∃ ξR ∈ Sub(X) R wNext.1, ∃ ξH ∈ Sub(SD(Y)) Hfs_conj wNext.2,
      ξR + fderiv ℝ G wNext.1 + precomp ℝ K wNext.2 +
          (τ⁻¹ • banachSubgrad φ wNext.1 - precomp ℝ K wNext.2 - fderiv ℝ G wNext.1) -
          (τ⁻¹ • banachSubgrad φ w.1 - precomp ℝ K w.2 - fderiv ℝ G w.1) = 0 ∧
        ξH - Φ(Y) (K wNext.1) + (σ⁻¹ • banachSubgrad ψ wNext.2 - Φ(Y) (K wNext.1)) -
          (σ⁻¹ • banachSubgrad ψ w.2 - Φ(Y) (K w.1)) = 0 := by
  obtain ⟨hu, -, hv, -⟩ := condatVuBanachSeq_mem_dom_subdiff hX_refl hY_refl K hp hq hτ hσ hR hHc
    hA10 hA11 hu₀ hv₀ k
  obtain ⟨-, ξR, hξR, -, hprimal⟩ := banachPrimalStep_spec hX_refl K hp hτ hR hA10 hu _
  obtain ⟨-, ξH, hξH, -, hdual⟩ := banachDualStep_spec hY_refl K hq hσ hHc hA11 _ _ hv
  refine ⟨ξR, hξR, ξH, hξH,
    by simpa only [condatVuBanachSeq_succ, condatVuBanachStep_def] using by rw [← hprimal]; abel,
    ?_⟩
  simp only [condatVuBanachSeq_succ, condatVuBanachStep_def]; rw [← hdual]
  simp only [map_sub, map_smul]; module
end SeqProperties
end BanachCondatVuAlgorithm
/-! ### Generalized Faulhaber bound and ergodic Bregman convergence in reflexive Banach spaces -/
section BanachErgodicConvergence
/-- Generalized Faulhaber upper bound: for `1 < p` and any `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (p - 1) ≤ (n : ℝ) ^ p`. -/
theorem generalized_faulhaber_rpow_le {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (p - 1) ≤ (n : ℝ) ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (p - 1)
      ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) ^ (p - 1) := Finset.sum_le_sum fun k hk ↦
        Real.rpow_le_rpow k.cast_nonneg (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)
          (sub_pos.mpr hp).le
    _ = (n : ℝ) ^ p := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm,
          ← Real.rpow_add_one (Nat.cast_pos.mpr hn).ne', sub_add_cancel]
private lemma sum_Icc_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]
section BregmanIdentityBanach
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hX_refl : Surjective Φ(X)) (hY_refl : Surjective Φ(Y)) (K : X →L[ℝ] Y)
  {Hfs : Y → EReal} {R φ : X → EReal} {ψ : SD(Y) → EReal} {G : X → ℝ}
  {p q μ₁ μ₂ τ σ : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hτ : 0 < τ) (hσ : 0 < σ)
  (hHfs : InGamma0 Hfs) (hR : InGamma0 R) (hA10 : PrimalReferenceA10 R φ p μ₁)
  (hA11 : DualReferenceA11 (Conj(Y) Hfs) ψ q μ₂) {u₀ uDag : X} {v₀ vDag : SD(Y)}
  (hu₀ : (Sub(X) R u₀).Nonempty) (hv₀ : (Sub(SD(Y)) (Conj(Y) Hfs) v₀).Nonempty)
include hX_refl hY_refl hp hq hτ hσ hHfs hR hA10 hA11 hu₀ hv₀ in
/-- Fundamental one-step Bregman identity for the Banach-space Condat–Vũ iterates. -/
theorem condatVuBanachSeq_bregman_identity {ζd : SD(SD(Y))} (k : ℕ) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    let wDag : X × SD(Y) := (uDag, vDag)
    ∃ ξR ∈ Sub(X) R (w (k + 1)).1, ∃ ξH ∈ Sub(SD(Y)) Hfs_conj (w (k + 1)).2,
      symmBregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (ξR + fderiv ℝ G (w (k + 1)).1)
          (-(precomp ℝ K vDag)) (w (k + 1)).1 uDag +
        symmBregmanDiv DP(SD(Y)) Hfs_conj ξH ζd (w (k + 1)).2 vDag =
          (ζd - Φ(Y) (K uDag)) (vDag - (w (k + 1)).2) -
          condatVuBanachDiv K G φ ψ τ σ wDag (w (k + 1)) -
          condatVuBanachDiv K G φ ψ τ σ (w (k + 1)) (w k) +
          condatVuBanachDiv K G φ ψ τ σ wDag (w k) := by
  set Hfs_conj := Conj(Y) Hfs; set w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
  set wDag : X × SD(Y) := (uDag, vDag)
  obtain ⟨ξR, hξR, ξH, hξH, hfp1, hfp2⟩ := condatVuBanachSeq_fixedPoint_inclusion hX_refl
    hY_refl K hp hq hτ hσ hR (inGamma0_fenchelConjugate_banach hHfs) hA10 hA11 hu₀ hv₀ k
  refine ⟨ξR, hξR, ξH, hξH, ?_⟩
  have h1 := congrArg (fun ℓ : SD(X) ↦ ℓ ((w (k + 1)).1 - uDag)) hfp1
  have h2 := congrArg (fun ℓ : SD(SD(Y)) ↦ ℓ ((w (k + 1)).2 - vDag)) hfp2
  have h3pt := bregmanDiv_three_point DP(X × SD(Y)) (condatVuBanachB K G φ ψ τ σ)
    (condatVuBanachSubgrad K G φ ψ τ σ (w (k + 1))) (condatVuBanachSubgrad K G φ ψ τ σ (w k))
    wDag (w (k + 1)) (w k)
  rw [symmBregmanDiv_eq_pairing DP(X),
    symmBregmanDiv_eq_pairing (E := SD(Y)) (F := SD(SD(Y))) DP(SD(Y))]
  simp only [condatVuBanachDiv_def, condatVuBanachSubgrad_def, LinearMap.flip_apply,
    topDualPairing_apply] at h3pt ⊢
  change _ = (condatVuBanachGrad K G τ σ (banachSubgrad φ (w k).1) (banachSubgrad ψ (w k).2)
        (w k).1 (w k).2) (uDag - (w (k + 1)).1, vDag - (w (k + 1)).2) -
      (condatVuBanachGrad K G τ σ (banachSubgrad φ (w (k + 1)).1)
        (banachSubgrad ψ (w (k + 1)).2) (w (k + 1)).1 (w (k + 1)).2)
        (uDag - (w (k + 1)).1, vDag - (w (k + 1)).2) at h3pt
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, condatVuBanachGrad_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    NormedSpace.dual_def, map_sub, Hfs_conj, w] at h1 h2 h3pt ⊢; linarith [h1, h2, h3pt]
end BregmanIdentityBanach
section MainTheoremBanach
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hX_refl : Surjective Φ(X)) (hY_refl : Surjective Φ(Y)) (K : X →L[ℝ] Y)
  {Hf Hfs : Y → EReal} {R φ : X → EReal} {ψ : SD(Y) → EReal} {G : X → ℝ}
  {L μ₁ μ₂ τ σ C δ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hδ : 0 ≤ δ) (hHfs : InGamma0 Hfs)
  (hR : InGamma0 R) (hG : IsExpSmooth G 2 L) (hA10 : PrimalReferenceA10 R φ 2 μ₁)
  (hA11 : DualReferenceA11 (Conj(Y) Hfs) ψ 2 μ₂) (hstep : τ * (σ * ‖K‖ ^ 2 + μ₂ * L) < μ₁ * μ₂)
  {u₀ uDag : X} {v₀ vDag : SD(Y)} (hu₀ : (Sub(X) R u₀).Nonempty)
  (hv₀ : (Sub(SD(Y)) (Conj(Y) Hfs) v₀).Nonempty)
include hX_refl hY_refl hτ hσ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ in
/-- Telescoping quadratic bound on the dual iterate errors `‖v† - v^n‖ ^ 2` (`p = q = 2`). -/
theorem condatVuBanachSeq_dual_norm_pow_le (hSC : SourceConditionBanach K R G uDag vDag)
    (hA7 : AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag
      (fun k ↦ (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2) C δ) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    let wDag : X × SD(Y) := (uDag, vDag)
    ∃ ν > 0, ν < μ₂ / σ ∧ (∀ k : ℕ, ν / 2 * ‖vDag - (w k).2‖ ^ 2 ≤ condatVuBanachDiv K G φ ψ τ σ
      wDag (w k)) ∧ (∀ k : ℕ, 0 ≤ condatVuBanachDiv K G φ ψ τ σ (w (k + 1)) (w k)) ∧
      ∀ n : ℕ, 1 ≤ n → ‖vDag - (w n).2‖ ^ 2 ≤ 2 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
        2 * C * δ / ν * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ := by
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hX_refl
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hY_refl)
  set Hfs_conj := Conj(Y) Hfs; set w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
  set wDag : X × SD(Y) := (uDag, vDag); have hHc := inGamma0_fenchelConjugate_banach hHfs
  obtain ⟨-, -, ζd, hζd, hnoise⟩ := anchoredSubdiffNoiseBoundBanach_iff.mp hA7
  have huDag_int := hA10.2.2.2.1 ⟨_, sourceConditionBanach_decomp hR hG.2.1 hG.2.2.1 hSC⟩
  have hvDag_int := hA11.2.2.2.1 ⟨ζd, hζd⟩
  obtain ⟨μ_eff, hμ_eff, ν, hν, hν_lt, hle⟩ := exists_coercive_pair_condatVuBanachB K
    hτ hσ hA10.1.ne_bot hA11.1.ne_bot hG hA10.2.2.2.2.2 hA11.2.2.2.2.2 hstep
  have hdom : ∀ k : ℕ, (w k).1 ∈ interior {x : X | φ x ≠ ⊤} ∧
      (w k).2 ∈ interior {y : SD(Y) | ψ y ≠ ⊤} := fun k ↦
    let hk := condatVuBanachSeq_mem_dom_subdiff hX_refl hY_refl K le_rfl le_rfl hτ hσ hR hHc hA10
      hA11 hu₀ hv₀ k; ⟨hk.2.1, hk.2.2.2⟩
  have hdiv_ge : ∀ k : ℕ, ν / 2 * ‖vDag - (w k).2‖ ^ 2 ≤
      condatVuBanachDiv K G φ ψ τ σ wDag (w k) := fun k ↦ by
    have hbd := hle (w₁ := wDag) (w₂ := w k) (interior_subset huDag_int)
      (interior_subset hvDag_int) (banachSubgrad_mem_subdifferential hA10.1 (hdom k).1)
      (banachSubgrad_mem_subdifferential hA11.1 (hdom k).2)
    rw [condatVuBanachDiv_def, condatVuBanachSubgrad_def]
    linarith [show (0 : ℝ) ≤ μ_eff / 2 * ‖wDag.1 - (w k).1‖ ^ 2 by positivity]
  have hstep_nn : ∀ k : ℕ, 0 ≤ condatVuBanachDiv K G φ ψ τ σ (w (k + 1)) (w k) := fun k ↦ by
    rw [condatVuBanachDiv_def, condatVuBanachSubgrad_def]
    exact le_trans (by positivity) (hle (w₁ := w (k + 1)) (w₂ := w k)
      (interior_subset (hdom (k + 1)).1) (interior_subset (hdom (k + 1)).2)
      (banachSubgrad_mem_subdifferential hA10.1 (hdom k).1)
      (banachSubgrad_mem_subdifferential hA11.1 (hdom k).2))
  refine ⟨ν, hν, hν_lt, hdiv_ge, hstep_nn, fun n _ ↦ ?_⟩
  have hstep_le : ∀ k : ℕ, condatVuBanachDiv K G φ ψ τ σ wDag (w (k + 1)) -
      condatVuBanachDiv K G φ ψ τ σ wDag (w k) ≤ C * δ * ‖vDag - (w (k + 1)).2‖ := fun k ↦ by
    obtain ⟨ξR, hξR, ξH, hξH, hid⟩ := condatVuBanachSeq_bregman_identity hX_refl hY_refl K
      (G := G) le_rfl le_rfl hτ hσ hHfs hR hA10 hA11 hu₀ hv₀ (uDag := uDag) (vDag := vDag)
      (ζd := ζd) k
    have hRG_mem : ξR + fderiv ℝ G (w (k + 1)).1 ∈
        Sub(X) (fun u ↦ R u + (G u : EReal)) (w (k + 1)).1 :=
      TauCeti.subdifferential_add_subset DP(X) R (fun u ↦ (G u : EReal)) _
        (Set.add_mem_add hξR (hG.fderiv_mem_subdifferential _))
    have hD_R := symmBregmanDiv_nonneg_of_mem_subdifferential DP(X) hRG_mem hSC
    have hD_H := symmBregmanDiv_nonneg_of_mem_subdifferential
      (E := SD(Y)) (F := SD(SD(Y))) (g := Conj(Y) Hfs) DP(SD(Y)) hξH hζd
    linarith [hD_R, hD_H, hnoise (k + 1), hstep_nn k]
  have htele : condatVuBanachDiv K G φ ψ τ σ wDag (w n) - condatVuBanachDiv K G φ ψ τ σ wDag
      (w 0) ≤ C * δ * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ := by
    rw [sum_Icc_eq_sum_range_succ, Finset.mul_sum,
      ← Finset.sum_range_sub (fun k ↦ condatVuBanachDiv K G φ ψ τ σ wDag (w k)) n]
    exact Finset.sum_le_sum fun k _ ↦ hstep_le k
  have hdiv_ub : ν / 2 * ‖vDag - (w n).2‖ ^ 2 ≤ condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
      C * δ * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ := (hdiv_ge n).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv_ub (div_pos two_pos hν).le
  rw [show 2 / ν * (ν / 2 * ‖vDag - (w n).2‖ ^ 2) = ‖vDag - (w n).2‖ ^ 2 by
    field_simp [hν.ne']] at hmul; exact hmul.trans_eq (by ring)
include hX_refl hY_refl hτ hσ hδ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ in
/-- Explicit dual iterate norm bound derived via Schmidt's lemma (`p = q = 2`). -/
theorem condatVuBanachSeq_dual_norm_le (hSC : SourceConditionBanach K R G uDag vDag)
    (hA7 : AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag
      (fun k ↦ (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2) C δ) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    let wDag : X × SD(Y) := (uDag, vDag)
    ∃ ν > 0, ν < μ₂ / σ ∧ (∀ k : ℕ, 0 ≤ condatVuBanachDiv K G φ ψ τ σ wDag (w k)) ∧
      (∀ k : ℕ, 0 ≤ condatVuBanachDiv K G φ ψ τ σ (w (k + 1)) (w k)) ∧
      ∀ n : ℕ, 1 ≤ n → ‖vDag - (w n).2‖ ≤
        Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0)) +
          2 * (n : ℝ) * C * δ / ν := by
  set Hfs_conj := Conj(Y) Hfs; set w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
  set wDag : X × SD(Y) := (uDag, vDag)
  obtain ⟨ν, hν, hν_lt, hdiv_ge, hstep_nn, hpow⟩ := condatVuBanachSeq_dual_norm_pow_le hX_refl
    hY_refl K hτ hσ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ hSC hA7
  have hC : 0 < C := hA7.1
  have hdiv_nn : ∀ k : ℕ, 0 ≤ condatVuBanachDiv K G φ ψ τ σ wDag (w k) := fun k ↦
    le_trans (by positivity) (hdiv_ge k)
  refine ⟨ν, hν, hν_lt, hdiv_nn, hstep_nn, fun n hn ↦ ?_⟩
  have hsch := lemma_schmidt (a := fun k ↦ ‖vDag - (w k).2‖)
    (lam := fun _ ↦ 2 * C * δ / ν) (S := fun _ ↦ 2 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0))
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ _ _ ↦ le_rfl)
    (fun m hm ↦ by simpa only [← Finset.mul_sum] using hpow m hm) n hn
  have hsum_lam : (1 / 2 : ℝ) * ∑ _i ∈ Finset.Icc 1 n, (2 * C * δ / ν) = (n : ℝ) * C * δ / ν := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  rw [hsum_lam] at hsch
  have hsqrt : Real.sqrt (2 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
        ((n : ℝ) * C * δ / ν) ^ 2) ≤
      Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0)) + (n : ℝ) * C * δ / ν := by
    have h4nn : 0 ≤ 4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) :=
      mul_nonneg (div_pos (by norm_num) hν).le (hdiv_nn 0)
    have h2le4 : 2 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) ≤
        4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) := by
      have := hdiv_nn 0; field_simp [hν.ne']; linarith
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [h2le4, Real.sq_sqrt h4nn,
      mul_nonneg (Real.sqrt_nonneg (4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0)))
        (by positivity : 0 ≤ (n : ℝ) * C * δ / ν)]
  dsimp only [w, wDag] at hsch hsqrt ⊢
  linarith [show (n : ℝ) * C * δ / ν + (n : ℝ) * C * δ / ν = 2 * (n : ℝ) * C * δ / ν by ring]
include hX_refl hY_refl hτ hσ hδ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ in
private lemma ergodic_error_bound_core (hSC : SourceConditionBanach K R G uDag vDag) (hC : 0 < C)
    {ζd : SD(SD(Y))} (hζd : ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag)
    (hvDag_f : Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag)
    (hnoise : ∀ k : ℕ, (ζd - Φ(Y) (K uDag))
      (vDag - (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2) ≤
        C * δ * ‖vDag - (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2‖) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    let wDag : X × SD(Y) := (uDag, vDag)
    ∃ ν > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      R ((n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1) ≠ ⊤ ∧
        Hfs_conj ((n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2) ≠ ⊤ ∧
        bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (-(precomp ℝ K vDag))
            ((n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1) uDag +
          bregmanDiv DP(SD(Y)) Hfs_conj ζd ((n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2) vDag ≤
          (n : ℝ)⁻¹ * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
            (2 * C ^ 2 / ν) * δ ^ 2 * (n : ℝ) +
            C * Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0)) * δ := by
  set Hfs_conj := Conj(Y) Hfs; set w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
  set wDag : X × SD(Y) := (uDag, vDag); have hHc := inGamma0_fenchelConjugate_banach hHfs
  have hRG_in := hR.add_of_exists_ne_top hG.inGamma0
    (let ⟨x₀, hx₀⟩ := hR.exists_ne_top; ⟨x₀, hx₀, EReal.coe_ne_top _⟩)
  obtain ⟨ν, hν, -, hdiv_nn, hstep_nn, hdual_bd⟩ := condatVuBanachSeq_dual_norm_le hX_refl
    hY_refl K hτ hσ hδ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ hSC ⟨hC, hvDag_f, ζd, hζd, hnoise⟩
  refine ⟨ν, hν, fun {n} hn ↦ ?_⟩
  have hmem : ∀ k : ℕ, (Sub(X) R (w k).1).Nonempty ∧ (Sub(SD(Y)) Hfs_conj (w k).2).Nonempty :=
    fun k ↦ by
      have hk := condatVuBanachSeq_mem_dom_subdiff hX_refl hY_refl K (G := G) le_rfl le_rfl
        hτ hσ hR hHc hA10 hA11 hu₀ hv₀ k
      exact ⟨hk.1, hk.2.2.1⟩
  obtain ⟨hRG_bar_top, hjensen_RG⟩ := bregmanDiv_ergodic_le DP(X) hRG_in.ne_bot
    hRG_in.convex_epigraph hn (fun k _ ↦ EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential _
      (hmem k).1.choose_spec) (EReal.coe_ne_top _)) (-(precomp ℝ K vDag)) uDag
  obtain ⟨hH_bar_top, hjensen_H⟩ := bregmanDiv_ergodic_le DP(SD(Y)) hHc.ne_bot
    hHc.convex_epigraph hn
    (fun k _ ↦ TauCeti.ne_top_of_mem_subdifferential _ (hmem k).2.choose_spec) ζd vDag
  refine ⟨fun ht ↦ hRG_bar_top (by rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]),
    hH_bar_top, ?_⟩
  set A : ℝ := Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0))
  have hstep_breg : ∀ k : ℕ, bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (-(precomp ℝ K vDag))
        (w (k + 1)).1 uDag + bregmanDiv DP(SD(Y)) Hfs_conj ζd (w (k + 1)).2 vDag ≤
      C * δ * (A + 2 * ((k + 1 : ℕ) : ℝ) * C * δ / ν) -
        (condatVuBanachDiv K G φ ψ τ σ wDag (w (k + 1)) -
          condatVuBanachDiv K G φ ψ τ σ wDag (w k)) := fun k ↦ by
    obtain ⟨ξR, hξR, ξH, hξH, hid⟩ := condatVuBanachSeq_bregman_identity hX_refl hY_refl K
      (G := G) le_rfl le_rfl hτ hσ hHfs hR hA10 hA11 hu₀ hv₀ (uDag := uDag) (vDag := vDag)
      (ζd := ζd) k
    have hRG_mem : ξR + fderiv ℝ G (w (k + 1)).1 ∈ Sub(X) (fun u ↦ R u + (G u : EReal))
        (w (k + 1)).1 := TauCeti.subdifferential_add_subset DP(X) R (fun u ↦ (G u : EReal)) _
      (Set.add_mem_add hξR (hG.fderiv_mem_subdifferential _))
    have hnb := (hnoise (k + 1)).trans (mul_le_mul_of_nonneg_left
      (hdual_bd (k + 1) (Nat.succ_le_succ (Nat.zero_le _))) (mul_nonneg hC.le hδ))
    have hB_R := bregmanDiv_le_symmBregmanDiv DP(X) hRG_mem hSC
    have hB_H := bregmanDiv_le_symmBregmanDiv (E := SD(Y)) (F := SD(SD(Y)))
      (g := Hfs_conj) DP(SD(Y)) hξH hζd
    linarith [hB_R, hB_H, hstep_nn k]
  have hterm_eq : ∀ k : ℕ, C * δ * (2 * ((k + 1 : ℕ) : ℝ) * C * δ / ν) =
      (2 * C ^ 2 * δ ^ 2 / ν) * ((k + 1 : ℕ) : ℝ) := fun k ↦ by ring
  have hfaul2 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using
      generalized_faulhaber_rpow_le one_lt_two n
  have hsum_bd : ∑ k ∈ Finset.Icc 1 n,
      (bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (-(precomp ℝ K vDag)) (w k).1 uDag +
        bregmanDiv DP(SD(Y)) Hfs_conj ζd (w k).2 vDag) ≤
      condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
        (2 * C ^ 2 * δ ^ 2 / ν) * (n : ℝ) ^ 2 + C * δ * (n : ℝ) * A := by
    rw [sum_Icc_eq_sum_range_succ, Finset.sum_add_distrib]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep_breg k
    rw [Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ condatVuBanachDiv K G φ ψ τ σ wDag (w k)) n] at h1
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hterm_eq, ← Finset.mul_sum, ← sum_Icc_eq_sum_range_succ (fun k ↦ (k : ℝ)) n] at h1
    have hfaul := mul_le_mul_of_nonneg_left hfaul2 (show 0 ≤ 2 * C ^ 2 * δ ^ 2 / ν by positivity)
    linarith [hdiv_nn n, show (n : ℝ) * (C * δ * A) = C * δ * (n : ℝ) * A by ring]
  have hn_pos : (0 : ℝ) < n := by positivity
  have havg := mul_le_mul_of_nonneg_left hsum_bd (inv_pos.mpr hn_pos).le
  have hfin_eq : (n : ℝ)⁻¹ * (condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
        (2 * C ^ 2 * δ ^ 2 / ν) * (n : ℝ) ^ 2 + C * δ * (n : ℝ) * A) =
      (n : ℝ)⁻¹ * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
        (2 * C ^ 2 / ν) * δ ^ 2 * (n : ℝ) + C * A * δ := by field_simp [hn_pos.ne']
  rw [Finset.sum_add_distrib, mul_add] at havg; linarith [hjensen_RG, hjensen_H, hfin_eq]
include hX_refl hY_refl hτ hσ hδ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ in
/-- **Theorem `\ref{main-th-gen}`** (`p = q = 2`): ergodic Bregman error estimate for the
Condat–Vũ algorithm in reflexive Banach spaces with fixed subgradient `ζd ∈ ∂H_{f^δ}^*(v†)`. -/
theorem condatVuBanachSeq_ergodic_error_bound (hSC : SourceConditionBanach K R G uDag vDag)
    (hA7 : AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag
      (fun k ↦ (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2) C δ) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    let wDag : X × SD(Y) := (uDag, vDag)
    ∃ ν > 0, ∃ Cbar > 0, ∃ ζd ∈ Sub(SD(Y)) Hfs_conj vDag, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let uBar : X := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      let vBar : SD(Y) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
      R uBar ≠ ⊤ ∧ Hfs_conj vBar ≠ ⊤ ∧
        bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (-(precomp ℝ K vDag)) uBar uDag +
            bregmanDiv DP(SD(Y)) Hfs_conj ζd vBar vDag ≤
          (n : ℝ)⁻¹ * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) +
            (2 * Cbar ^ 2 / ν) * δ ^ 2 * (n : ℝ) +
            C * Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ τ σ wDag (w 0)) * δ := by
  obtain ⟨hC, hvDag_f, ζd, hζd, hnoise⟩ := anchoredSubdiffNoiseBoundBanach_iff.mp hA7
  obtain ⟨ν, hν, hbd⟩ := ergodic_error_bound_core hX_refl hY_refl K hτ hσ hδ hHfs hR hG
    hA10 hA11 hstep hu₀ hv₀ hSC hC hζd hvDag_f hnoise
  exact ⟨ν, hν, C, hC, ζd, hζd, fun {n} hn ↦ hbd hn⟩
include hX_refl hY_refl hτ hσ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ in
/-- Exact-data (`δ = 0`) ergodic `O(1 / n)` Bregman convergence rate (`p = q = 2`). -/
theorem condatVuBanachSeq_ergodic_exact_bound (hSC : SourceConditionBanach K R G uDag vDag)
    (hvDag : Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    let wDag : X × SD(Y) := (uDag, vDag)
    ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let uBar : X := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      let vBar : SD(Y) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
      R uBar ≠ ⊤ ∧ Hfs_conj vBar ≠ ⊤ ∧ bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal))
          (-(precomp ℝ K vDag)) uBar uDag +
          bregmanDiv DP(SD(Y)) Hfs_conj (Φ(Y) (K uDag)) vBar vDag ≤
          (n : ℝ)⁻¹ * condatVuBanachDiv K G φ ψ τ σ wDag (w 0) := by
  obtain ⟨_, -, hbd⟩ := ergodic_error_bound_core hX_refl hY_refl K (Hf := Hfs) (C := 1) (δ := 0)
    hτ hσ le_rfl hHfs hR hG hA10 hA11 hstep hu₀ hv₀ hSC zero_lt_one hvDag hvDag (fun _ ↦ by simp)
  dsimp only; intro n hn; obtain ⟨h1, h2, hle⟩ := hbd hn
  exact ⟨h1, h2, by simpa only [sq, mul_zero, zero_mul, add_zero] using hle⟩
include hX_refl hY_refl hτ hσ hδ hHfs hR hG hA10 hA11 hstep hu₀ hv₀ in
/-- Ergodic Bregman error bound deriving the source condition and dual inclusion from
Rockafellar's qualification condition and first-order optimality at `u†` (`p = q = 2`). -/
theorem condatVuBanachSeq_ergodic_error_bound_of_A5 (hHf : InGamma0 Hf)
    (hA5 : ∃ uBar : X, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal))
    (hHf_cont : ∃ x₀ : X, Hf (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ y in 𝓝 (K x₀), Hf y ≤ (M : EReal))
    (hopt : (0 : SD(X)) ∈ Sub(X) (fun u ↦ Hf (K u) + (R u + (G u : EReal))) uDag)
    (hnoise_all : ∀ v : SD(Y), Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) v →
      ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) v, ∀ k : ℕ, (ζd - Φ(Y) (K uDag))
        (v - (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2) ≤
          C * δ * ‖v - (condatVuBanachSeq K R (Conj(Y) Hfs) G φ ψ τ σ u₀ v₀ k).2‖) (hC : 0 < C) :
    let Hfs_conj := Conj(Y) Hfs; let w := condatVuBanachSeq K R Hfs_conj G φ ψ τ σ u₀ v₀
    ∃ vDag : SD(Y), ∃ ν > 0, ∃ Cbar > 0, ∃ ζd ∈ Sub(SD(Y)) Hfs_conj vDag, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let uBar : X := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      let vBar : SD(Y) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
      R uBar ≠ ⊤ ∧ Hfs_conj vBar ≠ ⊤ ∧
        bregmanDiv DP(X) (fun u ↦ R u + (G u : EReal)) (-(precomp ℝ K vDag)) uBar uDag +
            bregmanDiv DP(SD(Y)) Hfs_conj ζd vBar vDag ≤
          (n : ℝ)⁻¹ * condatVuBanachDiv K G φ ψ τ σ (uDag, vDag) (w 0) +
            (2 * Cbar ^ 2 / ν) * δ ^ 2 * (n : ℝ) +
            C * Real.sqrt (4 / ν * condatVuBanachDiv K G φ ψ τ σ (uDag, vDag) (w 0)) * δ := by
  obtain ⟨vDag, hSC, hvDag⟩ := sourceConditionBanach_of_A5 hHf hR hG hA5 hHf_cont hopt
  obtain ⟨ζd, hζd, hnb⟩ := hnoise_all vDag hvDag
  exact ⟨vDag, condatVuBanachSeq_ergodic_error_bound hX_refl hY_refl K hτ hσ hδ hHfs hR
    hG hA10 hA11 hstep hu₀ hv₀ hSC ⟨hC, hvDag, ζd, hζd, hnb⟩⟩
end MainTheoremBanach
end BanachErgodicConvergence
end Papers.arxiv_2608_27106
