module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2608_02933.Reachability

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete Sampled Boundary Map and Propagation of Exposed Normal Directions

Discrete boundary geometry of worst-case reachable sets for `arXiv:2608.02933` (*From Flows to Maps:
Sampling Laws for Attractor Intensity and Bounded-Noise Escape*, `arXiv:2608.02933v1`,
Section 5.4):
the sampled set-valued map $\mathcal{F}_{h, r}$, outward unit normal bundles $N_1^+ \partial S$,
inverse-transpose normal transport $\eta(x, n)$, the discrete boundary map $\beta_{h, r}$,
$C^k$ diffeomorphism transport of frontiers and outward unit normals, supporting-ball inequalities,
and invariance/bijectivity of $\beta_{h, r}$ on exposed boundary pairs.

## Main declarations

* `Papers.«arxiv-2608.02933».setValuedSampledMap`,
  `Papers.«arxiv-2608.02933».outwardNormalBundle`,
  `Papers.«arxiv-2608.02933».transportedNormalOfEquiv`,
  `Papers.«arxiv-2608.02933».transportedNormal`,
  `Papers.«arxiv-2608.02933».discreteBoundaryMap`
* `Papers.«arxiv-2608.02933».IsContDiffDiffeomorphOn`,
  `Papers.«arxiv-2608.02933».isContDiffDiffeomorphOn_flowOfLipschitz`,
  `Papers.«arxiv-2608.02933».infDist_eq_of_mem_frontier_add_closedBall`,
  `Papers.«arxiv-2608.02933».IsContDiffDiffeomorphOn.image_frontier_eq`,
  `Papers.«arxiv-2608.02933».IsContDiffDiffeomorphOn.hasC1Boundary_image`,
  `Papers.«arxiv-2608.02933».IsContDiffDiffeomorphOn.outwardUnitNormal_image`,
  `Papers.«arxiv-2608.02933».mem_frontier_and_eq_add_outwardUnitNormal_of_infDist_eq`,
  `Papers.«arxiv-2608.02933».outwardUnitNormal_eq_of_closedBall_subset`,
  `Papers.«arxiv-2608.02933».forall_le_norm_sub_iff_supporting_ball`
* `Papers.«arxiv-2608.02933».IsExposedBoundaryPair`,
  `Papers.«arxiv-2608.02933».discreteBoundaryMap_mem_outwardNormalBundle_of_exposed`,
  `Papers.«arxiv-2608.02933».existsUnique_exposed_discreteBoundaryMap_eq`,
  `Papers.«arxiv-2608.02933».bijOn_discreteBoundaryMap_outwardNormalBundle`,
  `Papers.«arxiv-2608.02933».image_discreteBoundaryMap_outwardNormalBundle`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933v1`):
  `\label{subsec:continuous-boundary-system}`, `\label{eq:set-valued-sampled-map}`,
  `\label{eq:transported-normal}`, `\label{eq:discrete-boundary-map}`,
  `\label{prop:normal-bundle-invariance}`, `\label{eq:supporting-ball}`.
-/

@[expose] public section
noncomputable section

open Filter Function Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Set-Valued Sampled Map, Outward Normal Bundle, and Discrete Boundary Map -/

section SampledMapAndBundle
variable {E : Type*} [NormedAddCommGroup E]

/-- The **set-valued sampled map** $\mathcal{F}_{h, r}(x) := \{F(x)\} + \overline{B_{h r}(0)}$. -/
def setValuedSampledMap (F : E → E) (h r : ℝ) (x : E) : Set E :=
  {F x} + closedBall (0 : E) (h * r)
theorem setValuedSampledMap_def (F : E → E) (h r : ℝ) (x : E) :
    setValuedSampledMap F h r x = {F x} + closedBall (0 : E) (h * r) := rfl

/-- Pointwise evaluation: $\mathcal{F}_{h, r}(x) = \overline{B_{h r}(F(x))}$. -/
@[simp, grind =] theorem setValuedSampledMap_eq_closedBall (F : E → E) (h r : ℝ) (x : E) :
    setValuedSampledMap F h r x = closedBall (F x) (h * r) := by
  ext y
  simp only [setValuedSampledMap, singleton_add, mem_image, mem_closedBall_zero_iff]
  rw [mem_closedBall, dist_eq_norm]
  exact ⟨fun ⟨v, hv, hy⟩ ↦ by rw [← hy, add_sub_cancel_left]; exact hv,
    fun hy ↦ ⟨y - F x, hy, add_sub_cancel _ _⟩⟩

/-- Set-valued image identity $\bigcup_{x \in M} \mathcal{F}_{h, r}(x) = F(M) +
\overline{B_{h r}(0)}$. -/
theorem biUnion_setValuedSampledMap (F : E → E) (h r : ℝ) (M : Set E) :
    (⋃ x ∈ M, setValuedSampledMap F h r x) = F '' M + closedBall (0 : E) (h * r) := by
  ext z
  simp only [setValuedSampledMap, mem_iUnion, Set.mem_add, mem_singleton_iff, mem_image]
  exact ⟨fun ⟨x, hx, _, rfl, b, hb, hzb⟩ ↦ ⟨F x, ⟨x, hx, rfl⟩, b, hb, hzb⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, b, hb, hzb⟩ ↦ ⟨x, hx, F x, rfl, b, hb, hzb⟩⟩

end SampledMapAndBundle

section DiscreteBoundaryMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **outward unit normal bundle** $N_1^+ \partial S := \{(x, n_S(x)) : x \in \partial S\}$. -/
def outwardNormalBundle (S : Set E) : Set (E × E) :=
  { p | p.1 ∈ frontier S ∧ p.2 = outwardUnitNormal S p.1 }
theorem outwardNormalBundle_def (S : Set E) :
    outwardNormalBundle S = { p | p.1 ∈ frontier S ∧ p.2 = outwardUnitNormal S p.1 } := rfl
@[simp, grind =] theorem mem_outwardNormalBundle_iff {S : Set E} {p : E × E} :
    p ∈ outwardNormalBundle S ↔ p.1 ∈ frontier S ∧ p.2 = outwardUnitNormal S p.1 := Iff.rfl

/-- For a set `S` with $C^1$ boundary, every `(x, n) ∈ outwardNormalBundle S` has `n` in the unit
sphere. -/
theorem outwardNormalBundle_snd_mem_sphere {S : Set E} (hS : HasC1Boundary S) {p : E × E}
    (hp : p ∈ outwardNormalBundle S) : p.2 ∈ sphere (0 : E) 1 := by
  rw [hp.2]
  exact outwardUnitNormal_mem_sphere hS hp.1

/-- Inclusion $N_1^+ \partial S \subseteq \partial S \times \mathbb{S}(E)$ under `HasC1Boundary`. -/
theorem outwardNormalBundle_subset_prod_sphere {S : Set E} (hS : HasC1Boundary S) :
    outwardNormalBundle S ⊆ frontier S ×ˢ sphere (0 : E) 1 :=
  fun _ hp ↦ ⟨hp.1, outwardNormalBundle_snd_mem_sphere hS hp⟩

/-- Inverse-transpose **transported normal** $(L^{-1})^\dagger n / \|(L^{-1})^\dagger n\|$ for a
continuous linear equivalence `L : E ≃L[ℝ] E`. -/
def transportedNormalOfEquiv (L : E ≃L[ℝ] E) (n : E) : E :=
  let w := ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap n
  ‖w‖⁻¹ • w
theorem transportedNormalOfEquiv_def (L : E ≃L[ℝ] E) (n : E) :
    transportedNormalOfEquiv L n =
      let w := ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap n; ‖w‖⁻¹ • w := rfl

/-- Inverse-transpose **transported normal** $\eta(x, n) = DF(x)^{-T} n / \|DF(x)^{-T} n\|$ of a
map `F : E → E` at `x` along `n` (via `ContinuousLinearMap.inverse (fderiv ℝ F x)`). -/
def transportedNormal (F : E → E) (x n : E) : E :=
  let w := ContinuousLinearMap.adjoint (fderiv ℝ F x).inverse n
  ‖w‖⁻¹ • w
theorem transportedNormal_def (F : E → E) (x n : E) :
    transportedNormal F x n =
      let w := ContinuousLinearMap.adjoint (fderiv ℝ F x).inverse n; ‖w‖⁻¹ • w := rfl

theorem transportedNormal_of_fderiv_eq {F : E → E} {x : E} {L : E ≃L[ℝ] E}
    (hL : fderiv ℝ F x = L.toContinuousLinearMap) (n : E) :
    transportedNormal F x n = transportedNormalOfEquiv L n := by
  simp [transportedNormal, transportedNormalOfEquiv, hL]

/-- Agreement of `transportedNormal` with `transportedNormalOfEquiv` when `HasFDerivAt F L x`. -/
theorem transportedNormal_eq_of_hasFDerivAt {F : E → E} {x : E} {L : E ≃L[ℝ] E}
    (hF : HasFDerivAt F L.toContinuousLinearMap x) (n : E) :
    transportedNormal F x n = transportedNormalOfEquiv L n :=
  transportedNormal_of_fderiv_eq hF.fderiv n

@[simp, grind =] theorem transportedNormal_continuousLinearEquiv (L : E ≃L[ℝ] E) (x n : E) :
    transportedNormal L x n = transportedNormalOfEquiv L n :=
  transportedNormal_eq_of_hasFDerivAt (L.hasFDerivAt (x := x)) n

/-- For any `L : E ≃L[ℝ] E` and nonzero `n : E`, `‖transportedNormalOfEquiv L n‖ = 1`. -/
theorem norm_transportedNormalOfEquiv (L : E ≃L[ℝ] E) {n : E} (hn : n ≠ 0) :
    ‖transportedNormalOfEquiv L n‖ = 1 := by
  set w := ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap n
  have hw_ne : w ≠ 0 := fun hw0 ↦ hn <| by
    have h1 : ContinuousLinearMap.adjoint L.toContinuousLinearMap w = 0 := by rw [hw0, map_zero]
    have hcomp : (ContinuousLinearMap.adjoint L.toContinuousLinearMap).comp
        (ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap) = .id ℝ E := by
      rw [← ContinuousLinearMap.adjoint_comp, show L.symm.toContinuousLinearMap.comp
        L.toContinuousLinearMap = .id ℝ E by ext; simp, ContinuousLinearMap.adjoint_id]
    simpa [w] using (congrArg (· n) hcomp).symm.trans h1
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  change ‖‖w‖⁻¹ • w‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']

/-- When `(fderiv ℝ F x).IsInvertible` and `n ≠ 0`, `‖transportedNormal F x n‖ = 1`. -/
theorem norm_transportedNormal {F : E → E} {x n : E} (hinv : (fderiv ℝ F x).IsInvertible)
    (hn : n ≠ 0) : ‖transportedNormal F x n‖ = 1 := by
  rcases hinv with ⟨L, hL⟩
  rw [transportedNormal_of_fderiv_eq hL.symm n]
  exact norm_transportedNormalOfEquiv L hn

/-- The **discrete-time boundary map** $\beta_{h, r}(x, n) = (F(x) + h r\,\eta(x, n), \eta(x, n))$.
-/
def discreteBoundaryMap (F : E → E) (h r : ℝ) (p : E × E) : E × E :=
  (F p.1 + (h * r) • transportedNormal F p.1 p.2, transportedNormal F p.1 p.2)
theorem discreteBoundaryMap_def (F : E → E) (h r : ℝ) (p : E × E) :
    discreteBoundaryMap F h r p =
      (F p.1 + (h * r) • transportedNormal F p.1 p.2, transportedNormal F p.1 p.2) := rfl
@[simp, grind =] theorem discreteBoundaryMap_fst (F : E → E) (h r : ℝ) (p : E × E) :
    (discreteBoundaryMap F h r p).1 = F p.1 + (h * r) • transportedNormal F p.1 p.2 := rfl
@[simp, grind =] theorem discreteBoundaryMap_snd (F : E → E) (h r : ℝ) (p : E × E) :
    (discreteBoundaryMap F h r p).2 = transportedNormal F p.1 p.2 := rfl

end DiscreteBoundaryMap

/-! ## 2. Propagation of Exposed Normal Directions -/

section OffsetDistance
variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Offset boundary distance**: every boundary point of $E_{\mathrm{set}} + \overline{B_\rho(0)}$
(`IsCompact E_set`, `E_set.Nonempty`) lies at distance `ρ` from `E_set`. -/
theorem infDist_eq_of_mem_frontier_add_closedBall {E_set : Set E} (hE_comp : IsCompact E_set)
    (hE_ne : E_set.Nonempty) {ρ : ℝ}
    {z : E} (hz : z ∈ frontier (E_set + closedBall (0 : E) ρ)) :
    infDist z E_set = ρ := by
  have hle : infDist z E_set ≤ ρ := by
    refine isClosed_le (continuous_infDist_pt E_set) continuous_const |>.closure_subset_iff.mpr
      (fun w hw ↦ ?_) hz.1
    rcases Set.mem_add.mp hw with ⟨y, hy, b, hb, rfl⟩
    exact (infDist_le_dist_of_mem hy).trans
      (by simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp hb)
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ hz.2 ?_)
  obtain ⟨y, hy, hzy⟩ := hE_comp.exists_infDist_eq_dist hE_ne z
  refine mem_interior.mpr ⟨ball z (ρ - infDist z E_set), fun w hw ↦ ?_, isOpen_ball,
    mem_ball_self (sub_pos.mpr hlt)⟩
  refine Set.mem_add.mpr ⟨y, hy, w - y, mem_closedBall_zero_iff.mpr ?_, add_sub_cancel _ _⟩
  rw [← dist_eq_norm]
  have hwz : dist w z < ρ - infDist z E_set := mem_ball.mp hw
  linarith [dist_triangle w z y, dist_comm z y]

end OffsetDistance

section DiffeomorphismAndGeometry
variable {E : Type*} [NormedAddCommGroup E]

/-- A map `F : E → E` is a **$C^k$ diffeomorphism on an open set `U`** onto an open image if `U` is
open, `ContDiffOn ℝ k F U`, and there exist an open set `V` and a $C^k$ inverse `G : E → E` on `V`
with `MapsTo F U V`, `MapsTo G V U`, `LeftInvOn G F U`, and `RightInvOn G F V`. -/
def IsContDiffDiffeomorphOn [NormedSpace ℝ E] (k : ℕ∞) (F : E → E) (U : Set E) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ k F U ∧ ∃ V : Set E, ∃ G : E → E,
    IsOpen V ∧ ContDiffOn ℝ k G V ∧ MapsTo F U V ∧ MapsTo G V U ∧
      LeftInvOn G F U ∧ RightInvOn G F V
theorem isContDiffDiffeomorphOn_def [NormedSpace ℝ E] (k : ℕ∞) (F : E → E) (U : Set E) :
    IsContDiffDiffeomorphOn k F U = (IsOpen U ∧ ContDiffOn ℝ k F U ∧ ∃ V : Set E, ∃ G : E → E,
      IsOpen V ∧ ContDiffOn ℝ k G V ∧ MapsTo F U V ∧ MapsTo G V U ∧
        LeftInvOn G F U ∧ RightInvOn G F V) := rfl

/-- Every time-`h` map of a globally Lipschitz $C^{n + 1}$ flow is a global $C^{n + 1}$
diffeomorphism on `univ`. -/
theorem isContDiffDiffeomorphOn_flowOfLipschitz [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ)
    (f : E → E) {L : ℝ≥0} (hf_lip : LipschitzWith L f) (hf_cd : ContDiff ℝ (n + 1) f) (h : ℝ) :
    IsContDiffDiffeomorphOn (n + 1) (TauCeti.flowOfLipschitz f hf_lip h) univ :=
  ⟨isOpen_univ, (TauCeti.contDiff_flowOfLipschitz_apply n f hf_lip hf_cd h).contDiffOn,
    univ, TauCeti.flowOfLipschitz f hf_lip (-h), isOpen_univ,
    (TauCeti.contDiff_flowOfLipschitz_apply n f hf_lip hf_cd (-h)).contDiffOn,
    mapsTo_univ _ _, mapsTo_univ _ _,
    fun x _ ↦ by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply],
    fun y _ ↦ by rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]⟩

namespace IsContDiffDiffeomorphOn
section Normed
variable [NormedSpace ℝ E] {k : ℕ∞} {F : E → E} {U : Set E}

theorem isOpen (hF : IsContDiffDiffeomorphOn k F U) : IsOpen U := hF.1
theorem contDiffOn (hF : IsContDiffDiffeomorphOn k F U) : ContDiffOn ℝ k F U := hF.2.1
theorem injOn (hF : IsContDiffDiffeomorphOn k F U) : InjOn F U :=
  let ⟨_, _, _, _, _, _, hleft, _⟩ := hF.2.2; hleft.injOn

private lemma image_interior_eq (hF : IsContDiffDiffeomorphOn k F U) {M : Set E} (hMU : M ⊆ U) :
    F '' interior M = interior (F '' M) := by
  have ⟨hU, hF_cd, V, G, hV, hG_cd, hFG, _, hleft, hright⟩ := hF
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := hMU (interior_subset hx)
    refine mem_interior.mpr ⟨V ∩ G ⁻¹' interior M, fun z ⟨hzV, hzG⟩ ↦
      ⟨G z, interior_subset hzG, hright hzV⟩,
      hG_cd.continuousOn.isOpen_inter_preimage hV isOpen_interior,
      hFG hxU, by simpa [hleft hxU] using hx⟩
  · intro y hy
    obtain ⟨x, hxM, rfl⟩ : y ∈ F '' M := interior_subset hy
    have hxU : x ∈ U := hMU hxM
    refine ⟨x, mem_interior.mpr ⟨U ∩ F ⁻¹' interior (F '' M), fun w ⟨hwU, hwF⟩ ↦ ?_,
      hF_cd.continuousOn.isOpen_inter_preimage hU isOpen_interior, hxU, hy⟩, rfl⟩
    obtain ⟨m, hmM, hFm⟩ := interior_subset hwF
    have hwm : w = m := by simpa [hleft hwU, hleft (hMU hmM)] using congrArg G hFm.symm
    exact hwm ▸ hmM

/-- A $C^k$ diffeomorphism on `U ⊇ M` carries `frontier M` onto `frontier (F '' M)` for compact
`M`. -/
theorem image_frontier_eq (hF : IsContDiffDiffeomorphOn k F U) {M : Set E} (hM : IsCompact M)
    (hMU : M ⊆ U) : F '' frontier M = frontier (F '' M) := by
  have hFM_cl : IsClosed (F '' M) :=
    (hM.image_of_continuousOn (hF.contDiffOn.continuousOn.mono hMU)).isClosed
  rw [hM.isClosed.frontier_eq, hFM_cl.frontier_eq, ← hF.image_interior_eq hMU]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hxM, hx_ni⟩, rfl⟩
    refine ⟨mem_image_of_mem F hxM, fun ⟨x', hx'i, hFx⟩ ↦ hx_ni ?_⟩
    exact hF.injOn (hMU hxM) (hMU (interior_subset hx'i)) hFx.symm ▸ hx'i
  · rintro _ ⟨⟨x, hxM, rfl⟩, hy_ni⟩
    exact ⟨x, ⟨hxM, fun hxi ↦ hy_ni (mem_image_of_mem F hxi)⟩, rfl⟩

private lemma pullback_defining (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) {M Uₓ : Set E}
    (hMU : M ⊆ U) {x : E} (hxU : x ∈ U) (hUₓ : IsOpen Uₓ) (hxUₓ : x ∈ Uₓ) {g : E → ℝ}
    (hg_cd : ContDiffOn ℝ 1 g Uₓ) (hUₓM : Uₓ ∩ M = { y ∈ Uₓ | g y ≤ 0 })
    (hdf : fderiv ℝ g x ≠ 0) :
    ∃ V₀ : Set E, IsOpen V₀ ∧ F x ∈ V₀ ∧ ∃ g_E : E → ℝ, ContDiffOn ℝ 1 g_E V₀ ∧
      V₀ ∩ F '' M = { z ∈ V₀ | g_E z ≤ 0 } ∧
      fderiv ℝ g_E (F x) = (fderiv ℝ g x).comp (fderiv ℝ F x).inverse ∧
      fderiv ℝ g_E (F x) ≠ 0 := by
  have ⟨hU, hF_cd, V, G, hV, hG_cd, hFG, _, hleft, hright⟩ := hF
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := mod_cast (show k ≠ 0 from fun h0 ↦ by simp [h0] at hk)
  have hk1 : (1 : WithTop ℕ∞) ≤ k := mod_cast hk
  have hdF : DifferentiableAt ℝ F x := (hF_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt hk0
  have hdG : DifferentiableAt ℝ G (F x) :=
    (hG_cd.contDiffAt (hV.mem_nhds (hFG hxU))).differentiableAt hk0
  have hcomp₁ : (fderiv ℝ G (F x)).comp (fderiv ℝ F x) = .id ℝ E :=
    (hdG.hasFDerivAt.comp x hdF.hasFDerivAt).unique <|
      (hasFDerivAt_id x).congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) fun z hz ↦ hleft hz
  have hcomp₂ : (fderiv ℝ F x).comp (fderiv ℝ G (F x)) = .id ℝ E := by
    have hdF' : HasFDerivAt F (fderiv ℝ F x) (G (F x)) := by rw [hleft hxU]; exact hdF.hasFDerivAt
    exact (hdF'.comp (F x) hdG.hasFDerivAt).unique <|
      (hasFDerivAt_id (F x)).congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem (hV.mem_nhds (hFG hxU)) fun w hw ↦ hright hw
  have hinv : (fderiv ℝ F x).IsInvertible := .of_inverse hcomp₂ hcomp₁
  have hinv_eq : (fderiv ℝ F x).inverse = fderiv ℝ G (F x) :=
    ContinuousLinearMap.inverse_eq hcomp₂ hcomp₁
  let V₀ := V ∩ G ⁻¹' (U ∩ Uₓ)
  have hV₀ : IsOpen V₀ := hG_cd.continuousOn.isOpen_inter_preimage hV (hU.inter hUₓ)
  have hFxV₀ : F x ∈ V₀ := ⟨hFG hxU, by simpa [hleft hxU] using And.intro hxU hxUₓ⟩
  have hgG_cd : ContDiffOn ℝ 1 (g ∘ G) V₀ :=
    (hg_cd.mono inter_subset_right).comp ((hG_cd.of_le hk1).mono inter_subset_left) fun _ hz ↦ hz.2
  have hV₀_eq : V₀ ∩ F '' M = { z ∈ V₀ | (g ∘ G) z ≤ 0 } := by
    ext z; simp only [V₀, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, comp_apply]
    refine ⟨fun ⟨⟨hzV, hzGU, hzGUₓ⟩, m, hmM, hFm⟩ ↦ ?_,
      fun ⟨⟨hzV, hzGU, hzGUₓ⟩, hgz⟩ ↦ ⟨⟨hzV, hzGU, hzGUₓ⟩, G z,
        ((Set.ext_iff.mp hUₓM (G z)).mpr ⟨hzGUₓ, hgz⟩).2, hright hzV⟩⟩
    have hGm : G z = m := by rw [← hFm, hleft (hMU hmM)]
    exact ⟨⟨hzV, hzGU, hzGUₓ⟩, ((Set.ext_iff.mp hUₓM (G z)).mp ⟨hzGUₓ, hGm ▸ hmM⟩).2⟩
  have hdg : DifferentiableAt ℝ g (G (F x)) := by
    rw [hleft hxU]; exact (hg_cd.contDiffAt (hUₓ.mem_nhds hxUₓ)).differentiableAt one_ne_zero
  have hdf_comp : fderiv ℝ (g ∘ G) (F x) = (fderiv ℝ g x).comp (fderiv ℝ F x).inverse := by
    rw [fderiv_comp (F x) hdg hdG, hleft hxU, hinv_eq]
  have hdf_ne : fderiv ℝ (g ∘ G) (F x) ≠ 0 := by
    rw [hdf_comp]; intro h0
    have h1 := congrArg (ContinuousLinearMap.comp · (fderiv ℝ F x)) h0
    exact hdf (by simpa [ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self] using h1)
  exact ⟨V₀, hV₀, hFxV₀, g ∘ G, hgG_cd, hV₀_eq, hdf_comp, hdf_ne⟩

/-- A $C^k$ (`1 ≤ k`) diffeomorphism on `U ⊇ M` preserves compactness and `HasC1Boundary`. -/
theorem hasC1Boundary_image (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) {M : Set E}
    (hM_comp : IsCompact M) (hM_c1 : HasC1Boundary M) (hMU : M ⊆ U) :
    HasC1Boundary (F '' M) := by
  have hFM_comp : IsCompact (F '' M) :=
    hM_comp.image_of_continuousOn (hF.contDiffOn.continuousOn.mono hMU)
  refine ⟨hFM_comp.isClosed, ?_, fun y hy ↦ ?_⟩
  · refine Subset.antisymm ?_ (hFM_comp.isClosed.closure_subset_iff.mpr interior_subset)
    calc F '' M = F '' closure (interior M) := by rw [← hM_c1.2.1]
      _ ⊆ closure (F '' interior M) :=
          (hF.contDiffOn.continuousOn.mono (hM_c1.2.1 ▸ hMU)).image_closure
      _ = closure (interior (F '' M)) := by rw [hF.image_interior_eq hMU]
  · rw [← hF.image_frontier_eq hM_comp hMU] at hy
    obtain ⟨x, hx_fr, rfl⟩ := hy
    obtain ⟨Uₓ, hUₓ, hxUₓ, g, hg_cd, hUₓM, hdf⟩ := hM_c1.2.2 x hx_fr
    obtain ⟨V₀, hV₀, hFxV₀, g_E, hgE_cd, hV₀_eq, _, hdf_ne⟩ :=
      hF.pullback_defining hk hMU (hMU ((hM_c1.1.frontier_eq ▸ hx_fr).1)) hUₓ hxUₓ hg_cd hUₓM hdf
    exact ⟨V₀, hV₀, hFxV₀, g_E, hgE_cd, hV₀_eq, hdf_ne⟩

end Normed

section Hilbert
variable [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ∞} {F : E → E} {U : Set E}

/-- **Normal transport** under a $C^k$ (`1 ≤ k`) diffeomorphism:
$n_{F(M)}(F(x)) = \eta(x, n_M(x))$ for every $x \in \partial M$. -/
theorem outwardUnitNormal_image (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) {M : Set E}
    (hM_comp : IsCompact M) (hM_c1 : HasC1Boundary M) (hMU : M ⊆ U) {x : E}
    (hx : x ∈ frontier M) :
    outwardUnitNormal (F '' M) (F x) = transportedNormal F x (outwardUnitNormal M x) := by
  obtain ⟨Uₓ, hUₓ, hxUₓ, g, hg_cd, hUₓM, hdf⟩ := hM_c1.2.2 x hx
  obtain ⟨V₀, hV₀, hFxV₀, g_E, hgE_cd, hV₀_eq, hdf_comp, hdf_ne⟩ :=
    hF.pullback_defining hk hMU (hMU ((hM_c1.1.frontier_eq ▸ hx).1)) hUₓ hxUₓ hg_cd hUₓM hdf
  have hFx_fr : F x ∈ frontier (F '' M) :=
    hF.image_frontier_eq hM_comp hMU ▸ mem_image_of_mem F hx
  rw [outwardUnitNormal_eq_of_defining hUₓ hxUₓ hx hg_cd hUₓM hdf,
    outwardUnitNormal_eq_of_defining hV₀ hFxV₀ hFx_fr hgE_cd hV₀_eq hdf_ne]
  set w_M := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  set A := ContinuousLinearMap.adjoint (fderiv ℝ F x).inverse
  have hw_E : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g_E (F x)) = A w_M := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, hdf_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
  have hw_pos : 0 < ‖w_M‖ := norm_pos_iff.mpr fun h0 ↦
    hdf (by simpa [w_M] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  dsimp only [transportedNormal]
  rw [hw_E, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), mul_inv,
    inv_inv, smul_smul, mul_right_comm, mul_inv_cancel₀ hw_pos.ne', one_mul]

end Hilbert
end IsContDiffDiffeomorphOn

end DiffeomorphismAndGeometry

section NearestPointHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_of_forall_inner_lt_zero_imp_nonpos {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (himp : ∀ v : E, ⟪u₁, v⟫_ℝ < 0 → ⟪u₂, v⟫_ℝ ≤ 0) : u₁ = u₂ := by
  refine eq_of_forall_inner_nonpos_imp hu₁ hu₂ fun v hv ↦ le_of_not_gt fun hgt ↦ ?_
  let δ : ℝ := ⟪u₂, v⟫_ℝ / (2 * (|⟪u₂, u₁⟫_ℝ| + 1))
  have hδ : 0 < δ := div_pos hgt (by positivity)
  have hu₁_sq : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have hle := himp (v - δ • u₁) (by rw [inner_sub_right, inner_smul_right, hu₁_sq]; linarith)
  rw [inner_sub_right, inner_smul_right] at hle
  have hbd : δ * ⟪u₂, u₁⟫_ℝ ≤ ⟪u₂, v⟫_ℝ / 2 :=
    calc δ * ⟪u₂, u₁⟫_ℝ ≤ δ * (|⟪u₂, u₁⟫_ℝ| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ.le
      _ = ⟪u₂, v⟫_ℝ / 2 := by
          dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < |⟪u₂, u₁⟫_ℝ| + 1).ne']
  linarith

private lemma defining_ray_deriv {S U : Set E} {g : E → ℝ} {y : E} (hU : IsOpen U) (hyU : y ∈ U)
    (hyf : y ∈ frontier S) (hg : ContDiffOn ℝ 1 g U) (hUS : U ∩ S = { w ∈ U | g w ≤ 0 })
    (v : E) : g y = 0 ∧ HasDerivAt (fun t : ℝ ↦ g (y + t • v)) (fderiv ℝ g y v) 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ U := by
  have hg_c : ContinuousAt g y := (hg.contDiffAt (hU.mem_nhds hyU)).continuousAt
  have hg0 : g y = 0 := le_antisymm (by_contra fun h ↦ by
      obtain ⟨w, ⟨hwU, hw_pos⟩, hwS⟩ := mem_closure_iff_nhds.mp hyf.1 _ <|
        Filter.inter_mem (hU.mem_nhds hyU) (hg_c.preimage_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h)))
      linarith [((Set.ext_iff.mp hUS w).mp ⟨hwU, hwS⟩).2, mem_Ioi.mp hw_pos])
    (by_contra fun h ↦ hyf.2 <| mem_interior.mpr ⟨U ∩ g ⁻¹' Iio 0,
      fun w ⟨hwU, hw_lt⟩ ↦ ((Set.ext_iff.mp hUS w).mpr ⟨hwU, (mem_Iio.mp hw_lt).le⟩).2,
      hg.continuousOn.isOpen_inter_preimage hU isOpen_Iio, hyU, lt_of_not_ge h⟩)
  have hf_at : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • v) := by
    simpa using ((hg.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero).hasFDerivAt
  have hray : Continuous (fun t : ℝ ↦ y + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact ⟨hg0, hf_at.comp_hasDerivAt 0 (by simpa using
    ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y), nhdsWithin_le_nhds <|
    (hray.continuousAt (x := 0)).preimage_mem_nhds (by simpa using hU.mem_nhds hyU)⟩

/-- **Supporting-ball inequality**: for unit `η` and `0 < ρ`, `z := y + ρ • η` lies at distance at
least `ρ` from every point of `E_set` if and only if $\langle \eta, v \rangle \le \|v\|^2 / (2\rho)$
whenever `y + v ∈ E_set`. -/
theorem forall_le_norm_sub_iff_supporting_ball {E_set : Set E} {y η : E} {ρ : ℝ}
    (hη : ‖η‖ = 1) (hρ : 0 < ρ) :
    (∀ w ∈ E_set, ρ ≤ ‖(y + ρ • η) - w‖) ↔
      ∀ v : E, y + v ∈ E_set → ⟪η, v⟫_ℝ ≤ ‖v‖ ^ 2 / (2 * ρ) := by
  have hη_sq : ‖ρ • η‖ ^ 2 = ρ ^ 2 := by
    rw [norm_smul, hη, mul_one, Real.norm_of_nonneg hρ.le]
  have key : ∀ v : E, ρ ≤ ‖ρ • η - v‖ ↔ ⟪η, v⟫_ℝ ≤ ‖v‖ ^ 2 / (2 * ρ) := fun v ↦ by
    have hsq : ‖ρ • η - v‖ ^ 2 = ρ ^ 2 - 2 * ρ * ⟪η, v⟫_ℝ + ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, hη_sq, inner_smul_left, RCLike.conj_to_real]; ring
    refine ⟨fun h ↦ (le_div_iff₀ (by positivity)).mpr ?_, fun h ↦
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_⟩
    · have h1 := pow_le_pow_left₀ hρ.le h 2; linarith
    · have h1 := (le_div_iff₀ (by positivity)).mp h; linarith
  refine ⟨fun h v hv ↦ (key v).mp ?_, fun h w hw ↦ ?_⟩
  · simpa [show y + ρ • η - (y + v) = ρ • η - v by abel] using h (y + v) hv
  · have h1 := (key (w - y)).mpr (h (w - y) (by simpa using hw))
    simpa [show ρ • η - (w - y) = y + ρ • η - w by abel] using h1

end NearestPointHelpers

section NearestPointAndTangentBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma eventually_add_smul_mem_of_inner_lt_zero {S : Set E} (hS : HasC1Boundary S) {y v : E}
    (hy : y ∈ frontier S) (hlt : ⟪outwardUnitNormal S y, v⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ S := by
  obtain ⟨U, hU, hyU, g, hg, hUS, hdf⟩ := hS.2.2 y hy
  rw [outwardUnitNormal_eq_of_defining hU hyU hy hg hUS hdf] at hlt
  set w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g y)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦
    hdf (by simpa [w] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  have hdf_lt : fderiv ℝ g y v < 0 := by
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply] at hlt
    nlinarith [inv_pos.mpr hw_pos]
  obtain ⟨hg0, hd, hev_U⟩ := defining_ray_deriv hU hyU hy hg hUS v
  filter_upwards [self_mem_nhdsWithin, hd.tendsto_slope_zero_right.eventually
    (Iio_mem_nhds hdf_lt), hev_U] with t ht hsl htU
  rw [zero_add, zero_smul, add_zero, hg0, sub_zero, smul_eq_mul] at hsl
  have hle : g (y + t • v) ≤ 0 := by
    by_contra! hpos; linarith [mul_pos (inv_pos.mpr (mem_Ioi.mp ht)) hpos]
  exact ((Set.ext_iff.mp hUS _).mpr ⟨htU, hle⟩).2

private lemma inner_outwardUnitNormal_nonpos_of_eventually_mem {S : Set E} (hS : HasC1Boundary S)
    {y v : E} (hy : y ∈ frontier S) (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ S) :
    ⟪outwardUnitNormal S y, v⟫_ℝ ≤ 0 := by
  obtain ⟨U, hU, hyU, g, hg, hUS, hdf⟩ := hS.2.2 y hy
  rw [outwardUnitNormal_eq_of_defining hU hyU hy hg hUS hdf]
  set w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g y)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦
    hdf (by simpa [w] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  obtain ⟨hg0, hd, hev_U⟩ := defining_ray_deriv hU hyU hy hg hUS v
  have hsl_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (g (y + (0 + t) • v) - g (y + (0 : ℝ) • v)) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hev, hev_U] with t ht htS htU
    rw [zero_add, zero_smul, add_zero, hg0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mem_Ioi.mp ht).le)
      ((Set.ext_iff.mp hUS _).mp ⟨htU, htS⟩).2
  have hdf_le : fderiv ℝ g y v ≤ 0 := le_of_tendsto hd.tendsto_slope_zero_right hsl_le
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw_pos.le) hdf_le

/-- **Nearest points on a $C^1$ boundary**: if `infDist z E_set = ρ > 0` and `y ∈ E_set` achieves
`dist z y = ρ`, then `y ∈ frontier E_set` and `z = y + ρ • outwardUnitNormal E_set y`. -/
theorem mem_frontier_and_eq_add_outwardUnitNormal_of_infDist_eq {E_set : Set E}
    (hE_c1 : HasC1Boundary E_set) {z y : E} {ρ : ℝ} (hρ : 0 < ρ) (hinf : infDist z E_set = ρ)
    (hy : y ∈ E_set) (hdist : dist z y = ρ) :
    y ∈ frontier E_set ∧ z = y + ρ • outwardUnitNormal E_set y := by
  have hy_fr : y ∈ frontier E_set := ⟨subset_closure hy, fun hint ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    let t := min (r / 2) (ρ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hρ)
    have ht_lt_ρ : t < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
    let w := y + (t / ρ) • (z - y)
    have hnorm_zy : ‖z - y‖ = ρ := by rwa [← dist_eq_norm]
    have hw_mem : w ∈ E_set := interior_subset <| hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm_zy,
        Real.norm_of_nonneg (div_nonneg ht_pos.le hρ.le), div_mul_cancel₀ _ hρ.ne']
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hzw : dist z w = ρ - t := by
      rw [dist_eq_norm, show z - w = (1 - t / ρ) • (z - y) by simp [w, sub_smul]; abel,
        norm_smul, hnorm_zy, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hρ).mpr ht_lt_ρ.le))]
      field_simp [hρ.ne']
    linarith [infDist_le_dist_of_mem hw_mem (x := z)]⟩
  refine ⟨hy_fr, ?_⟩
  have hnorm_zy : ‖z - y‖ = ρ := by rwa [← dist_eq_norm]
  have hn_eq : outwardUnitNormal E_set y = ρ⁻¹ • (z - y) := by
    refine eq_of_forall_inner_lt_zero_imp_nonpos (norm_outwardUnitNormal hE_c1 hy_fr)
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), hnorm_zy,
        inv_mul_cancel₀ hρ.ne']) fun v hlt ↦ ?_
    have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪z - y, v⟫_ℝ ≤ (t / 2) * ‖v‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_add_smul_mem_of_inner_lt_zero hE_c1 hy_fr hlt] with t ht htE
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hd_ge : ρ ≤ ‖(z - y) - t • v‖ := by
        have h1 : ρ ≤ dist z (y + t • v) := hinf ▸ infDist_le_dist_of_mem htE (x := z)
        rwa [dist_eq_norm, show z - (y + t • v) = (z - y) - t • v by abel] at h1
      have hsq : ρ ^ 2 ≤ ρ ^ 2 - 2 * t * ⟪z - y, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
        calc ρ ^ 2 ≤ ‖(z - y) - t • v‖ ^ 2 := pow_le_pow_left₀ hρ.le hd_ge 2
          _ = ‖z - y‖ ^ 2 - 2 * ⟪z - y, t • v⟫_ℝ + ‖t • v‖ ^ 2 := norm_sub_sq_real _ _
          _ = ρ ^ 2 - 2 * t * ⟪z - y, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
              rw [hnorm_zy, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
      have hmul : (2 * t) * ⟪z - y, v⟫_ℝ ≤ (2 * t) * ((t / 2) * ‖v‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hcont : Continuous (fun t : ℝ ↦ (t / 2) * ‖v‖ ^ 2) :=
      (continuous_id.div_const 2).mul continuous_const
    have hlim : Tendsto (fun t : ℝ ↦ (t / 2) * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hρ.le) (ge_of_tendsto hlim hev_le)
  rw [hn_eq, smul_inv_smul₀ hρ.ne', add_sub_cancel]

/-- **Interior tangent balls determine the outward unit normal**: if $\overline{B_\rho(c)} \subseteq
S$ touches $\partial S$ at `z` (`dist z c = ρ > 0`), then $n_S(z) = \rho^{-1}(z - c)$. -/
theorem outwardUnitNormal_eq_of_closedBall_subset {S : Set E} (hS : HasC1Boundary S) {c z : E}
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ S) (hz : z ∈ frontier S)
    (hdist : dist z c = ρ) : outwardUnitNormal S z = ρ⁻¹ • (z - c) := by
  have hnorm : ‖z - c‖ = ρ := by rwa [← dist_eq_norm]
  symm
  refine eq_of_forall_inner_lt_zero_imp_nonpos
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), hnorm, inv_mul_cancel₀ hρ.ne'])
    (norm_outwardUnitNormal hS hz) fun v hlt ↦ ?_
  have hzc_lt : ⟪z - c, v⟫_ℝ < 0 := by
    rw [real_inner_smul_left] at hlt; nlinarith [inv_pos.mpr hρ]
  refine inner_outwardUnitNormal_nonpos_of_eventually_mem hS hz ?_
  let δ : ℝ := -2 * ⟪z - c, v⟫_ℝ / (‖v‖ ^ 2 + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  refine hsub <| mem_closedBall.mpr ?_
  rw [dist_eq_norm, show z + t • v - c = (z - c) + t • v by abel]
  have hsq : ‖(z - c) + t • v‖ ^ 2 ≤ ρ ^ 2 := by
    have htv : t * (‖v‖ ^ 2 + 1) ≤ -2 * ⟪z - c, v⟫_ℝ := (le_div_iff₀ (by positivity)).mp ht.2.le
    calc ‖(z - c) + t • v‖ ^ 2
        = ‖z - c‖ ^ 2 + 2 * ⟪z - c, t • v⟫_ℝ + ‖t • v‖ ^ 2 := norm_add_sq_real _ _
      _ = ρ ^ 2 + t * (2 * ⟪z - c, v⟫_ℝ + t * ‖v‖ ^ 2) := by
          rw [hnorm, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
      _ ≤ ρ ^ 2 := by nlinarith [ht.1]
  exact le_of_pow_le_pow_left₀ two_ne_zero hρ.le hsq

end NearestPointAndTangentBall

section ExposedNormalPropagation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A pair `p ∈ outwardNormalBundle M` is **exposed** at offset radius `ρ` under `F` if
`z := F p.1 + ρ • transportedNormal F p.1 p.2` satisfies `infDist z (F '' M) = ρ` with unique
nearest point `F p.1 ∈ F '' M`. -/
def IsExposedBoundaryPair (F : E → E) (M : Set E) (ρ : ℝ) (p : E × E) : Prop :=
  let z := F p.1 + ρ • transportedNormal F p.1 p.2
  p ∈ outwardNormalBundle M ∧ infDist z (F '' M) = ρ ∧
    ∀ w ∈ F '' M, dist z w = ρ → w = F p.1
theorem isExposedBoundaryPair_def (F : E → E) (M : Set E) (ρ : ℝ) (p : E × E) :
    IsExposedBoundaryPair F M ρ p =
      (let z := F p.1 + ρ • transportedNormal F p.1 p.2
       p ∈ outwardNormalBundle M ∧ infDist z (F '' M) = ρ ∧
         ∀ w ∈ F '' M, dist z w = ρ → w = F p.1) := rfl

/-- **Propagation of exposed normal directions (forward invariance)**: every exposed pair
`p ∈ outwardNormalBundle M` maps into `outwardNormalBundle M` under `discreteBoundaryMap F h r`. -/
theorem discreteBoundaryMap_mem_outwardNormalBundle_of_exposed {k : ℕ∞} {F : E → E} {U M : Set E}
    {h r : ℝ} (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) (hM_comp : IsCompact M)
    (hM_c1 : HasC1Boundary M) (hMU : M ⊆ U) (hρ : 0 < h * r)
    (hinv : M = F '' M + closedBall (0 : E) (h * r)) {p : E × E}
    (hexp : IsExposedBoundaryPair F M (h * r) p) :
    discreteBoundaryMap F h r p ∈ outwardNormalBundle M := by
  set ρ := h * r
  set E_set := F '' M
  obtain ⟨⟨hx_fr, hn_eq⟩, hinf, huniq⟩ := hexp
  set x := p.1
  have hxM : x ∈ M := (hM_c1.1.frontier_eq ▸ hx_fr).1
  set y := F x
  have hyE : y ∈ E_set := mem_image_of_mem F hxM
  have hE_comp : IsCompact E_set :=
    hM_comp.image_of_continuousOn (hF.contDiffOn.continuousOn.mono hMU)
  have hE_c1 : HasC1Boundary E_set := hF.hasC1Boundary_image hk hM_comp hM_c1 hMU
  have hy_fr : y ∈ frontier E_set := hF.image_frontier_eq hM_comp hMU ▸ mem_image_of_mem F hx_fr
  set η := transportedNormal F x p.2
  have hη_eq : outwardUnitNormal E_set y = η := by
    simpa [η, y, hn_eq] using hF.outwardUnitNormal_image hk hM_comp hM_c1 hMU hx_fr
  have hη_norm : ‖η‖ = 1 := hη_eq ▸ norm_outwardUnitNormal hE_c1 hy_fr
  set z := y + ρ • η
  have hzM : z ∈ M := hinv.symm ▸ Set.mem_add.mpr ⟨y, hyE, ρ • η,
    mem_closedBall_zero_iff.mpr (by rw [norm_smul, hη_norm, mul_one, Real.norm_of_nonneg hρ.le]),
    rfl⟩
  have hsupp := (forall_le_norm_sub_iff_supporting_ball (E_set := E_set) (y := y) hη_norm hρ).mp
    fun w hw ↦ by
      have h1 : ρ ≤ dist z w := hinf ▸ infDist_le_dist_of_mem hw (x := z)
      rwa [dist_eq_norm] at h1
  have hnear : ∀ t : ℝ, 0 < t → ∀ w ∈ E_set ∩ ball y ρ, ρ < dist (z + t • η) w :=
      fun t ht w ⟨hwE, hwy⟩ ↦ by
    let v := w - y
    have hv_le : ‖v‖ ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [v, dist_eq_norm] using (mem_ball.mp hwy).le) 2
    have hiv : ⟪η, v⟫_ℝ ≤ ‖v‖ ^ 2 / (2 * ρ) := hsupp v (by simpa [v] using hwE)
    have h2iv : 2 * (ρ + t) * ⟪η, v⟫_ℝ ≤ ‖v‖ ^ 2 + (t / ρ) * ‖v‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hiv (by positivity : 0 ≤ 2 * (ρ + t))
      calc 2 * (ρ + t) * ⟪η, v⟫_ℝ ≤ 2 * (ρ + t) * (‖v‖ ^ 2 / (2 * ρ)) := hmul
        _ = ‖v‖ ^ 2 + (t / ρ) * ‖v‖ ^ 2 := by field_simp [hρ.ne']
    have hsq : ρ ^ 2 < ‖z + t • η - w‖ ^ 2 := by
      have hdiff : z + t • η - w = (ρ + t) • η - v := by dsimp only [z, v]; rw [add_smul]; abel
      have hnorm_ρt : ‖(ρ + t) • η‖ ^ 2 = (ρ + t) ^ 2 := by
        rw [norm_smul, hη_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      have htv : (t / ρ) * ‖v‖ ^ 2 ≤ t * ρ := by
        calc (t / ρ) * ‖v‖ ^ 2 ≤ (t / ρ) * ρ ^ 2 :=
              mul_le_mul_of_nonneg_left hv_le (div_nonneg ht.le hρ.le)
          _ = t * ρ := by field_simp [hρ.ne']
      have hexp : ‖z + t • η - w‖ ^ 2 = (ρ + t) ^ 2 - 2 * (ρ + t) * ⟪η, v⟫_ℝ + ‖v‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real ((ρ + t) • η) v, hnorm_ρt, inner_smul_left,
          RCLike.conj_to_real]; ring
      rw [hexp]; nlinarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hout : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ioo 0 c, z + t • η ∉ M := by
    let K' := E_set ∩ (ball y ρ)ᶜ
    have hK'_comp : IsCompact K' := hE_comp.inter_right isOpen_ball.isClosed_compl
    rcases K'.eq_empty_or_nonempty with hK'_emp | hK'_ne
    · refine ⟨1, zero_lt_one, fun t ht hmem ↦ ?_⟩
      rw [hinv] at hmem
      rcases Set.mem_add.mp hmem with ⟨w, hwE, b, hb, hwb⟩
      have hw_ball : w ∈ ball y ρ := by
        by_contra hnb; exact Set.notMem_empty w (hK'_emp ▸ ⟨hwE, hnb⟩)
      have hgt := hnear t ht.1 w ⟨hwE, hw_ball⟩
      have hle : dist (z + t • η) w ≤ ρ := by
        rw [← hwb, dist_eq_norm, add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp hb
      linarith
    · obtain ⟨w₀, hw₀K, hmin⟩ :=
        hK'_comp.exists_isMinOn hK'_ne (continuous_const.dist continuous_id).continuousOn
      have hw₀_gt : ρ < dist z w₀ :=
        (hinf ▸ infDist_le_dist_of_mem hw₀K.1 (x := z)).lt_of_ne' fun heq ↦
          hw₀K.2 (huniq w₀ hw₀K.1 heq ▸ mem_ball_self hρ)
      refine ⟨dist z w₀ - ρ, sub_pos.mpr hw₀_gt, fun t ht hmem ↦ ?_⟩
      rw [hinv] at hmem
      rcases Set.mem_add.mp hmem with ⟨w, hwE, b, hb, hwb⟩
      have hle : dist (z + t • η) w ≤ ρ := by
        rw [← hwb, dist_eq_norm, add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp hb
      by_cases hw_ball : w ∈ ball y ρ
      · linarith [hnear t ht.1 w ⟨hwE, hw_ball⟩]
      · have hzw : dist z w₀ ≤ dist z w := hmin ⟨hwE, hw_ball⟩
        have hzt : dist z (z + t • η) = t := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hη_norm, mul_one,
            Real.norm_of_nonneg ht.1.le]
        linarith [dist_triangle z (z + t • η) w, ht.2]
  have hz_fr : z ∈ frontier M := ⟨subset_closure hzM, fun hint ↦ by
    obtain ⟨c, hc_pos, hnot⟩ := hout
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    let t := min (c / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hc_pos) (half_pos hδ)
    refine hnot t ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hc_pos)⟩ (interior_subset
      (hball ?_))
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hη_norm, mul_one,
      Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
  have hball_sub : closedBall y ρ ⊆ M := fun w hw ↦ by
    rw [hinv]
    refine Set.mem_add.mpr ⟨y, hyE, w - y, mem_closedBall_zero_iff.mpr ?_, add_sub_cancel _ _⟩
    simpa [dist_eq_norm] using mem_closedBall.mp hw
  have hdist_zy : dist z y = ρ := by
    rw [dist_eq_norm, show z - y = ρ • η by simp [z], norm_smul, hη_norm, mul_one,
      Real.norm_of_nonneg hρ.le]
  have hnM_z : outwardUnitNormal M z = η := by
    rw [outwardUnitNormal_eq_of_closedBall_subset hM_c1 hρ hball_sub hz_fr hdist_zy,
      show z - y = ρ • η by simp [z], inv_smul_smul₀ hρ.ne']
  exact ⟨hz_fr, hnM_z.symm⟩

/-- **Propagation of exposed normal directions (unique preimage)**: every
`q ∈ outwardNormalBundle M` whose base point `q.1` has a unique nearest point in `F '' M` is the
image under `discreteBoundaryMap F h r` of a unique `p ∈ outwardNormalBundle M`, and `p` is
exposed. -/
theorem existsUnique_exposed_discreteBoundaryMap_eq {k : ℕ∞} {F : E → E} {U M : Set E}
    {h r : ℝ} (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) (hM_comp : IsCompact M)
    (hM_c1 : HasC1Boundary M) (hMU : M ⊆ U) (hρ : 0 < h * r)
    (hinv : M = F '' M + closedBall (0 : E) (h * r)) {q : E × E}
    (hq : q ∈ outwardNormalBundle M)
    (huniq_near : ∃! y, y ∈ F '' M ∧ dist q.1 y = infDist q.1 (F '' M)) :
    ∃! p, p ∈ outwardNormalBundle M ∧ discreteBoundaryMap F h r p = q ∧
      IsExposedBoundaryPair F M (h * r) p := by
  set ρ := h * r
  set E_set := F '' M
  obtain ⟨y, ⟨hyE, hy_dist⟩, hy_uniq⟩ := huniq_near
  have hE_comp : IsCompact E_set :=
    hM_comp.image_of_continuousOn (hF.contDiffOn.continuousOn.mono hMU)
  have hE_c1 : HasC1Boundary E_set := hF.hasC1Boundary_image hk hM_comp hM_c1 hMU
  have hz_fr : q.1 ∈ frontier M := hq.1
  have hinf : infDist q.1 E_set = ρ :=
    infDist_eq_of_mem_frontier_add_closedBall hE_comp ⟨y, hyE⟩ (hinv ▸ hz_fr)
  have hy_dist_ρ : dist q.1 y = ρ := hy_dist.trans hinf
  obtain ⟨hy_fr, hz_eq⟩ :=
    mem_frontier_and_eq_add_outwardUnitNormal_of_infDist_eq hE_c1 hρ hinf hyE hy_dist_ρ
  have hball_sub : closedBall y ρ ⊆ M := fun w hw ↦ by
    rw [hinv]
    refine Set.mem_add.mpr ⟨y, hyE, w - y, mem_closedBall_zero_iff.mpr ?_, add_sub_cancel _ _⟩
    simpa [dist_eq_norm] using mem_closedBall.mp hw
  have hq2_eq : q.2 = outwardUnitNormal E_set y := by
    rw [hq.2, outwardUnitNormal_eq_of_closedBall_subset hM_c1 hρ hball_sub hz_fr hy_dist_ρ, hz_eq,
      add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
  obtain ⟨x, hx_fr, hFx⟩ : y ∈ F '' frontier M :=
    (hF.image_frontier_eq hM_comp hMU).symm ▸ hy_fr
  have htrans : transportedNormal F x (outwardUnitNormal M x) = outwardUnitNormal E_set y := by
    rw [← hFx, ← hF.outwardUnitNormal_image hk hM_comp hM_c1 hMU hx_fr]
  let p₀ : E × E := (x, outwardUnitNormal M x)
  have hp₀_mem : p₀ ∈ outwardNormalBundle M := ⟨hx_fr, rfl⟩
  have hp₀_map : discreteBoundaryMap F h r p₀ = q :=
    Prod.ext (by simp [p₀, htrans, hFx, hz_eq.symm, ρ]) (by simp [p₀, htrans, hq2_eq])
  have hp₀_exp : IsExposedBoundaryPair F M ρ p₀ := by
    refine ⟨hp₀_mem, ?_, fun w hw hdw ↦ ?_⟩
    · simpa [p₀, htrans, hFx, hz_eq.symm] using hinf
    · rw [show F p₀.1 + ρ • transportedNormal F p₀.1 p₀.2 = q.1 by
        simp [p₀, htrans, hFx, hz_eq.symm]] at hdw
      exact (hy_uniq w ⟨hw, hdw.trans hinf.symm⟩).trans hFx.symm
  refine ⟨p₀, ⟨hp₀_mem, hp₀_map, hp₀_exp⟩, fun p' ⟨hp'_mem, hp'_map, _⟩ ↦ ?_⟩
  have hx'_fr : p'.1 ∈ frontier M := hp'_mem.1
  have htrans' : transportedNormal F p'.1 p'.2 = outwardUnitNormal E_set (F p'.1) := by
    rw [hp'_mem.2, ← hF.outwardUnitNormal_image hk hM_comp hM_c1 hMU hx'_fr]
  have hFx'_fr : F p'.1 ∈ frontier E_set :=
    hF.image_frontier_eq hM_comp hMU ▸ mem_image_of_mem F hx'_fr
  have hn_norm : ‖transportedNormal F p'.1 p'.2‖ = 1 :=
    htrans' ▸ norm_outwardUnitNormal hE_c1 hFx'_fr
  have hq1_eq : q.1 = F p'.1 + ρ • transportedNormal F p'.1 p'.2 :=
    (congrArg Prod.fst hp'_map).symm
  have hdist' : dist q.1 (F p'.1) = infDist q.1 E_set := by
    rw [hinf, hq1_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
      Real.norm_of_nonneg hρ.le]
  have hx'M : p'.1 ∈ M := (hM_c1.1.frontier_eq ▸ hx'_fr).1
  have hFx'_eq : F p'.1 = F x :=
    (hy_uniq (F p'.1) ⟨mem_image_of_mem F hx'M, hdist'⟩).trans hFx.symm
  have hx'_eq : p'.1 = x :=
    hF.injOn (hMU hx'M) (hMU ((hM_c1.1.frontier_eq ▸ hx_fr).1)) hFx'_eq
  exact Prod.ext hx'_eq (by rw [hp'_mem.2, hx'_eq])

/-- **Bijectivity of `discreteBoundaryMap` on `outwardNormalBundle M`** when all boundary points
have unique nearest points in `F '' M` and all normal-bundle pairs are exposed. -/
theorem bijOn_discreteBoundaryMap_outwardNormalBundle {k : ℕ∞} {F : E → E} {U M : Set E}
    {h r : ℝ} (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) (hM_comp : IsCompact M)
    (hM_c1 : HasC1Boundary M) (hMU : M ⊆ U) (hρ : 0 < h * r)
    (hinv : M = F '' M + closedBall (0 : E) (h * r))
    (huniq_near : ∀ z ∈ frontier M, ∃! y, y ∈ F '' M ∧ dist z y = infDist z (F '' M))
    (hexp : ∀ p ∈ outwardNormalBundle M, IsExposedBoundaryPair F M (h * r) p) :
    BijOn (discreteBoundaryMap F h r) (outwardNormalBundle M) (outwardNormalBundle M) := by
  refine ⟨fun p hp ↦ discreteBoundaryMap_mem_outwardNormalBundle_of_exposed hF hk hM_comp hM_c1 hMU
    hρ hinv (hexp p hp), fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq : discreteBoundaryMap F h r p₁ ∈ outwardNormalBundle M :=
      discreteBoundaryMap_mem_outwardNormalBundle_of_exposed hF hk hM_comp hM_c1 hMU hρ hinv
        (hexp p₁ hp₁)
    obtain ⟨_, _, hu⟩ := existsUnique_exposed_discreteBoundaryMap_eq hF hk hM_comp hM_c1 hMU hρ
      hinv hq (huniq_near _ hq.1)
    exact (hu p₁ ⟨hp₁, rfl, hexp p₁ hp₁⟩).trans (hu p₂ ⟨hp₂, heq.symm, hexp p₂ hp₂⟩).symm
  · obtain ⟨p, ⟨hp, hpq, _⟩, _⟩ := existsUnique_exposed_discreteBoundaryMap_eq hF hk hM_comp hM_c1
      hMU hρ hinv hq (huniq_near q.1 hq.1)
    exact ⟨p, hp, hpq⟩

/-- **Normal-bundle invariance** $\beta_{h, r}(N_1^+ \partial M) = N_1^+ \partial M$ when all
boundary points have unique nearest points in `F '' M` and all normal-bundle pairs are exposed. -/
theorem image_discreteBoundaryMap_outwardNormalBundle {k : ℕ∞} {F : E → E} {U M : Set E}
    {h r : ℝ} (hF : IsContDiffDiffeomorphOn k F U) (hk : 1 ≤ k) (hM_comp : IsCompact M)
    (hM_c1 : HasC1Boundary M) (hMU : M ⊆ U) (hρ : 0 < h * r)
    (hinv : M = F '' M + closedBall (0 : E) (h * r))
    (huniq_near : ∀ z ∈ frontier M, ∃! y, y ∈ F '' M ∧ dist z y = infDist z (F '' M))
    (hexp : ∀ p ∈ outwardNormalBundle M, IsExposedBoundaryPair F M (h * r) p) :
    discreteBoundaryMap F h r '' outwardNormalBundle M = outwardNormalBundle M :=
  (bijOn_discreteBoundaryMap_outwardNormalBundle hF hk hM_comp hM_c1 hMU hρ hinv huniq_near
    hexp).image_eq

end ExposedNormalPropagation

end Papers.arxiv_2608_02933
