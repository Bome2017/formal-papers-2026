module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Safe Control of Feedback-Interconnected Systems via Singular
   Perturbations", arXiv:2604.02132, https://arxiv.org/abs/2604.02132. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ODE.NagumoViability

/-!
# Control Barrier Function Preliminaries and Nagumo Forward Invariance

Foundational definitions, regular-value boundary geometry, Nagumo forward-invariance theory, and a
polynomial sharpness counterexample for Control Barrier Functions (CBFs) on Euclidean state
spaces (`arXiv:2604.02132`, Section II):

1. **Zero-superlevel sets, zero-level boundaries, and system safety**:
   `zeroSuperlevelSet`, `zeroLevelSet`, closure/interior/frontier relations, regular-value
   frontier and interior-closure equalities, `UniqueDiffOn`, and `IsSystemSafeWith`.
2. **Control barrier functions, Bouligand tangent cones, and forward invariance**:
   `cbfLieSup` (valued in `EReal` so empty input sets yield `⊥` and unbounded Lie derivatives
   yield `⊤`), `IsControlBarrierFunction`, Bouligand tangent-cone membership under nonvanishing
   boundary gradients, local and global forward invariance, and a polynomial sharpness
   counterexample (`not_isForwardInvariant_zeroSuperlevelSet_without_regularValue`).

## Main declarations

* `Papers.arxiv_2604_02132.zeroSuperlevelSet`, `Papers.arxiv_2604_02132.zeroLevelSet`,
  `Papers.arxiv_2604_02132.frontier_zeroSuperlevelSet_eq_zeroLevelSet_of_regular`,
  `Papers.arxiv_2604_02132.closure_interior_zeroSuperlevelSet_eq_of_regular`,
  `Papers.arxiv_2604_02132.uniqueDiffOn_zeroSuperlevelSet_of_regular`,
  `Papers.arxiv_2604_02132.IsSystemSafeWith`
* `Papers.arxiv_2604_02132.cbfLieSup`, `Papers.arxiv_2604_02132.IsControlBarrierFunction`,
  `Papers.arxiv_2604_02132.isControlBarrierFunction_of_policy`,
  `Papers.arxiv_2604_02132.mem_tangentConeAt_zeroSuperlevelSet`,
  `Papers.arxiv_2604_02132.mem_zeroSuperlevelSet_of_isLocalForwardODESol`,
  `Papers.arxiv_2604_02132.isForwardInvariant_zeroSuperlevelSet_of_cbf`,
  `Papers.arxiv_2604_02132.isSystemSafeWith_of_cbf`,
  `Papers.arxiv_2604_02132.not_isForwardInvariant_zeroSuperlevelSet_without_regularValue`

## Source correspondence

- Source file: `1st_sbm_cdc_cbf_timescale_.tex` (`arXiv:2604.02132`).
- Section II, `\eqref{eq:generic_system}`, `\label{def:zero_superlevel}` (lines 810–842):
  `zeroSuperlevelSet`, `zeroLevelSet`, boundary lemmas, and `IsSystemSafeWith`.
- Section II, `\label{lemma:cbf}` (lines 868–909): `cbfLieSup`,
  `IsControlBarrierFunction`, `mem_tangentConeAt_zeroSuperlevelSet`,
  `mem_zeroSuperlevelSet_of_isLocalForwardODESol`,
  `isForwardInvariant_zeroSuperlevelSet_of_cbf`, `isSystemSafeWith_of_cbf`, and
  `not_isForwardInvariant_zeroSuperlevelSet_without_regularValue`.

## Formalization Notes

- Statement discrepancy in `\label{lemma:cbf}` (lines 890–909): forward invariance of
  $\mathcal{C} = \{x \in \mathbb{R}^n \mid h(x) \ge 0\}$ under $\dot{x} = f(x, \pi(x))$ requires
  local Lipschitz regularity of $(x, u) \mapsto f(x, u)$ (standing in Section III via
  `\label{ass:lip}`) together with $\nabla h(x) \ne 0$ on
  $\partial\mathcal{C} = \{x \mid h(x) = 0\}$ (assumed in the cited Theorem 4 of Cohen, Molnar,
  and Ames, *Annual Reviews in Control* 57 (2024), 100947). Without $\nabla h \ne 0$ on
  $\{h = 0\}$, `not_isForwardInvariant_zeroSuperlevelSet_without_regularValue` exhibits a $C^1$
  polynomial counterexample with compact $\mathcal{C}$, nonempty interior, globally Lipschitz
  dynamics, constant policy, and linear $\mathcal{K}_\infty$ rate; the repaired theorem is
  `isForwardInvariant_zeroSuperlevelSet_of_cbf`.
-/

@[expose] public section

namespace Papers.arxiv_2604_02132

open Filter Function InnerProductSpace Metric ODE Set
open scoped NNReal RealInnerProductSpace Topology

/-! ## 1. Zero-Superlevel Sets, Boundaries, Regular-Value Geometry, and System Safety -/

section ZeroSuperlevel

variable {n m : ℕ}

/-- Zero-superlevel set `{x | 0 ≤ h x}` of a scalar barrier candidate `h`. -/
def zeroSuperlevelSet (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ h x}

/-- Zero-level set `{x | h x = 0}` of a scalar barrier candidate `h`. -/
def zeroLevelSet (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | h x = 0}

theorem zeroSuperlevelSet_def (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    zeroSuperlevelSet h = {x | 0 ≤ h x} := rfl
theorem zeroLevelSet_def (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    zeroLevelSet h = {x | h x = 0} := rfl

section ZeroSuperlevelAPI

variable {h : EuclideanSpace ℝ (Fin n) → ℝ}

@[simp, grind =] theorem mem_zeroSuperlevelSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroSuperlevelSet h ↔ 0 ≤ h x := Iff.rfl
@[simp, grind =] theorem mem_zeroLevelSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroLevelSet h ↔ h x = 0 := Iff.rfl

/-- Every zero-level point belongs to the zero-superlevel set. -/
@[simp] theorem zeroLevelSet_subset_zeroSuperlevelSet : zeroLevelSet h ⊆ zeroSuperlevelSet h :=
  fun _ hx ↦ (mem_zeroLevelSet_iff.mp hx).symm.le

/-- For continuous `h`, `zeroSuperlevelSet h` is closed. -/
theorem isClosed_zeroSuperlevelSet (hh : Continuous h) : IsClosed (zeroSuperlevelSet h) :=
  isClosed_Ici.preimage hh

/-- For continuous `h`, `zeroLevelSet h` is closed. -/
theorem isClosed_zeroLevelSet (hh : Continuous h) : IsClosed (zeroLevelSet h) :=
  isClosed_singleton.preimage hh

/-- For continuous `h`, `{x | 0 < h x}` lies in the interior of `zeroSuperlevelSet h`. -/
theorem strictPos_subset_interior_zeroSuperlevelSet (hh : Continuous h) :
    {x | 0 < h x} ⊆ interior (zeroSuperlevelSet h) :=
  interior_maximal (fun _ hx ↦ mem_zeroSuperlevelSet_iff.mpr (le_of_lt hx)) (isOpen_Ioi.preimage hh)

/-- For continuous `h`, `frontier (zeroSuperlevelSet h)` is contained in `zeroLevelSet h`. -/
theorem frontier_zeroSuperlevelSet_subset_zeroLevelSet (hh : Continuous h) :
    frontier (zeroSuperlevelSet h) ⊆ zeroLevelSet h := fun _ hx ↦
  mem_zeroLevelSet_iff.mpr <| le_antisymm
    (not_lt.mp fun hpos ↦ hx.2 (strictPos_subset_interior_zeroSuperlevelSet hh hpos))
    (mem_zeroSuperlevelSet_iff.mp ((isClosed_zeroSuperlevelSet hh).closure_eq ▸ hx.1))

private lemma hasDerivAt_ray_gradient {x w : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ h x) :
    HasDerivAt (fun t : ℝ ↦ h (x + t • w)) ⟪gradient h x, w⟫_ℝ 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hd0 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • w) := by simpa using hd.hasFDerivAt
  have hcomp := hd0.comp_hasDerivAt 0 hray
  rw [← inner_gradient_left] at hcomp; exact hcomp

private lemma eventually_pos_of_hasDerivAt_pos {φ : ℝ → ℝ} {d : ℝ} (h0 : φ 0 = 0)
    (hd : HasDerivAt φ d 0) (hpos : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ne_of_gt ht)
  filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t hst ht
  exact (div_pos_iff_of_pos_right (mem_Ioi.mp ht)).mp (by simpa [slope_def_field, h0] using hst)

/-- When `h` is $C^1$ and `gradient h x ≠ 0` at every `x ∈ zeroLevelSet h`, the topological
frontier of `zeroSuperlevelSet h` equals `zeroLevelSet h`. -/
theorem frontier_zeroSuperlevelSet_eq_zeroLevelSet_of_regular (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0) :
    frontier (zeroSuperlevelSet h) = zeroLevelSet h := by
  refine Subset.antisymm (frontier_zeroSuperlevelSet_subset_zeroLevelSet hh.continuous) fun x hx ↦
    ⟨subset_closure (zeroLevelSet_subset_zeroSuperlevelSet hx), fun hx_int ↦ ?_⟩
  set g := gradient h x
  have hd : HasDerivAt (fun t : ℝ ↦ -(h (x + t • (-g)))) (‖g‖ ^ 2) 0 :=
    (hasDerivAt_ray_gradient (hh.differentiable one_ne_zero x) (w := -g)).neg.congr_deriv <| by
      rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (x + t • (-g)) < 0 := by
    filter_upwards [eventually_pos_of_hasDerivAt_pos (by simp [mem_zeroLevelSet_iff.mp hx]) hd
      (sq_pos_of_pos (norm_pos_iff.mpr (hreg x hx)))] with _ ht; linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • (-g)) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnhds : zeroSuperlevelSet h ∈ 𝓝 (x + (0 : ℝ) • (-g)) := by
    simpa using mem_interior_iff_mem_nhds.mp hx_int
  rcases (hneg.and ((hcont.eventually hnhds).filter_mono nhdsWithin_le_nhds)).exists with
    ⟨_, hlt, hge⟩
  exact not_le_of_gt hlt (mem_zeroSuperlevelSet_iff.mp hge)

/-- When `h` is $C^1$ and `gradient h x ≠ 0` at every `x ∈ zeroLevelSet h`, the closure of the
interior of `zeroSuperlevelSet h` equals `zeroSuperlevelSet h`. -/
theorem closure_interior_zeroSuperlevelSet_eq_of_regular (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0) :
    closure (interior (zeroSuperlevelSet h)) = zeroSuperlevelSet h := by
  refine Subset.antisymm
    ((closure_mono interior_subset).trans (isClosed_zeroSuperlevelSet hh.continuous).closure_eq.le)
    fun x hx ↦ ?_
  rcases (mem_zeroSuperlevelSet_iff.mp hx).eq_or_lt with hx0 | hpos
  · have hzl : x ∈ zeroLevelSet h := mem_zeroLevelSet_iff.mpr hx0.symm
    set g := gradient h x
    have hd : HasDerivAt (fun t : ℝ ↦ h (x + t • g)) (‖g‖ ^ 2) 0 :=
      (hasDerivAt_ray_gradient (hh.differentiable one_ne_zero x) (w := g)).congr_deriv
        (real_inner_self_eq_norm_sq g)
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • g ∈ interior (zeroSuperlevelSet h) := by
      filter_upwards [eventually_pos_of_hasDerivAt_pos (by simp [hx0.symm]) hd
        (sq_pos_of_pos (norm_pos_iff.mpr (hreg x hzl)))] with _ ht
      exact strictPos_subset_interior_zeroSuperlevelSet hh.continuous ht
    have hc : ContinuousAt (fun t : ℝ ↦ x + t • g) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have htend : Tendsto (fun t : ℝ ↦ x + t • g) (𝓝[>] 0) (𝓝 (x + (0 : ℝ) • g)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_smul, add_zero] at htend
    exact mem_closure_of_tendsto htend hpos_ev
  · exact subset_closure (strictPos_subset_interior_zeroSuperlevelSet hh.continuous hpos)

end ZeroSuperlevelAPI

/-- Closed-loop safety of $\dot{x} = f(x, u)$ with input constraint `Uset` and state safe set `Sx`
under feedback policy `π`: `π` maps `Sx` into `Uset` and `Sx` contains a forward-invariant subset
for $\dot{x} = f(x, \pi(x))$. -/
def IsSystemSafeWith
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (Sx : Set (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  MapsTo π Sx Uset ∧ ∃ C ⊆ Sx, IsForwardInvariant (fun x ↦ f x (π x)) C

theorem isSystemSafeWith_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (Sx : Set (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsSystemSafeWith f Uset Sx π =
      (MapsTo π Sx Uset ∧ ∃ C ⊆ Sx, IsForwardInvariant (fun x ↦ f x (π x)) C) := rfl

@[grind =] theorem isSystemSafeWith_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Uset : Set (EuclideanSpace ℝ (Fin m))} {Sx : Set (EuclideanSpace ℝ (Fin n))}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsSystemSafeWith f Uset Sx π ↔
      MapsTo π Sx Uset ∧ ∃ C ⊆ Sx, IsForwardInvariant (fun x ↦ f x (π x)) C := Iff.rfl

end ZeroSuperlevel

/-! ## 2. Control Barrier Functions, Bouligand Tangent Cones, and Forward Invariance -/

section ControlBarrier

variable {n m : ℕ}

/-- Extended-real supremum `⨆ u ∈ Uset, (⟪gradient h x, f x u⟫_ℝ : EReal)` of the Lie derivative of
`h` along `f x u` over admissible controls `u ∈ Uset`. -/
noncomputable def cbfLieSup (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨆ u ∈ Uset, (⟪gradient h x, f x u⟫_ℝ : EReal)

/-- Control Barrier Function (CBF) predicate for $\dot{x} = f(x, u)$ with input set `Uset` on
`zeroSuperlevelSet h`. -/
def IsControlBarrierFunction
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ α : ℝ → ℝ, IsClassKInf α ∧
    ∀ x ∈ zeroSuperlevelSet h, (-α (h x) : EReal) ≤ cbfLieSup h f Uset x

theorem cbfLieSup_def (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) :
    cbfLieSup h f Uset x = ⨆ u ∈ Uset, (⟪gradient h x, f x u⟫_ℝ : EReal) := rfl

theorem isControlBarrierFunction_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Uset : Set (EuclideanSpace ℝ (Fin m))) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsControlBarrierFunction f Uset h = (ContDiff ℝ 1 h ∧ ∃ α : ℝ → ℝ, IsClassKInf α ∧
      ∀ x ∈ zeroSuperlevelSet h, (-α (h x) : EReal) ≤ cbfLieSup h f Uset x) := rfl

@[simp, grind =] theorem cbfLieSup_empty (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : cbfLieSup h f ∅ x = ⊥ := by simp [cbfLieSup_def]

section ControlBarrierAPI

variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Sx : Set (EuclideanSpace ℝ (Fin n))}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {α : ℝ → ℝ}

@[grind =] theorem isControlBarrierFunction_iff :
    IsControlBarrierFunction f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ α : ℝ → ℝ, IsClassKInf α ∧
      ∀ x ∈ zeroSuperlevelSet h, (-α (h x) : EReal) ≤ cbfLieSup h f Uset x := Iff.rfl

/-- When `Uset` is nonempty and `u ↦ ⟪gradient h x, f x u⟫_ℝ` is bounded above on `Uset`,
`cbfLieSup` coincides with the coerced real supremum `sSup`. -/
theorem cbfLieSup_eq_coe_sSup {x : EuclideanSpace ℝ (Fin n)} (hU : Uset.Nonempty)
    (hbdd : BddAbove ((fun u ↦ ⟪gradient h x, f x u⟫_ℝ) '' Uset)) :
    cbfLieSup h f Uset x = ((sSup ((fun u ↦ ⟪gradient h x, f x u⟫_ℝ) '' Uset) : ℝ) : EReal) := by
  set S : Set ℝ := (fun u ↦ ⟪gradient h x, f x u⟫_ℝ) '' Uset
  have hle : cbfLieSup h f Uset x ≤ ((sSup S : ℝ) : EReal) :=
    iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd (mem_image_of_mem _ hu))
  rcases hU with ⟨u₀, hu₀⟩
  have hbot : ⊥ < cbfLieSup h f Uset x :=
    lt_of_lt_of_le (EReal.bot_lt_coe _) (le_biSup (fun u ↦ (⟪gradient h x, f x u⟫_ℝ : EReal)) hu₀)
  have htop : cbfLieSup h f Uset x < ⊤ := lt_of_le_of_lt hle (EReal.coe_lt_top _)
  set c : ℝ := (cbfLieSup h f Uset x).toReal
  have hc : (c : EReal) = cbfLieSup h f Uset x := EReal.coe_toReal htop.ne hbot.ne'
  have hge : sSup S ≤ c := csSup_le ⟨_, mem_image_of_mem _ hu₀⟩ (by
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hc ▸ le_biSup (fun v ↦ (⟪gradient h x, f x v⟫_ℝ : EReal)) hu))
  exact le_antisymm hle (hc ▸ EReal.coe_le_coe_iff.mpr hge)

/-- Real `sSup` bridge for the CBF Lie-derivative inequality when `Uset` is nonempty and bounded
above in the Lie derivative at `x`. -/
theorem coe_le_cbfLieSup_iff_le_sSup {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hU : Uset.Nonempty)
    (hbdd : BddAbove ((fun u ↦ ⟪gradient h x, f x u⟫_ℝ) '' Uset)) :
    (r : EReal) ≤ cbfLieSup h f Uset x ↔ r ≤ sSup ((fun u ↦ ⟪gradient h x, f x u⟫_ℝ) '' Uset) := by
  rw [cbfLieSup_eq_coe_sSup hU hbdd, EReal.coe_le_coe_iff]

/-- Every CBF on a nonempty zero-superlevel set forces `Uset` to be nonempty. -/
theorem IsControlBarrierFunction.nonempty_input_of_nonempty
    (hcbf : IsControlBarrierFunction f Uset h) (hne : (zeroSuperlevelSet h).Nonempty) :
    Uset.Nonempty := by
  rcases hne with ⟨x, hx⟩; rcases hcbf.2 with ⟨α, _, hlie⟩
  by_contra hempty
  have hbot := hlie x hx
  rw [not_nonempty_iff_eq_empty.mp hempty, cbfLieSup_empty, le_bot_iff] at hbot
  exact EReal.coe_ne_bot _ hbot

/-- Any feedback policy `π` mapping `zeroSuperlevelSet h` into `Uset` and satisfying
`-α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ` on `zeroSuperlevelSet h` certifies
`IsControlBarrierFunction f Uset h`. -/
theorem isControlBarrierFunction_of_policy (hh : ContDiff ℝ 1 h) (hα : IsClassKInf α)
    (hπ : MapsTo π (zeroSuperlevelSet h) Uset)
    (hlie : ∀ x ∈ zeroSuperlevelSet h, -α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ) :
    IsControlBarrierFunction f Uset h :=
  ⟨hh, α, hα, fun x hx ↦ (EReal.coe_le_coe_iff.mpr (hlie x hx)).trans
    (le_biSup (fun u ↦ (⟪gradient h x, f x u⟫_ℝ : EReal)) (hπ hx))⟩

/-- Pointwise Bouligand tangent-cone membership at a regular zero-level boundary point. -/
theorem mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet
    {x w : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ h x) (hx : x ∈ zeroLevelSet h)
    (hreg : gradient h x ≠ 0) (hlie : 0 ≤ ⟪gradient h x, w⟫_ℝ) :
    w ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x := by
  set g := gradient h x
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hreg)
  have hpert : ∀ ε : ℝ, 0 < ε → w + ε • g ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x := by
    intro ε hε
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (w + ε • g)
    have hγ_deriv : HasDerivAt γ (w + ε • g) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (w + ε • g)).const_add x
    have hd_pos : 0 < ⟪g, w + ε • g⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; nlinarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp <|
      eventually_pos_of_hasDerivAt_pos (by simp [mem_zeroLevelSet_iff.mp hx])
        (hasDerivAt_ray_gradient hd (w := w + ε • g)) hd_pos
    have hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ zeroSuperlevelSet h := by
      filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ)] with t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · exact mem_zeroSuperlevelSet_iff.mpr (by simp [γ, mem_zeroLevelSet_iff.mp hx])
      · have hdist : t ∈ ball (0 : ℝ) δ := by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht.2
        exact mem_zeroSuperlevelSet_iff.mpr (le_of_lt (hball ⟨hdist, ht_pos⟩))
    exact hasDerivWithinAt_mem_tangentConeAt (by simp [γ]) hγ_deriv.hasDerivWithinAt hmem
  have htend : Tendsto (fun k : ℕ ↦ w + ((1 : ℝ) / (k + 1 : ℝ)) • g) atTop (𝓝 (w + (0 : ℝ) • g)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const g)
  rw [zero_smul, add_zero] at htend
  exact (isClosed_tangentConeAt (zeroSuperlevelSet h) x).mem_of_tendsto htend
    (.of_forall fun _ ↦ hpert _ (by positivity))

/-- Bouligand tangent-cone membership on `zeroSuperlevelSet h` under continuity, differentiability
on `zeroLevelSet h`, nonvanishing boundary gradient, and nonnegative boundary Lie derivative. -/
theorem mem_tangentConeAt_zeroSuperlevelSet_of_differentiableAt (hh_cont : Continuous h)
    (hh_diff : ∀ x ∈ zeroLevelSet h, DifferentiableAt ℝ h x)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0)
    (hlie : ∀ x ∈ zeroLevelSet h, 0 ≤ ⟪gradient h x, v x⟫_ℝ) :
    ∀ x ∈ zeroSuperlevelSet h, v x ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x := fun x hx ↦ by
  rcases (mem_zeroSuperlevelSet_iff.mp hx).eq_or_lt with hx0 | hpos
  · have hzl : x ∈ zeroLevelSet h := mem_zeroLevelSet_iff.mpr hx0.symm
    exact mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet
      (hh_diff x hzl) hzl (hreg x hzl) (hlie x hzl)
  · rw [tangentConeAt_eq_univ_of_mem_interior
      (strictPos_subset_interior_zeroSuperlevelSet hh_cont hpos)]
    exact mem_univ _

/-- Bouligand tangent-cone membership on `zeroSuperlevelSet h` under nonvanishing boundary
gradient and nonnegative boundary Lie derivative. -/
theorem mem_tangentConeAt_zeroSuperlevelSet (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0)
    (hlie : ∀ x ∈ zeroLevelSet h, 0 ≤ ⟪gradient h x, v x⟫_ℝ) :
    ∀ x ∈ zeroSuperlevelSet h, v x ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x :=
  mem_tangentConeAt_zeroSuperlevelSet_of_differentiableAt hh.continuous
    (fun x _ ↦ hh.differentiable one_ne_zero x) hreg hlie

/-- When `h` is $C^1$ and `gradient h x ≠ 0` on `zeroLevelSet h`, `zeroSuperlevelSet h`
satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_zeroSuperlevelSet_of_regular (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0) :
    UniqueDiffOn ℝ (zeroSuperlevelSet h) := fun x hx ↦ by
  rw [uniqueDiffWithinAt_iff]; refine ⟨?_, subset_closure hx⟩
  suffices huniv : (Submodule.span ℝ (tangentConeAt ℝ (zeroSuperlevelSet h) x) :
      Set (EuclideanSpace ℝ (Fin n))) = univ by rw [huniv]; exact dense_univ
  ext w; simp only [SetLike.mem_coe, mem_univ, iff_true]
  rcases (mem_zeroSuperlevelSet_iff.mp hx).eq_or_lt with hx0 | hpos
  · have hzl : x ∈ zeroLevelSet h := mem_zeroLevelSet_iff.mpr hx0.symm
    rcases le_total 0 ⟪gradient h x, w⟫_ℝ with hw | hw
    · exact Submodule.subset_span <| tangentConeAt_mono_field <|
        mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet
          (hh.differentiable one_ne_zero x) hzl (hreg x hzl) hw
    · have hneg : -w ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x :=
        mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet
          (hh.differentiable one_ne_zero x) hzl (hreg x hzl) (by rw [inner_neg_right]; linarith)
      simpa using neg_mem (Submodule.subset_span (tangentConeAt_mono_field hneg))
  · exact Submodule.subset_span <| tangentConeAt_mono_field <| by
      rw [tangentConeAt_eq_univ_of_mem_interior
        (strictPos_subset_interior_zeroSuperlevelSet hh.continuous hpos)]; exact mem_univ _

private lemma exists_radial_cutoff_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {w₀ : E → E} (hw₀ : LocallyLipschitz w₀) (R : ℝ) :
    ∃ (φ : E → ℝ) (L : ℝ≥0), (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y, ‖y‖ ≤ R → φ y = 1) ∧
      LipschitzWith L (fun y ↦ φ y • w₀ y) := by
  let φ : E → ℝ := fun y ↦ max 0 (min 1 (R + 1 - ‖y‖))
  have hφ_bounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_one : ∀ y, ‖y‖ ≤ R → φ y = 1 := fun y hy ↦ by
    simp [φ, min_eq_left (by linarith : 1 ≤ R + 1 - ‖y‖)]
  have hφ_zero : ∀ y, R + 1 ≤ ‖y‖ → φ y = 0 := fun y hy ↦
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hnorm_lip : LipschitzWith 1 (fun y : E ↦ ‖y‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hφ_lip : LipschitzWith 1 φ := by
    have hsub : LipschitzWith 1 (fun y : E ↦ R + 1 - ‖y‖) := by
      simpa using (LipschitzWith.const (R + 1)).sub hnorm_lip
    simpa [φ] using (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min hsub)
  have hK_comp : IsCompact (closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  obtain ⟨Lv, hLv⟩ := hw₀.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨M, hM_raw⟩ := (hK_comp.image_of_continuousOn hLv.continuousOn.norm).bddAbove
  let M₀ : ℝ := max M 0
  have hM : ∀ y ∈ closedBall (0 : E) (R + 1), ‖w₀ y‖ ≤ M₀ := fun y hy ↦
    (hM_raw ⟨y, hy, rfl⟩).trans (le_max_left M 0)
  let L : ℝ≥0 := Real.toNNReal M₀ + Lv
  have hL_coe : (L : ℝ) = M₀ + Lv := by
    change (Real.toNNReal M₀ : ℝ) + (Lv : ℝ) = M₀ + (Lv : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right M 0)]
  have hout : ∀ x y, x ∈ closedBall (0 : E) (R + 1) → y ∉ closedBall (0 : E) (R + 1) →
      ‖φ x • w₀ x - φ y • w₀ y‖ ≤ (L : ℝ) * dist x y := fun x y hx hy ↦ by
    have hy_gt : R + 1 ≤ ‖y‖ :=
      le_of_lt (not_le.mp fun hle ↦ hy (mem_closedBall_zero_iff.mpr hle))
    have hφy : φ y = 0 := hφ_zero y hy_gt
    have hφx : φ x ≤ dist x y := by
      have h0 : |φ x - φ y| ≤ dist x y := by simpa [Real.dist_eq] using hφ_lip.dist_le_mul x y
      rwa [hφy, sub_zero, abs_of_nonneg (hφ_bounds x).1] at h0
    rw [hφy, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hφ_bounds x).1, hL_coe, add_mul]
    have h1 : φ x * ‖w₀ x‖ ≤ M₀ * dist x y :=
      (mul_le_mul hφx (hM x hx) (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
    nlinarith [Lv.coe_nonneg, dist_nonneg (x := x) (y := y)]
  refine ⟨φ, L, hφ_bounds, hφ_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm]
  by_cases hx : x ∈ closedBall (0 : E) (R + 1)
  · by_cases hy : y ∈ closedBall (0 : E) (R + 1)
    · have hφ_dist : |φ x - φ y| ≤ dist x y := by simpa [Real.dist_eq] using hφ_lip.dist_le_mul x y
      have hsplit : φ x • w₀ x - φ y • w₀ y = (φ x - φ y) • w₀ x + φ y • (w₀ x - w₀ y) := by
        rw [sub_smul, smul_sub]; abel
      have htri := hsplit ▸ norm_add_le ((φ x - φ y) • w₀ x) (φ y • (w₀ x - w₀ y))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hφ_bounds y).1] at htri
      have h1 : |φ x - φ y| * ‖w₀ x‖ ≤ M₀ * dist x y :=
        (mul_le_mul hφ_dist (hM x hx) (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
      have hvy : ‖w₀ x - w₀ y‖ ≤ (Lv : ℝ) * dist x y := by
        simpa [dist_eq_norm] using hLv.dist_le_mul x hx y hy
      have h2 : φ y * ‖w₀ x - w₀ y‖ ≤ (Lv : ℝ) * dist x y :=
        (mul_le_mul (hφ_bounds y).2 hvy (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [hL_coe, add_mul]; linarith
    · exact hout x y hx hy
  · by_cases hy : y ∈ closedBall (0 : E) (R + 1)
    · simpa [norm_sub_rev, dist_comm] using hout y x hy hx
    · have hx0 := hφ_zero x (le_of_lt (not_le.mp fun hle ↦ hx (mem_closedBall_zero_iff.mpr hle)))
      have hy0 := hφ_zero y (le_of_lt (not_le.mp fun hle ↦ hy (mem_closedBall_zero_iff.mpr hle)))
      simp only [hx0, hy0, zero_smul, sub_self, norm_zero]
      positivity

/-- Local `[0, T]` forward invariance of `zeroSuperlevelSet h` for a continuous barrier `h`
differentiable on `zeroLevelSet h` and a locally Lipschitz autonomous vector field `v` satisfying
`0 ≤ ⟪gradient h x, v x⟫_ℝ` on `zeroLevelSet h` under nonvanishing boundary gradient. -/
theorem mem_zeroSuperlevelSet_of_isLocalForwardODESol_differentiableAt_lie_nonneg
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh_cont : Continuous h) (hh_diff : ∀ y ∈ zeroLevelSet h, DifferentiableAt ℝ h y)
    (hv : LocallyLipschitz v)
    (hreg : ∀ y ∈ zeroLevelSet h, gradient h y ≠ 0)
    (hlie : ∀ y ∈ zeroLevelSet h, 0 ≤ ⟪gradient h y, v y⟫_ℝ)
    (hx₀ : x₀ ∈ zeroSuperlevelSet h) (hx : IsLocalForwardODESol v univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ zeroSuperlevelSet h := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hx.continuousOn).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hx_norm : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hR₀ ⟨t, ht, rfl⟩)).trans (le_max_left R₀ 0)
  obtain ⟨φ, L, hφ_bounds, hφ_one, hw_lip⟩ := exists_radial_cutoff_lipschitz hv R
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ φ y • v y
  have htan_v :=
    mem_tangentConeAt_zeroSuperlevelSet_of_differentiableAt hh_cont hh_diff hreg hlie
  have htan_w : ∀ y ∈ zeroSuperlevelSet h, w y ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) y := by
    intro y hy
    let c : ℝ≥0 := Real.toNNReal (φ y)
    have hc : c • v y = w y := by rw [NNReal.smul_def, Real.coe_toNNReal _ (hφ_bounds y).1]
    exact hc ▸ smul_mem_tangentConeAt (htan_v y hy) c
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ TauCeti.flowOfLipschitz w hw_lip t x₀
  have hγ0 : γ 0 = x₀ := Flow.map_zero_apply _ x₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w (γ t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hw_lip x₀
  have hx_w : IsLocalForwardODESol w univ x₀ T x :=
    ⟨hx.nonneg, hx.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      have heq : w (x t) = v (x t) := by dsimp [w]; rw [hφ_one (x t) (hx_norm t ht), one_smul]
      rw [heq]; exact hx.hasDerivWithinAt ht⟩
  have hγ_w : IsLocalForwardODESol w univ x₀ T γ :=
    ⟨hx.nonneg, hγ0, fun _ _ ↦ mem_univ _, fun t _ ↦ (hγ_deriv t).hasDerivWithinAt⟩
  have heq : EqOn x γ (Icc 0 T) :=
    eqOn_Icc_of_locallyLipschitzOn hw_lip.locallyLipschitz.locallyLipschitzOn hx_w hγ_w
  have hγ_mem : ∀ t ∈ Icc 0 T, γ t ∈ zeroSuperlevelSet h :=
    nagumo_viability (isClosed_zeroSuperlevelSet hh_cont) hw_lip htan_w
      (hγ0.symm ▸ hx₀) (fun t _ ↦ hγ_deriv t)
  exact fun t ht ↦ heq ht ▸ hγ_mem t ht

/-- Local `[0, T]` forward invariance of `zeroSuperlevelSet h` for any locally Lipschitz
autonomous vector field `v` satisfying `0 ≤ ⟪gradient h x, v x⟫_ℝ` on `zeroLevelSet h` under
nonvanishing boundary gradient. -/
theorem mem_zeroSuperlevelSet_of_isLocalForwardODESol_lie_nonneg
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h) (hv : LocallyLipschitz v)
    (hreg : ∀ y ∈ zeroLevelSet h, gradient h y ≠ 0)
    (hlie : ∀ y ∈ zeroLevelSet h, 0 ≤ ⟪gradient h y, v y⟫_ℝ)
    (hx₀ : x₀ ∈ zeroSuperlevelSet h) (hx : IsLocalForwardODESol v univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ zeroSuperlevelSet h :=
  mem_zeroSuperlevelSet_of_isLocalForwardODESol_differentiableAt_lie_nonneg hh.continuous
    (fun y _ ↦ hh.differentiable one_ne_zero y) hv hreg hlie hx₀ hx

/-- Local `[0, T]` forward invariance of `zeroSuperlevelSet h` under a locally Lipschitz
feedback policy `π` satisfying `-α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ` on `zeroSuperlevelSet h`. -/
theorem mem_zeroSuperlevelSet_of_isLocalForwardODESol
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (Function.uncurry f))
    (hπ : LocallyLipschitz π) (hα : IsClassKInf α)
    (hreg : ∀ y ∈ zeroLevelSet h, gradient h y ≠ 0)
    (hlie : ∀ y ∈ zeroSuperlevelSet h, -α (h y) ≤ ⟪gradient h y, f y (π y)⟫_ℝ)
    (hx₀ : x₀ ∈ zeroSuperlevelSet h)
    (hx : IsLocalForwardODESol (fun y ↦ f y (π y)) univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ zeroSuperlevelSet h := by
  have hv : LocallyLipschitz (fun y ↦ f y (π y)) := by
    change LocallyLipschitz (Function.uncurry f ∘ fun y ↦ (y, π y))
    exact hf.comp (LipschitzWith.id.locallyLipschitz.prodMk hπ)
  refine mem_zeroSuperlevelSet_of_isLocalForwardODESol_lie_nonneg hh hv hreg (fun y hy ↦ ?_) hx₀ hx
  have h0 : -α (h y) = 0 := by rw [mem_zeroLevelSet_iff.mp hy, hα.isClassK.map_zero, neg_zero]
  exact h0 ▸ hlie y (zeroLevelSet_subset_zeroSuperlevelSet hy)

/-- Global forward invariance of `zeroSuperlevelSet h` for a continuous barrier `h`
differentiable on `zeroLevelSet h` and a locally Lipschitz autonomous vector field `v` satisfying
`0 ≤ ⟪gradient h x, v x⟫_ℝ` on `zeroLevelSet h` under nonvanishing boundary gradient. -/
theorem isForwardInvariant_zeroSuperlevelSet_of_differentiableAt_lie_nonneg
    (hh_cont : Continuous h) (hh_diff : ∀ x ∈ zeroLevelSet h, DifferentiableAt ℝ h x)
    (hv : LocallyLipschitz v) (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0)
    (hlie : ∀ x ∈ zeroLevelSet h, 0 ≤ ⟪gradient h x, v x⟫_ℝ) :
    IsForwardInvariant v (zeroSuperlevelSet h) :=
  isForwardInvariant_iff.mpr fun _ hx₀ _ hx t ht ↦
    mem_zeroSuperlevelSet_of_isLocalForwardODESol_differentiableAt_lie_nonneg hh_cont hh_diff
      hv hreg hlie hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Global forward invariance of `zeroSuperlevelSet h` for any locally Lipschitz autonomous
vector field `v` satisfying `0 ≤ ⟪gradient h x, v x⟫_ℝ` on `zeroLevelSet h` under nonvanishing
boundary gradient. -/
theorem isForwardInvariant_zeroSuperlevelSet_of_lie_nonneg (hh : ContDiff ℝ 1 h)
    (hv : LocallyLipschitz v) (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0)
    (hlie : ∀ x ∈ zeroLevelSet h, 0 ≤ ⟪gradient h x, v x⟫_ℝ) :
    IsForwardInvariant v (zeroSuperlevelSet h) :=
  isForwardInvariant_zeroSuperlevelSet_of_differentiableAt_lie_nonneg hh.continuous
    (fun x _ ↦ hh.differentiable one_ne_zero x) hv hreg hlie

/-- Closed-loop forward invariance of `zeroSuperlevelSet h` under a locally Lipschitz feedback
controller `π` satisfying `-α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ` on `zeroSuperlevelSet h`,
provided `(x, u) ↦ f x u` is locally Lipschitz and `gradient h` does not vanish on
`zeroLevelSet h`. -/
theorem isForwardInvariant_zeroSuperlevelSet_of_cbf (hh : ContDiff ℝ 1 h)
    (hf : LocallyLipschitz (Function.uncurry f)) (hπ : LocallyLipschitz π) (hα : IsClassKInf α)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0)
    (hlie : ∀ x ∈ zeroSuperlevelSet h, -α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ) :
    IsForwardInvariant (fun x ↦ f x (π x)) (zeroSuperlevelSet h) :=
  isForwardInvariant_iff.mpr fun _ hx₀ _ hx t ht ↦
    mem_zeroSuperlevelSet_of_isLocalForwardODESol hh hf hπ hα hreg hlie hx₀
      (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Under `MapsTo π univ Uset` and `zeroSuperlevelSet h ⊆ Sx`, a locally Lipschitz CBF feedback
policy certifies both `IsControlBarrierFunction f Uset h` and `IsSystemSafeWith f Uset Sx π`
with forward-invariant witness `zeroSuperlevelSet h`. -/
theorem isSystemSafeWith_of_cbf (hh : ContDiff ℝ 1 h)
    (hf : LocallyLipschitz (Function.uncurry f)) (hπ : LocallyLipschitz π)
    (hπU : MapsTo π univ Uset) (hsub : zeroSuperlevelSet h ⊆ Sx) (hα : IsClassKInf α)
    (hreg : ∀ x ∈ zeroLevelSet h, gradient h x ≠ 0)
    (hlie : ∀ x ∈ zeroSuperlevelSet h, -α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ) :
    IsControlBarrierFunction f Uset h ∧ IsSystemSafeWith f Uset Sx π :=
  ⟨isControlBarrierFunction_of_policy hh hα (hπU.mono_left (subset_univ _)) hlie,
    isSystemSafeWith_iff.mpr ⟨hπU.mono_left (subset_univ _), zeroSuperlevelSet h, hsub,
      isForwardInvariant_zeroSuperlevelSet_of_cbf hh hf hπ hα hreg hlie⟩⟩

end ControlBarrierAPI

/-! ### Sharpness Counterexample Without Nonvanishing Boundary Gradient -/

/-- Without the regular-value hypothesis `∀ x ∈ zeroLevelSet h, gradient h x ≠ 0`, CBF forward
invariance fails even for a polynomial $C^1$ barrier `h` on `EuclideanSpace ℝ (Fin 1)` with compact
`zeroSuperlevelSet h` and nonempty interior, globally Lipschitz dynamics `f`, constant policy `π`,
and globally Lipschitz class-$\mathcal{K}_\infty$ function `α`. -/
theorem not_isForwardInvariant_zeroSuperlevelSet_without_regularValue :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2 * (x 0 - 1) * (x 0 - 2)
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ EuclideanSpace.single 0 (3 / 2 - x 0)
    let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let α : ℝ → ℝ := fun r ↦ 20 * r
    ContDiff ℝ 1 h ∧ IsCompact (zeroSuperlevelSet h) ∧ (interior (zeroSuperlevelSet h)).Nonempty ∧
      LipschitzWith 1 (Function.uncurry f) ∧ LocallyLipschitz (Function.uncurry f) ∧
      LipschitzWith 0 π ∧ LocallyLipschitz π ∧ IsClassKInf α ∧ LipschitzWith 20 α ∧
      IsControlBarrierFunction f univ h ∧
      (∀ x ∈ zeroSuperlevelSet h, -α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ) ∧
      ¬ IsForwardInvariant (fun x ↦ f x (π x)) (zeroSuperlevelSet h) := by
  intro h f π α
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hh_eq : h = fun x ↦ -(proj0 x) ^ 2 * (proj0 x - 1) * (proj0 x - 2) := rfl
  have hh_cd : ContDiff ℝ 1 h := by
    rw [hh_eq]
    exact (((proj0.contDiff.pow 2).neg).mul (proj0.contDiff.sub contDiff_const)).mul
      (proj0.contDiff.sub contDiff_const)
  have hh_comp : IsCompact (zeroSuperlevelSet h) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_zeroSuperlevelSet hh_cd.continuous) ?_
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset
      fun x hx ↦ mem_closedBall_zero_iff.mpr ?_
    have h0 : 0 ≤ -(x 0) ^ 2 * (x 0 - 1) * (x 0 - 2) := mem_zeroSuperlevelSet_iff.mp hx
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    by_cases hs : x 0 = 0
    · simp [hs]
    · have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hs
      have hprod : (x 0 - 1) * (x 0 - 2) ≤ 0 := by nlinarith
      have hge1 : 1 ≤ x 0 := by by_contra hlt; have : x 0 < 1 := not_le.mp hlt; nlinarith
      have hle2 : x 0 ≤ 2 := by by_contra hgt; have : 2 < x 0 := not_le.mp hgt; nlinarith
      rw [abs_of_nonneg (by linarith)]; exact hle2
  have hh_int : (interior (zeroSuperlevelSet h)).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (3 / 2 : ℝ),
      strictPos_subset_interior_zeroSuperlevelSet hh_cd.continuous ?_⟩
    change 0 < -((EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)) 0) ^ 2 *
      ((EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)) 0 - 1) *
      ((EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)) 0 - 2)
    simp only [PiLp.single_eq_same]; norm_num
  have hf_lip : LipschitzWith 1 (Function.uncurry f) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    change ‖f p.1 p.2 - f q.1 q.2‖ ≤ (1 : ℝ≥0) * dist p q
    simp only [NNReal.coe_one, one_mul, f, dist_eq_norm]
    have hsub : EuclideanSpace.single (0 : Fin 1) (3 / 2 - p.1 0) -
        EuclideanSpace.single (0 : Fin 1) (3 / 2 - q.1 0) =
        EuclideanSpace.single (0 : Fin 1) (q.1 0 - p.1 0) := by ext i; fin_cases i; simp
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs, abs_sub_comm]
    have hcoord : |p.1 0 - q.1 0| ≤ ‖p.1 - q.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.1 - q.1) 0
    exact hcoord.trans (le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖)
  have hπ_lip : LipschitzWith 0 π := by simp [π]
  have hα_k : IsClassKInf α := isClassKInf_mul_left (by norm_num : (0 : ℝ) < 20)
  have hα_lip : LipschitzWith 20 α := LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
    simp only [α, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_ofNat]; norm_num
  have hlie : ∀ x ∈ zeroSuperlevelSet h, -α (h x) ≤ ⟪gradient h x, f x (π x)⟫_ℝ := by
    intro x hx
    let φ : ℝ → ℝ := fun s ↦ -s ^ 2 * (s - 1) * (s - 2)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-4 * s ^ 3 + 9 * s ^ 2 - 4 * s) s := fun s ↦ by
      have hp : φ = fun r ↦ -r ^ 4 + 3 * r ^ 3 - 2 * r ^ 2 := by ext r; dsimp [φ]; ring
      rw [hp]
      convert ((((hasDerivAt_pow 4 s).neg).add ((hasDerivAt_pow 3 s).const_mul 3)).sub
        ((hasDerivAt_pow 2 s).const_mul 2)) using 1; ring
    have hfderiv : HasFDerivAt h ((-4 * (x 0) ^ 3 + 9 * (x 0) ^ 2 - 4 * (x 0)) • proj0) x := by
      have hcomp : h = φ ∘ proj0 := rfl
      rw [hcomp]; exact (hφ_deriv (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt
    rw [inner_gradient_left, hfderiv.fderiv]
    simp only [smul_apply, proj0, EuclideanSpace.proj, PiLp.proj_apply, f, PiLp.single_eq_same,
      smul_eq_mul, α, h]
    set s : ℝ := x 0
    have hs0 : 0 ≤ -s ^ 2 * (s - 1) * (s - 2) := mem_zeroSuperlevelSet_iff.mp hx
    by_cases hsz : s = 0
    · simp [hsz]
    · have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hsz
      have hprod : (s - 1) * (s - 2) ≤ 0 := by nlinarith
      have hs1 : 1 ≤ s := by by_contra hlt; have : s < 1 := not_le.mp hlt; nlinarith
      have hs2 : s ≤ 2 := by by_contra hgt; have : 2 < s := not_le.mp hgt; nlinarith
      have hid : (-4 * s ^ 3 + 9 * s ^ 2 - 4 * s) * (3 / 2 - s) -
          (-(20 * (-s ^ 2 * (s - 1) * (s - 2)))) =
          2 * s ^ 2 * (s - 3 / 2) ^ 2 + (18 * s + 3) * s * (s - 1) * (2 - s) := by ring
      have hnn1 : 0 ≤ 2 * s ^ 2 * (s - 3 / 2) ^ 2 := by positivity
      have hnn2 : 0 ≤ (18 * s + 3) * s * (s - 1) * (2 - s) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
      linarith
  have hcbf : IsControlBarrierFunction f univ h :=
    isControlBarrierFunction_of_policy hh_cd hα_k (mapsTo_univ π _) hlie
  refine ⟨hh_cd, hh_comp, hh_int, hf_lip, hf_lip.locallyLipschitz, hπ_lip,
    hπ_lip.locallyLipschitz, hα_k, hα_lip, hcbf, hlie, fun hinv ↦ ?_⟩
  let single0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.toContinuousLinearMap
    { toFun := EuclideanSpace.single 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp }
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ single0 (3 / 2 * (1 - Real.exp (-t)))
  have hx0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ zeroSuperlevelSet h :=
    mem_zeroSuperlevelSet_iff.mpr (by simp [h])
  have hx_sol : IsGlobalForwardODESol (fun y ↦ f y (π y)) univ 0 x := by
    refine isGlobalForwardODESol_iff.mpr ⟨by simp [x, single0], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hscalar : HasDerivAt (fun s : ℝ ↦ 3 / 2 * (1 - Real.exp (-s)))
        (3 / 2 - 3 / 2 * (1 - Real.exp (-t))) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (3 / 2 : ℝ) using 1; ring
    exact (single0.hasFDerivAt.comp_hasDerivAt t hscalar).hasDerivWithinAt.congr_deriv
      (by simp [x, single0, f])
  have hmem := isForwardInvariant_iff.mp hinv 0 hx0_mem x hx_sol (Real.log 2)
    (Real.log_nonneg (by norm_num))
  have hval : (x (Real.log 2)) 0 = 3 / 4 := by
    simp only [x, single0, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.single_eq_same, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hneg : h (x (Real.log 2)) < 0 := by dsimp [h]; rw [hval]; norm_num
  exact not_le_of_gt hneg (mem_zeroSuperlevelSet_iff.mp hmem)

end ControlBarrier

end Papers.arxiv_2604_02132
