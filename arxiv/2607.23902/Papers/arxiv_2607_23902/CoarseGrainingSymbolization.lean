module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Setoid.Basic
public import Papers.arxiv_2607_23902.Defs

/-!
# Coarse-Graining Transition Preservation and Robust Physical Symbolization

Develops quotient-dynamical coarse-graining and metric/stochastic physical symbolization for
stroboscopic reservoir systems: unique induced abstract transitions, finite-time and Lipschitz error
propagation, external control schedules, the weighted walker metric, basin separation and symbolic
capacity, confusion-matrix and multi-step Markov reliability bounds, and the five failure modes.

## Main declarations

- `Papers.arxiv_2607_23902.coarseEquiv_eq_ker`,
  `Papers.arxiv_2607_23902.existsUnique_induced_transition_on_image`,
  `Papers.arxiv_2607_23902.existsUnique_quotient_transition_of_surjective`,
  `Papers.arxiv_2607_23902.preservesEquivOn_iff_exists_transition`,
  `Papers.arxiv_2607_23902.transitionMismatch`,
  `Papers.arxiv_2607_23902.approxPreservesFiniteHorizonOn_of_approxPreservesOn`,
  `Papers.arxiv_2607_23902.applySchedule`.
- `Papers.arxiv_2607_23902.instMetricSpaceWeightedWalkerPoint`,
  `Papers.arxiv_2607_23902.weightedWalkerPosBasin`,
  `Papers.arxiv_2607_23902.areDistinguishableAt_weightedWalkerPosBasin`,
  `Papers.arxiv_2607_23902.areDistinguishableAt_weightedWalkerL2_phaseBasins`,
  `Papers.arxiv_2607_23902.minBasinSeparation`, `Papers.arxiv_2607_23902.separationMargin`,
  `Papers.arxiv_2607_23902.HasSymbolicCapacityAtLeast`,
  `Papers.arxiv_2607_23902.IsDeterministicBasinStable`,
  `Papers.arxiv_2607_23902.IsNeighborhoodBasinStable`,
  `Papers.arxiv_2607_23902.BasinRealization.inducedProj`.
- `Papers.arxiv_2607_23902.confusionEntry`, `Papers.arxiv_2607_23902.measureBasinStability`,
  `Papers.arxiv_2607_23902.multiStepSuccessProb`.
- `Papers.arxiv_2607_23902.HasBasinAliasing`, `Papers.arxiv_2607_23902.iterateWriteWave`,
  `Papers.arxiv_2607_23902.HasRepresentativeDependence`,
  `Papers.arxiv_2607_23902.memoryDecay_pow_mul_le_iff_horizon`,
  `Papers.arxiv_2607_23902.HasTransitionDeformation`.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` §§V--VI (`\label{sec:coarse-grain}`, Proposition
1 and Eqs. (18)--(28)), `s3_coarseGrain.tex`, and
`s4_PhysSymbolization.tex`. On $U \subseteq
X$, unique induction of $G : \Pi(U) \to A$ holds without global surjectivity of $\Pi$; surjectivity
identifies $X / {\sim_\Pi} \simeq A$ and yields a unique $G : A \to A$ on $U = X$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_23902

open MeasureTheory Metric PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal

universe u v w

variable {X : Type u} {A : Type v} {F : X → X} {G : A → A} {proj : X → A} {U : Set X}

/-! ### Coarse-Graining Quotient and Induced Abstract Transitions -/

/-- `coarseEquiv proj` agrees with the kernel relation of `Setoid.ker proj`, whose quotient
bijects with `Set.range proj` via `Setoid.quotientKerEquivRange` and (when surjective) with $A$
via `Setoid.quotientKerEquivOfSurjective`. -/
theorem coarseEquiv_eq_ker (proj : X → A) : coarseEquiv proj = (Setoid.ker proj).r := rfl

/-- The relation $x \sim_\Pi x' \iff \Pi(x) = \Pi(x')$ is an equivalence relation on $X$. -/
theorem equivalence_coarseEquiv (proj : X → A) : Equivalence (coarseEquiv proj) :=
  (Setoid.ker proj).iseqv

/-- Equivalence preservation on $U$ induces a unique $G : \Pi(U) \to A$ commuting with $\Pi$. -/
theorem existsUnique_induced_transition_on_image (hEquiv : PreservesEquivOn F proj U) :
    ∃! G : ↥(proj '' U) → A, ∀ x (hx : x ∈ U), proj (F x) = G ⟨proj x, ⟨x, hx, rfl⟩⟩ := by
  rw [preservesEquivOn_iff] at hEquiv
  refine ⟨fun a ↦ proj (F a.2.choose), fun x hx ↦ ?_, fun G' hG' ↦ ?_⟩
  · have hspec := (⟨proj x, ⟨x, hx, rfl⟩⟩ : ↥(proj '' U)).2.choose_spec
    exact hEquiv x hx _ hspec.1 hspec.2.symm
  · ext ⟨a, x, hx, rfl⟩
    have hspec := (⟨proj x, ⟨x, hx, rfl⟩⟩ : ↥(proj '' U)).2.choose_spec
    exact (hG' x hx).symm.trans (hEquiv x hx _ hspec.1 hspec.2.symm)

/-- Surjective $\Pi$ and equivalence preservation on $U$ induce a unique transition into the
canonical kernel quotient `Quotient (Setoid.ker proj)` commuting with
`Setoid.quotientKerEquivOfSurjective`. -/
theorem existsUnique_quotient_transition_of_surjective
    (hSurj : Function.Surjective proj) (hEquiv : PreservesEquivOn F proj U) :
    ∃! G_q : ↥(proj '' U) → Quotient (Setoid.ker proj), ∀ x (hx : x ∈ U),
      Setoid.quotientKerEquivOfSurjective proj hSurj (G_q ⟨proj x, ⟨x, hx, rfl⟩⟩) = proj (F x) := by
  obtain ⟨G₀, hG₀, hUniq⟩ := existsUnique_induced_transition_on_image hEquiv
  let e := Setoid.quotientKerEquivOfSurjective proj hSurj
  refine ⟨fun a ↦ e.symm (G₀ a), fun x hx ↦ by simp [e, ← hG₀ x hx], fun G_q hGq ↦ ?_⟩
  have hEq : (fun a ↦ e (G_q a)) = G₀ := hUniq _ fun x hx ↦ (hGq x hx).symm
  funext a; simpa [e] using congr_arg e.symm (congr_fun hEq a)

/-- Surjective $\Pi$ and global $\Pi$-equivalence preservation induce a unique $G : A \to A$. -/
theorem existsUnique_abstract_transition_of_surjective
    (hSurj : Function.Surjective proj) (hEquiv : PreservesEquivOn F proj Set.univ) :
    ∃! G : A → A, ∀ x : X, proj (F x) = G (proj x) := by
  rw [preservesEquivOn_iff] at hEquiv
  refine ⟨fun a ↦ proj (F (hSurj a).choose),
    fun x ↦ hEquiv x trivial _ trivial (hSurj (proj x)).choose_spec.symm, fun G' hG' ↦ ?_⟩
  funext a; obtain ⟨x, rfl⟩ := hSurj a
  exact (hG' x).symm.trans (hEquiv x trivial _ trivial (hSurj (proj x)).choose_spec.symm)

/-- $F$ preserves $\Pi$-equivalence on $U$ iff some $G : A \to A$ commutes with $\Pi$ on $U$. -/
theorem preservesEquivOn_iff_exists_transition (F : X → X) (proj : X → A) (U : Set X) :
    PreservesEquivOn F proj U ↔ ∃ G : A → A, PreservesTransitionsOn F G proj U := by
  refine ⟨fun hEquiv ↦ ?_, fun ⟨G, hG⟩ ↦ ?_⟩
  · classical
    obtain ⟨G₀, hG₀, _⟩ := existsUnique_induced_transition_on_image hEquiv
    refine ⟨fun a ↦ if ha : a ∈ proj '' U then G₀ ⟨a, ha⟩ else a,
      (preservesTransitionsOn_iff _ _ _ _).mpr fun x hx ↦ ?_⟩
    have hmem : proj x ∈ proj '' U := ⟨x, hx, rfl⟩
    simp only [hmem, ↓reduceDIte]; exact hG₀ x hx
  · rw [preservesTransitionsOn_iff] at hG; rw [preservesEquivOn_iff]
    intro x hx x' hx' hproj; rw [hG x hx, hG x' hx', hproj]

/-- Pointwise $\{0, 1\}$-valued mismatch indicator $\mathbf{1}[\Pi(F(x)) \neq G(\Pi(x))]$. -/
def transitionMismatch (G : A → A) (proj : X → A) (F : X → X) (x : X) : ℕ :=
  @ite ℕ (proj (F x) = G (proj x)) (Classical.propDecidable _) 0 1
lemma transitionMismatch_def (G : A → A) (proj : X → A) (F : X → X) (x : X) :
    transitionMismatch G proj F x =
      @ite ℕ (proj (F x) = G (proj x)) (Classical.propDecidable _) 0 1 := rfl
lemma transitionMismatch_eq_zero_iff (G : A → A) (proj : X → A) (F : X → X) (x : X) :
    transitionMismatch G proj F x = 0 ↔ proj (F x) = G (proj x) := by
  classical simp [transitionMismatch]

/-- Exact transition preservation on $U$ is equivalent to zero mismatch across all $x \in U$. -/
theorem preservesTransitionsOn_iff_transitionMismatch_eq_zero
    (F : X → X) (G : A → A) (proj : X → A) (U : Set X) :
    PreservesTransitionsOn F G proj U ↔ ∀ x ∈ U, transitionMismatch G proj F x = 0 := by
  simp [transitionMismatch_eq_zero_iff]

/-- Forward invariance of $U$ and one-step commutation imply finite-horizon preservation. -/
theorem preservesFiniteHorizonOn_of_preservesTransitionsOn
    (hMaps : Set.MapsTo F U U) (hPres : PreservesTransitionsOn F G proj U) (T : ℕ) :
    PreservesFiniteHorizonOn F G proj U T := by
  rw [preservesTransitionsOn_iff] at hPres; rw [preservesFiniteHorizonOn_iff]
  suffices hIt : ∀ m : ℕ, ∀ x ∈ U, proj (F^[m] x) = G^[m] (proj x) from fun m _ x hx ↦ hIt m x hx
  intro m; induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih => intro x hx; simp [Function.iterate_succ_apply, ih (F x) (hMaps hx), hPres x hx]

/-- Multi-step Lipschitz approximate commutation error bound $\varepsilon_A \sum_{k < m} K^k$. -/
theorem dist_iterate_proj_le_of_approxPreservesOn [PseudoMetricSpace A] {ε_A : ℝ} {K_lip : ℝ≥0}
    (hMaps : Set.MapsTo F U U) (hApprox : ApproxPreservesOn F G proj U ε_A)
    (hLip : LipschitzWith K_lip G) (m : ℕ) {x : X} (hx : x ∈ U) :
    dist (proj (F^[m] x)) (G^[m] (proj x)) ≤ ε_A * ∑ k ∈ Finset.range m, (K_lip : ℝ) ^ k := by
  rw [approxPreservesOn_iff] at hApprox
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (dist_triangle _ (G (proj (F^[m] x))) _).trans
      ((add_le_add (hApprox _ (hMaps.iterate m hx))
        ((hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ih K_lip.2))).trans_eq ?_)
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, ← mul_assoc, mul_comm (K_lip : ℝ),
      mul_assoc, Finset.mul_sum]
    simp only [pow_succ']; ring

/-- Non-expansive ($K_{\mathrm{lip}} = 1$) multi-step error bound $m \varepsilon_A$. -/
theorem dist_iterate_proj_le_mul_of_nonexpansive [PseudoMetricSpace A] {ε_A : ℝ}
    (hMaps : Set.MapsTo F U U) (hApprox : ApproxPreservesOn F G proj U ε_A)
    (hLip : LipschitzWith 1 G) (m : ℕ) {x : X} (hx : x ∈ U) :
    dist (proj (F^[m] x)) (G^[m] (proj x)) ≤ (m : ℝ) * ε_A := by
  simpa [mul_comm] using dist_iterate_proj_le_of_approxPreservesOn hMaps hApprox hLip m hx

/-- One-step approximate preservation on a forward-invariant $U$ implies finite-horizon
approximate preservation `ApproxPreservesFiniteHorizonOn` at tolerance
$\varepsilon_A \sum_{k < T} K_{\mathrm{lip}}^k$ when $\varepsilon_A \ge 0$. -/
theorem approxPreservesFiniteHorizonOn_of_approxPreservesOn [PseudoMetricSpace A] {ε_A : ℝ}
    {K_lip : ℝ≥0} (hε : 0 ≤ ε_A) (hMaps : Set.MapsTo F U U)
    (hApprox : ApproxPreservesOn F G proj U ε_A) (hLip : LipschitzWith K_lip G) (T : ℕ) :
    ApproxPreservesFiniteHorizonOn F G proj U T
      (ε_A * ∑ k ∈ Finset.range T, (K_lip : ℝ) ^ k) := by
  rw [approxPreservesFiniteHorizonOn_iff]
  intro m hm x hx
  exact (dist_iterate_proj_le_of_approxPreservesOn hMaps hApprox hLip m hx).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
        fun _ _ _ ↦ pow_nonneg K_lip.2 _)
      hε)

/-- Non-expansive ($K_{\mathrm{lip}} = 1$) finite-horizon approximate preservation at tolerance
$T \varepsilon_A$ when $\varepsilon_A \ge 0$. -/
theorem approxPreservesFiniteHorizonOn_of_nonexpansive [PseudoMetricSpace A] {ε_A : ℝ}
    (hε : 0 ≤ ε_A) (hMaps : Set.MapsTo F U U) (hApprox : ApproxPreservesOn F G proj U ε_A)
    (hLip : LipschitzWith 1 G) (T : ℕ) :
    ApproxPreservesFiniteHorizonOn F G proj U T ((T : ℝ) * ε_A) := by
  simpa [mul_comm] using approxPreservesFiniteHorizonOn_of_approxPreservesOn hε hMaps hApprox hLip T

/-- Sequential left-to-right application of a finite schedule of operations to an initial state. -/
def applySchedule {S : Type u} {Op : Type v} (step : Op → S → S) : List Op → S → S
  | [], s => s
  | o :: ops, s => applySchedule step ops (step o s)
@[simp, grind =] lemma applySchedule_nil {S : Type u} {Op : Type v} (step : Op → S → S) (s : S) :
    applySchedule step [] s = s := rfl
@[simp, grind =] lemma applySchedule_cons {S : Type u} {Op : Type v}
    (step : Op → S → S) (o : Op) (ops : List Op) (s : S) :
    applySchedule step (o :: ops) s = applySchedule step ops (step o s) := rfl

/-- External schedules `ops` commute with `ops.map Θ` under `PreservesControlledOn`. -/
theorem applySchedule_proj_eq_of_preservesControlledOn {𝓞 : Type w} {𝓤 : Type*}
    {F : 𝓞 → X → X} {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} (hMaps : ∀ o, Set.MapsTo (F o) U U)
    (hCtrl : PreservesControlledOn F G Θ proj U) (ops : List 𝓞) {x : X} (hx : x ∈ U) :
    proj (applySchedule F ops x) = applySchedule G (ops.map Θ) (proj x) := by
  rw [preservesControlledOn_iff] at hCtrl
  induction ops generalizing x with
  | nil => rfl
  | cons o ops ih =>
    simp only [applySchedule_cons, List.map_cons]; rw [ih (hMaps o hx), hCtrl o x hx]

/-! ### Weighted Walker Metric, Basin Distinguishability, and Symbolic Capacity -/

private def walkerDistVec {α_r α_v α_σ α_H : ℝ} {𝓗 : Type u} [PseudoMetricSpace 𝓗]
    (x y : WeightedWalkerPoint α_r α_v α_σ α_H 𝓗) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun
    | 0 => Real.sqrt α_r * dist x.ofPoint.pos y.ofPoint.pos
    | 1 => Real.sqrt α_v * dist x.ofPoint.vel y.ofPoint.vel
    | 2 => Real.sqrt α_σ * |bounceSign x.ofPoint.phase - bounceSign y.ofPoint.phase|
    | 3 => Real.sqrt α_H * dist x.ofPoint.field y.ofPoint.field

private lemma norm_walkerDistVec_eq {α_r α_v α_σ α_H : ℝ} {𝓗 : Type u} [PseudoMetricSpace 𝓗]
    (hr : 0 ≤ α_r) (hv : 0 ≤ α_v) (hσ : 0 ≤ α_σ) (hH : 0 ≤ α_H)
    (x y : WeightedWalkerPoint α_r α_v α_σ α_H 𝓗) :
    ‖walkerDistVec x y‖ = Real.sqrt (α_r * dist x.ofPoint.pos y.ofPoint.pos ^ 2 +
      α_v * dist x.ofPoint.vel y.ofPoint.vel ^ 2 +
      α_σ * |bounceSign x.ofPoint.phase - bounceSign y.ofPoint.phase| ^ 2 +
      α_H * dist x.ofPoint.field y.ofPoint.field ^ 2) := by
  rw [EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_four]
  simp only [walkerDistVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hr, Real.sq_sqrt hv, Real.sq_sqrt hσ, Real.sq_sqrt hH]

/-- Weighted Euclidean stroboscopic metric on `WeightedWalkerPoint` for positive scale weights. -/
instance instMetricSpaceWeightedWalkerPoint (α_r α_v α_σ α_H : ℝ) (𝓗 : Type u)
    [Fact (0 < α_r)] [Fact (0 < α_v)] [Fact (0 < α_σ)] [Fact (0 < α_H)] [MetricSpace 𝓗] :
    MetricSpace (WeightedWalkerPoint α_r α_v α_σ α_H 𝓗) where
  dist x y := Real.sqrt (α_r * dist x.ofPoint.pos y.ofPoint.pos ^ 2 +
    α_v * dist x.ofPoint.vel y.ofPoint.vel ^ 2 +
    α_σ * |bounceSign x.ofPoint.phase - bounceSign y.ofPoint.phase| ^ 2 +
    α_H * dist x.ofPoint.field y.ofPoint.field ^ 2)
  dist_self _ := by simp
  dist_comm x y := by
    simp only [dist_comm x.ofPoint.pos, dist_comm x.ofPoint.vel,
      abs_sub_comm (bounceSign x.ofPoint.phase), dist_comm x.ofPoint.field]
  dist_triangle x y z := by
    have hr := (Fact.out : 0 < α_r).le; have hv := (Fact.out : 0 < α_v).le
    have hσ := (Fact.out : 0 < α_σ).le; have hH := (Fact.out : 0 < α_H).le
    rw [← norm_walkerDistVec_eq hr hv hσ hH x z, ← norm_walkerDistVec_eq hr hv hσ hH x y,
      ← norm_walkerDistVec_eq hr hv hσ hH y z]
    refine le_trans ?_ (norm_add_le (walkerDistVec x y) (walkerDistVec y z))
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    fin_cases i <;> simp only [walkerDistVec, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply,
      Real.norm_eq_abs, sq_abs, ← mul_add] <;>
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) 2
        <;> first | exact dist_triangle _ _ _ | exact abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h0 := by
    have hr : 0 < α_r := Fact.out; have hv : 0 < α_v := Fact.out
    have hσ : 0 < α_σ := Fact.out; have hH : 0 < α_H := Fact.out
    have hsum := (Real.sqrt_eq_zero (by positivity)).mp h0
    have h1 := sq_nonneg (dist x.ofPoint.pos y.ofPoint.pos)
    have h2 := sq_nonneg (dist x.ofPoint.vel y.ofPoint.vel)
    have h3 := sq_nonneg |bounceSign x.ofPoint.phase - bounceSign y.ofPoint.phase|
    have h4 := sq_nonneg (dist x.ofPoint.field y.ofPoint.field)
    apply WeightedWalkerPoint.ext; apply WalkerPoint.ext <;>
      try exact eq_of_dist_eq_zero (sq_eq_zero_iff.mp (by nlinarith))
    have hbs : bounceSign x.ofPoint.phase = bounceSign y.ofPoint.phase :=
      sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
    rw [bounceSign_def, bounceSign_def] at hbs; exact Units.ext (Int.cast_injective hbs)
lemma WeightedWalkerPoint.dist_eq {α_r α_v α_σ α_H : ℝ} {𝓗 : Type u}
    [Fact (0 < α_r)] [Fact (0 < α_v)] [Fact (0 < α_σ)] [Fact (0 < α_H)] [MetricSpace 𝓗]
    (x y : WeightedWalkerPoint α_r α_v α_σ α_H 𝓗) :
    dist x y = Real.sqrt (α_r * dist x.ofPoint.pos y.ofPoint.pos ^ 2 +
      α_v * dist x.ofPoint.vel y.ofPoint.vel ^ 2 +
      α_σ * |bounceSign x.ofPoint.phase - bounceSign y.ofPoint.phase| ^ 2 +
      α_H * dist x.ofPoint.field y.ofPoint.field ^ 2) := rfl

/-- Squared distance identity on `WeightedWalkerPoint` recovering the weighted quadratic sum. -/
theorem WeightedWalkerPoint.dist_sq {α_r α_v α_σ α_H : ℝ} {𝓗 : Type u}
    [Fact (0 < α_r)] [Fact (0 < α_v)] [Fact (0 < α_σ)] [Fact (0 < α_H)] [MetricSpace 𝓗]
    (x y : WeightedWalkerPoint α_r α_v α_σ α_H 𝓗) :
    dist x y ^ 2 = α_r * dist x.ofPoint.pos y.ofPoint.pos ^ 2 +
      α_v * dist x.ofPoint.vel y.ofPoint.vel ^ 2 +
      α_σ * |bounceSign x.ofPoint.phase - bounceSign y.ofPoint.phase| ^ 2 +
      α_H * dist x.ofPoint.field y.ofPoint.field ^ 2 := by
  have hr : 0 < α_r := Fact.out; have hv : 0 < α_v := Fact.out
  have hσ : 0 < α_σ := Fact.out; have hH : 0 < α_H := Fact.out
  rw [WeightedWalkerPoint.dist_eq, Real.sq_sqrt (by positivity)]

/-- For nonempty $B$ and $\varepsilon_X \ge 0$, `x ∈ cthickening ε_X B ↔ infDist x B ≤ ε_X`. -/
theorem mem_cthickening_iff_infDist_le [PseudoMetricSpace X] {B : Set X} (hB : B.Nonempty)
    {ε_X : ℝ} (hε : 0 ≤ ε_X) {x : X} :
    x ∈ Metric.cthickening ε_X B ↔ Metric.infDist x B ≤ ε_X := by
  rw [Metric.mem_cthickening_iff, Metric.infDist,
    ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hB) hε]

/-- Strict separation $\mathrm{dist}(B_1, B_2) > 2\varepsilon_X$ implies `AreDistinguishableAt`. -/
theorem areDistinguishableAt_of_two_mul_lt_setDist [PseudoMetricSpace X] {B₁ B₂ : Set X}
    {ε_X : ℝ} (hε : 0 ≤ ε_X) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hsep : 2 * ε_X < Metric.setDist B₁ B₂) : AreDistinguishableAt ε_X B₁ B₂ := by
  rw [areDistinguishableAt_iff, Set.disjoint_left]; intro z hz₁ hz₂
  rw [mem_cthickening_iff_infDist_le hB₁ hε] at hz₁
  rw [mem_cthickening_iff_infDist_le hB₂ hε] at hz₂
  set δ := (Metric.setDist B₁ B₂ - 2 * ε_X) / 3 with hδ_def
  obtain ⟨x₁, hx₁, hd₁⟩ := (Metric.infDist_lt_iff hB₁).mp (show infDist z B₁ < ε_X + δ by linarith)
  obtain ⟨x₂, hx₂, hd₂⟩ := (Metric.infDist_lt_iff hB₂).mp (show infDist z B₂ < ε_X + δ by linarith)
  have hle : Metric.setDist B₁ B₂ ≤ dist x₁ x₂ := Metric.setDist_le_dist_of_mem hx₁ hx₂
  linarith [dist_triangle_left x₁ x₂ z]

/-- Spatial position-region basin $\{x \in \mathrm{WeightedWalkerPoint} : \mathbf{r} \in R\}$ in
the weighted stroboscopic walker metric space. -/
def weightedWalkerPosBasin (α_r α_v α_σ α_H : ℝ) (𝓗 : Type u) (R : Set EuclideanPlane) :
    Set (WeightedWalkerPoint α_r α_v α_σ α_H 𝓗) :=
  {x | x.ofPoint.pos ∈ R}

lemma weightedWalkerPosBasin_def (α_r α_v α_σ α_H : ℝ) (𝓗 : Type u) (R : Set EuclideanPlane) :
    weightedWalkerPosBasin α_r α_v α_σ α_H 𝓗 R = {x | x.ofPoint.pos ∈ R} := rfl

@[simp, grind =] lemma mem_weightedWalkerPosBasin_iff {α_r α_v α_σ α_H : ℝ} {𝓗 : Type u}
    {R : Set EuclideanPlane} {x : WeightedWalkerPoint α_r α_v α_σ α_H 𝓗} :
    x ∈ weightedWalkerPosBasin α_r α_v α_σ α_H 𝓗 R ↔ x.ofPoint.pos ∈ R := Iff.rfl

/-- Separated spatial regions $R_1, R_2 \subseteq \mathbb{R}^2$ satisfying
$2\varepsilon_X < \sqrt{\alpha_r}\,\mathrm{dist}(R_1, R_2)$ induce metrically distinguishable
basins on `WeightedWalkerPoint`. -/
theorem areDistinguishableAt_weightedWalkerPosBasin {α_r α_v α_σ α_H : ℝ} {𝓗 : Type u}
    [Fact (0 < α_r)] [Fact (0 < α_v)] [Fact (0 < α_σ)] [Fact (0 < α_H)]
    [MetricSpace 𝓗] [Nonempty 𝓗] {R₁ R₂ : Set EuclideanPlane} {ε_X : ℝ}
    (hε : 0 ≤ ε_X) (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    (hsep : 2 * ε_X < Real.sqrt α_r * Metric.setDist R₁ R₂) :
    AreDistinguishableAt ε_X (weightedWalkerPosBasin α_r α_v α_σ α_H 𝓗 R₁)
      (weightedWalkerPosBasin α_r α_v α_σ α_H 𝓗 R₂) := by
  have hr : 0 < α_r := Fact.out; have hv : 0 < α_v := Fact.out
  have hσ : 0 < α_σ := Fact.out; have hH : 0 < α_H := Fact.out
  obtain ⟨H₀⟩ := ‹Nonempty 𝓗›
  obtain ⟨r₁, hr₁⟩ := hR₁; obtain ⟨r₂, hr₂⟩ := hR₂
  have hB₁ : (weightedWalkerPosBasin α_r α_v α_σ α_H 𝓗 R₁).Nonempty :=
    ⟨⟨⟨r₁, 0, 1, H₀⟩⟩, hr₁⟩
  have hB₂ : (weightedWalkerPosBasin α_r α_v α_σ α_H 𝓗 R₂).Nonempty :=
    ⟨⟨⟨r₂, 0, 1, H₀⟩⟩, hr₂⟩
  refine areDistinguishableAt_of_two_mul_lt_setDist hε hB₁ hB₂ (hsep.trans_le ?_)
  refine (Metric.le_setDist_iff hB₁ hB₂).mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hleR : Metric.setDist R₁ R₂ ≤ dist x₁.ofPoint.pos x₂.ofPoint.pos :=
    Metric.setDist_le_dist_of_mem hx₁ hx₂
  have hsd_nn : 0 ≤ Metric.setDist R₁ R₂ := Metric.setDist_nonneg R₁ R₂
  rw [WeightedWalkerPoint.dist_eq, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg α_r) hsd_nn)]
  refine Real.sqrt_le_sqrt ?_
  have hmul : Real.sqrt α_r * Metric.setDist R₁ R₂ ≤
      Real.sqrt α_r * dist x₁.ofPoint.pos x₂.ofPoint.pos :=
    mul_le_mul_of_nonneg_left hleR (Real.sqrt_nonneg α_r)
  have hsq : (Real.sqrt α_r * Metric.setDist R₁ R₂) ^ 2 ≤
      α_r * dist x₁.ofPoint.pos x₂.ofPoint.pos ^ 2 := by
    calc (Real.sqrt α_r * Metric.setDist R₁ R₂) ^ 2
        ≤ (Real.sqrt α_r * dist x₁.ofPoint.pos x₂.ofPoint.pos) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg α_r) hsd_nn) hmul 2
      _ = α_r * dist x₁.ofPoint.pos x₂.ofPoint.pos ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr.le]
  have hrest : 0 ≤ α_v * dist x₁.ofPoint.vel x₂.ofPoint.vel ^ 2 +
      α_σ * |bounceSign x₁.ofPoint.phase - bounceSign x₂.ofPoint.phase| ^ 2 +
      α_H * dist x₁.ofPoint.field x₂.ofPoint.field ^ 2 := by positivity
  linarith

local instance instFactOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Concrete Hilbert-space $L^2(\Omega)$ instantiation of `WeightedWalkerPoint`: on unit-weighted
stroboscopic walker states with wave fields in `Lp ℝ 2 (volume.restrict Ω)`, opposite bounce-phase
basins $\{\sigma = +1\}$ and $\{\sigma = -1\}$ have exact metric separation $2$ and satisfy
`AreDistinguishableAt ε_X` for every $0 \le \varepsilon_X < 1$. -/
theorem areDistinguishableAt_weightedWalkerL2_phaseBasins (Ω : Set EuclideanPlane) {ε_X : ℝ}
    (hε_nn : 0 ≤ ε_X) (hε_lt : ε_X < 1) :
    let X_w := WeightedWalkerPoint 1 1 1 1 (Lp ℝ 2 (volume.restrict Ω))
    let B_plus : Set X_w := {x | x.ofPoint.phase = 1}
    let B_minus : Set X_w := {x | x.ofPoint.phase = -1}
    Metric.setDist B_plus B_minus = 2 ∧ AreDistinguishableAt ε_X B_plus B_minus := by
  intro X_w B_plus B_minus
  have hBp : B_plus.Nonempty := ⟨⟨⟨0, 0, 1, 0⟩⟩, rfl⟩
  have hBm : B_minus.Nonempty := ⟨⟨⟨0, 0, -1, 0⟩⟩, rfl⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hdist_eq : Metric.setDist B_plus B_minus = 2 := by
    apply le_antisymm
    · refine (Metric.setDist_le_dist_of_mem
        (x := (⟨⟨0, 0, 1, 0⟩⟩ : X_w)) rfl (y := (⟨⟨0, 0, -1, 0⟩⟩ : X_w)) rfl).trans_eq ?_
      rw [WeightedWalkerPoint.dist_eq]
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add, one_mul, bounceSign_one, bounceSign_neg]
      rw [show |(1 : ℝ) - -1| ^ 2 = 4 by norm_num, hsqrt4]
    · refine (Metric.le_setDist_iff hBp hBm).mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      rw [WeightedWalkerPoint.dist_eq, show x₁.ofPoint.phase = 1 from hx₁,
        show x₂.ofPoint.phase = -1 from hx₂, ← hsqrt4]
      refine Real.sqrt_le_sqrt ?_
      have h1 := sq_nonneg (dist x₁.ofPoint.pos x₂.ofPoint.pos)
      have h2 := sq_nonneg (dist x₁.ofPoint.vel x₂.ofPoint.vel)
      have h3 := sq_nonneg (dist x₁.ofPoint.field x₂.ofPoint.field)
      simp only [bounceSign_one, bounceSign_neg, one_mul]
      linarith [show |(1 : ℝ) - -1| ^ 2 = 4 by norm_num]
  exact ⟨hdist_eq, areDistinguishableAt_of_two_mul_lt_setDist hε_nn hBp hBm (by linarith)⟩

lemma univ_offDiag_nonempty [Fintype A] (hCard : 2 ≤ Fintype.card A) :
    (Finset.univ : Finset A).offDiag.Nonempty := by
  rw [← Finset.card_pos, Finset.offDiag_card, Finset.card_univ]
  have hsq := Nat.mul_le_mul_left (Fintype.card A) hCard; omega

/-- Minimal basin separation $\Delta_{\min} = \min_{a \neq b} \mathrm{dist}(B_a, B_b)$. -/
def minBasinSeparation [PseudoMetricSpace X] [Fintype A]
    (𝓑 : BasinRealization X A) (hCard : 2 ≤ Fintype.card A) : ℝ :=
  (Finset.univ : Finset A).offDiag.inf' (univ_offDiag_nonempty hCard)
    (fun p ↦ Metric.setDist (𝓑.basin p.1) (𝓑.basin p.2))
lemma minBasinSeparation_def [PseudoMetricSpace X] [Fintype A]
    (𝓑 : BasinRealization X A) (hCard : 2 ≤ Fintype.card A) :
    minBasinSeparation 𝓑 hCard = (Finset.univ : Finset A).offDiag.inf'
      (univ_offDiag_nonempty hCard) (fun p ↦ Metric.setDist (𝓑.basin p.1) (𝓑.basin p.2)) := rfl
lemma minBasinSeparation_le_setDist [PseudoMetricSpace X] [Fintype A] (𝓑 : BasinRealization X A)
    (hCard : 2 ≤ Fintype.card A) {a b : A} (hab : a ≠ b) :
    minBasinSeparation 𝓑 hCard ≤ Metric.setDist (𝓑.basin a) (𝓑.basin b) :=
  minBasinSeparation_def 𝓑 hCard ▸ Finset.inf'_le
    (fun p : A × A ↦ Metric.setDist (𝓑.basin p.1) (𝓑.basin p.2)) (b := (a, b))
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩)

/-- Separation margin $m_{\mathrm{sep}} = \frac{1}{2}\Delta_{\min} - \varepsilon_X$. -/
def separationMargin [PseudoMetricSpace X] [Fintype A]
    (𝓑 : BasinRealization X A) (hCard : 2 ≤ Fintype.card A) (ε_X : ℝ) : ℝ :=
  minBasinSeparation 𝓑 hCard / 2 - ε_X
lemma separationMargin_def [PseudoMetricSpace X] [Fintype A]
    (𝓑 : BasinRealization X A) (hCard : 2 ≤ Fintype.card A) (ε_X : ℝ) :
    separationMargin 𝓑 hCard ε_X = minBasinSeparation 𝓑 hCard / 2 - ε_X := rfl

/-- Positive separation margin $m_{\mathrm{sep}} > 0$ holds iff $\Delta_{\min} > 2\varepsilon_X$. -/
theorem separationMargin_pos_iff [PseudoMetricSpace X] [Fintype A]
    (𝓑 : BasinRealization X A) (hCard : 2 ≤ Fintype.card A) (ε_X : ℝ) :
    0 < separationMargin 𝓑 hCard ε_X ↔ 2 * ε_X < minBasinSeparation 𝓑 hCard := by
  rw [separationMargin_def]; constructor <;> intro h <;> linarith

/-- Positive margin $m_{\mathrm{sep}} > 0$ implies pairwise `AreDistinguishableAt` of basins. -/
theorem areDistinguishableAt_of_separationMargin_pos [PseudoMetricSpace X] [Fintype A]
    {𝓑 : BasinRealization X A} (hCard : 2 ≤ Fintype.card A)
    (hNonempty : ∀ a : A, (𝓑.basin a).Nonempty) {ε_X : ℝ} (hε : 0 ≤ ε_X)
    (hm : 0 < separationMargin 𝓑 hCard ε_X) {a b : A} (hab : a ≠ b) :
    AreDistinguishableAt ε_X (𝓑.basin a) (𝓑.basin b) :=
  areDistinguishableAt_of_two_mul_lt_setDist hε (hNonempty a) (hNonempty b)
    (((separationMargin_pos_iff 𝓑 hCard ε_X).mp hm).trans_le
      (minBasinSeparation_le_setDist 𝓑 hCard hab))

/-- Symbolic capacity $N_{\varepsilon_X}(U) \ge K$: $K$ nonempty distinguishable basins in $U$. -/
def HasSymbolicCapacityAtLeast [PseudoEMetricSpace X] (ε_X : ℝ) (U : Set X) (K : ℕ) : Prop :=
  ∃ B : Fin K → Set X,
    (∀ i, (B i).Nonempty ∧ B i ⊆ U) ∧ Pairwise fun i j ↦ AreDistinguishableAt ε_X (B i) (B j)
@[simp, grind =] lemma hasSymbolicCapacityAtLeast_iff [PseudoEMetricSpace X]
    (ε_X : ℝ) (U : Set X) (K : ℕ) : HasSymbolicCapacityAtLeast ε_X U K ↔
      ∃ B : Fin K → Set X, (∀ i, (B i).Nonempty ∧ B i ⊆ U) ∧
        Pairwise fun i j ↦ AreDistinguishableAt ε_X (B i) (B j) := Iff.rfl

/-- Symbolic capacity is downward closed in the alphabet size $K$. -/
theorem HasSymbolicCapacityAtLeast.mono_card [PseudoEMetricSpace X] {ε_X : ℝ} {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) (hCap : HasSymbolicCapacityAtLeast ε_X U K₂) :
    HasSymbolicCapacityAtLeast ε_X U K₁ := by
  obtain ⟨B, hBU, hPair⟩ := hCap
  exact ⟨fun i ↦ B (Fin.castLE hK i), fun i ↦ hBU (Fin.castLE hK i),
    fun _ _ hij ↦ hPair fun hEq ↦ hij (Fin.castLE_injective hK hEq)⟩

/-- Symbolic capacity is antitone in the uncertainty scale $\varepsilon_X$. -/
theorem HasSymbolicCapacityAtLeast.anti_eps [PseudoEMetricSpace X] {ε₁ ε₂ : ℝ} {K : ℕ}
    (hε : ε₁ ≤ ε₂) (hCap : HasSymbolicCapacityAtLeast ε₂ U K) :
    HasSymbolicCapacityAtLeast ε₁ U K := by
  obtain ⟨B, hBU, hPair⟩ := hCap; refine ⟨B, hBU, fun i j hij ↦ ?_⟩
  have hDisj : AreDistinguishableAt ε₂ (B i) (B j) := hPair hij
  change AreDistinguishableAt ε₁ (B i) (B j); rw [areDistinguishableAt_iff] at hDisj ⊢
  exact hDisj.mono (Metric.cthickening_mono hε (B i)) (Metric.cthickening_mono hε (B j))

/-- Finite $A$ realized in $U$ by nonempty distinguishable basins yields capacity $|A|$. -/
theorem BasinRealization.hasSymbolicCapacityAtLeast_card [PseudoEMetricSpace X] [Fintype A]
    (𝓑 : BasinRealization X A) {ε_X : ℝ} {U : Set X}
    (hBasins : ∀ a : A, (𝓑.basin a).Nonempty ∧ 𝓑.basin a ⊆ U)
    (hDist : ∀ a b : A, a ≠ b → AreDistinguishableAt ε_X (𝓑.basin a) (𝓑.basin b)) :
    HasSymbolicCapacityAtLeast ε_X U (Fintype.card A) := by
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  exact ⟨fun i ↦ 𝓑.basin (e i), fun i ↦ hBasins (e i), fun _ _ hij ↦ hDist _ _ (e.injective.ne hij)⟩

/-- Exact deterministic basin transition stability $F(B_a) \subseteq B_{G(a)}$ for all $a \in A$. -/
def IsDeterministicBasinStable (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) : Prop :=
  ∀ a : A, F '' 𝓑.basin a ⊆ 𝓑.basin (G a)
@[simp, grind =] lemma isDeterministicBasinStable_iff
    (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) :
    IsDeterministicBasinStable 𝓑 F G ↔ ∀ a : A, F '' 𝓑.basin a ⊆ 𝓑.basin (G a) := Iff.rfl

/-- Neighborhood stability $F(N_{\varepsilon_X}(B_a)) \subseteq N_{\varepsilon_X}(B_{G(a)})$. -/
def IsNeighborhoodBasinStable [PseudoEMetricSpace X]
    (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) (ε_X : ℝ) : Prop :=
  ∀ a : A, F '' Metric.cthickening ε_X (𝓑.basin a) ⊆ Metric.cthickening ε_X (𝓑.basin (G a))
@[simp, grind =] lemma isNeighborhoodBasinStable_iff [PseudoEMetricSpace X]
    (𝓑 : BasinRealization X A) (F : X → X) (G : A → A) (ε_X : ℝ) :
    IsNeighborhoodBasinStable 𝓑 F G ε_X ↔ ∀ a : A, F '' Metric.cthickening ε_X (𝓑.basin a) ⊆
      Metric.cthickening ε_X (𝓑.basin (G a)) := Iff.rfl

/-- Contraction $F(N_{\varepsilon_X}(B_a)) \subseteq B_{G(a)}$ implies both basin stabilities. -/
theorem isNeighborhoodBasinStable_of_thickening_mapsTo_basin [PseudoEMetricSpace X]
    {𝓑 : BasinRealization X A} {ε_X : ℝ}
    (hStrong : ∀ a : A, F '' Metric.cthickening ε_X (𝓑.basin a) ⊆ 𝓑.basin (G a)) :
    IsDeterministicBasinStable 𝓑 F G ∧ IsNeighborhoodBasinStable 𝓑 F G ε_X :=
  ⟨fun a ↦ (Set.image_mono (Metric.self_subset_cthickening (𝓑.basin a))).trans (hStrong a),
    fun a ↦ (hStrong a).trans (Metric.self_subset_cthickening (𝓑.basin (G a)))⟩

/-- Induced coarse-graining $\Pi_{\mathcal{B}} : X \to A$ mapping $x \in B_a$ to $a \in A$. -/
def BasinRealization.inducedProj [Nonempty A] (𝓑 : BasinRealization X A) (x : X) : A :=
  @dite A (x ∈ 𝓑.domain) (Classical.propDecidable _)
    (fun hx ↦ ((𝓑.mem_domain_iff x).mp hx).choose) (fun _ ↦ Classical.arbitrary A)
lemma BasinRealization.inducedProj_def [Nonempty A] (𝓑 : BasinRealization X A) (x : X) :
    𝓑.inducedProj x = @dite A (x ∈ 𝓑.domain) (Classical.propDecidable _)
      (fun hx ↦ ((𝓑.mem_domain_iff x).mp hx).choose) (fun _ ↦ Classical.arbitrary A) := rfl

/-- On pairwise disjoint basins, `𝓑.inducedProj` evaluates to $a$ on every $x \in B_a$. -/
theorem BasinRealization.inducedProj_eq_of_mem [Nonempty A] {𝓑 : BasinRealization X A}
    (hDisj : Pairwise fun a b ↦ Disjoint (𝓑.basin a) (𝓑.basin b)) {a : A} {x : X}
    (hx : x ∈ 𝓑.basin a) : 𝓑.inducedProj x = a := by
  have hxDom : x ∈ 𝓑.domain := (𝓑.mem_domain_iff x).mpr ⟨a, hx⟩
  rw [BasinRealization.inducedProj_def]; simp only [hxDom, ↓reduceDIte]
  have hx' := ((𝓑.mem_domain_iff x).mp hxDom).choose_spec
  by_contra hne; exact Set.disjoint_left.mp (hDisj hne) hx' hx

/-- Disjoint basins with $F(B_a) \subseteq B_{G(a)}$ preserve `𝓑.domain` and commute with $G$. -/
theorem BasinRealization.preservesTransitionsOn_inducedProj [Nonempty A] {𝓑 : BasinRealization X A}
    (hDisj : Pairwise fun a b ↦ Disjoint (𝓑.basin a) (𝓑.basin b))
    (hStable : IsDeterministicBasinStable 𝓑 F G) :
    Set.MapsTo F 𝓑.domain 𝓑.domain ∧ PreservesTransitionsOn F G 𝓑.inducedProj 𝓑.domain := by
  rw [isDeterministicBasinStable_iff] at hStable; refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨a, hxa⟩ := (𝓑.mem_domain_iff x).mp hx
    exact (𝓑.mem_domain_iff (F x)).mpr ⟨G a, hStable a ⟨x, hxa, rfl⟩⟩
  · rw [preservesTransitionsOn_iff]; intro x hx; obtain ⟨a, hxa⟩ := (𝓑.mem_domain_iff x).mp hx
    rw [𝓑.inducedProj_eq_of_mem hDisj hxa, 𝓑.inducedProj_eq_of_mem hDisj (hStable a ⟨x, hxa, rfl⟩)]

/-- Measurable $F$ with $F(N_{\varepsilon_X}(B_a)) \subseteq B_{G(a)}$ yields $(\varepsilon_X, 0)$
robustness. -/
theorem isRobustImplementation_deterministic [PseudoEMetricSpace X] [MeasurableSpace X]
    {𝓑 : BasinRealization X A} (hF : Measurable F) {ε_X : ℝ}
    (hDist : ∀ a b : A, a ≠ b → AreDistinguishableAt ε_X (𝓑.basin a) (𝓑.basin b))
    (hStrong : ∀ a : A, F '' Metric.cthickening ε_X (𝓑.basin a) ⊆ 𝓑.basin (G a)) :
    IsRobustImplementation 𝓑 (Kernel.deterministic F hF) G ε_X 0 := by
  rw [isRobustImplementation_iff]; refine ⟨hDist, fun a x hx ↦ ?_⟩
  rw [Kernel.deterministic_apply, Measure.dirac_apply_of_mem (hStrong a ⟨x, hx, rfl⟩)]; simp

lemma BasinRealization.pairwise_disjoint_of_areDistinguishableAt [PseudoEMetricSpace X]
    {𝓑 : BasinRealization X A} {ε_X : ℝ}
    (hDist : ∀ a b : A, a ≠ b → AreDistinguishableAt ε_X (𝓑.basin a) (𝓑.basin b)) :
    Pairwise fun a b ↦ Disjoint (𝓑.basin a) (𝓑.basin b) := fun a b hab ↦
  ((areDistinguishableAt_iff _ _ _).mp (hDist a b hab)).mono
    (Metric.self_subset_cthickening (𝓑.basin a)) (Metric.self_subset_cthickening (𝓑.basin b))

/-! ### Stochastic Kernel Confusion Matrix, Measure Stability, and Multi-Step Reliability -/

section StochasticStability

variable [MeasurableSpace X]

/-- Confusion matrix entry $Q_{ab} = \mathbb{P}[x_{n+1} \in B_b \mid x_n \in B_a]$. -/
def confusionEntry (μ : Measure X) (K : Kernel X X) (𝓑 : BasinRealization X A) (a b : A) : ℝ :=
  ((μ.restrict (𝓑.basin a)).bind K).real (𝓑.basin b) / μ.real (𝓑.basin a)
lemma confusionEntry_def (μ : Measure X) (K : Kernel X X) (𝓑 : BasinRealization X A) (a b : A) :
    confusionEntry μ K 𝓑 a b =
      ((μ.restrict (𝓑.basin a)).bind K).real (𝓑.basin b) / μ.real (𝓑.basin a) := rfl

private lemma bind_restrict_univ_eq (μ : Measure X) (K : Kernel X X) [IsMarkovKernel K]
    (s : Set X) : ((μ.restrict s).bind K) Set.univ = μ s := by
  rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp

private lemma measure_ne_top_of_real_pos {μ : Measure X} {s : Set X} (h : 0 < μ.real s) :
    μ s ≠ ∞ := fun htop ↦ by
  rw [Measure.real, htop, ENNReal.toReal_top] at h; exact lt_irrefl 0 h

/-- Under $(\varepsilon_X, \delta)$-robustness, $Q_{a, G(a)} \ge 1 - \delta$ for $\mu(B_a) > 0$. -/
theorem one_sub_le_confusionEntry_of_isRobustImplementation [PseudoEMetricSpace X]
    {μ : Measure X} {K : Kernel X X} [IsMarkovKernel K] {𝓑 : BasinRealization X A} {ε_X δ : ℝ}
    {a : A} (hμ : 0 < μ.real (𝓑.basin a)) (hMeas_a : MeasurableSet (𝓑.basin a))
    (hMeas_target : MeasurableSet (𝓑.basin (G a))) (hRob : IsRobustImplementation 𝓑 K G ε_X δ) :
    1 - δ ≤ confusionEntry μ K 𝓑 a (G a) := by
  rw [confusionEntry_def]; rcases le_or_gt δ 1 with hδ | hδ
  · rw [isRobustImplementation_iff] at hRob; set ν := (μ.restrict (𝓑.basin a)).bind K
    have hν_top : ν (𝓑.basin (G a)) ≠ ∞ := ne_top_of_le_ne_top
      (bind_restrict_univ_eq μ K (𝓑.basin a) ▸ measure_ne_top_of_real_pos hμ)
      (measure_mono (Set.subset_univ _))
    have hbound : ENNReal.ofReal (1 - δ) * μ (𝓑.basin a) ≤ ν (𝓑.basin (G a)) := by
      rw [← MeasureTheory.setLIntegral_const (𝓑.basin a) (ENNReal.ofReal (1 - δ)),
        Measure.bind_apply hMeas_target K.aemeasurable]
      exact MeasureTheory.setLIntegral_mono' hMeas_a fun x hx ↦
        hRob.2 a x (Metric.self_subset_cthickening (𝓑.basin a) hx)
    have htoReal := ENNReal.toReal_mono hν_top hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ), ← Measure.real,
      ← Measure.real] at htoReal
    rwa [le_div_iff₀ hμ]
  · exact (sub_neg.mpr hδ).le.trans (div_nonneg measureReal_nonneg measureReal_nonneg)

/-- Finite-$A$ $(\varepsilon_X, \delta)$-robustness gives $\sum_{b \neq G(a)} Q_{ab} \le \delta$. -/
theorem sum_offTarget_confusionEntry_le_of_isRobustImplementation [PseudoEMetricSpace X]
    [Fintype A] [DecidableEq A] {μ : Measure X} {K : Kernel X X} [IsMarkovKernel K]
    {𝓑 : BasinRealization X A} {ε_X δ : ℝ} {a : A} (hμ : 0 < μ.real (𝓑.basin a))
    (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b)) (hRob : IsRobustImplementation 𝓑 K G ε_X δ) :
    ∑ b ∈ Finset.univ.erase (G a), confusionEntry μ K 𝓑 a b ≤ δ := by
  set ν := (μ.restrict (𝓑.basin a)).bind K
  have hν_univ : ν Set.univ ≠ ∞ :=
    bind_restrict_univ_eq μ K (𝓑.basin a) ▸ measure_ne_top_of_real_pos hμ
  have hRobCopy := hRob; rw [isRobustImplementation_iff] at hRobCopy
  have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset A)) 𝓑.basin :=
    fun _ _ _ _ hne ↦ BasinRealization.pairwise_disjoint_of_areDistinguishableAt hRobCopy.1 hne
  have hsum_real : ∑ b : A, ν.real (𝓑.basin b) ≤ μ.real (𝓑.basin a) := by
    rw [← MeasureTheory.measureReal_biUnion_finset hDisj (fun b _ ↦ hMeas b)
      (fun _ _ ↦ ne_top_of_le_ne_top hν_univ (measure_mono (Set.subset_univ _)))]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _) hν_univ).trans_eq
      (by simp [Measure.real, ν, bind_restrict_univ_eq])
  have hsum_conf : ∑ b : A, confusionEntry μ K 𝓑 a b ≤ 1 := by
    simp only [confusionEntry_def, ← Finset.sum_div]; exact (div_le_one hμ).mpr hsum_real
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset A)
    (fun b ↦ confusionEntry μ K 𝓑 a b) (Finset.mem_univ (G a))
  linarith [one_sub_le_confusionEntry_of_isRobustImplementation hμ (hMeas a) (hMeas (G a)) hRob]

/-- Measure-based one-step basin stability $S_a = \int_X K(x, B_{\mathrm{target}})\,d\mu_a(x)$. -/
def measureBasinStability (μ_a : Measure X) (K : Kernel X X) (B_target : Set X) : ℝ :=
  ∫ x, (K x).real B_target ∂μ_a
lemma measureBasinStability_def (μ_a : Measure X) (K : Kernel X X) (B_target : Set X) :
    measureBasinStability μ_a K B_target = ∫ x, (K x).real B_target ∂μ_a := rfl

/-- If $\mu_a(B_a) = 1$ and $K(x, B_{G(a)}) \ge 1 - \delta$ on $B_a$, then $S_a \ge 1 - \delta$. -/
theorem one_sub_le_measureBasinStability {μ_a : Measure X} [IsProbabilityMeasure μ_a]
    {K : Kernel X X} [IsMarkovKernel K] {𝓑 : BasinRealization X A} {a : A} {δ : ℝ}
    (hMeas_a : MeasurableSet (𝓑.basin a)) (hMeas_target : MeasurableSet (𝓑.basin (G a)))
    (hSupp : μ_a (𝓑.basin a) = 1)
    (hKernel : ∀ x ∈ 𝓑.basin a, ENNReal.ofReal (1 - δ) ≤ K x (𝓑.basin (G a))) :
    1 - δ ≤ measureBasinStability μ_a K (𝓑.basin (G a)) := by
  rw [measureBasinStability_def]
  have hMeasFun := (Kernel.measurable_coe K hMeas_target).ennreal_toReal
  have hInt : Integrable (fun x ↦ (K x).real (𝓑.basin (G a))) μ_a := by
    refine Integrable.of_bound hMeasFun.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
      (by simp [Measure.real])
  have hae : ∀ᵐ x ∂μ_a, x ∈ 𝓑.basin a := ae_iff.mpr ((prob_compl_eq_zero_iff hMeas_a).mpr hSupp)
  rcases le_or_gt δ 1 with hδ | hδ
  · have hae_le : (fun _ : X ↦ 1 - δ) ≤ᵐ[μ_a] fun x ↦ (K x).real (𝓑.basin (G a)) := by
      filter_upwards [hae] with x hx
      have hle := ENNReal.toReal_mono (measure_ne_top (K x) _) (hKernel x hx)
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ), ← Measure.real] at hle
    simpa using integral_mono_ae (integrable_const (1 - δ)) hInt hae_le
  · exact (sub_neg.mpr hδ).le.trans (integral_nonneg fun _ ↦ measureReal_nonneg)

/-- Recursive $T$-step probability that a trajectory visits $B_{G^m(a)}$ for $1 \le m \le T$. -/
def multiStepSuccessProb (K : Kernel X X) (𝓑 : BasinRealization X A) (G : A → A) :
    ℕ → A → X → ℝ≥0∞
  | 0, _, _ => 1
  | T + 1, a, x => ∫⁻ y in 𝓑.basin (G a), multiStepSuccessProb K 𝓑 G T (G a) y ∂(K x)
@[simp, grind =] lemma multiStepSuccessProb_zero (K : Kernel X X) (𝓑 : BasinRealization X A)
    (G : A → A) (a : A) (x : X) : multiStepSuccessProb K 𝓑 G 0 a x = 1 := rfl
lemma multiStepSuccessProb_succ (K : Kernel X X) (𝓑 : BasinRealization X A) (G : A → A)
    (T : ℕ) (a : A) (x : X) : multiStepSuccessProb K 𝓑 G (T + 1) a x =
      ∫⁻ y in 𝓑.basin (G a), multiStepSuccessProb K 𝓑 G T (G a) y ∂(K x) := rfl

/-- At $T = 1$, `multiStepSuccessProb` equals the one-step target probability $K(x, B_{G(a)})$. -/
@[simp] theorem multiStepSuccessProb_one (K : Kernel X X) (𝓑 : BasinRealization X A) (G : A → A)
    (a : A) (x : X) : multiStepSuccessProb K 𝓑 G 1 a x = K x (𝓑.basin (G a)) := by
  simp [multiStepSuccessProb_succ]

/-- Under any Markov kernel $K$, the $T$-step correct-trajectory probability is at most $1$. -/
theorem multiStepSuccessProb_le_one (K : Kernel X X) [IsMarkovKernel K]
    (𝓑 : BasinRealization X A) (G : A → A) (T : ℕ) (a : A) (x : X) :
    multiStepSuccessProb K 𝓑 G T a x ≤ 1 := by
  induction T generalizing a x with
  | zero => exact le_rfl
  | succ T ih =>
    exact multiStepSuccessProb_succ K 𝓑 G T a x ▸ (MeasureTheory.lintegral_mono
      fun y ↦ ih (G a) y).trans (by simpa using (prob_le_one : K x (𝓑.basin (G a)) ≤ 1))

private lemma bernoulli_one_sub_mul_le_pow {δ : ℝ} (hδ : δ ≤ 1) (T : ℕ) :
    1 - (T : ℝ) * δ ≤ (1 - δ) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    push_cast; exact (show 1 - (T + 1) * δ ≤ (1 - (T : ℝ) * δ) * (1 - δ) by
      nlinarith [Nat.cast_nonneg (α := ℝ) T, sq_nonneg δ]).trans
      ((mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ)).trans_eq (pow_succ _ _).symm)

/-- Geometric $T$-step reliability bound $(1 - \delta)^T$ from $x_0 \in B_{a_0}$. -/
theorem ofReal_one_sub_pow_le_multiStepSuccessProb {K : Kernel X X} {𝓑 : BasinRealization X A}
    {δ : ℝ} (hδ : δ ≤ 1) (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b))
    (hStep : ∀ a : A, ∀ x ∈ 𝓑.basin a, ENNReal.ofReal (1 - δ) ≤ K x (𝓑.basin (G a)))
    (T : ℕ) {a₀ : A} {x₀ : X} (hx₀ : x₀ ∈ 𝓑.basin a₀) :
    ENNReal.ofReal ((1 - δ) ^ T) ≤ multiStepSuccessProb K 𝓑 G T a₀ x₀ := by
  induction T generalizing a₀ x₀ with
  | zero => simp
  | succ T ih =>
    rw [multiStepSuccessProb_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hδ) T)]
    exact (mul_le_mul_of_nonneg_left (hStep a₀ x₀ hx₀) zero_le).trans
      (MeasureTheory.setLIntegral_const (𝓑.basin (G a₀)) _ ▸
        MeasureTheory.setLIntegral_mono' (hMeas (G a₀)) fun _ hy ↦ ih hy)

/-- Union-bound $T$-step reliability lower bound $1 - T\delta$ from $x_0 \in B_{a_0}$. -/
theorem ofReal_one_sub_mul_le_multiStepSuccessProb {K : Kernel X X} {𝓑 : BasinRealization X A}
    {δ : ℝ} (hδ : δ ≤ 1) (hMeas : ∀ b : A, MeasurableSet (𝓑.basin b))
    (hStep : ∀ a : A, ∀ x ∈ 𝓑.basin a, ENNReal.ofReal (1 - δ) ≤ K x (𝓑.basin (G a)))
    (T : ℕ) {a₀ : A} {x₀ : X} (hx₀ : x₀ ∈ 𝓑.basin a₀) :
    ENNReal.ofReal (1 - (T : ℝ) * δ) ≤ multiStepSuccessProb K 𝓑 G T a₀ x₀ :=
  (ENNReal.ofReal_le_ofReal (bernoulli_one_sub_mul_le_pow hδ T)).trans
    (ofReal_one_sub_pow_le_multiStepSuccessProb hδ hMeas hStep T hx₀)

/-- Exponential upper bound $(1 - \delta)^T \le \exp(-T\delta)$ for $\delta \le 1$. -/
theorem one_sub_pow_le_exp_neg_mul {δ : ℝ} (hδ : δ ≤ 1) (T : ℕ) :
    (1 - δ) ^ T ≤ Real.exp (-(T : ℝ) * δ) :=
  (pow_le_pow_left₀ (sub_nonneg.mpr hδ)
    (show 1 - δ ≤ Real.exp (-δ) by linarith [Real.add_one_le_exp (-δ)]) T).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)

end StochasticStability

/-! ### Five Structural Failure Modes of Physical Symbolization -/

/-- Basin aliasing: overlapping closed $\varepsilon_X$-thickenings
$N_{\varepsilon_X}(B_1) \cap N_{\varepsilon_X}(B_2) \neq \varnothing$. -/
def HasBasinAliasing [PseudoEMetricSpace X] (ε_X : ℝ) (B₁ B₂ : Set X) : Prop :=
  (Metric.cthickening ε_X B₁ ∩ Metric.cthickening ε_X B₂).Nonempty
@[simp, grind =] lemma hasBasinAliasing_iff [PseudoEMetricSpace X] (ε_X : ℝ) (B₁ B₂ : Set X) :
    HasBasinAliasing ε_X B₁ B₂ ↔
      (Metric.cthickening ε_X B₁ ∩ Metric.cthickening ε_X B₂).Nonempty := Iff.rfl

/-- Basin aliasing at scale $\varepsilon_X$ is the negation of `AreDistinguishableAt`. -/
theorem hasBasinAliasing_iff_not_areDistinguishableAt [PseudoEMetricSpace X]
    (ε_X : ℝ) (B₁ B₂ : Set X) : HasBasinAliasing ε_X B₁ B₂ ↔ ¬ AreDistinguishableAt ε_X B₁ B₂ := by
  rw [hasBasinAliasing_iff, areDistinguishableAt_iff, Set.not_disjoint_iff_nonempty_inter]

/-- Aliasing prevents any `dec : X → A` from separating thickenings into $a_1 \neq a_2$. -/
theorem not_exists_classifier_of_hasBasinAliasing [PseudoEMetricSpace X]
    {ε_X : ℝ} {B₁ B₂ : Set X} {a₁ a₂ : A} (hAlias : HasBasinAliasing ε_X B₁ B₂) (hne : a₁ ≠ a₂) :
    ¬ ∃ dec : X → A, (∀ x ∈ Metric.cthickening ε_X B₁, dec x = a₁) ∧
      (∀ x ∈ Metric.cthickening ε_X B₂, dec x = a₂) := by
  rintro ⟨dec, h₁, h₂⟩; obtain ⟨z, hz₁, hz₂⟩ := hAlias
  exact hne ((h₁ z hz₁).symm.trans (h₂ z hz₂))

/-- Representative dependence: $\Pi(x) = \Pi(x')$ with $\Pi(F(x)) \neq \Pi(F(x'))$ on $U$. -/
def HasRepresentativeDependence (F : X → X) (proj : X → A) (U : Set X) : Prop :=
  ∃ x ∈ U, ∃ x' ∈ U, proj x = proj x' ∧ proj (F x) ≠ proj (F x')
@[simp, grind =] lemma hasRepresentativeDependence_iff
    (F : X → X) (proj : X → A) (U : Set X) : HasRepresentativeDependence F proj U ↔
      ∃ x ∈ U, ∃ x' ∈ U, proj x = proj x' ∧ proj (F x) ≠ proj (F x') := Iff.rfl

/-- Representative dependence on $U$ is equivalent to `¬ PreservesEquivOn F proj U`. -/
theorem hasRepresentativeDependence_iff_not_preservesEquivOn
    (F : X → X) (proj : X → A) (U : Set X) :
    HasRepresentativeDependence F proj U ↔ ¬ PreservesEquivOn F proj U := by
  rw [hasRepresentativeDependence_iff, preservesEquivOn_iff]; push Not; rfl

/-- Representative dependence on $U$ rules out any $G : A \to A$ commuting with $F$ under $\Pi$. -/
theorem not_exists_transition_of_hasRepresentativeDependence
    (hRep : HasRepresentativeDependence F proj U) :
    ¬ ∃ G : A → A, PreservesTransitionsOn F G proj U :=
  mt (preservesEquivOn_iff_exists_transition F proj U).mpr
    ((hasRepresentativeDependence_iff_not_preservesEquivOn F proj U).mp hRep)

/-- Basin safety-margin guarantee: $d_X(y, F(x)) \le \varepsilon_X < m_a(x) \implies y \in
B_{G(a)}$. -/
theorem mem_target_basin_of_dist_le_of_lt_safetyMargin [PseudoMetricSpace X]
    {𝓑 : BasinRealization X A} {a : A} {x y : X} {ε_X : ℝ}
    (hMargin : ε_X < safetyMargin 𝓑 F G a x) (hd : dist y (F x) ≤ ε_X) : y ∈ 𝓑.basin (G a) := by
  rw [safetyMargin_def] at hMargin; rw [dist_comm] at hd
  exact Set.notMem_compl_iff.mp (Metric.notMem_of_dist_lt_infDist (hd.trans_lt hMargin))

/-- Basin-escape sharpness: $(B_{G(a)})^c \neq \varnothing$ and $m_a(x) < \varepsilon_X$ witness
perturbation escape from $B_{G(a)}$. -/
theorem exists_outside_target_basin_of_safetyMargin_lt [PseudoMetricSpace X]
    {𝓑 : BasinRealization X A} {a : A} {x : X} {ε_X : ℝ}
    (hCompl : ((𝓑.basin (G a))ᶜ).Nonempty) (hMargin : safetyMargin 𝓑 F G a x < ε_X) :
    ∃ y : X, dist y (F x) < ε_X ∧ y ∉ 𝓑.basin (G a) := by
  obtain ⟨y, hyCompl, hdist⟩ :=
    (Metric.infDist_lt_iff hCompl).mp (safetyMargin_def 𝓑 F G a x ▸ hMargin)
  exact ⟨y, by rwa [dist_comm], hyCompl⟩

/-- Multi-step wave-field evolution iterating $H_{k+1} = W_{r_k, \sigma_k}(H_k)$ for $m$ steps. -/
def iterateWriteWave {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) : ℕ → 𝓗 → 𝓗
  | 0, H => H
  | m + 1, H => writeWave lam ψ (r m) (σ m) (iterateWriteWave lam ψ r σ m H)
@[simp, grind =] lemma iterateWriteWave_zero {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (H : 𝓗) :
    iterateWriteWave lam ψ r σ 0 H = H := rfl
@[simp, grind =] lemma iterateWriteWave_succ {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (m : ℕ) (H : 𝓗) :
    iterateWriteWave lam ψ r σ (m + 1) H =
      writeWave lam ψ (r m) (σ m) (iterateWriteWave lam ψ r σ m H) := rfl

/-- Under shared subsequent impacts, wave-field differences contract as $\lambda^m (H - H')$. -/
theorem iterateWriteWave_sub {𝓗 : Type u} [AddCommGroup 𝓗] [Module ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (m : ℕ) (H H' : 𝓗) :
    iterateWriteWave lam ψ r σ m H - iterateWriteWave lam ψ r σ m H' = (lam ^ m) • (H - H') := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterateWriteWave_succ, iterateWriteWave_succ, writeWave_def, writeWave_def,
      add_sub_add_right_eq_sub, ← smul_sub, ih, smul_smul, pow_succ']

/-- Norm contraction $\lVert F_H^m(H) - F_H^m(H') \rVert = |\lambda|^m \lVert H - H' \rVert$. -/
theorem norm_iterateWriteWave_sub {𝓗 : Type u} [SeminormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (m : ℕ) (H H' : 𝓗) :
    ‖iterateWriteWave lam ψ r σ m H - iterateWriteWave lam ψ r σ m H'‖ = |lam| ^ m * ‖H - H'‖ := by
  rw [iterateWriteWave_sub, norm_smul, Real.norm_eq_abs, abs_pow]

/-- Memory-decay distinguishability horizon: $\lambda^m D_0 \le 2\varepsilon_H \iff m \ge M_e
\log(D_0 / (2\varepsilon_H))$. -/
theorem memoryDecay_pow_mul_le_iff_horizon {M_e D₀ ε_H : ℝ}
    (hM : 0 < M_e) (hD : 0 < D₀) (hε : 0 < ε_H) (m : ℕ) :
    (memoryDecay M_e) ^ m * D₀ ≤ 2 * ε_H ↔ M_e * Real.log (D₀ / (2 * ε_H)) ≤ (m : ℝ) := by
  have h2ε : 0 < 2 * ε_H := by positivity
  rw [memoryDecay_def, ← Real.exp_nat_mul, show (m : ℝ) * (-1 / M_e) = -(m : ℝ) / M_e by ring,
    ← le_div_iff₀ hD, ← Real.le_log_iff_exp_le (div_pos h2ε hD),
    show 2 * ε_H / D₀ = (D₀ / (2 * ε_H))⁻¹ by rw [inv_div], Real.log_inv, div_le_iff₀ hM]
  constructor <;> intro h <;> linarith

/-- Transition deformation: commutation on $U_0 \subseteq U$ failing on $U \setminus U_0$. -/
def HasTransitionDeformation (F : X → X) (G : A → A) (proj : X → A) (U₀ U : Set X) : Prop :=
  U₀ ⊆ U ∧ PreservesTransitionsOn F G proj U₀ ∧ ∃ x ∈ U \ U₀, proj (F x) ≠ G (proj x)
@[simp, grind =] lemma hasTransitionDeformation_iff
    (F : X → X) (G : A → A) (proj : X → A) (U₀ U : Set X) :
    HasTransitionDeformation F G proj U₀ U ↔
      U₀ ⊆ U ∧ PreservesTransitionsOn F G proj U₀ ∧
        ∃ x ∈ U \ U₀, proj (F x) ≠ G (proj x) := Iff.rfl

/-- Transition deformation between $U_0$ and $U$ implies `¬ PreservesTransitionsOn F G proj U`. -/
theorem HasTransitionDeformation.not_preservesTransitionsOn {U₀ : Set X}
    (hDef : HasTransitionDeformation F G proj U₀ U) : ¬ PreservesTransitionsOn F G proj U := by
  rcases hDef with ⟨_, _, x, ⟨hxU, _⟩, hne⟩
  rw [preservesTransitionsOn_iff]; exact fun hAll ↦ hne (hAll x hxU)

/-- Concrete nonlinear witness of transition deformation for $F(x) = x^2$ on $(0, 1) \subset
(-2, 1)$. -/
theorem hasTransitionDeformation_sq_threshold :
    HasTransitionDeformation (fun x : ℝ ↦ x ^ 2) id
      (fun x : ℝ ↦ if x < 1 then (0 : Fin 2) else 1) (Set.Ioo 0 1) (Set.Ioo (-2) 1) :=
  (hasTransitionDeformation_iff _ _ _ _ _).mpr
    ⟨fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩, (preservesTransitionsOn_iff _ _ _ _).mpr
      fun x hx ↦ by simp [hx.2, show x ^ 2 < 1 by nlinarith [hx.1, hx.2]],
    ⟨-(3 / 2 : ℝ), ⟨⟨by norm_num, by norm_num⟩, fun h ↦ by linarith [h.1]⟩, by norm_num⟩⟩

end Papers.arxiv_2607_23902
