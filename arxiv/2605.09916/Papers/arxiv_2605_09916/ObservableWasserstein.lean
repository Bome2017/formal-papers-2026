module

public import Papers.arxiv_2605_09916.LipschitzTransform
public import Papers.arxiv_2605_09916.StratifiedInjectivity
public import TauCeti.MeasureTheory.OptimalTransport.Gluing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The Observable Wasserstein Distance

For a pseudometric or Polish metric space $X$ and exponent $p \in [1, \infty]$, this module
formalizes the observable Wasserstein distance $\theta_p(\mu, \nu)$ and its restricted hierarchy
$\theta_{p,n}(\mu, \nu)$ ($0 \le n \le \infty$) on $W_p(X)$, the $L^q$-averaged variant
$\rho_{p,q}(\mu, \nu)$, the isometric coincidence $\theta_1 = w_1$ via Kantorovich–Rubinstein
duality, the pushforward-coupling lifting property via gluing, compact-space diameter Hölder
comparisons, and the topological equivalence of $\theta_p$ and $w_p$ on compact metric spaces
for $1 \le p < \infty$.

## Main declarations

- `wassersteinEDist_lipschitzTransform_le`, `dist_wassersteinLipschitzTransform_le`:
  pushforward contraction $w_p(f_\sharp \mu, f_\sharp \nu) \le w_p(\mu, \nu)$ for
  $f \in \Lambda(X)$.
- `observableWassersteinEDist`, `observableWassersteinDist`,
  `restrictedObservableWassersteinEDist`, `restrictedObservableWassersteinDist`,
  `observableWassersteinDist_eq_iSup`, `restrictedObservableWassersteinDist_eq_iSup`:
  observable Wasserstein distances $\theta_p$ and $\theta_{p,n}$ ($0 \le n \le \infty$).
- `observableWassersteinDist_eq_zero_iff`, `restrictedObservableWassersteinDist_top_eq_zero_iff`,
  `restrictedObservableWassersteinDist_eq_zero_iff_of_nDistanceTransform_eq`,
  `restrictedObservableWassersteinDist_mono`,
  `restrictedObservableWassersteinDist_le_observableWassersteinDist`,
  `observableWassersteinDist_le_dist`, `ObservableWassersteinSpace`:
  metric axioms on $W_p(X)$ and $\Omega_{p,n}(X)$, and the chain
  $\theta_{p,m} \le \theta_{p,n} \le \theta_p \le w_p$.
- `avgObservableWassersteinDist`,
  `avgObservableWassersteinDist_le_rpow_mul_restrictedObservableWassersteinDist_zero`:
  the $L^q$-averaged observable distance $\rho_{p,q}(\mu, \nu)$ and its upper bound
  $\mathrm{vol}(X)^{1/q}\,\theta_{p,0}(\mu, \nu)$.
- `observableWassersteinEDist_one_eq_wassersteinEDist`, `observableWassersteinDist_one_eq_dist`:
  equality $\theta_1(\mu, \nu) = w_1(\mu, \nu)$ on separable standard Borel pseudometric spaces.
- `exists_isCoupling_map_prodMap_eq`,
  `wassersteinEDist_rpow_lipschitzTransform_eq_iInf_isCoupling`,
  `observableWassersteinDist_mono_exponent`, `observableWassersteinDist_le_diam_rpow_mul`,
  `dist_le_diam_rpow_mul`, `tendsto_iff_tendsto_observableWassersteinDist_zero`,
  `observableWassersteinHomeomorph`:
  coupling lifting along pushforwards, compact-space diameter Hölder bounds, and topological
  equivalence of $\theta_p$ and $w_p$ for $1 \le p < \infty$.

## Source correspondence

- `\label{S:odistances}`, `\label{L:bound}` (`arXiv:2605.09916`, Section 4):
  `wassersteinEDist_lipschitzTransform_le`, `dist_wassersteinLipschitzTransform_le`.
- `\label{P:distance}` (`arXiv:2605.09916`, Section 4):
  `observableWassersteinEDist`, `observableWassersteinDist`,
  `restrictedObservableWassersteinEDist`, `restrictedObservableWassersteinDist`,
  `observableWassersteinDist_eq_iSup`, `restrictedObservableWassersteinDist_eq_iSup`,
  `observableWassersteinDist_eq_zero_iff`, `restrictedObservableWassersteinDist_top_eq_zero_iff`,
  `restrictedObservableWassersteinDist_eq_zero_iff_of_nDistanceTransform_eq`,
  `restrictedObservableWassersteinDist_eq_zero_iff_of_mem_supportDimSubspace`,
  `restrictedObservableWassersteinDist_mono`,
  `restrictedObservableWassersteinDist_le_observableWassersteinDist`,
  `observableWassersteinDist_le_dist`, `ObservableWassersteinSpace`.
- `\label{rmk:LpVersion}` (`arXiv:2605.09916`, Section 4):
  `avgObservableWassersteinDist`,
  `avgObservableWassersteinDist_le_rpow_mul_restrictedObservableWassersteinDist_zero`.
- `\label{prop:equivalence_p_equals_1}` (`arXiv:2605.09916`, Section 4):
  `observableWassersteinEDist_one_eq_wassersteinEDist`, `observableWassersteinDist_one_eq_dist`.
- `\label{cor:topologically_equivalent}` (`arXiv:2605.09916`, Section 4):
  `exists_isCoupling_map_prodMap_eq`,
  `wassersteinEDist_rpow_lipschitzTransform_eq_iInf_isCoupling`,
  `observableWassersteinDist_mono_exponent`, `observableWassersteinDist_le_diam_rpow_mul`,
  `dist_le_diam_rpow_mul`, `exists_compact_holder_linear_exponent_counterexample`,
  `tendsto_iff_tendsto_observableWassersteinDist_zero`, `observableWassersteinHomeomorph`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09916

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Pushforward contraction for metric observables -/

section PushforwardBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Pushforward contraction** (extended distance): for every $1$-Lipschitz observable
$f \in \Lambda(X)$ and $p \in [0, \infty]$,
$W_p(f_\sharp \mu, f_\sharp \nu) \le W_p(\mu, \nu)$. -/
theorem wassersteinEDist_lipschitzTransform_le (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X)
    (f : MetricObservable X) :
    TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
        (lipschitzTransform ν f : Measure ℝ) ≤
      TauCeti.wassersteinEDist p (μ : Measure X) (ν : Measure X) := by
  simpa only [toMeasure_lipschitzTransform, ENNReal.coe_one, one_mul] using
    TauCeti.wassersteinEDist_map_le_mul (p := p) measurable_edist f.measurable f.lipschitz
      (μ : Measure X) (ν : Measure X)

/-- **Pushforward contraction** (real-valued distance on $W_p(X)$): for $1 \le p \le \infty$,
$\mu, \nu \in W_p(X)$, and $f \in \Lambda(X)$,
$w_p(T_\mu(f), T_\nu(f)) \le w_p(\mu, \nu)$. -/
theorem dist_wassersteinLipschitzTransform_le [StandardBorelSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : TauCeti.WassersteinSpace p X) (f : MetricObservable X) :
    dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform ν f) ≤ dist μ ν := by
  rw [dist_edist, dist_edist]
  have hfin : edist μ ν ≠ ∞ :=
    TauCeti.WassersteinSpace.edist_def μ ν ▸
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  refine ENNReal.toReal_mono hfin ?_
  simpa only [TauCeti.WassersteinSpace.edist_def, coe_wassersteinLipschitzTransform] using
    wassersteinEDist_lipschitzTransform_le p (μ : ProbabilityMeasure X)
      (ν : ProbabilityMeasure X) f

end PushforwardBound

/-! ### Observable Wasserstein distances $\theta_p$ and $\theta_{p,n}$ -/

section ExtendedDefinitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Extended **observable Wasserstein $p$-distance**
$\theta_p(\mu, \nu) = \sup_{f \in \Lambda(X)} W_p(f_\sharp \mu, f_\sharp \nu)$ on $P(X)$. -/
noncomputable def observableWassersteinEDist (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ f : MetricObservable X,
    TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
      (lipschitzTransform ν f : Measure ℝ)

theorem observableWassersteinEDist_def (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) :
    observableWassersteinEDist p μ ν =
      ⨆ f : MetricObservable X,
        TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
          (lipschitzTransform ν f : Measure ℝ) := rfl

/-- Extended **restricted observable Wasserstein $p$-distance**
$\theta_{p,n}(\mu, \nu) = \sup_{f \in \Lambda_n(X)} W_p(f_\sharp \mu, f_\sharp \nu)$
for $n \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def restrictedObservableWassersteinEDist (p : ℝ≥0∞) (n : ℕ∞)
    (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ f : observableSubspaceENat (X := X) n,
    TauCeti.wassersteinEDist p (lipschitzTransform μ f.1 : Measure ℝ)
      (lipschitzTransform ν f.1 : Measure ℝ)

theorem restrictedObservableWassersteinEDist_def (p : ℝ≥0∞) (n : ℕ∞)
    (μ ν : ProbabilityMeasure X) :
    restrictedObservableWassersteinEDist p n μ ν =
      ⨆ f : observableSubspaceENat (X := X) n,
        TauCeti.wassersteinEDist p (lipschitzTransform μ f.1 : Measure ℝ)
          (lipschitzTransform ν f.1 : Measure ℝ) := rfl

/-- Monotonicity $\theta_{p,m}(\mu, \nu) \le \theta_{p,n}(\mu, \nu)$ for $m \le n$. -/
theorem restrictedObservableWassersteinEDist_mono (p : ℝ≥0∞) {m n : ℕ∞} (hmn : m ≤ n)
    (μ ν : ProbabilityMeasure X) :
    restrictedObservableWassersteinEDist p m μ ν ≤
      restrictedObservableWassersteinEDist p n μ ν :=
  iSup_le fun f ↦
    le_iSup (fun g : observableSubspaceENat (X := X) n ↦
      TauCeti.wassersteinEDist p (lipschitzTransform μ g.1 : Measure ℝ)
        (lipschitzTransform ν g.1 : Measure ℝ)) ⟨f.1, observableSubspaceENat_mono hmn f.2⟩

/-- Comparison $\theta_{p,n}(\mu, \nu) \le \theta_p(\mu, \nu)$ between restricted and full
observable Wasserstein extended distances. -/
theorem restrictedObservableWassersteinEDist_le_observableWassersteinEDist (p : ℝ≥0∞) (n : ℕ∞)
    (μ ν : ProbabilityMeasure X) :
    restrictedObservableWassersteinEDist p n μ ν ≤ observableWassersteinEDist p μ ν :=
  iSup_le fun f ↦
    le_iSup (fun g : MetricObservable X ↦
      TauCeti.wassersteinEDist p (lipschitzTransform μ g : Measure ℝ)
        (lipschitzTransform ν g : Measure ℝ)) f.1

/-- Self-distance $\theta_p(\mu, \mu) = 0$. -/
@[simp] theorem observableWassersteinEDist_self (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    observableWassersteinEDist p μ μ = 0 := by
  simp [observableWassersteinEDist]

/-- Self-distance $\theta_{p,n}(\mu, \mu) = 0$. -/
@[simp] theorem restrictedObservableWassersteinEDist_self (p : ℝ≥0∞) (n : ℕ∞)
    (μ : ProbabilityMeasure X) :
    restrictedObservableWassersteinEDist p n μ μ = 0 := by
  simp [restrictedObservableWassersteinEDist]

/-- Symmetry $\theta_p(\mu, \nu) = \theta_p(\nu, \mu)$. -/
theorem observableWassersteinEDist_comm (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) :
    observableWassersteinEDist p μ ν = observableWassersteinEDist p ν μ := by
  simp only [observableWassersteinEDist]
  exact iSup_congr fun f ↦ TauCeti.wassersteinEDist_comm measurable_edist p _ _

/-- Symmetry $\theta_{p,n}(\mu, \nu) = \theta_{p,n}(\nu, \mu)$. -/
theorem restrictedObservableWassersteinEDist_comm (p : ℝ≥0∞) (n : ℕ∞)
    (μ ν : ProbabilityMeasure X) :
    restrictedObservableWassersteinEDist p n μ ν =
      restrictedObservableWassersteinEDist p n ν μ := by
  simp only [restrictedObservableWassersteinEDist]
  exact iSup_congr fun f ↦ TauCeti.wassersteinEDist_comm measurable_edist p _ _

/-- Triangle inequality $\theta_p(\mu, \rho) \le \theta_p(\mu, \nu) + \theta_p(\nu, \rho)$ for
$1 \le p$. -/
theorem observableWassersteinEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν ρ : ProbabilityMeasure X) :
    observableWassersteinEDist p μ ρ ≤
      observableWassersteinEDist p μ ν + observableWassersteinEDist p ν ρ := by
  refine iSup_le fun f ↦ ?_
  calc
    TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
        (lipschitzTransform ρ f : Measure ℝ)
      ≤ TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
          (lipschitzTransform ν f : Measure ℝ) +
        TauCeti.wassersteinEDist p (lipschitzTransform ν f : Measure ℝ)
          (lipschitzTransform ρ f : Measure ℝ) :=
      TauCeti.wassersteinEDist_triangle measurable_edist hp _ _ _
    _ ≤ observableWassersteinEDist p μ ν + observableWassersteinEDist p ν ρ :=
      add_le_add
        (le_iSup (fun g : MetricObservable X ↦
          TauCeti.wassersteinEDist p (lipschitzTransform μ g : Measure ℝ)
            (lipschitzTransform ν g : Measure ℝ)) f)
        (le_iSup (fun g : MetricObservable X ↦
          TauCeti.wassersteinEDist p (lipschitzTransform ν g : Measure ℝ)
            (lipschitzTransform ρ g : Measure ℝ)) f)

/-- Triangle inequality
$\theta_{p,n}(\mu, \rho) \le \theta_{p,n}(\mu, \nu) + \theta_{p,n}(\nu, \rho)$ for $1 \le p$. -/
theorem restrictedObservableWassersteinEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ∞)
    (μ ν ρ : ProbabilityMeasure X) :
    restrictedObservableWassersteinEDist p n μ ρ ≤
      restrictedObservableWassersteinEDist p n μ ν +
        restrictedObservableWassersteinEDist p n ν ρ := by
  refine iSup_le fun f ↦ ?_
  calc
    TauCeti.wassersteinEDist p (lipschitzTransform μ f.1 : Measure ℝ)
        (lipschitzTransform ρ f.1 : Measure ℝ)
      ≤ TauCeti.wassersteinEDist p (lipschitzTransform μ f.1 : Measure ℝ)
          (lipschitzTransform ν f.1 : Measure ℝ) +
        TauCeti.wassersteinEDist p (lipschitzTransform ν f.1 : Measure ℝ)
          (lipschitzTransform ρ f.1 : Measure ℝ) :=
      TauCeti.wassersteinEDist_triangle measurable_edist hp _ _ _
    _ ≤ restrictedObservableWassersteinEDist p n μ ν +
          restrictedObservableWassersteinEDist p n ν ρ :=
      add_le_add
        (le_iSup (fun g : observableSubspaceENat (X := X) n ↦
          TauCeti.wassersteinEDist p (lipschitzTransform μ g.1 : Measure ℝ)
            (lipschitzTransform ν g.1 : Measure ℝ)) f)
        (le_iSup (fun g : observableSubspaceENat (X := X) n ↦
          TauCeti.wassersteinEDist p (lipschitzTransform ν g.1 : Measure ℝ)
            (lipschitzTransform ρ g.1 : Measure ℝ)) f)

/-- Upper bound $\theta_p(\mu, \nu) \le W_p(\mu, \nu)$ on $P(X)$ when open sets are measurable. -/
theorem observableWassersteinEDist_le_wassersteinEDist [OpensMeasurableSpace X] (p : ℝ≥0∞)
    (μ ν : ProbabilityMeasure X) :
    observableWassersteinEDist p μ ν ≤
      TauCeti.wassersteinEDist p (μ : Measure X) (ν : Measure X) :=
  iSup_le fun f ↦ wassersteinEDist_lipschitzTransform_le p μ ν f

/-- The real-valued **observable Wasserstein $p$-distance**
$\theta_p(\mu, \nu) = \sup_{f \in \Lambda(X)} w_p(T_\mu(f), T_\nu(f))$ on $W_p(X)$. -/
noncomputable def observableWassersteinDist {p : ℝ≥0∞}
    (μ ν : TauCeti.WassersteinSpace p X) : ℝ :=
  (observableWassersteinEDist p (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure X)).toReal

theorem observableWassersteinDist_def {p : ℝ≥0∞} (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ ν =
      (observableWassersteinEDist p (μ : ProbabilityMeasure X)
        (ν : ProbabilityMeasure X)).toReal := rfl

/-- The real-valued **restricted observable Wasserstein $p$-distance**
$\theta_{p,n}(\mu, \nu) = \sup_{f \in \Lambda_n(X)} w_p(T_\mu^n(f), T_\nu^n(f))$ on $W_p(X)$
for $n \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def restrictedObservableWassersteinDist {p : ℝ≥0∞} (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) : ℝ :=
  (restrictedObservableWassersteinEDist p n (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure X)).toReal

theorem restrictedObservableWassersteinDist_def {p : ℝ≥0∞} (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist n μ ν =
      (restrictedObservableWassersteinEDist p n (μ : ProbabilityMeasure X)
        (ν : ProbabilityMeasure X)).toReal := rfl

/-- Non-negativity $\theta_p(\mu, \nu) \ge 0$. -/
theorem observableWassersteinDist_nonneg {p : ℝ≥0∞} (μ ν : TauCeti.WassersteinSpace p X) :
    0 ≤ observableWassersteinDist μ ν :=
  ENNReal.toReal_nonneg

/-- Non-negativity $\theta_{p,n}(\mu, \nu) \ge 0$. -/
theorem restrictedObservableWassersteinDist_nonneg {p : ℝ≥0∞} (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    0 ≤ restrictedObservableWassersteinDist n μ ν :=
  ENNReal.toReal_nonneg

/-- Self-distance $\theta_p(\mu, \mu) = 0$. -/
@[simp] theorem observableWassersteinDist_self {p : ℝ≥0∞}
    (μ : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ μ = 0 := by
  simp [observableWassersteinDist]

/-- Self-distance $\theta_{p,n}(\mu, \mu) = 0$. -/
@[simp] theorem restrictedObservableWassersteinDist_self {p : ℝ≥0∞} (n : ℕ∞)
    (μ : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist n μ μ = 0 := by
  simp [restrictedObservableWassersteinDist]

/-- Symmetry $\theta_p(\mu, \nu) = \theta_p(\nu, \mu)$. -/
theorem observableWassersteinDist_comm {p : ℝ≥0∞} (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ ν = observableWassersteinDist ν μ := by
  rw [observableWassersteinDist_def, observableWassersteinDist_def,
    observableWassersteinEDist_comm]

/-- Symmetry $\theta_{p,n}(\mu, \nu) = \theta_{p,n}(\nu, \mu)$. -/
theorem restrictedObservableWassersteinDist_comm {p : ℝ≥0∞} (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist n μ ν = restrictedObservableWassersteinDist n ν μ := by
  rw [restrictedObservableWassersteinDist_def, restrictedObservableWassersteinDist_def,
    restrictedObservableWassersteinEDist_comm]

end ExtendedDefinitions

/-! ### Finiteness, supremum formulas, triangle inequalities, and monotonicity -/

section Finiteness

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {p : ℝ≥0∞}

/-- Finiteness of $\theta_p(\mu, \nu)$ on $W_p(X)$. -/
theorem observableWassersteinEDist_ne_top (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinEDist p (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure X) ≠ ∞ :=
  ne_top_of_le_ne_top
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
    (observableWassersteinEDist_le_wassersteinEDist p (μ : ProbabilityMeasure X)
      (ν : ProbabilityMeasure X))

/-- Finiteness of $\theta_{p,n}(\mu, \nu)$ on $W_p(X)$. -/
theorem restrictedObservableWassersteinEDist_ne_top (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinEDist p n (μ : ProbabilityMeasure X)
      (ν : ProbabilityMeasure X) ≠ ∞ :=
  ne_top_of_le_ne_top (observableWassersteinEDist_ne_top μ ν)
    (restrictedObservableWassersteinEDist_le_observableWassersteinEDist p n
      (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure X))

/-- Monotonicity $\theta_{p,m}(\mu, \nu) \le \theta_{p,n}(\mu, \nu)$ for
$0 \le m \le n \le \infty$. -/
theorem restrictedObservableWassersteinDist_mono {m n : ℕ∞} (hmn : m ≤ n)
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist m μ ν ≤ restrictedObservableWassersteinDist n μ ν :=
  ENNReal.toReal_mono (restrictedObservableWassersteinEDist_ne_top n μ ν)
    (restrictedObservableWassersteinEDist_mono p hmn _ _)

/-- Hierarchy upper bound $\theta_{p,n}(\mu, \nu) \le \theta_p(\mu, \nu)$ for
$0 \le n \le \infty$. -/
theorem restrictedObservableWassersteinDist_le_observableWassersteinDist (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist n μ ν ≤ observableWassersteinDist μ ν :=
  ENNReal.toReal_mono (observableWassersteinEDist_ne_top μ ν)
    (restrictedObservableWassersteinEDist_le_observableWassersteinEDist p n _ _)

end Finiteness

section MetricProperties

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Real supremum characterization
$\theta_p(\mu, \nu) = \sup_{f \in \Lambda(X)} w_p(T_\mu(f), T_\nu(f))$. -/
theorem observableWassersteinDist_eq_iSup (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ ν =
      ⨆ f : MetricObservable X,
        dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform ν f) := by
  rw [observableWassersteinDist_def, observableWassersteinEDist_def]
  have hfin : ∀ f : MetricObservable X,
      TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
        (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ≠ ∞ := fun f ↦
    ne_top_of_le_ne_top (observableWassersteinEDist_ne_top μ ν)
      (le_iSup (fun g : MetricObservable X ↦
        TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) g : Measure ℝ)
          (lipschitzTransform (ν : ProbabilityMeasure X) g : Measure ℝ)) f)
  rw [ENNReal.toReal_iSup hfin]
  refine iSup_congr fun f ↦ ?_
  rw [TauCeti.WassersteinSpace.dist_def, coe_wassersteinLipschitzTransform,
    coe_wassersteinLipschitzTransform]

/-- Real supremum characterization
$\theta_{p,n}(\mu, \nu) = \sup_{f \in \Lambda_n(X)} w_p(T_\mu^n(f), T_\nu^n(f))$. -/
theorem restrictedObservableWassersteinDist_eq_iSup (n : ℕ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist n μ ν =
      ⨆ f : observableSubspaceENat (X := X) n,
        dist (wassersteinNDistanceTransform n μ f) (wassersteinNDistanceTransform n ν f) := by
  rw [restrictedObservableWassersteinDist_def, restrictedObservableWassersteinEDist_def]
  have hfin : ∀ f : observableSubspaceENat (X := X) n,
      TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) f.1 : Measure ℝ)
        (lipschitzTransform (ν : ProbabilityMeasure X) f.1 : Measure ℝ) ≠ ∞ := fun f ↦
    ne_top_of_le_ne_top (restrictedObservableWassersteinEDist_ne_top n μ ν)
      (le_iSup (fun g : observableSubspaceENat (X := X) n ↦
        TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) g.1 : Measure ℝ)
          (lipschitzTransform (ν : ProbabilityMeasure X) g.1 : Measure ℝ)) f)
  rw [ENNReal.toReal_iSup hfin]
  refine iSup_congr fun f ↦ ?_
  rw [TauCeti.WassersteinSpace.dist_def, wassersteinNDistanceTransform_apply,
    wassersteinNDistanceTransform_apply, coe_wassersteinLipschitzTransform,
    coe_wassersteinLipschitzTransform]

/-- Triangle inequality $\theta_p(\mu, \rho) \le \theta_p(\mu, \nu) + \theta_p(\nu, \rho)$. -/
theorem observableWassersteinDist_triangle (μ ν ρ : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ ρ ≤
      observableWassersteinDist μ ν + observableWassersteinDist ν ρ := by
  rw [observableWassersteinDist_def, observableWassersteinDist_def, observableWassersteinDist_def,
    ← ENNReal.toReal_add (observableWassersteinEDist_ne_top μ ν)
      (observableWassersteinEDist_ne_top ν ρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨observableWassersteinEDist_ne_top μ ν,
      observableWassersteinEDist_ne_top ν ρ⟩)
    (observableWassersteinEDist_triangle Fact.out _ _ _)

/-- Triangle inequality
$\theta_{p,n}(\mu, \rho) \le \theta_{p,n}(\mu, \nu) + \theta_{p,n}(\nu, \rho)$. -/
theorem restrictedObservableWassersteinDist_triangle (n : ℕ∞)
    (μ ν ρ : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist n μ ρ ≤
      restrictedObservableWassersteinDist n μ ν + restrictedObservableWassersteinDist n ν ρ := by
  rw [restrictedObservableWassersteinDist_def, restrictedObservableWassersteinDist_def,
    restrictedObservableWassersteinDist_def,
    ← ENNReal.toReal_add (restrictedObservableWassersteinEDist_ne_top n μ ν)
      (restrictedObservableWassersteinEDist_ne_top n ν ρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨restrictedObservableWassersteinEDist_ne_top n μ ν,
      restrictedObservableWassersteinEDist_ne_top n ν ρ⟩)
    (restrictedObservableWassersteinEDist_triangle Fact.out n _ _ _)

/-- On $W_p(X)$ ($1 \le p$), $\theta_p(\mu, \nu) \le \mathrm{edist}(\mu, \nu)$. -/
theorem observableWassersteinEDist_le_edist [StandardBorelSpace X]
    (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinEDist p (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure X) ≤
      edist μ ν := by
  rw [TauCeti.WassersteinSpace.edist_def]
  exact observableWassersteinEDist_le_wassersteinEDist p (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure X)

/-- Upper bound $\theta_p(\mu, \nu) \le w_p(\mu, \nu)$ by the Wasserstein $p$-distance. -/
theorem observableWassersteinDist_le_dist [StandardBorelSpace X]
    (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ ν ≤ dist μ ν := by
  rw [observableWassersteinDist_def, dist_edist]
  exact ENNReal.toReal_mono
    (TauCeti.WassersteinSpace.edist_def μ ν ▸
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
    (observableWassersteinEDist_le_edist μ ν)

end MetricProperties

/-! ### Separable metric definiteness and `ObservableWassersteinSpace` -/

section SeparableMetric

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Definiteness of $\theta_p$ on $P(X)$**: on a separable metric space $X$ and for $p \ne 0$,
$\theta_p(\mu, \nu) = 0 \iff \mu = \nu$. -/
theorem observableWassersteinEDist_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0)
    (μ ν : ProbabilityMeasure X) :
    observableWassersteinEDist p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ observableWassersteinEDist_self p μ⟩
  apply lipschitzTransform_injective
  ext1 f
  apply ProbabilityMeasure.toMeasure_injective
  refine TauCeti.eq_of_wassersteinEDist_eq_zero hp _ _ (nonpos_iff_eq_zero.mp ?_)
  exact (le_iSup (fun g : MetricObservable X ↦
    TauCeti.wassersteinEDist p (lipschitzTransform μ g : Measure ℝ)
      (lipschitzTransform ν g : Measure ℝ)) f).trans_eq h

/-- **Metric definiteness of $\theta_p$ on $W_p(X)$**: on a separable metric space $X$ with
$1 \le p$, $\theta_p(\mu, \nu) = 0 \iff \mu = \nu$. -/
theorem observableWassersteinDist_eq_zero_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : TauCeti.WassersteinSpace p X) :
    observableWassersteinDist μ ν = 0 ↔ μ = ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [observableWassersteinDist_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (observableWassersteinEDist_ne_top μ ν),
    observableWassersteinEDist_eq_zero_iff hp0,
    TauCeti.WassersteinSpace.toProbabilityMeasure_injective.eq_iff]

/-- **Definiteness of $\theta_{p,n}$ from $n$-distance transform injectivity**: whenever
$T_\mu^n = T_\nu^n$ implies $\mu = \nu$, $\theta_{p,n}(\mu, \nu) = 0 \iff \mu = \nu$. -/
theorem restrictedObservableWassersteinDist_eq_zero_iff_of_nDistanceTransform_eq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ∞} {μ ν : TauCeti.WassersteinSpace p X}
    (hinj : nDistanceTransform n (μ : ProbabilityMeasure X) =
      nDistanceTransform n (ν : ProbabilityMeasure X) → μ = ν) :
    restrictedObservableWassersteinDist n μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ hinj (funext fun f ↦ ?_),
    fun h ↦ h ▸ restrictedObservableWassersteinDist_self n μ⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hed : restrictedObservableWassersteinEDist p n (μ : ProbabilityMeasure X)
      (ν : ProbabilityMeasure X) = 0 := by
    rw [restrictedObservableWassersteinDist_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (restrictedObservableWassersteinEDist_ne_top n μ ν)
  apply ProbabilityMeasure.toMeasure_injective
  refine TauCeti.eq_of_wassersteinEDist_eq_zero hp0 _ _ (nonpos_iff_eq_zero.mp ?_)
  exact (le_iSup (fun g : observableSubspaceENat (X := X) n ↦
    TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) g.1 : Measure ℝ)
      (lipschitzTransform (ν : ProbabilityMeasure X) g.1 : Measure ℝ)) f).trans_eq hed

/-- **Metric definiteness of $\theta_{p,\infty}$ on $W_p(X)$**: on a separable metric space $X$
with $1 \le p$, $\theta_{p,\infty}(\mu, \nu) = 0 \iff \mu = \nu$. -/
theorem restrictedObservableWassersteinDist_top_eq_zero_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : TauCeti.WassersteinSpace p X) :
    restrictedObservableWassersteinDist ⊤ μ ν = 0 ↔ μ = ν :=
  restrictedObservableWassersteinDist_eq_zero_iff_of_nDistanceTransform_eq fun h ↦
    TauCeti.WassersteinSpace.ext (nDistanceTransform_top_injective h)

end SeparableMetric

section ObservableWassersteinSpaceDef

/-- Type synonym for $W_p(X)$ equipped with the observable Wasserstein metric $\theta_p$. -/
def ObservableWassersteinSpace (p : ℝ≥0∞) (X : Type*) [MeasurableSpace X]
    [PseudoEMetricSpace X] : Type _ :=
  TauCeti.WassersteinSpace p X

namespace ObservableWassersteinSpace

/-- Canonical map identifying `TauCeti.WassersteinSpace p X` with
`ObservableWassersteinSpace p X`. -/
def ofWassersteinSpace {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] {p : ℝ≥0∞}
    (μ : TauCeti.WassersteinSpace p X) : ObservableWassersteinSpace p X := μ

/-- Underlying element of `TauCeti.WassersteinSpace p X`. -/
def toWassersteinSpace {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] {p : ℝ≥0∞}
    (μ : ObservableWassersteinSpace p X) : TauCeti.WassersteinSpace p X := μ

@[simp] theorem toWassersteinSpace_ofWassersteinSpace {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] {p : ℝ≥0∞} (μ : TauCeti.WassersteinSpace p X) :
    toWassersteinSpace (ofWassersteinSpace μ) = μ := rfl

@[simp] theorem ofWassersteinSpace_toWassersteinSpace {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] {p : ℝ≥0∞} (μ : ObservableWassersteinSpace p X) :
    ofWassersteinSpace (toWassersteinSpace μ) = μ := rfl

/-- On a separable metric space $X$ with $1 \le p$, `ObservableWassersteinSpace p X` carries the
metric $\theta_p$. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    MetricSpace (ObservableWassersteinSpace p X) where
  dist μ ν := observableWassersteinDist (toWassersteinSpace μ) (toWassersteinSpace ν)
  dist_self μ := observableWassersteinDist_self (toWassersteinSpace μ)
  dist_comm μ ν := observableWassersteinDist_comm (toWassersteinSpace μ) (toWassersteinSpace ν)
  dist_triangle μ ν ρ :=
    observableWassersteinDist_triangle (toWassersteinSpace μ) (toWassersteinSpace ν)
      (toWassersteinSpace ρ)
  eq_of_dist_eq_zero h :=
    (observableWassersteinDist_eq_zero_iff (toWassersteinSpace _) (toWassersteinSpace _)).mp h

@[simp] theorem dist_def {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : ObservableWassersteinSpace p X) :
    dist μ ν = observableWassersteinDist (toWassersteinSpace μ) (toWassersteinSpace ν) := rfl

end ObservableWassersteinSpace

end ObservableWassersteinSpaceDef

/-! ### $L^q$-averaged observable Wasserstein distance $\rho_{p,q}$ -/

section AverageVersion

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The **$L^q$-averaged observable Wasserstein distance**
$\rho_{p,q}(\mu, \nu) = \left(\int_X w_p((f_x)_\sharp \mu, (f_x)_\sharp \nu)^q \,
d\mathrm{vol}(x)\right)^{1/q}$ with respect to a reference measure $\mathrm{vol}$ on $X$. -/
noncomputable def avgObservableWassersteinDist (q : ℝ) (vol : Measure X)
    (μ ν : TauCeti.WassersteinSpace p X) : ℝ :=
  (∫ x, dist (wassersteinLipschitzTransform μ (distObservable x))
    (wassersteinLipschitzTransform ν (distObservable x)) ^ q ∂vol) ^ (1 / q)

theorem avgObservableWassersteinDist_def (q : ℝ) (vol : Measure X)
    (μ ν : TauCeti.WassersteinSpace p X) :
    avgObservableWassersteinDist q vol μ ν =
      (∫ x, dist (wassersteinLipschitzTransform μ (distObservable x))
        (wassersteinLipschitzTransform ν (distObservable x)) ^ q ∂vol) ^ (1 / q) := rfl

/-- Non-negativity $\rho_{p,q}(\mu, \nu) \ge 0$. -/
theorem avgObservableWassersteinDist_nonneg (q : ℝ) (vol : Measure X)
    (μ ν : TauCeti.WassersteinSpace p X) :
    0 ≤ avgObservableWassersteinDist q vol μ ν :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg q) _

/-- The anchor-parametrized transform $x \mapsto T_\mu(f_x)$ from $X$ to $W_p(\mathbb{R})$ is
$1$-Lipschitz for every $1 \le p \le \infty$. -/
theorem lipschitzWith_wassersteinLipschitzTransform_distObservable
    (μ : TauCeti.WassersteinSpace p X) :
    LipschitzWith 1 (fun x : X ↦ wassersteinLipschitzTransform μ (distObservable x)) := by
  intro x y
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  rw [ENNReal.coe_one, one_mul, TauCeti.WassersteinSpace.edist_def,
    coe_wassersteinLipschitzTransform, coe_wassersteinLipschitzTransform]
  refine (wassersteinEDist_lipschitzTransform_le_eLpNorm p (μ : ProbabilityMeasure X)
    (distObservable x) (distObservable y)).trans ?_
  have hle : eLpNorm (fun z ↦ distObservable x z - distObservable y z) p m ≤
      eLpNorm (fun _ : X ↦ edist x y) p m :=
    eLpNorm_mono_eNorm
      ((distObservable x).continuous.sub (distObservable y).continuous).aestronglyMeasurable
      fun z ↦ by
        rw [← eDist_eq_eNorm_sub, edist_dist, edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (abs_distObservable_sub_le x y z)
  exact hle.trans_eq (by rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero m)]; simp)

/-- Continuity of $x \mapsto w_p(T_\mu(f_x), T_\nu(f_x))$ on $X$. -/
theorem continuous_dist_wassersteinLipschitzTransform_distObservable
    (μ ν : TauCeti.WassersteinSpace p X) :
    Continuous (fun x : X ↦
      dist (wassersteinLipschitzTransform μ (distObservable x))
        (wassersteinLipschitzTransform ν (distObservable x))) :=
  (lipschitzWith_wassersteinLipschitzTransform_distObservable μ).continuous.dist
    (lipschitzWith_wassersteinLipschitzTransform_distObservable ν).continuous

section AverageBounds

variable [StandardBorelSpace X] [SecondCountableTopology X]

/-- Pointwise bound $w_p(T_\mu(f_x), T_\nu(f_x)) \le \theta_{p,0}(\mu, \nu)$ for every
$x \in X$. -/
theorem dist_wassersteinLipschitzTransform_distObservable_le
    (μ ν : TauCeti.WassersteinSpace p X) (x : X) :
    dist (wassersteinLipschitzTransform μ (distObservable x))
        (wassersteinLipschitzTransform ν (distObservable x)) ≤
      restrictedObservableWassersteinDist 0 μ ν := by
  rw [restrictedObservableWassersteinDist_eq_iSup]
  have hbdd : BddAbove (range fun g : observableSubspaceENat (X := X) 0 ↦
      dist (wassersteinNDistanceTransform 0 μ g) (wassersteinNDistanceTransform 0 ν g)) :=
    ⟨dist μ ν, by
      rintro _ ⟨g, rfl⟩
      exact dist_wassersteinLipschitzTransform_le μ ν g.1⟩
  exact le_ciSup hbdd ⟨distObservable x, distObservable_mem_observableSubspace_zero x⟩

/-- **Comparison with $\theta_{p,0}$**: for any finite reference measure $\mathrm{vol}$ on $X$ and
$1 \le q < \infty$, $\rho_{p,q}(\mu, \nu) \le \mathrm{vol}(X)^{1/q}\,\theta_{p,0}(\mu, \nu)$. -/
theorem avgObservableWassersteinDist_le_rpow_mul_restrictedObservableWassersteinDist_zero
    (vol : Measure X) [IsFiniteMeasure vol] {q : ℝ} (hq : 1 ≤ q)
    (μ ν : TauCeti.WassersteinSpace p X) :
    avgObservableWassersteinDist q vol μ ν ≤
      vol.real univ ^ (1 / q) * restrictedObservableWassersteinDist 0 μ ν := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let C : ℝ := restrictedObservableWassersteinDist 0 μ ν
  have hC_nonneg : 0 ≤ C := restrictedObservableWassersteinDist_nonneg 0 μ ν
  have hint_le : ∫ x, dist (wassersteinLipschitzTransform μ (distObservable x))
      (wassersteinLipschitzTransform ν (distObservable x)) ^ q ∂vol ≤
      vol.real univ * C ^ q := by
    have hcont : Continuous (fun x : X ↦
        dist (wassersteinLipschitzTransform μ (distObservable x))
          (wassersteinLipschitzTransform ν (distObservable x)) ^ q) :=
      (continuous_dist_wassersteinLipschitzTransform_distObservable μ ν).rpow_const
        fun _ ↦ Or.inr hq_pos.le
    have hbound : ∀ x : X,
        ‖dist (wassersteinLipschitzTransform μ (distObservable x))
          (wassersteinLipschitzTransform ν (distObservable x)) ^ q‖ ≤ C ^ q := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg q)]
      exact Real.rpow_le_rpow dist_nonneg
        (dist_wassersteinLipschitzTransform_distObservable_le μ ν x) hq_pos.le
    have hintegrable : Integrable (fun x : X ↦
        dist (wassersteinLipschitzTransform μ (distObservable x))
          (wassersteinLipschitzTransform ν (distObservable x)) ^ q) vol :=
      Integrable.of_bound hcont.aestronglyMeasurable (C ^ q) (.of_forall hbound)
    calc
      ∫ x, dist (wassersteinLipschitzTransform μ (distObservable x))
          (wassersteinLipschitzTransform ν (distObservable x)) ^ q ∂vol
        ≤ ∫ _ : X, C ^ q ∂vol :=
          integral_mono hintegrable (integrable_const _) fun x ↦
            Real.rpow_le_rpow dist_nonneg
              (dist_wassersteinLipschitzTransform_distObservable_le μ ν x) hq_pos.le
      _ = vol.real univ * C ^ q := by simp [smul_eq_mul]
  calc
    avgObservableWassersteinDist q vol μ ν
      ≤ (vol.real univ * C ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg q) hint_le
          (one_div_nonneg.mpr hq_pos.le)
    _ = vol.real univ ^ (1 / q) * (C ^ q) ^ (1 / q) :=
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hC_nonneg q)
    _ = vol.real univ ^ (1 / q) * C := by
        rw [← Real.rpow_mul hC_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

end AverageBounds

end AverageVersion

/-! ### Isometric equality $\theta_1 = w_1$ via Kantorovich–Rubinstein duality -/

section EquivalencePOne

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  [BorelSpace X] [SecondCountableTopology X]

/-- **Kantorovich–Rubinstein equality for extended $1$-distances**: on a separable standard
Borel pseudometric space $X$, $\theta_1(\mu, \nu) = W_1(\mu, \nu)$ for all
$\mu, \nu \in W_1(X)$. -/
theorem observableWassersteinEDist_one_eq_wassersteinEDist
    (μ ν : TauCeti.WassersteinSpace 1 X) :
    observableWassersteinEDist 1 (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure X) =
      TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure X) : Measure X)
        ((ν : ProbabilityMeasure X) : Measure X) := by
  refine le_antisymm
    (observableWassersteinEDist_le_wassersteinEDist 1 (μ : ProbabilityMeasure X)
      (ν : ProbabilityMeasure X)) ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup μ.hasFiniteMoment ν.hasFiniteMoment]
  refine iSup₂_le fun h hh ↦ ?_
  let f : MetricObservable X := MetricObservable.ofFun h hh
  let g : MetricObservable ℝ := MetricObservable.ofFun id LipschitzWith.id
  have hμf : TauCeti.HasFiniteMoment 1
      (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ) := by
    simpa only [coe_wassersteinLipschitzTransform] using
      (wassersteinLipschitzTransform μ f).hasFiniteMoment
  have hνf : TauCeti.HasFiniteMoment 1
      (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) := by
    simpa only [coe_wassersteinLipschitzTransform] using
      (wassersteinLipschitzTransform ν f).hasFiniteMoment
  have hKR_real := TauCeti.wassersteinEDist_one_eq_iSup hμf hνf
  have h_id_le : ENNReal.ofReal
      (∫ t, (g : ℝ → ℝ) t ∂(lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ) -
        ∫ t, (g : ℝ → ℝ) t ∂(lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ)) ≤
      TauCeti.wassersteinEDist 1 (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
        (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) := by
    rw [hKR_real]
    exact le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : LipschitzWith 1 φ) ↦
      ENNReal.ofReal
        (∫ t, φ t ∂(lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ) -
          ∫ t, φ t ∂(lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ)))
      (g : ℝ → ℝ) g.lipschitz
  have hint_μ : ∫ t, (g : ℝ → ℝ) t ∂(lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ) =
      ∫ x, h x ∂((μ : ProbabilityMeasure X) : Measure X) := by
    rw [toMeasure_lipschitzTransform,
      integral_map f.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  have hint_ν : ∫ t, (g : ℝ → ℝ) t ∂(lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) =
      ∫ x, h x ∂((ν : ProbabilityMeasure X) : Measure X) := by
    rw [toMeasure_lipschitzTransform,
      integral_map f.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  rw [hint_μ, hint_ν] at h_id_le
  exact h_id_le.trans (le_iSup (fun φ : MetricObservable X ↦
    TauCeti.wassersteinEDist 1 (lipschitzTransform (μ : ProbabilityMeasure X) φ : Measure ℝ)
      (lipschitzTransform (ν : ProbabilityMeasure X) φ : Measure ℝ)) f)

/-- **Isometric equality $\theta_1(\mu, \nu) = w_1(\mu, \nu)$**: on a separable standard Borel
pseudometric space $X$, the observable $1$-Wasserstein distance coincides identically with the
$1$-Wasserstein distance on $W_1(X)$. -/
theorem observableWassersteinDist_one_eq_dist (μ ν : TauCeti.WassersteinSpace 1 X) :
    observableWassersteinDist μ ν = dist μ ν := by
  rw [observableWassersteinDist_def, dist_edist, TauCeti.WassersteinSpace.edist_def,
    observableWassersteinEDist_one_eq_wassersteinEDist]

end EquivalencePOne

/-! ### Pushforward-coupling lifting, compact Hölder bounds, and topological equivalence -/

section CouplingLifting

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableEq Y]

/-- **Pushforward-coupling lifting lemma**: on standard Borel spaces $X, Y$ (with measurable
diagonal on $Y$), every coupling $\bar{\pi} \in \Gamma(f_\sharp \mu, f_\sharp \nu)$ of pushforward
probability measures arises as $(f \times f)_\sharp \pi$ for some coupling
$\pi \in \Gamma(\mu, \nu)$. -/
theorem exists_isCoupling_map_prodMap_eq {f : X → Y} (hf : Measurable f)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {πY : Measure (Y × Y)} (hπY : TauCeti.IsCoupling πY (μ.map f) (ν.map f)) :
    ∃ πX : Measure (X × X), TauCeti.IsCoupling πX μ ν ∧ πX.map (Prod.map f f) = πY := by
  have : IsProbabilityMeasure πY := hπY.isProbabilityMeasure
  let γ₁ : Measure (Y × X) := μ.map fun x ↦ (f x, x)
  let γ₂ : Measure (Y × X) := ν.map fun x ↦ (f x, x)
  have hγ₁_meas : Measurable fun x : X ↦ (f x, x) := hf.prodMk measurable_id
  have hγ₂_meas : Measurable fun x : X ↦ (f x, x) := hf.prodMk measurable_id
  have hγ₁_fst : γ₁.fst = μ.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst hγ₁_meas]; rfl
  have hγ₁_snd : γ₁.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hγ₁_meas]; exact Measure.map_id
  have hγ₂_fst : γ₂.fst = ν.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst hγ₂_meas]; rfl
  have hγ₂_snd : γ₂.snd = ν := by
    rw [Measure.snd, Measure.map_map measurable_snd hγ₂_meas]; exact Measure.map_id
  obtain ⟨η₁, hη₁_fst, hη₁_snd⟩ :=
    Measure.exists_glue_of_fst_eq (π := πY) (ρ := γ₁) (hπY.fst_eq.trans hγ₁_fst.symm)
  let σ : Measure (Y × X × Y) := η₁.map fun q : Y × Y × X ↦ (q.2.1, q.2.2, q.1)
  have hσ_meas : Measurable fun q : Y × Y × X ↦ (q.2.1, q.2.2, q.1) := by fun_prop
  have hσ_fst : σ.fst = ν.map f := by
    have hcomp : (Prod.fst : Y × X × Y → Y) ∘ (fun q : Y × Y × X ↦ (q.2.1, q.2.2, q.1)) =
        Prod.snd ∘ Prod.map id Prod.fst := rfl
    rw [Measure.fst, Measure.map_map measurable_fst hσ_meas, hcomp,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst), hη₁_fst]
    exact hπY.snd_eq
  obtain ⟨η₂, hη₂_fst, hη₂_snd⟩ :=
    Measure.exists_glue_of_fst_eq (π := σ) (ρ := γ₂) (hσ_fst.trans hγ₂_fst.symm)
  let proj : Y × (X × Y) × X → X × X := fun w ↦ (w.2.1.1, w.2.2)
  have hproj_meas : Measurable proj := by fun_prop
  refine ⟨η₂.map proj, ⟨?_, ?_⟩, ?_⟩
  · have hcomp1 : (Prod.fst : X × X → X) ∘ proj =
        (fun t : Y × X × Y ↦ t.2.1) ∘ Prod.map id Prod.fst := rfl
    have hcomp2 : (fun t : Y × X × Y ↦ t.2.1) ∘ (fun q : Y × Y × X ↦ (q.2.1, q.2.2, q.1)) =
        Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [Measure.fst, Measure.map_map measurable_fst hproj_meas, hcomp1,
      ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst), hη₂_fst,
      Measure.map_map (by fun_prop) hσ_meas, hcomp2,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hη₁_snd]
    exact hγ₁_snd
  · have hcomp : (Prod.snd : X × X → X) ∘ proj = Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd hproj_meas, hcomp,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hη₂_snd]
    exact hγ₂_snd
  · rw [Measure.map_map (hf.prodMap hf) hproj_meas]
    have hae₁ : (fun w : Y × (X × Y) × X ↦ f w.2.1.1) =ᵐ[η₂] fun w ↦ w.2.1.2 := by
      have hset : MeasurableSet {p : Y × X | p.1 = f p.2} :=
        measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
      have hmap_eq : η₂.map (fun w : Y × (X × Y) × X ↦ (w.2.1.2, w.2.1.1)) = γ₁ := by
        have hcomp1 : (fun w : Y × (X × Y) × X ↦ (w.2.1.2, w.2.1.1)) =
            (fun t : Y × X × Y ↦ (t.2.2, t.2.1)) ∘ Prod.map id Prod.fst := rfl
        have hcomp2 : (fun t : Y × X × Y ↦ (t.2.2, t.2.1)) ∘
            (fun q : Y × Y × X ↦ (q.2.1, q.2.2, q.1)) = Prod.map id Prod.snd := rfl
        rw [hcomp1, ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst),
          hη₂_fst, Measure.map_map (by fun_prop) hσ_meas, hcomp2, hη₁_snd]
      have hzero : η₂ {w : Y × (X × Y) × X | w.2.1.2 ≠ f w.2.1.1} = 0 := by
        have hpre : {w : Y × (X × Y) × X | w.2.1.2 ≠ f w.2.1.1} =
            (fun w : Y × (X × Y) × X ↦ (w.2.1.2, w.2.1.1)) ⁻¹' {p : Y × X | p.1 = f p.2}ᶜ := rfl
        rw [hpre, ← Measure.map_apply (by fun_prop) hset.compl, hmap_eq,
          Measure.map_apply hγ₁_meas hset.compl]
        have hemp : (fun x : X ↦ (f x, x)) ⁻¹' {p : Y × X | p.1 = f p.2}ᶜ = ∅ := by ext x; simp
        rw [hemp, measure_empty]
      filter_upwards [ae_iff.mpr hzero] with w hw
      exact hw.symm
    have hae₂ : (fun w : Y × (X × Y) × X ↦ f w.2.2) =ᵐ[η₂] fun w ↦ w.1 := by
      have hset : MeasurableSet {p : Y × X | p.1 = f p.2} :=
        measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
      have hzero : η₂ {w : Y × (X × Y) × X | w.1 ≠ f w.2.2} = 0 := by
        have hpre : {w : Y × (X × Y) × X | w.1 ≠ f w.2.2} =
            (Prod.map (id : Y → Y) (Prod.snd : (X × Y) × X → X)) ⁻¹'
              {p : Y × X | p.1 = f p.2}ᶜ := rfl
        rw [hpre, ← Measure.map_apply (measurable_id.prodMap measurable_snd) hset.compl,
          hη₂_snd, Measure.map_apply hγ₂_meas hset.compl]
        have hemp : (fun x : X ↦ (f x, x)) ⁻¹' {p : Y × X | p.1 = f p.2}ᶜ = ∅ := by ext x; simp
        rw [hemp, measure_empty]
      filter_upwards [ae_iff.mpr hzero] with w hw
      exact hw.symm
    have hae : (Prod.map f f ∘ proj) =ᵐ[η₂] fun w : Y × (X × Y) × X ↦ (w.2.1.2, w.1) := by
      filter_upwards [hae₁, hae₂] with w hw₁ hw₂
      exact Prod.ext hw₁ hw₂
    rw [Measure.map_congr hae]
    have hcomp1 : (fun w : Y × (X × Y) × X ↦ (w.2.1.2, w.1)) =
        (fun t : Y × X × Y ↦ (t.2.2, t.1)) ∘ Prod.map id Prod.fst := rfl
    have hcomp2 : (fun t : Y × X × Y ↦ (t.2.2, t.1)) ∘
        (fun q : Y × Y × X ↦ (q.2.1, q.2.2, q.1)) = Prod.map id Prod.fst := rfl
    rw [hcomp1, ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst), hη₂_fst,
      Measure.map_map (by fun_prop) hσ_meas, hcomp2, hη₁_fst]

end CouplingLifting

section CouplingRepresentation

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  [BorelSpace X]

/-- Coupling-level representation
$W_p(f_\sharp \mu, f_\sharp \nu)^p = \inf_{\pi \in \Gamma(\mu, \nu)} \int_{X \times X}
|f(x) - f(y)|^p \, d\pi(x, y)$ for $0 < p < \infty$. -/
theorem wassersteinEDist_rpow_lipschitzTransform_eq_iInf_isCoupling {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (μ ν : ProbabilityMeasure X) (f : MetricObservable X) :
    TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
        (lipschitzTransform ν f : Measure ℝ) ^ p.toReal =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π (μ : Measure X) (ν : Measure X)),
        ∫⁻ z, edist (f z.1) (f z.2) ^ p.toReal ∂π := by
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hmap : TauCeti.IsCoupling (π.map (Prod.map f f))
        (lipschitzTransform μ f : Measure ℝ) (lipschitzTransform ν f : Measure ℝ) := by
      simpa only [toMeasure_lipschitzTransform] using hπ.map f.measurable f.measurable
    refine (TauCeti.transportCost_le_lintegral hmap _).trans_eq ?_
    rw [lintegral_map ((measurable_edist (α := ℝ)).pow_const _)
      (f.measurable.prodMap f.measurable)]
    rfl
  · refine TauCeti.le_transportCost fun πY hπY ↦ ?_
    have hπY' : TauCeti.IsCoupling πY ((μ : Measure X).map f) ((ν : Measure X).map f) := by
      simpa only [toMeasure_lipschitzTransform] using hπY
    obtain ⟨πX, hπX, rfl⟩ := exists_isCoupling_map_prodMap_eq f.measurable
      (μ : Measure X) (ν : Measure X) hπY'
    rw [lintegral_map ((measurable_edist (α := ℝ)).pow_const _)
      (f.measurable.prodMap f.measurable)]
    exact iInf₂_le πX hπX

end CouplingRepresentation

section ExponentMonotonicity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

/-- **Monotonicity of $\theta_p$ in the exponent**: for $0 \le p \le q \le \infty$,
$\theta_p(\mu, \nu) \le \theta_q(\mu, \nu)$. -/
theorem observableWassersteinDist_mono_exponent {p q : ℝ≥0∞}
    (hpq : p ≤ q) (μ ν : TauCeti.WassersteinSpace q X) :
    observableWassersteinDist (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν) ≤
      observableWassersteinDist μ ν := by
  rw [observableWassersteinDist_def, observableWassersteinDist_def]
  refine ENNReal.toReal_mono (observableWassersteinEDist_ne_top μ ν) (iSup_mono fun f ↦ ?_)
  simp only [coe_wassersteinSpaceOfLE]
  exact TauCeti.wassersteinEDist_mono_exponent hpq _ _

end ExponentMonotonicity

section CompactHolder

private lemma finite_exponent_toReal_props {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞) :
    p ≠ ∞ ∧ p ≠ 0 ∧ q ≠ 0 ∧ 0 < p.toReal ∧ 0 < q.toReal := by
  have hp : p ≠ ∞ := (hpq.trans_lt hq.lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  exact ⟨hp, hp0, hq0, ENNReal.toReal_pos hp0 hp, ENNReal.toReal_pos hq0 hq⟩

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [StandardBorelSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Compact-space diameter Hölder bound for pushforward observables**: for compact $X$ with
diameter $D = \mathrm{diam}(X)$, $1 \le p \le q < \infty$, $\mu, \nu \in W_q(X)$, and
$f \in \Lambda(X)$,
$w_q(T_\mu(f), T_\nu(f)) \le D^{1 - p/q}\, w_p(T_\mu(f), T_\nu(f))^{p/q}$. -/
theorem dist_wassersteinLipschitzTransform_le_diam_rpow_mul {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (hq : q ≠ ∞)
    (μ ν : TauCeti.WassersteinSpace q X) (f : MetricObservable X) :
    dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform ν f) ≤
      Metric.diam (univ : Set X) ^ (1 - p.toReal / q.toReal) *
        dist (wassersteinLipschitzTransform (wassersteinSpaceOfLE hpq μ) f)
          (wassersteinLipschitzTransform (wassersteinSpaceOfLE hpq ν) f) ^
            (p.toReal / q.toReal) := by
  obtain ⟨hp, hp0, hq0, hp_pos, hq_pos⟩ := finite_exponent_toReal_props hpq hq
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  let D : ℝ := Metric.diam (univ : Set X)
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  rcases eq_or_lt_of_le hpq_real with heq | hlt
  · have hpq_eq : p = q := (ENNReal.toReal_eq_toReal_iff' hp hq).mp heq
    subst hpq_eq
    simp [div_self hp_pos.ne']
  have hsub_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hlt
  have hpt : ∀ z : X × X, edist (f z.1) (f z.2) ^ q.toReal ≤
      ENNReal.ofReal (D ^ (q.toReal - p.toReal)) * edist (f z.1) (f z.2) ^ p.toReal := by
    intro z
    have hleD : dist (f z.1) (f z.2) ≤ D :=
      (f.dist_apply_le_dist z.1 z.2).trans
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z.1) (mem_univ z.2))
    rw [edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq_pos.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hD_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : dist (f z.1) (f z.2) ^ q.toReal =
        dist (f z.1) (f z.2) ^ (q.toReal - p.toReal) * dist (f z.1) (f z.2) ^ p.toReal := by
      rw [← Real.rpow_add' dist_nonneg (by linarith : q.toReal - p.toReal + p.toReal ≠ 0),
        sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg hleD hsub_pos.le) (Real.rpow_nonneg dist_nonneg _)
  have hcost_le : TauCeti.wassersteinEDist q
      (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
      (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ^ q.toReal ≤
      ENNReal.ofReal (D ^ (q.toReal - p.toReal)) *
        TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
          (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ^ p.toReal := by
    rw [wassersteinEDist_rpow_lipschitzTransform_eq_iInf_isCoupling hq0 hq,
      wassersteinEDist_rpow_lipschitzTransform_eq_iInf_isCoupling hp0 hp]
    set C : ℝ≥0∞ := ENNReal.ofReal (D ^ (q.toReal - p.toReal))
    by_cases hC0 : C = 0
    · rw [hC0, zero_mul, nonpos_iff_eq_zero]
      let π₀ : Measure (X × X) :=
        ((μ : ProbabilityMeasure X) : Measure X).prod ((ν : ProbabilityMeasure X) : Measure X)
      have hprod : TauCeti.IsCoupling π₀
          ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) :=
        TauCeti.isCoupling_prod _ _
      refine nonpos_iff_eq_zero.mp ((iInf₂_le π₀ hprod).trans_eq ?_)
      refine lintegral_eq_zero_iff'
        (((measurable_edist.comp (f.measurable.prodMap f.measurable)).pow_const _).aemeasurable)
          |>.mpr (.of_forall fun z ↦ ?_)
      exact nonpos_iff_eq_zero.mp ((hpt z).trans_eq (by simp [hC0]))
    · rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
      refine iInf_mono fun π ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
      refine iInf_mono fun _ ↦ ?_
      calc
        ∫⁻ z, edist (f z.1) (f z.2) ^ q.toReal ∂π
          ≤ ∫⁻ z, C * edist (f z.1) (f z.2) ^ p.toReal ∂π := lintegral_mono hpt
        _ = C * ∫⁻ z, edist (f z.1) (f z.2) ^ p.toReal ∂π :=
            lintegral_const_mul _
              ((measurable_edist.comp (f.measurable.prodMap f.measurable)).pow_const _)
  have hroot : TauCeti.wassersteinEDist q
      (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
      (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ≤
      ENNReal.ofReal (D ^ (q.toReal - p.toReal)) ^ (1 / q.toReal) *
        TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
          (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ^
            (p.toReal / q.toReal) := by
    have hpow := ENNReal.rpow_le_rpow hcost_le (one_div_nonneg.mpr hq_pos.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
      ← ENNReal.rpow_mul, mul_one_div] at hpow
    exact hpow
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
    coe_wassersteinLipschitzTransform, coe_wassersteinLipschitzTransform,
    coe_wassersteinLipschitzTransform, coe_wassersteinLipschitzTransform,
    coe_wassersteinSpaceOfLE, coe_wassersteinSpaceOfLE]
  have hfin_p : TauCeti.wassersteinEDist p
      (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
      (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ≠ ∞ := by
    have htop := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
      (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν)
    rw [coe_wassersteinSpaceOfLE, coe_wassersteinSpaceOfLE] at htop
    exact ((wassersteinEDist_lipschitzTransform_le p (μ : ProbabilityMeasure X)
      (ν : ProbabilityMeasure X) f).trans_lt htop.lt_top).ne
  have hfin_rhs : ENNReal.ofReal (D ^ (q.toReal - p.toReal)) ^ (1 / q.toReal) *
      TauCeti.wassersteinEDist p (lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ)
        (lipschitzTransform (ν : ProbabilityMeasure X) f : Measure ℝ) ^
          (p.toReal / q.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp_pos.le hq_pos.le) hfin_p)
  refine (ENNReal.toReal_mono hfin_rhs hroot).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hD_nonneg _), ← Real.rpow_mul hD_nonneg,
    sub_mul, mul_one_div_cancel hq_pos.ne', mul_one_div]

/-- **Compact-space diameter Hölder bound for $\theta_p$**: for compact $X$ with diameter
$D = \mathrm{diam}(X)$ and $1 \le p \le q < \infty$,
$\theta_q(\mu, \nu) \le D^{1 - p/q}\,\theta_p(\mu, \nu)^{p/q}$. -/
theorem observableWassersteinDist_le_diam_rpow_mul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞) (μ ν : TauCeti.WassersteinSpace q X) :
    observableWassersteinDist μ ν ≤
      Metric.diam (univ : Set X) ^ (1 - p.toReal / q.toReal) *
        observableWassersteinDist (wassersteinSpaceOfLE hpq μ)
          (wassersteinSpaceOfLE hpq ν) ^ (p.toReal / q.toReal) := by
  rw [observableWassersteinDist_eq_iSup]
  refine ciSup_le fun f ↦
    (dist_wassersteinLipschitzTransform_le_diam_rpow_mul hpq hq μ ν f).trans ?_
  gcongr
  have hbdd : BddAbove (range fun g : MetricObservable X ↦
      dist (wassersteinLipschitzTransform (wassersteinSpaceOfLE hpq μ) g)
        (wassersteinLipschitzTransform (wassersteinSpaceOfLE hpq ν) g)) :=
    ⟨dist (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν), by
      rintro _ ⟨g, rfl⟩
      exact dist_wassersteinLipschitzTransform_le _ _ g⟩
  rw [observableWassersteinDist_eq_iSup]
  exact le_ciSup hbdd f

/-- **Compact-space diameter Hölder bound for $w_p$**: for compact $X$ with diameter
$D = \mathrm{diam}(X)$ and $1 \le p \le q < \infty$,
$w_q(\mu, \nu) \le D^{1 - p/q}\, w_p(\mu, \nu)^{p/q}$. -/
theorem dist_le_diam_rpow_mul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ∞) (μ ν : TauCeti.WassersteinSpace q X) :
    dist μ ν ≤
      Metric.diam (univ : Set X) ^ (1 - p.toReal / q.toReal) *
        dist (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν) ^
          (p.toReal / q.toReal) := by
  obtain ⟨hp, hp0, hq0, hp_pos, hq_pos⟩ := finite_exponent_toReal_props hpq hq
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  let D : ℝ := Metric.diam (univ : Set X)
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  rcases eq_or_lt_of_le hpq_real with heq | hlt
  · have hpq_eq : p = q := (ENNReal.toReal_eq_toReal_iff' hp hq).mp heq
    subst hpq_eq
    simp [div_self hp_pos.ne']
  have hsub_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hlt
  have hpt : ∀ z : X × X, edist z.1 z.2 ^ q.toReal ≤
      ENNReal.ofReal (D ^ (q.toReal - p.toReal)) * edist z.1 z.2 ^ p.toReal := by
    intro z
    have hleD : dist z.1 z.2 ≤ D :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z.1) (mem_univ z.2)
    rw [edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq_pos.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hD_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : dist z.1 z.2 ^ q.toReal =
        dist z.1 z.2 ^ (q.toReal - p.toReal) * dist z.1 z.2 ^ p.toReal := by
      rw [← Real.rpow_add' dist_nonneg (by linarith : q.toReal - p.toReal + p.toReal ≠ 0),
        sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg hleD hsub_pos.le) (Real.rpow_nonneg dist_nonneg _)
  have hcost_le : TauCeti.wassersteinEDist q
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) ^ q.toReal ≤
      ENNReal.ofReal (D ^ (q.toReal - p.toReal)) *
        TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
          ((ν : ProbabilityMeasure X) : Measure X) ^ p.toReal := by
    rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hq0 hq]
    set C : ℝ≥0∞ := ENNReal.ofReal (D ^ (q.toReal - p.toReal))
    by_cases hC0 : C = 0
    · rw [hC0, zero_mul, nonpos_iff_eq_zero]
      let π₀ : Measure (X × X) :=
        ((μ : ProbabilityMeasure X) : Measure X).prod ((ν : ProbabilityMeasure X) : Measure X)
      have hprod : TauCeti.IsCoupling π₀
          ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) :=
        TauCeti.isCoupling_prod _ _
      refine nonpos_iff_eq_zero.mp ((TauCeti.transportCost_le_lintegral hprod _).trans_eq ?_)
      refine lintegral_eq_zero_iff' ((measurable_edist.pow_const _).aemeasurable)
        |>.mpr (.of_forall fun z ↦ ?_)
      exact nonpos_iff_eq_zero.mp ((hpt z).trans_eq (by simp [hC0]))
    · have hCtop : C ≠ ∞ := ENNReal.ofReal_ne_top
      rw [mul_comm C, ← ENNReal.div_le_iff hC0 hCtop]
      have hdiv_rpow : (TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
          ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) / C) ^
            (1 / p.toReal) ≤
          TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
            ((ν : ProbabilityMeasure X) : Measure X) := by
        refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
        have h1 : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
            ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) ≤
            C * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal := by
          calc
            TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
                ((μ : ProbabilityMeasure X) : Measure X)
                ((ν : ProbabilityMeasure X) : Measure X)
              ≤ ∫⁻ z, edist z.1 z.2 ^ q.toReal ∂π := TauCeti.transportCost_le_lintegral hπ _
            _ ≤ ∫⁻ z, C * edist z.1 z.2 ^ p.toReal ∂π := lintegral_mono hpt
            _ = C * ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π :=
                lintegral_const_mul _ (measurable_edist.pow_const _)
            _ = C * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal := by
                rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp measurable_edist.aemeasurable]
        have h2 : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
            ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) / C ≤
            eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal :=
          ENNReal.div_le_of_le_mul' h1
        calc
          (TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
              ((μ : ProbabilityMeasure X) : Measure X)
              ((ν : ProbabilityMeasure X) : Measure X) / C) ^ (1 / p.toReal)
            ≤ (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow h2 (one_div_nonneg.mpr hp_pos.le)
          _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      calc
        TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
            ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) / C
          = ((TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ q.toReal)
              ((μ : ProbabilityMeasure X) : Measure X)
              ((ν : ProbabilityMeasure X) : Measure X) / C) ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
              ((ν : ProbabilityMeasure X) : Measure X) ^ p.toReal :=
            ENNReal.rpow_le_rpow hdiv_rpow hp_pos.le
  have hroot : TauCeti.wassersteinEDist q
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) ≤
      ENNReal.ofReal (D ^ (q.toReal - p.toReal)) ^ (1 / q.toReal) *
        TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
          ((ν : ProbabilityMeasure X) : Measure X) ^ (p.toReal / q.toReal) := by
    have hpow := ENNReal.rpow_le_rpow hcost_le (one_div_nonneg.mpr hq_pos.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
      ← ENNReal.rpow_mul, mul_one_div] at hpow
    exact hpow
  rw [dist_edist, dist_edist, TauCeti.WassersteinSpace.edist_def,
    TauCeti.WassersteinSpace.edist_def, coe_wassersteinSpaceOfLE, coe_wassersteinSpaceOfLE]
  have hfin_p : TauCeti.wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) ≠ ∞ := by
    have htop := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
      (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν)
    simpa only [coe_wassersteinSpaceOfLE] using htop
  have hfin_rhs : ENNReal.ofReal (D ^ (q.toReal - p.toReal)) ^ (1 / q.toReal) *
      TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
        ((ν : ProbabilityMeasure X) : Measure X) ^ (p.toReal / q.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp_pos.le hq_pos.le) hfin_p)
  refine (ENNReal.toReal_mono hfin_rhs hroot).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hD_nonneg _), ← Real.rpow_mul hD_nonneg,
    sub_mul, mul_one_div_cancel hq_pos.ne', mul_one_div]

end CompactHolder

section TopologicalEquivalence

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Convergence equivalence for $\theta_p$ and $w_p$ on compact spaces**: for a compact metric
space $X$ and $1 \le p < \infty$, convergence in $W_p(X)$ is equivalent to
$\theta_p(\mu_i, \mu) \to 0$. -/
theorem tendsto_iff_tendsto_observableWassersteinDist_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {ι : Type*} {l : Filter ι} {μs : ι → TauCeti.WassersteinSpace p X}
    {μ : TauCeti.WassersteinSpace p X} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ observableWassersteinDist (μs i) μ) l (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [tendsto_iff_dist_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i ↦ observableWassersteinDist_nonneg (μs i) μ)
      (fun i ↦ observableWassersteinDist_le_dist (μs i) μ)
  · let D : ℝ := Metric.diam (univ : Set X)
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
    have hbound : ∀ i : ι,
        dist (μs i) μ ≤
          D ^ (1 - 1 / p.toReal) * observableWassersteinDist (μs i) μ ^ (1 / p.toReal) := by
      intro i
      have h1 := dist_le_diam_rpow_mul hp1 hp (μs i) μ
      rw [ENNReal.toReal_one] at h1
      refine h1.trans ?_
      rw [← observableWassersteinDist_one_eq_dist]
      gcongr
      · exact observableWassersteinDist_nonneg _ _
      · exact observableWassersteinDist_mono_exponent hp1 (μs i) μ
    have hlim : Tendsto
        (fun i ↦ D ^ (1 - 1 / p.toReal) * observableWassersteinDist (μs i) μ ^ (1 / p.toReal))
        l (𝓝 0) := by
      have hpow : Tendsto (fun i ↦ observableWassersteinDist (μs i) μ ^ (1 / p.toReal))
          l (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] using
          ((Real.continuous_rpow_const (one_div_nonneg.mpr hp_pos.le)).tendsto 0).comp h
      simpa only [mul_zero] using (tendsto_const_nhds (x := D ^ (1 - 1 / p.toReal))).mul hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ dist_nonneg) hbound

/-- **Topological equivalence of $\theta_p$ and $w_p$ on compact spaces**: for a compact metric
space $X$ and $1 \le p < \infty$, the identity map between $(W_p(X), w_p)$ and
$(W_p(X), \theta_p)$ is a homeomorphism. -/
noncomputable def observableWassersteinHomeomorph {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TauCeti.WassersteinSpace p X ≃ₜ ObservableWassersteinSpace p X where
  toEquiv := Equiv.refl _
  continuous_toFun := continuous_iff_continuousAt.mpr fun μ ↦ by
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    exact (tendsto_iff_tendsto_observableWassersteinDist_zero hp).mp tendsto_id
  continuous_invFun := continuous_iff_continuousAt.mpr fun μ ↦ by
    rw [ContinuousAt]
    have h : Tendsto (fun ν : ObservableWassersteinSpace p X ↦
        observableWassersteinDist (ObservableWassersteinSpace.toWassersteinSpace ν)
          (ObservableWassersteinSpace.toWassersteinSpace μ)) (𝓝 μ) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp tendsto_id
    exact (tendsto_iff_tendsto_observableWassersteinDist_zero hp).mpr h

end TopologicalEquivalence

section StratifiedMetricAndCounterexample

/-- **Metric definiteness of $\theta_{p,n}$ on $\Omega_{p,n}(X)$**: on a Polish metric space
$X$ with $1 \le p$ and $n \in \mathbb{N}$, $\theta_{p,n}(\mu, \nu) = 0 \iff \mu = \nu$ whenever
$\mu, \nu \in \Omega_n(X) \cap W_p(X)$. -/
theorem restrictedObservableWassersteinDist_eq_zero_iff_of_mem_supportDimSubspace
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {μ ν : TauCeti.WassersteinSpace p X}
    (hμ : (μ : ProbabilityMeasure X) ∈ supportDimSubspace X n)
    (hν : (ν : ProbabilityMeasure X) ∈ supportDimSubspace X n) :
    restrictedObservableWassersteinDist n μ ν = 0 ↔ μ = ν :=
  restrictedObservableWassersteinDist_eq_zero_iff_of_nDistanceTransform_eq fun h ↦
    TauCeti.WassersteinSpace.ext
      (eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace hμ hν h)

/-- **Sharpness of the exponent $p / q$ in the compact-space diameter Hölder bound**:
on the compact Polish metric space $X = [0, 1] \subseteq \mathbb{R}$ (diameter $D = 1$) with
$p = 1$ and $q = 2$, there exist $\mu, \nu \in W_2(X)$ such that
$D^{1 - p/q}\,\theta_p(\mu, \nu) < \theta_q(\mu, \nu)$, confirming that the exponent $p / q$
in `observableWassersteinDist_le_diam_rpow_mul` cannot be replaced by $1$. -/
theorem exists_compact_holder_linear_exponent_counterexample :
    ∃ (μ ν : TauCeti.WassersteinSpace 2 (Icc (0 : ℝ) 1)),
      Metric.diam (univ : Set (Icc (0 : ℝ) 1)) ^
          (1 - (1 : ℝ≥0∞).toReal / (2 : ℝ≥0∞).toReal) *
        observableWassersteinDist
          (wassersteinSpaceOfLE (by norm_num : (1 : ℝ≥0∞) ≤ 2) μ)
          (wassersteinSpaceOfLE (by norm_num : (1 : ℝ≥0∞) ≤ 2) ν) <
      observableWassersteinDist μ ν := by
  classical
  have hpq : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hx01 : dist x₀ x₁ = 1 := by simp [x₀, x₁, Subtype.dist_eq]
  have hdiam : Metric.diam (univ : Set (Icc (0 : ℝ) 1)) = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_) ?_
    · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]
    · simpa [hx01] using
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀) (mem_univ x₁)
  let F : Finset (Icc (0 : ℝ) 1) := {x₀, x₁}
  let μProb : ProbabilityMeasure (Icc (0 : ℝ) 1) := diracProba x₀
  let νProb : ProbabilityMeasure (Icc (0 : ℝ) 1) :=
    mkEmpiricalMeasure (![x₀, x₁] : Fin 2 → Icc (0 : ℝ) 1) (![(3 / 4 : ℝ), 1 / 4] : Fin 2 → ℝ)
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; ring)
  have hμ_ae : ∀ᵐ y ∂(μProb : Measure (Icc (0 : ℝ) 1)), y ∈ F :=
    ae_iff.mpr (by simp [μProb, diracProba, F])
  have hν_ae : ∀ᵐ y ∂(νProb : Measure (Icc (0 : ℝ) 1)), y ∈ F := by
    rw [ae_iff]
    change (νProb : Measure (Icc (0 : ℝ) 1)) (F : Set (Icc (0 : ℝ) 1))ᶜ = 0
    simp [νProb, toMeasure_mkEmpiricalMeasure, Fin.sum_univ_two, F]
  let μ : TauCeti.WassersteinSpace 2 (Icc (0 : ℝ) 1) :=
    TauCeti.WassersteinSpace.mk μProb (TauCeti.hasFiniteMoment_of_ae_mem_finset x₀ hμ_ae)
  let ν : TauCeti.WassersteinSpace 2 (Icc (0 : ℝ) 1) :=
    TauCeti.WassersteinSpace.mk νProb (TauCeti.hasFiniteMoment_of_ae_mem_finset x₀ hν_ae)
  have hμ_coe : ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)) =
      Measure.dirac x₀ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk μProb _)
  have hν_coe : ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac x₀ +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac x₁ := by
    rw [congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk νProb _)]
    simp [νProb, toMeasure_mkEmpiricalMeasure, Fin.sum_univ_two]
  have hθ1_le : observableWassersteinDist (wassersteinSpaceOfLE hpq μ)
      (wassersteinSpaceOfLE hpq ν) ≤ 1 / 4 := by
    refine (observableWassersteinDist_le_dist _ _).trans ?_
    rw [dist_edist, TauCeti.WassersteinSpace.edist_def, coe_wassersteinSpaceOfLE,
      coe_wassersteinSpaceOfLE]
    let π₀ : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
      ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)).prod
        ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
    have hprod : TauCeti.IsCoupling π₀
        ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
        ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)) :=
      TauCeti.isCoupling_prod _ _
    have hed1 : TauCeti.wassersteinEDist 1
        ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
        ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (1 / 4) := by
      have hcost1 := TauCeti.wassersteinEDist_rpow_eq_transportCost
        measurable_edist one_ne_zero ENNReal.one_ne_top
        ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
        ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
      rw [ENNReal.toReal_one, ENNReal.rpow_one] at hcost1
      rw [hcost1]
      refine (TauCeti.transportCost_le_lintegral hprod _).trans_eq ?_
      simp only [ENNReal.rpow_one, π₀, hμ_coe, hν_coe]
      rw [lintegral_prod _ measurable_edist.aemeasurable, lintegral_dirac,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      simp [edist_dist, hx01]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed1).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  let f : MetricObservable (Icc (0 : ℝ) 1) := distObservable x₀
  have hfx0 : f x₀ = 0 := by simp [f]
  have hfx1 : f x₁ = 1 := by simp [f, dist_comm, hx01]
  have hθ2_ge : (1 / 2 : ℝ) ≤ observableWassersteinDist μ ν := by
    have hle_sup : dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform ν f) ≤
        observableWassersteinDist μ ν := by
      rw [observableWassersteinDist_eq_iSup]
      refine le_ciSup (f := fun g : MetricObservable (Icc (0 : ℝ) 1) ↦
        dist (wassersteinLipschitzTransform μ g) (wassersteinLipschitzTransform ν g))
        ⟨dist μ ν, ?_⟩ f
      rintro _ ⟨g, rfl⟩
      exact dist_wassersteinLipschitzTransform_le μ ν g
    refine le_trans ?_ hle_sup
    have hcost : TauCeti.wassersteinEDist 2
        (lipschitzTransform (μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) f : Measure ℝ)
        (lipschitzTransform (ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) f : Measure ℝ) ^
          (2 : ℝ≥0∞).toReal = ENNReal.ofReal (1 / 4) := by
      rw [wassersteinEDist_rpow_lipschitzTransform_eq_iInf_isCoupling (by norm_num) (by norm_num)]
      refine le_antisymm ?_ ?_
      · let π₀ : Measure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
          ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)).prod
            ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
        have hprod : TauCeti.IsCoupling π₀
            ((μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1))
            ((ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Measure (Icc (0 : ℝ) 1)) :=
          TauCeti.isCoupling_prod _ _
        refine (iInf₂_le π₀ hprod).trans_eq ?_
        let g2 : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ≥0∞ :=
          fun z ↦ edist (f z.1) (f z.2) ^ (2 : ℝ)
        have hg2 : Measurable g2 :=
          (measurable_edist.comp ((f.measurable.comp measurable_fst).prodMk
            (f.measurable.comp measurable_snd))).pow_const _
        change ∫⁻ z, g2 z ∂π₀ = ENNReal.ofReal (1 / 4)
        simp only [π₀, hμ_coe, hν_coe]
        rw [lintegral_prod _ hg2.aemeasurable, lintegral_dirac,
          lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac, lintegral_dirac]
        simp [g2, hfx0, hfx1]
      · refine le_iInf₂ fun π hπ ↦ ?_
        have hzero : π {z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | z.1 ≠ x₀} = 0 := by
          have hpre : {z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | z.1 ≠ x₀} =
              Prod.fst ⁻¹' ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) := rfl
          rw [hpre, ← Measure.fst_apply (measurableSet_singleton x₀).compl, hπ.fst_eq, hμ_coe,
            Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl]
          simp
        have hae : (fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦
            edist (f z.1) (f z.2) ^ (2 : ℝ≥0∞).toReal) =ᵐ[π]
            fun z ↦ edist (f x₀) (f z.2) ^ (2 : ℝ≥0∞).toReal := by
          filter_upwards [ae_iff.mpr hzero] with z hz
          rw [hz]
        rw [lintegral_congr_ae hae]
        let g1 : Icc (0 : ℝ) 1 → ℝ≥0∞ := fun y ↦ edist (f x₀) (f y) ^ (2 : ℝ≥0∞).toReal
        have hg1 : Measurable g1 :=
          (measurable_edist.comp (measurable_const.prodMk f.measurable)).pow_const _
        have hcomp : ∫⁻ z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, g1 z.2 ∂π = ∫⁻ y, g1 y ∂π.snd := by
          rw [Measure.snd, lintegral_map hg1 measurable_snd]
        change ∫⁻ z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, g1 z.2 ∂π ≥ ENNReal.ofReal (1 / 4)
        rw [hcomp, hπ.snd_eq, hν_coe,
          lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac, lintegral_dirac]
        simp [g1, hfx0, hfx1, ENNReal.toReal_ofNat]
    have hed2 : TauCeti.wassersteinEDist 2
        (lipschitzTransform (μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) f : Measure ℝ)
        (lipschitzTransform (ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) f : Measure ℝ) =
        ENNReal.ofReal (1 / 2) := by
      have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / (2 : ℝ))) hcost
      rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
        ENNReal.rpow_one] at hpow
      rw [hpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
      exact congrArg ENNReal.ofReal (by norm_num)
    rw [TauCeti.WassersteinSpace.dist_def, coe_wassersteinLipschitzTransform,
      coe_wassersteinLipschitzTransform, hed2, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨μ, ν, ?_⟩
  rw [hdiam, Real.one_rpow, one_mul]
  linarith

end StratifiedMetricAndCounterexample

end Papers.arxiv_2605_09916
