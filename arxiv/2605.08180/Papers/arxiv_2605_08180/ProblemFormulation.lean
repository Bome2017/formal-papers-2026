module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishikesh Dutta, Roberto Minerva, Reza
   Farahbakhsh, Noel Crespi, "Information Density as a Quantitative Measure for AI-enabled
   Virtual Sensing: Feasibility and Limits", arXiv:2605.08180 (v1),
   https://arxiv.org/abs/2605.08180, DOI: https://doi.org/10.1109/TSUSC.2026.3688833. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Information Density Problem Formulation (`arXiv:2605.08180v1`, Section 3)

Formalization of the spatial sensor deployment, information inference, and minimum-sensor
$\epsilon$-consistency optimization problem from Section 3 of Dutta, Minerva,
Farahbakhsh, and Crespi, *Information Density as a Quantitative Measure for AI-enabled Virtual
Sensing: Feasibility and Limits* (`arXiv:2605.08180v1`):

- **Planar polar environment and sensor network**: `PolarCoord`, `polarToEuclidean`,
  `norm_polarToEuclidean_sq`, `SensorNetwork`, `SensorNetwork.InEnv`,
  `SensorNetwork.activeSensorsAt`, `SensorNetwork.activeModalitiesAt`,
  `SensorNetwork.sum_card_activeSensorsAt`, and `SensorNetwork.sum_card_activeModalitiesAt`.
- **Network-coupled information inference and spatial consistency**: `SpatialInference`,
  `SpatialInference.localSensors`, `SpatialInference.localSensors_subset`,
  `SpatialInference.channelAt`, `IsSpatiallyConsistent`, `IsAccurateInference`,
  `IsInformationSufficient`, and `IsOptimalSensorSubset`.
- **Existence, modality-sum optimality, monotonicity, and redundancy-reduction witness**:
  `exists_isOptimalSensorSubset_of_isInformationSufficient`,
  `exists_isOptimalSensorSubset_of_univ`, `card_isOptimalSensorSubset_le`,
  `isOptimalSensorSubset_card_le_one_of_singleton`,
  `isOptimalSensorSubset_card_eq_one_of_singleton`, `isSpatiallyConsistent_of_le`,
  `isInformationSufficient_of_le`, `card_isOptimalSensorSubset_anti_eps`,
  `sum_card_activeModalitiesAt_le_of_isOptimalSensorSubset`,
  `sum_card_activeModalitiesAt_minimal`, and
  `exists_planar_three_sensor_reduction_witness`.

## Main declarations

- `Papers.arxiv_2605_08180.PolarCoord`
- `Papers.arxiv_2605_08180.polarToEuclidean`
- `Papers.arxiv_2605_08180.SensorNetwork`
- `Papers.arxiv_2605_08180.SpatialInference`
- `Papers.arxiv_2605_08180.IsSpatiallyConsistent`
- `Papers.arxiv_2605_08180.IsAccurateInference`
- `Papers.arxiv_2605_08180.IsInformationSufficient`
- `Papers.arxiv_2605_08180.IsOptimalSensorSubset`
- `Papers.arxiv_2605_08180.exists_isOptimalSensorSubset_of_isInformationSufficient`
- `Papers.arxiv_2605_08180.card_isOptimalSensorSubset_anti_eps`
- `Papers.arxiv_2605_08180.sum_card_activeModalitiesAt_le_of_isOptimalSensorSubset`
- `Papers.arxiv_2605_08180.sum_card_activeModalitiesAt_minimal`
- `Papers.arxiv_2605_08180.exists_planar_three_sensor_reduction_witness`

## Source correspondence

Source file: `main_final_submission.tex` (`arXiv:2605.08180v1`):

- Section 3 (, lines 527–572): `PolarCoord`, `SensorNetwork`,
  `SpatialInference`.
- Equation (1) (, line 537): `SpatialInference.eval`,
  `SpatialInference.localSensors`, `SpatialInference.channelAt`.
- Equations (2)–(3) (, ,
  lines 543–562): `SensorNetwork.sum_card_activeModalitiesAt`, `IsSpatiallyConsistent`,
  `IsAccurateInference`, `IsInformationSufficient`, `IsOptimalSensorSubset`,
  `exists_isOptimalSensorSubset_of_isInformationSufficient`,
  `sum_card_activeModalitiesAt_le_of_isOptimalSensorSubset`,
  `sum_card_activeModalitiesAt_minimal`.
- Figure 1 (, line 628): `card_isOptimalSensorSubset_anti_eps` (monotone
  sensor-count trade-off under the divergence threshold $\epsilon$).
-/

@[expose] public section

namespace Papers.arxiv_2605_08180

/-! ### Planar Polar Coordinates and Physical Sensor Networks -/

/-- Planar polar coordinate pair `(r, θ) ∈ ℝ × ℝ` representing a spatial location in the
physical environment $\mathcal{E} \subseteq \mathbb{R}^2$. -/
abbrev PolarCoord := ℝ × ℝ

/-- Embedding of polar coordinates `(r, θ)` into the two-dimensional Euclidean plane
`EuclideanSpace ℝ (Fin 2)` via `(r cos θ, r sin θ)`. -/
noncomputable def polarToEuclidean (p : PolarCoord) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]

/-- Definitional unfolding of `polarToEuclidean`. -/
theorem polarToEuclidean_def (p : PolarCoord) :
    polarToEuclidean p = WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] :=
  rfl

/-- Coordinate evaluation of `polarToEuclidean` at index `0`. -/
@[simp, grind =]
theorem polarToEuclidean_zero (p : PolarCoord) :
    (polarToEuclidean p).ofLp 0 = p.1 * Real.cos p.2 :=
  rfl

/-- Coordinate evaluation of `polarToEuclidean` at index `1`. -/
@[simp, grind =]
theorem polarToEuclidean_one (p : PolarCoord) :
    (polarToEuclidean p).ofLp 1 = p.1 * Real.sin p.2 :=
  rfl

/-- The squared Euclidean norm of `polarToEuclidean (r, θ)` equals `r ^ 2`. -/
theorem norm_polarToEuclidean_sq (p : PolarCoord) :
    ‖polarToEuclidean p‖ ^ 2 = p.1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, polarToEuclidean_zero,
    polarToEuclidean_one]
  calc
    (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
      = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- A physical sensor deployment over sensor index type `ι`, modality type `M`, and time index
type `τ`, recording the spatial environment $\mathcal{E}$, sensor polar coordinates `(r, θ)`,
assigned modalities $m_i \in \mathcal{M}$, and time-indexed real data streams
$S_{(r,\theta)}(t)$. -/
@[ext]
structure SensorNetwork (ι M τ : Type*) where
  /-- Ambient spatial environment $\mathcal{E} \subseteq \mathbb{R}^2$. -/
  env : Set PolarCoord
  /-- Spatial polar coordinate `(r_s, θ_s)` of each sensor `s`. -/
  coord : ι → PolarCoord
  /-- Sensing modality $m_s \in \mathcal{M}$ of each sensor `s`. -/
  modality : ι → M
  /-- Time-indexed real-valued measurement stream $S_s(t)$ of each sensor `s`. -/
  stream : ι → τ → ℝ

namespace SensorNetwork

variable {ι M τ : Type*}

/-- Predicate asserting that every sensor in `net` is deployed inside `net.env`. -/
def InEnv (net : SensorNetwork ι M τ) : Prop :=
  ∀ s : ι, net.coord s ∈ net.env

/-- Definitional unfolding of `SensorNetwork.InEnv`. -/
theorem inEnv_def (net : SensorNetwork ι M τ) :
    net.InEnv ↔ ∀ s : ι, net.coord s ∈ net.env :=
  Iff.rfl

/-- Subset of deployed sensors `S` located at polar coordinate `loc`. -/
def activeSensorsAt [DecidableEq PolarCoord] (net : SensorNetwork ι M τ)
    (S : Finset ι) (loc : PolarCoord) : Finset ι :=
  S.filter (fun s ↦ net.coord s = loc)

/-- Definitional unfolding of `SensorNetwork.activeSensorsAt`. -/
theorem activeSensorsAt_def [DecidableEq PolarCoord] (net : SensorNetwork ι M τ)
    (S : Finset ι) (loc : PolarCoord) :
    net.activeSensorsAt S loc = S.filter (fun s ↦ net.coord s = loc) :=
  rfl

/-- Membership characterization for `SensorNetwork.activeSensorsAt`. -/
@[simp, grind =]
theorem mem_activeSensorsAt [DecidableEq PolarCoord] (net : SensorNetwork ι M τ)
    (S : Finset ι) (loc : PolarCoord) (s : ι) :
    s ∈ net.activeSensorsAt S loc ↔ s ∈ S ∧ net.coord s = loc :=
  Finset.mem_filter

/-- Distinct modalities available at coordinate `loc` among the deployed sensor subset `S`. -/
def activeModalitiesAt [DecidableEq PolarCoord] [DecidableEq M]
    (net : SensorNetwork ι M τ) (S : Finset ι) (loc : PolarCoord) : Finset M :=
  (net.activeSensorsAt S loc).image net.modality

/-- Definitional unfolding of `SensorNetwork.activeModalitiesAt`. -/
theorem activeModalitiesAt_def [DecidableEq PolarCoord] [DecidableEq M]
    (net : SensorNetwork ι M τ) (S : Finset ι) (loc : PolarCoord) :
    net.activeModalitiesAt S loc = (net.activeSensorsAt S loc).image net.modality :=
  rfl

/-- Membership characterization for `SensorNetwork.activeModalitiesAt`. -/
@[simp, grind =]
theorem mem_activeModalitiesAt [DecidableEq PolarCoord] [DecidableEq M]
    (net : SensorNetwork ι M τ) (S : Finset ι) (loc : PolarCoord) (m : M) :
    m ∈ net.activeModalitiesAt S loc ↔ ∃ s ∈ S, net.coord s = loc ∧ net.modality s = m := by
  simp only [activeModalitiesAt_def, Finset.mem_image, mem_activeSensorsAt]
  exact ⟨fun ⟨s, ⟨hs, hloc⟩, hmod⟩ ↦ ⟨s, hs, hloc, hmod⟩,
    fun ⟨s, hs, hloc, hmod⟩ ↦ ⟨s, ⟨hs, hloc⟩, hmod⟩⟩

/-- Partitioning a sensor subset `S` by deployment locations `L` decomposes `S.card` as the
spatial sum of active sensor counts across `L`. -/
theorem sum_card_activeSensorsAt [DecidableEq PolarCoord]
    (net : SensorNetwork ι M τ) (S : Finset ι) (L : Finset PolarCoord)
    (hcover : ∀ s ∈ S, net.coord s ∈ L) :
    ∑ loc ∈ L, (net.activeSensorsAt S loc).card = S.card := by
  simp only [activeSensorsAt_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun s hs ↦ ?_).trans (Finset.card_eq_sum_ones S).symm
  simp [Finset.sum_ite_eq, hcover s hs]

/-- When at most one sensor per modality is placed at each location in `S`, the sum of active
modality counts $M_{(r,\theta)}$ over `L` equals the total deployed sensor count `S.card`. -/
theorem sum_card_activeModalitiesAt [DecidableEq PolarCoord] [DecidableEq M]
    (net : SensorNetwork ι M τ) (S : Finset ι) (L : Finset PolarCoord)
    (hcover : ∀ s ∈ S, net.coord s ∈ L)
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      net.coord s₁ = net.coord s₂ → net.modality s₁ = net.modality s₂ → s₁ = s₂) :
    ∑ loc ∈ L, (net.activeModalitiesAt S loc).card = S.card := by
  have hcard : ∀ loc ∈ L,
      (net.activeModalitiesAt S loc).card = (net.activeSensorsAt S loc).card := by
    intro loc _
    rw [activeModalitiesAt_def]
    refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ hmod ↦ ?_
    have hs₁' := (net.mem_activeSensorsAt S loc s₁).mp hs₁
    have hs₂' := (net.mem_activeSensorsAt S loc s₂).mp hs₂
    exact hinj s₁ hs₁'.1 s₂ hs₂'.1 (hs₁'.2.trans hs₂'.2.symm) hmod
  rw [Finset.sum_congr rfl hcard]
  exact net.sum_card_activeSensorsAt S L hcover

end SensorNetwork

/-! ### Information Inference Functions and Spatial Consistency Optimization -/

/-- Family of $P$ information inference functions $I_k(\phi) = f_k(\mathcal{S}', \mathcal{D}')$
coupled to a physical `SensorNetwork net`, together with ground-truth phenomenon targets,
per-location sensor availability sets $\mathcal{A}(\mathrm{loc})$, and an output divergence
measure $\Delta : Y \times Y \to \mathbb{R}$. -/
@[ext]
structure SpatialInference {ι M τ : Type*} (net : SensorNetwork ι M τ)
    (κ Φ Y : Type*) (P : ℕ) where
  /-- Inference evaluation $f_k(\mathcal{S}', \mathcal{D}')$ reading only the coordinates,
  modalities, and time-indexed streams of `net` on the active sensor subset `S'`. -/
  eval : Fin P → (S' : Finset ι) → (S' → PolarCoord × M × (τ → ℝ)) → Finset κ → Φ → Y
  /-- Ground-truth phenomenon aspect $I_k^{\mathrm{true}}(\phi; \mathrm{loc})$ at spatial
  location `loc` against which inference accuracy is evaluated. -/
  target : Fin P → PolarCoord → Φ → Y
  /-- Spatial availability set $\mathcal{A}(\mathrm{loc})$ of physical sensors accessible at
  polar location `loc`. -/
  avail : PolarCoord → Finset ι
  /-- Divergence or distance measure $\Delta(y_1, y_2)$ between inference outputs. -/
  div : Y → Y → ℝ

namespace SpatialInference

variable {ι M τ κ Φ Y : Type*} {net : SensorNetwork ι M τ} {P : ℕ}

/-- Sensor subset $\mathcal{S}_{\mathrm{loc}}' = S \cap \mathcal{A}(\mathrm{loc}) \subseteq S$
available at spatial location `loc` from the deployed configuration `S`. -/
def localSensors [DecidableEq ι] (inf : SpatialInference net κ Φ Y P) (loc : PolarCoord)
    (S : Finset ι) : Finset ι :=
  S ∩ inf.avail loc

/-- Definitional unfolding of `SpatialInference.localSensors`. -/
theorem localSensors_def [DecidableEq ι] (inf : SpatialInference net κ Φ Y P) (loc : PolarCoord)
    (S : Finset ι) :
    inf.localSensors loc S = S ∩ inf.avail loc :=
  rfl

/-- Every sensor available at location `loc` belongs to the deployed subset `S`. -/
theorem localSensors_subset [DecidableEq ι] (inf : SpatialInference net κ Φ Y P) (loc : PolarCoord)
    (S : Finset ι) :
    inf.localSensors loc S ⊆ S :=
  Finset.inter_subset_left

/-- Deploying no physical sensors yields an empty local sensor set at every location. -/
@[simp]
theorem localSensors_empty [DecidableEq ι] (inf : SpatialInference net κ Φ Y P) (loc : PolarCoord) :
    inf.localSensors loc ∅ = ∅ :=
  Finset.empty_inter _

/-- Location-specific inference output $I_k^{(\mathrm{loc})}(\phi) =
f_k(\mathcal{S}_{\mathrm{loc}}', \mathcal{D}')$ evaluated strictly on the sensor observations of
`net` restricted to `inf.localSensors loc S`. -/
def channelAt [DecidableEq ι] (inf : SpatialInference net κ Φ Y P) (k : Fin P)
    (S : Finset ι) (D' : Finset κ) (φ : Φ) (loc : PolarCoord) : Y :=
  inf.eval k (inf.localSensors loc S)
    (fun s ↦ (net.coord s.1, net.modality s.1, net.stream s.1)) D' φ

/-- Definitional unfolding of `SpatialInference.channelAt`. -/
theorem channelAt_def [DecidableEq ι] (inf : SpatialInference net κ Φ Y P) (k : Fin P)
    (S : Finset ι) (D' : Finset κ) (φ : Φ) (loc : PolarCoord) :
    inf.channelAt k S D' φ loc =
      inf.eval k (inf.localSensors loc S)
        (fun s ↦ (net.coord s.1, net.modality s.1, net.stream s.1)) D' φ :=
  rfl

end SpatialInference

section OptimizationProblem

variable {ι M τ κ Φ Y : Type*} {net : SensorNetwork ι M τ} {P : ℕ}

/-- Spatial $\epsilon$-consistency condition: for every inference channel `k : Fin P`, every
phenomenon `φ : Φ`, and every pair of distinct spatial locations `loc₁, loc₂ ∈ locs`, the
divergence between $I_k^{(\mathrm{loc}_1)}(\phi)$ and $I_k^{(\mathrm{loc}_2)}(\phi)$ is
strictly less than $\epsilon$. -/
def IsSpatiallyConsistent [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) : Prop :=
  ∀ (k : Fin P) (φ : Φ), ∀ loc₁ ∈ locs, ∀ loc₂ ∈ locs,
    loc₁ ≠ loc₂ → inf.div (inf.channelAt k S D' φ loc₁) (inf.channelAt k S D' φ loc₂) < ε

/-- Definitional unfolding of `IsSpatiallyConsistent`. -/
theorem isSpatiallyConsistent_def [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) :
    IsSpatiallyConsistent inf locs D' ε S ↔
      ∀ (k : Fin P) (φ : Φ), ∀ loc₁ ∈ locs, ∀ loc₂ ∈ locs,
        loc₁ ≠ loc₂ → inf.div (inf.channelAt k S D' φ loc₁) (inf.channelAt k S D' φ loc₂) < ε :=
  Iff.rfl

/-- Accurate phenomenon inference condition: deployed sensor configuration `S` enables every
channel `k : Fin P` at every location `loc ∈ locs` to infer every phenomenon `φ : Φ` within
divergence threshold $\epsilon$ of `inf.target k loc φ`. -/
def IsAccurateInference [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) : Prop :=
  ∀ (k : Fin P) (φ : Φ), ∀ loc ∈ locs,
    inf.div (inf.channelAt k S D' φ loc) (inf.target k loc φ) < ε

/-- Definitional unfolding of `IsAccurateInference`. -/
theorem isAccurateInference_def [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) :
    IsAccurateInference inf locs D' ε S ↔
      ∀ (k : Fin P) (φ : Φ), ∀ loc ∈ locs,
        inf.div (inf.channelAt k S D' φ loc) (inf.target k loc φ) < ε :=
  Iff.rfl

/-- Information sufficiency of sensor subset `S`: `S` achieves both accurate inference of all
phenomena across `locs` and pairwise spatial $\epsilon$-consistency across distinct locations in
`locs`. -/
def IsInformationSufficient [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) : Prop :=
  IsAccurateInference inf locs D' ε S ∧ IsSpatiallyConsistent inf locs D' ε S

/-- Definitional unfolding of `IsInformationSufficient`. -/
theorem isInformationSufficient_def [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) :
    IsInformationSufficient inf locs D' ε S ↔
      IsAccurateInference inf locs D' ε S ∧ IsSpatiallyConsistent inf locs D' ε S :=
  Iff.rfl

/-- An optimal sensor configuration $\mathcal{S}_{\text{opt}}$ is information-sufficient across
`locs` and minimizes the deployed sensor cardinality `S.card` among all information-sufficient
sensor subsets. -/
def IsOptimalSensorSubset [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) : Prop :=
  IsInformationSufficient inf locs D' ε S ∧
    ∀ S' : Finset ι, IsInformationSufficient inf locs D' ε S' → S.card ≤ S'.card

/-- Definitional unfolding of `IsOptimalSensorSubset`. -/
theorem isOptimalSensorSubset_def [DecidableEq ι] (inf : SpatialInference net κ Φ Y P)
    (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ) (S : Finset ι) :
    IsOptimalSensorSubset inf locs D' ε S ↔
      IsInformationSufficient inf locs D' ε S ∧
        ∀ S' : Finset ι, IsInformationSufficient inf locs D' ε S' → S.card ≤ S'.card :=
  Iff.rfl

/-- Any optimal sensor subset has cardinality at most that of every information-sufficient
configuration. -/
theorem card_isOptimalSensorSubset_le [DecidableEq ι] {inf : SpatialInference net κ Φ Y P}
    {locs : Finset PolarCoord} {D' : Finset κ} {ε : ℝ} {Sopt S' : Finset ι}
    (hopt : IsOptimalSensorSubset inf locs D' ε Sopt)
    (hS' : IsInformationSufficient inf locs D' ε S') :
    Sopt.card ≤ S'.card :=
  hopt.2 S' hS'

/-- Over a finite sensor deployment `ι`, if at least one information-sufficient subset `S₀`
exists, then a minimum-cardinality optimal subset `Sopt` exists. -/
theorem exists_isOptimalSensorSubset_of_isInformationSufficient [Finite ι] [DecidableEq ι]
    (inf : SpatialInference net κ Φ Y P) (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ)
    {S₀ : Finset ι} (hS₀ : IsInformationSufficient inf locs D' ε S₀) :
    ∃ Sopt : Finset ι, IsOptimalSensorSubset inf locs D' ε Sopt := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let feasible : Finset (Finset ι) :=
    Finset.univ.filter (fun S ↦ IsInformationSufficient inf locs D' ε S)
  have hne : feasible.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩⟩
  obtain ⟨Sopt, hmem, hmin⟩ := Finset.exists_min_image feasible Finset.card hne
  refine ⟨Sopt, (Finset.mem_filter.mp hmem).2, fun S' hS' ↦ ?_⟩
  exact hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'⟩)

/-- Whenever the full sensor deployment `Finset.univ` is information-sufficient, an optimal
sensor subset `Sopt` exists with `Sopt.card ≤ Fintype.card ι`. -/
theorem exists_isOptimalSensorSubset_of_univ [Fintype ι] [DecidableEq ι]
    (inf : SpatialInference net κ Φ Y P) (locs : Finset PolarCoord) (D' : Finset κ) (ε : ℝ)
    (huniv : IsInformationSufficient inf locs D' ε Finset.univ) :
    ∃ Sopt : Finset ι,
      IsOptimalSensorSubset inf locs D' ε Sopt ∧ Sopt.card ≤ Fintype.card ι := by
  obtain ⟨Sopt, hopt⟩ :=
    exists_isOptimalSensorSubset_of_isInformationSufficient inf locs D' ε huniv
  exact ⟨Sopt, hopt, (card_isOptimalSensorSubset_le hopt huniv).trans_eq (Finset.card_univ)⟩

/-- If a single physical sensor `{s₀}` achieves information sufficiency, then every optimal sensor
subset has cardinality at most `1`. -/
theorem isOptimalSensorSubset_card_le_one_of_singleton [DecidableEq ι]
    {inf : SpatialInference net κ Φ Y P} {locs : Finset PolarCoord} {D' : Finset κ} {ε : ℝ}
    {s₀ : ι} (hs₀ : IsInformationSufficient inf locs D' ε {s₀})
    {Sopt : Finset ι} (hopt : IsOptimalSensorSubset inf locs D' ε Sopt) :
    Sopt.card ≤ 1 := by
  simpa using card_isOptimalSensorSubset_le hopt hs₀

/-- Single-sensor virtualization criterion: if a single physical sensor `{s₀}` achieves
information sufficiency while the empty deployment `∅` is not information-sufficient, then every
optimal sensor subset has cardinality exactly `1`. -/
theorem isOptimalSensorSubset_card_eq_one_of_singleton [DecidableEq ι]
    {inf : SpatialInference net κ Φ Y P} {locs : Finset PolarCoord} {D' : Finset κ} {ε : ℝ}
    {s₀ : ι} (hs₀ : IsInformationSufficient inf locs D' ε {s₀})
    (hempty : ¬ IsInformationSufficient inf locs D' ε ∅)
    {Sopt : Finset ι} (hopt : IsOptimalSensorSubset inf locs D' ε Sopt) :
    Sopt.card = 1 := by
  have hle : Sopt.card ≤ 1 := isOptimalSensorSubset_card_le_one_of_singleton hs₀ hopt
  have hne : Sopt.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0] at hopt
    exact hempty hopt.1
  omega

/-- Relaxing the divergence tolerance from `ε₁` to `ε₂ ≥ ε₁` preserves spatial consistency. -/
theorem isSpatiallyConsistent_of_le [DecidableEq ι] {inf : SpatialInference net κ Φ Y P}
    {locs : Finset PolarCoord} {D' : Finset κ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S : Finset ι}
    (hS : IsSpatiallyConsistent inf locs D' ε₁ S) :
    IsSpatiallyConsistent inf locs D' ε₂ S :=
  fun k φ loc₁ hloc₁ loc₂ hloc₂ hne ↦ lt_of_lt_of_le (hS k φ loc₁ hloc₁ loc₂ hloc₂ hne) hε

/-- Relaxing the divergence tolerance from `ε₁` to `ε₂ ≥ ε₁` preserves inference accuracy. -/
theorem isAccurateInference_of_le [DecidableEq ι] {inf : SpatialInference net κ Φ Y P}
    {locs : Finset PolarCoord} {D' : Finset κ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S : Finset ι}
    (hS : IsAccurateInference inf locs D' ε₁ S) :
    IsAccurateInference inf locs D' ε₂ S :=
  fun k φ loc hloc ↦ lt_of_lt_of_le (hS k φ loc hloc) hε

/-- Relaxing the divergence tolerance from `ε₁` to `ε₂ ≥ ε₁` preserves information sufficiency. -/
theorem isInformationSufficient_of_le [DecidableEq ι] {inf : SpatialInference net κ Φ Y P}
    {locs : Finset PolarCoord} {D' : Finset κ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S : Finset ι}
    (hS : IsInformationSufficient inf locs D' ε₁ S) :
    IsInformationSufficient inf locs D' ε₂ S :=
  ⟨isAccurateInference_of_le hε hS.1, isSpatiallyConsistent_of_le hε hS.2⟩

/-- Increasing the tolerable divergence threshold `ε₁ ≤ ε₂` can only decrease or maintain the
minimum required physical sensor count. -/
theorem card_isOptimalSensorSubset_anti_eps [DecidableEq ι] {inf : SpatialInference net κ Φ Y P}
    {locs : Finset PolarCoord} {D' : Finset κ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S₁ S₂ : Finset ι}
    (hopt₁ : IsOptimalSensorSubset inf locs D' ε₁ S₁)
    (hopt₂ : IsOptimalSensorSubset inf locs D' ε₂ S₂) :
    S₂.card ≤ S₁.card :=
  card_isOptimalSensorSubset_le hopt₂ (isInformationSufficient_of_le hε hopt₁.1)

/-- When at most one sensor per modality sits at each location in an optimal subset `Sopt` and
all coordinates of `Sopt` lie in `L`, the deployed modality count $\sum_{\mathrm{loc} \in L}
|\mathcal{M}_{\mathrm{active}}(S_{\mathrm{opt}}, \mathrm{loc})|$ is at most `S'.card` for every
information-sufficient configuration `S'`. -/
theorem sum_card_activeModalitiesAt_le_of_isOptimalSensorSubset
    [DecidableEq ι] [DecidableEq PolarCoord] [DecidableEq M]
    {inf : SpatialInference net κ Φ Y P} {locs L : Finset PolarCoord} {D' : Finset κ} {ε : ℝ}
    {Sopt : Finset ι} (hopt : IsOptimalSensorSubset inf locs D' ε Sopt)
    (hcover : ∀ s ∈ Sopt, net.coord s ∈ L)
    (hinj : ∀ s₁ ∈ Sopt, ∀ s₂ ∈ Sopt,
      net.coord s₁ = net.coord s₂ → net.modality s₁ = net.modality s₂ → s₁ = s₂)
    {S' : Finset ι} (hS' : IsInformationSufficient inf locs D' ε S') :
    ∑ loc ∈ L, (net.activeModalitiesAt Sopt loc).card ≤ S'.card :=
  (net.sum_card_activeModalitiesAt Sopt L hcover hinj).trans_le (hopt.2 S' hS')

/-- **Modality-sum minimality**: when both `Sopt` and any competing information-sufficient
configuration `S'` place at most one sensor per modality at each coordinate in `L` and `L'`, the
optimal subset `Sopt` minimizes the total deployed modality count $\sum_{(r, \theta)}
|\mathcal{M}_{\mathrm{active}}(S, (r, \theta))|$. -/
theorem sum_card_activeModalitiesAt_minimal
    [DecidableEq ι] [DecidableEq PolarCoord] [DecidableEq M]
    {inf : SpatialInference net κ Φ Y P} {locs L L' : Finset PolarCoord} {D' : Finset κ}
    {ε : ℝ} {Sopt : Finset ι} (hopt : IsOptimalSensorSubset inf locs D' ε Sopt)
    (hcover : ∀ s ∈ Sopt, net.coord s ∈ L)
    (hinj : ∀ s₁ ∈ Sopt, ∀ s₂ ∈ Sopt,
      net.coord s₁ = net.coord s₂ → net.modality s₁ = net.modality s₂ → s₁ = s₂)
    {S' : Finset ι} (hS' : IsInformationSufficient inf locs D' ε S')
    (hcover' : ∀ s ∈ S', net.coord s ∈ L')
    (hinj' : ∀ s₁ ∈ S', ∀ s₂ ∈ S',
      net.coord s₁ = net.coord s₂ → net.modality s₁ = net.modality s₂ → s₁ = s₂) :
    ∑ loc ∈ L, (net.activeModalitiesAt Sopt loc).card ≤
      ∑ loc ∈ L', (net.activeModalitiesAt S' loc).card :=
  (sum_card_activeModalitiesAt_le_of_isOptimalSensorSubset hopt hcover hinj hS').trans_eq
    (net.sum_card_activeModalitiesAt S' L' hcover' hinj').symm

end OptimizationProblem

/-! ### Non-Vacuity Witness on a Planar Three-Sensor Network -/

/-- Concrete 3-sensor, 2-modality planar network in `ℝ × ℝ` coupled to a `SpatialInference`
model reading sensor streams directly from `net`, proving strict sensor count reduction from 3
physical sensors to an optimal 1-sensor subset `{0}` (`IsOptimalSensorSubset`). -/
theorem exists_planar_three_sensor_reduction_witness :
    ∃ (net : SensorNetwork (Fin 3) (Fin 2) (Fin 2))
      (inf : SpatialInference net (Fin 1) Unit ℝ 1)
      (locs : Finset PolarCoord),
      net.InEnv ∧
      locs.card = 3 ∧
      (∀ s : Fin 3, net.coord s ∈ locs) ∧
      (∀ i j : Fin 3, i ≠ j → net.coord i ≠ net.coord j) ∧
      IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) Finset.univ ∧
      IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) {0} ∧
      ¬ IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) ∅ ∧
      ¬ IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) {2} ∧
      IsOptimalSensorSubset inf locs ∅ (1 / 10 : ℝ) {0} ∧
      ({0} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
  classical
  let loc₀ : PolarCoord := (1, 0)
  let loc₁ : PolarCoord := (2, Real.pi / 4)
  let loc₂ : PolarCoord := (3, Real.pi / 2)
  let locs : Finset PolarCoord := {loc₀, loc₁, loc₂}
  let net : SensorNetwork (Fin 3) (Fin 2) (Fin 2) :=
    { env := {p : PolarCoord | 0 < p.1}
      coord := ![loc₀, loc₁, loc₂]
      modality := ![0, 0, 1]
      stream := ![fun t ↦ (t : ℝ) + 1, fun t ↦ (t : ℝ) + 1, fun _ ↦ 0] }
  let inf : SpatialInference net (Fin 1) Unit ℝ 1 :=
    { eval := fun _ S' obs _ _ ↦
        let mod0 := S'.attach.filter (fun s ↦ (obs s).2.1 = 0)
        if h : mod0.Nonempty then (obs h.choose).2.2 0 else 0
      target := fun _ _ _ ↦ 1
      avail := fun loc ↦
        insert 0 (if loc = loc₁ then {1} else if loc = loc₂ then {2} else ∅)
      div := fun y₁ y₂ ↦ |y₁ - y₂| }
  have h01 : loc₀ ≠ loc₁ := by intro h; have := congrArg Prod.fst h; norm_num [loc₀, loc₁] at this
  have h02 : loc₀ ≠ loc₂ := by intro h; have := congrArg Prod.fst h; norm_num [loc₀, loc₂] at this
  have h12 : loc₁ ≠ loc₂ := by intro h; have := congrArg Prod.fst h; norm_num [loc₁, loc₂] at this
  have hInEnv : net.InEnv := by
    intro s
    fin_cases s <;> simp [net, loc₀, loc₁, loc₂]
  have hLocsCard : locs.card = 3 := by
    simp [locs, Finset.card_insert_of_notMem, h01, h02, h12]
  have hCover : ∀ s : Fin 3, net.coord s ∈ locs := by
    intro s
    fin_cases s <;> simp [net, locs]
  have hDistinct : ∀ i j : Fin 3, i ≠ j → net.coord i ≠ net.coord j := by
    intro i j hij hEq
    fin_cases i <;> fin_cases j <;>
      simp [net, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hij hEq
  have hmod0_stream : ∀ s : Fin 3, net.modality s = 0 → net.stream s 0 = 1 := by
    intro s hs
    fin_cases s <;> simp [net] at hs ⊢
  have heval_of_zero_mem : ∀ (k : Fin 1) (φ : Unit) (S : Finset (Fin 3)) (loc : PolarCoord),
      (0 : Fin 3) ∈ inf.localSensors loc S → inf.channelAt k S ∅ φ loc = 1 := by
    intro k φ S loc h0
    rw [SpatialInference.channelAt_def]
    dsimp [inf]
    have hne : ((inf.localSensors loc S).attach.filter
        (fun s ↦ (net.coord s.1, net.modality s.1, net.stream s.1).2.1 = 0)).Nonempty := by
      refine ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩⟩
      simp [net]
    split_ifs with h
    · exact hmod0_stream h.choose.1 (Finset.mem_filter.mp h.choose_spec).2
    · exact False.elim (h hne)
  have heval_of_subset_two : ∀ (S : Finset (Fin 3)) (loc : PolarCoord),
      inf.localSensors loc S ⊆ ({2} : Finset (Fin 3)) → inf.channelAt 0 S ∅ () loc = 0 := by
    intro S loc hsub
    rw [SpatialInference.channelAt_def]
    dsimp [inf]
    split_ifs with h
    · obtain ⟨⟨s, hs⟩, hmem⟩ := h
      have hs2 : s = 2 := Finset.mem_singleton.mp (hsub hs)
      subst hs2
      have hmod := (Finset.mem_filter.mp hmem).2
      simp [net] at hmod
    · rfl
  have h0_univ : ∀ loc : PolarCoord, (0 : Fin 3) ∈ inf.localSensors loc Finset.univ := by
    intro loc
    simp [SpatialInference.localSensors_def, inf]
  have h0_sing : ∀ loc : PolarCoord, (0 : Fin 3) ∈ inf.localSensors loc {0} := by
    intro loc
    simp [SpatialInference.localSensors_def, inf]
  have hUniv : IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) Finset.univ := by
    refine ⟨?_, ?_⟩
    · rw [isAccurateInference_def]
      intro k φ loc _
      rw [heval_of_zero_mem k φ _ loc (h0_univ loc)]
      simp [inf]
    · rw [isSpatiallyConsistent_def]
      intro k φ loc₁ _ loc₂ _ _
      rw [heval_of_zero_mem k φ _ loc₁ (h0_univ loc₁),
        heval_of_zero_mem k φ _ loc₂ (h0_univ loc₂)]
      simp [inf]
  have hSing : IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) {0} := by
    refine ⟨?_, ?_⟩
    · rw [isAccurateInference_def]
      intro k φ loc _
      rw [heval_of_zero_mem k φ _ loc (h0_sing loc)]
      simp [inf]
    · rw [isSpatiallyConsistent_def]
      intro k φ loc₁ _ loc₂ _ _
      rw [heval_of_zero_mem k φ _ loc₁ (h0_sing loc₁),
        heval_of_zero_mem k φ _ loc₂ (h0_sing loc₂)]
      simp [inf]
  have hNotEmpty : ¬ IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) ∅ := by
    intro h
    have hacc := h.1 0 () loc₀ (by simp [locs])
    rw [heval_of_subset_two ∅ loc₀ (by simp)] at hacc
    simp [inf] at hacc
    norm_num at hacc
  have hNotTwo : ¬ IsInformationSufficient inf locs ∅ (1 / 10 : ℝ) {2} := by
    intro h
    have hacc := h.1 0 () loc₀ (by simp [locs])
    have hsub : inf.localSensors loc₀ {2} ⊆ ({2} : Finset (Fin 3)) :=
      inf.localSensors_subset loc₀ {2}
    rw [heval_of_subset_two {2} loc₀ hsub] at hacc
    simp [inf] at hacc
    norm_num at hacc
  have hOpt : IsOptimalSensorSubset inf locs ∅ (1 / 10 : ℝ) {0} := by
    refine ⟨hSing, fun S' hS' ↦ ?_⟩
    by_contra hlt
    simp only [Finset.card_singleton, not_le, Nat.lt_one_iff] at hlt
    exact hNotEmpty (Finset.card_eq_zero.mp hlt ▸ hS')
  exact ⟨net, inf, locs, hInEnv, hLocsCard, hCover, hDistinct,
    hUniv, hSing, hNotEmpty, hNotTwo, hOpt, by decide⟩

end Papers.arxiv_2605_08180
