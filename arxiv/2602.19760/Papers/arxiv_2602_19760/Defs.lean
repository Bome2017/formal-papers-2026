module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erich Novak, Friedrich Pillichshammer,
   "Extreme $L_p$ discrepancy, numerical integration and the curse of dimensionality",
   arXiv:2602.19760, https://arxiv.org/abs/2602.19760. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Extreme $L_p$ Discrepancy and Dual Integration

Defines the simplex domain $\mathbb{D}_d$, axis-parallel test boxes
$[\boldsymbol{a},\boldsymbol{b})$, local and extreme $L_p$ discrepancies
$L_{p,N}^{\mathrm{ext}}(\mathcal{P},\mathcal{A})$, the initial extreme discrepancy
$L_{p,0}^{\mathrm{ext}}$, the box-indicator representation operator $T_d$, the dual
integration space $F_{d,q}$ with box norm $\|\cdot\|_{F_{d,q},\mathrm{box}}$, worst-case
integration errors, minimal discrepancies/errors, and inverse discrepancy / information
complexities.

## Main declarations

- `Papers.«arxiv-2602.19760».simplexDomain`: The $2d$-dimensional simplex $\mathbb{D}_d$.
- `Papers.«arxiv-2602.19760».halfOpenBox`: Half-open box $[\boldsymbol{a},\boldsymbol{b})$.
- `Papers.«arxiv-2602.19760».localDiscrepancy`: Local discrepancy
  $\Delta_{\mathcal{P},\mathcal{A}}$.
- `Papers.«arxiv-2602.19760».extremeLpDiscrepancy`: Extreme $L_p$ discrepancy
  $L_{p,N}^{\mathrm{ext}}(\mathcal{P},\mathcal{A})$.
- `Papers.«arxiv-2602.19760».initialExtremeLpDiscrepancy`: Initial discrepancy
  $L_{p,0}^{\mathrm{ext}}$.
- `Papers.«arxiv-2602.19760».boxRepOperator`: Integral operator $T_d$ on $L_q(\mathbb{D}_d)$.
- `Papers.«arxiv-2602.19760».InBoxSpace`: Membership predicate for $F_{d,q}$.
- `Papers.«arxiv-2602.19760».boxNorm`: Box norm $\|\cdot\|_{F_{d,q},\mathrm{box}}$ on $F_{d,q}$.
- `Papers.«arxiv-2602.19760».worstCaseError`: Worst-case error
  $e(Q_{\mathcal{P},\mathcal{A}}; F_{d,q})$.
- `Papers.«arxiv-2602.19760».inverseExtremeDiscrepancy`: Inverse discrepancy
  $N_p^{\mathrm{disc},\bullet}(\varepsilon,d)$.
- `Papers.«arxiv-2602.19760».infoComplexity`: Information complexity
  $N_q^{\mathrm{int},\bullet}(\varepsilon,d)$.

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Sections 2–3,
  Definition 1 (`def:box`, box operator $T_d$ and box norm), and Section 3 (integral $I(f)$ and
  quadrature $Q_{\mathcal{P},\mathcal{A}}$).
-/

@[expose] public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-- The $2d$-dimensional simplex domain
$\mathbb{D}_d = \{(\boldsymbol{a},\boldsymbol{b}) \in [0,1]^d \times [0,1]^d :
\boldsymbol{a} \le \boldsymbol{b}\}$. -/
def simplexDomain (d : ℕ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {z | z.1 ∈ QMC.unitCube d ∧ z.2 ∈ QMC.unitCube d ∧ ∀ j, z.1 j ≤ z.2 j}

/-- Unfolding lemma for membership in `simplexDomain`. -/
@[simp]
lemma mem_simplexDomain {d : ℕ} {z : (Fin d → ℝ) × (Fin d → ℝ)} :
    z ∈ simplexDomain d ↔
      z.1 ∈ QMC.unitCube d ∧ z.2 ∈ QMC.unitCube d ∧ ∀ j, z.1 j ≤ z.2 j :=
  Iff.rfl

/-- `simplexDomain d` is closed in `(Fin d → ℝ) × (Fin d → ℝ)`. -/
lemma isClosed_simplexDomain (d : ℕ) : IsClosed (simplexDomain d) := by
  have h1 : IsClosed {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ∈ QMC.unitCube d} :=
    (QMC.isCompact_unitCube d).isClosed.preimage continuous_fst
  have h2 : IsClosed {z : (Fin d → ℝ) × (Fin d → ℝ) | z.2 ∈ QMC.unitCube d} :=
    (QMC.isCompact_unitCube d).isClosed.preimage continuous_snd
  have h3 : IsClosed {z : (Fin d → ℝ) × (Fin d → ℝ) | ∀ j, z.1 j ≤ z.2 j} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    exact isClosed_le ((continuous_apply j).comp continuous_fst)
      ((continuous_apply j).comp continuous_snd)
  have h4 :
      simplexDomain d =
        ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ∈ QMC.unitCube d} ∩
          {z : (Fin d → ℝ) × (Fin d → ℝ) | z.2 ∈ QMC.unitCube d}) ∩
            {z : (Fin d → ℝ) × (Fin d → ℝ) | ∀ j, z.1 j ≤ z.2 j} := by
    ext z; simp [and_assoc]
  rw [h4]
  exact (h1.inter h2).inter h3

/-- `simplexDomain d` is measurable. -/
lemma measurableSet_simplexDomain (d : ℕ) : MeasurableSet (simplexDomain d) :=
  (isClosed_simplexDomain d).measurableSet

/-- `simplexDomain d` is a subset of `unitCube d ×ˢ unitCube d`. -/
lemma simplexDomain_subset_prod (d : ℕ) :
    simplexDomain d ⊆ QMC.unitCube d ×ˢ QMC.unitCube d :=
  fun _ hz ↦ ⟨hz.1, hz.2.1⟩

/-- The volume of `simplexDomain d` is at most `1`. -/
lemma volume_simplexDomain_le_one (d : ℕ) :
    (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (simplexDomain d) ≤ 1 := by
  calc
    volume (simplexDomain d) ≤ volume (QMC.unitCube d ×ˢ QMC.unitCube d) :=
      measure_mono (simplexDomain_subset_prod d)
    _ = (volume : Measure (Fin d → ℝ)) (QMC.unitCube d) *
          (volume : Measure (Fin d → ℝ)) (QMC.unitCube d) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = 1 := by simp [QMC.volume_unitCube]

/-- `volume.restrict (simplexDomain d)` is a finite measure. -/
instance instIsFiniteMeasureSimplexDomain (d : ℕ) :
    IsFiniteMeasure
      ((volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).restrict (simplexDomain d)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (volume_simplexDomain_le_one d) ENNReal.one_lt_top⟩

/-- The half-open axis-parallel box
$[\boldsymbol{a}, \boldsymbol{b}) = \prod_{j=1}^d [a_j, b_j)$. -/
def halfOpenBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ j, a j ≤ x j ∧ x j < b j}

/-- Unfolding lemma for membership in `halfOpenBox`. -/
@[simp]
lemma mem_halfOpenBox {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ halfOpenBox a b ↔ ∀ j, a j ≤ x j ∧ x j < b j :=
  Iff.rfl

/-- `halfOpenBox a b` is measurable. -/
lemma measurableSet_halfOpenBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (halfOpenBox a b) := by
  have : halfOpenBox a b = ⋂ j, {x : Fin d → ℝ | a j ≤ x j ∧ x j < b j} := by
    ext x; simp
  rw [this]
  refine MeasurableSet.iInter fun j ↦ ?_
  exact (measurableSet_le measurable_const (measurable_pi_apply j)).inter
    (measurableSet_lt (measurable_pi_apply j) measurable_const)

/-- The indicator of `halfOpenBox a b` factors as the product of $1$-dimensional indicators. -/
lemma indicator_halfOpenBox_eq_prod {d : ℕ} (a b x : Fin d → ℝ) :
    (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) x =
      ∏ j : Fin d, (Ico (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) (x j) := by
  by_cases hx : x ∈ halfOpenBox a b
  · rw [indicator_of_mem hx]
    symm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact indicator_of_mem (hx j) (fun _ ↦ (1 : ℝ))
  · rw [indicator_of_notMem hx]
    simp only [mem_halfOpenBox, not_forall] at hx
    obtain ⟨j₀, hj₀⟩ := hx
    symm
    refine Finset.prod_eq_zero (i := j₀) (Finset.mem_univ j₀) ?_
    exact indicator_of_notMem hj₀ (fun _ ↦ (1 : ℝ))

/-- The half-open unit cube $[0, 1)^d$. -/
def halfOpenUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j, 0 ≤ x j ∧ x j < 1}

/-- Unfolding lemma for `halfOpenUnitCube`. -/
@[simp]
lemma mem_halfOpenUnitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ halfOpenUnitCube d ↔ ∀ j, 0 ≤ x j ∧ x j < 1 :=
  Iff.rfl

/-- Every point of `halfOpenUnitCube d` belongs to `QMC.unitCube d`. -/
lemma halfOpenUnitCube_subset_unitCube (d : ℕ) :
    halfOpenUnitCube d ⊆ QMC.unitCube d :=
  fun _ hx j _ ↦ ⟨(hx j).1, (hx j).2.le⟩

/-- Equal QMC weights $c_1 = \dots = c_N = 1/N$. -/
noncomputable def qmcWeights (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ 1 / (N : ℝ)

/-- Evaluation lemma for `qmcWeights`. -/
@[simp]
lemma qmcWeights_apply {N : ℕ} (k : Fin N) : qmcWeights N k = 1 / (N : ℝ) :=
  rfl

/-- Predicate stating that weights $\mathcal{A}$ are non-negative ($\mathcal{A}^+$). -/
def NonnegWeights {N : ℕ} (weights : Fin N → ℝ) : Prop :=
  ∀ k, 0 ≤ weights k

/-- Unfolding lemma for `NonnegWeights`. -/
@[simp]
lemma nonnegWeights_iff {N : ℕ} {weights : Fin N → ℝ} :
    NonnegWeights weights ↔ ∀ k, 0 ≤ weights k :=
  Iff.rfl

/-- QMC weights are non-negative. -/
lemma nonnegWeights_qmcWeights (N : ℕ) : NonnegWeights (qmcWeights N) :=
  fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg N)

/-- The generalized local discrepancy function
$\Delta_{\mathcal{P},\mathcal{A}}([\boldsymbol{a},\boldsymbol{b})) =
\sum_{k=1}^N c_k \mathbf{1}_{[\boldsymbol{a},\boldsymbol{b})}(\boldsymbol{x}_k) -
\prod_{j=1}^d (b_j - a_j)$. -/
noncomputable def localDiscrepancy {d N : ℕ} (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ)
    (a b : Fin d → ℝ) : ℝ :=
  (∑ k : Fin N, weights k * (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (pts k)) -
    ∏ j : Fin d, (b j - a j)

/-- Unapplied definition lemma for `localDiscrepancy`. -/
lemma localDiscrepancy_def {d N : ℕ} (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ)
    (a b : Fin d → ℝ) :
    localDiscrepancy pts weights a b =
      (∑ k : Fin N, weights k * (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (pts k)) -
        ∏ j : Fin d, (b j - a j) :=
  rfl

/-- Classical local discrepancy $\Delta_{\mathcal{P}}([\boldsymbol{a},\boldsymbol{b}))$
with QMC weights $1/N$. -/
noncomputable def classicalLocalDiscrepancy {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (a b : Fin d → ℝ) : ℝ :=
  localDiscrepancy pts (qmcWeights N) a b

/-- Unapplied definition lemma for `classicalLocalDiscrepancy`. -/
lemma classicalLocalDiscrepancy_def {d N : ℕ} (pts : Fin N → Fin d → ℝ) (a b : Fin d → ℝ) :
    classicalLocalDiscrepancy pts a b = localDiscrepancy pts (qmcWeights N) a b :=
  rfl

/-- The generalized extreme $L_p$ discrepancy $L_{p,N}^{\mathrm{ext}}(\mathcal{P},\mathcal{A})$
for $p \in [1, \infty]$. -/
noncomputable def extremeLpDiscrepancy (p : ℝ≥0∞) {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) : ℝ :=
  (eLpNorm (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ localDiscrepancy pts weights z.1 z.2) p
    (volume.restrict (simplexDomain d))).toReal

/-- Unapplied definition lemma for `extremeLpDiscrepancy`. -/
lemma extremeLpDiscrepancy_def (p : ℝ≥0∞) {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    extremeLpDiscrepancy p pts weights =
      (eLpNorm (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ localDiscrepancy pts weights z.1 z.2) p
        (volume.restrict (simplexDomain d))).toReal :=
  rfl

/-- Classical extreme $L_p$ discrepancy $L_{p,N}^{\mathrm{ext}}(\mathcal{P})$. -/
noncomputable def classicalExtremeLpDiscrepancy (p : ℝ≥0∞) {d N : ℕ}
    (pts : Fin N → Fin d → ℝ) : ℝ :=
  extremeLpDiscrepancy p pts (qmcWeights N)

/-- Unapplied definition lemma for `classicalExtremeLpDiscrepancy`. -/
lemma classicalExtremeLpDiscrepancy_def (p : ℝ≥0∞) {d N : ℕ} (pts : Fin N → Fin d → ℝ) :
    classicalExtremeLpDiscrepancy p pts = extremeLpDiscrepancy p pts (qmcWeights N) :=
  rfl

/-- The initial extreme $L_p$ discrepancy
$L_{p,0}^{\mathrm{ext}} = L_{p,0}^{\mathrm{ext}}(\emptyset)$. -/
noncomputable def initialExtremeLpDiscrepancy (p : ℝ≥0∞) (d : ℕ) : ℝ :=
  extremeLpDiscrepancy p (Fin.elim0 : Fin 0 → Fin d → ℝ) (Fin.elim0 : Fin 0 → ℝ)

/-- Unapplied definition lemma for `initialExtremeLpDiscrepancy`. -/
lemma initialExtremeLpDiscrepancy_def (p : ℝ≥0∞) (d : ℕ) :
    initialExtremeLpDiscrepancy p d =
      extremeLpDiscrepancy p (Fin.elim0 : Fin 0 → Fin d → ℝ) (Fin.elim0 : Fin 0 → ℝ) :=
  rfl

/-- The linear box-indicator representation operator
$(T_d c)(\boldsymbol{x}) = \int_{\mathbb{D}_d} c(\boldsymbol{a},\boldsymbol{b})
\mathbf{1}_{[\boldsymbol{a},\boldsymbol{b})}(\boldsymbol{x}) \,
d(\boldsymbol{a},\boldsymbol{b})$. -/
noncomputable def boxRepOperator (d : ℕ) (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ z in simplexDomain d, c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x

/-- Unapplied definition lemma for `boxRepOperator`. -/
lemma boxRepOperator_def (d : ℕ) (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    boxRepOperator d c x =
      ∫ z in simplexDomain d, c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x :=
  rfl

/-- Membership of a function $f : \mathbb{R}^d \to \mathbb{R}$ in the representation space
$F_{d,q}$ (up to agreement on $[0,1]^d$). -/
def InBoxSpace (d : ℕ) (q : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
    MemLp c q (volume.restrict (simplexDomain d)) ∧
      EqOn f (boxRepOperator d c) (QMC.unitCube d)

/-- Unfolding lemma for `InBoxSpace`. -/
@[simp]
lemma inBoxSpace_iff {d : ℕ} {q : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} :
    InBoxSpace d q f ↔
      ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
        MemLp c q (volume.restrict (simplexDomain d)) ∧
          EqOn f (boxRepOperator d c) (QMC.unitCube d) :=
  Iff.rfl

/-- The box norm $\|f\|_{F_{d,q},\mathrm{box}} =
\inf \{ \|c\|_{L_q(\mathbb{D}_d)} : c \in L_q(\mathbb{D}_d), \,
f = T_d c \text{ on } [0,1]^d \}$. -/
noncomputable def boxNorm (d : ℕ) (q : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
    MemLp c q (volume.restrict (simplexDomain d)) ∧
      EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧
        r = (eLpNorm c q (volume.restrict (simplexDomain d))).toReal}

/-- Unapplied definition lemma for `boxNorm`. -/
lemma boxNorm_def (d : ℕ) (q : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) :
    boxNorm d q f =
      sInf {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
        MemLp c q (volume.restrict (simplexDomain d)) ∧
          EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧
            r = (eLpNorm c q (volume.restrict (simplexDomain d))).toReal} :=
  rfl

/-- The exact integral $I(f) = \int_{[0,1]^d} f(\boldsymbol{x}) \, d\boldsymbol{x}$. -/
noncomputable def unitCubeIntegral (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in QMC.unitCube d, f x

/-- Unapplied definition lemma for `unitCubeIntegral`. -/
lemma unitCubeIntegral_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    unitCubeIntegral d f = ∫ x in QMC.unitCube d, f x :=
  rfl

/-- Linear quadrature rule
$Q_{\mathcal{P},\mathcal{A}}(f) = \sum_{k=1}^N c_k f(\boldsymbol{x}_k)$. -/
noncomputable def quadratureRule {d N : ℕ} (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ k : Fin N, weights k * f (pts k)

/-- Unapplied definition lemma for `quadratureRule`. -/
lemma quadratureRule_def {d N : ℕ} (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    quadratureRule pts weights f = ∑ k : Fin N, weights k * f (pts k) :=
  rfl

/-- Integration error functional $L(f) = I(f) - Q_{\mathcal{P},\mathcal{A}}(f)$. -/
noncomputable def integrationError {d N : ℕ} (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  unitCubeIntegral d f - quadratureRule pts weights f

/-- Unapplied definition lemma for `integrationError`. -/
lemma integrationError_def {d N : ℕ} (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    integrationError pts weights f = unitCubeIntegral d f - quadratureRule pts weights f :=
  rfl

/-- Worst-case integration error $e(Q_{\mathcal{P},\mathcal{A}}; F_{d,q}) =
\sup_{\|f\|_{F_{d,q},\mathrm{box}} \le 1} |L(f)|$. -/
noncomputable def worstCaseError (d : ℕ) (q : ℝ≥0∞) {N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : (Fin d → ℝ) → ℝ,
    InBoxSpace d q f ∧ boxNorm d q f ≤ 1 ∧ r = |integrationError pts weights f|}

/-- Unapplied definition lemma for `worstCaseError`. -/
lemma worstCaseError_def (d : ℕ) (q : ℝ≥0∞) {N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    worstCaseError d q pts weights =
      sSup {r : ℝ | ∃ f : (Fin d → ℝ) → ℝ,
        InBoxSpace d q f ∧ boxNorm d q f ≤ 1 ∧ r = |integrationError pts weights f|} :=
  rfl

/-- Initial error $e(0; F_{d,q}) = \sup_{\|f\|_{F_{d,q},\mathrm{box}} \le 1} |I(f)|$. -/
noncomputable def initialError (d : ℕ) (q : ℝ≥0∞) : ℝ :=
  worstCaseError d q (Fin.elim0 : Fin 0 → Fin d → ℝ) (Fin.elim0 : Fin 0 → ℝ)

/-- Unapplied definition lemma for `initialError`. -/
lemma initialError_def (d : ℕ) (q : ℝ≥0∞) :
    initialError d q =
      worstCaseError d q (Fin.elim0 : Fin 0 → Fin d → ℝ) (Fin.elim0 : Fin 0 → ℝ) :=
  rfl

/-- $N$-th minimal extreme $L_p$ discrepancy $\mathrm{disc}_p^{\mathrm{ext}}(N, d)$
over unrestricted real weights. -/
noncomputable def minExtremeDiscrepancy (p : ℝ≥0∞) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
    (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = extremeLpDiscrepancy p pts weights}

/-- $N$-th minimal extreme $L_p$ discrepancy $\mathrm{disc}_p^{\mathrm{ext},+}(N, d)$
over non-negative weights. -/
noncomputable def minExtremeDiscrepancyNonneg (p : ℝ≥0∞) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
    (∀ k, pts k ∈ halfOpenUnitCube d) ∧ NonnegWeights weights ∧
      r = extremeLpDiscrepancy p pts weights}

/-- $N$-th minimal extreme $L_p$ discrepancy $\mathrm{disc}_p^{\mathrm{ext},\mathrm{QMC}}(N, d)$
over QMC rules. -/
noncomputable def minExtremeDiscrepancyQMC (p : ℝ≥0∞) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ pts : Fin N → Fin d → ℝ,
    (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = classicalExtremeLpDiscrepancy p pts}

/-- $N$-th minimal worst-case error $e_q(N, d)$ over unrestricted real weights. -/
noncomputable def minWorstCaseError (q : ℝ≥0∞) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
    (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = worstCaseError d q pts weights}

/-- $N$-th minimal worst-case error $e_q^+(N, d)$ over non-negative weights. -/
noncomputable def minWorstCaseErrorNonneg (q : ℝ≥0∞) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
    (∀ k, pts k ∈ halfOpenUnitCube d) ∧ NonnegWeights weights ∧
      r = worstCaseError d q pts weights}

/-- $N$-th minimal worst-case error $e_q^{\mathrm{QMC}}(N, d)$ over QMC rules. -/
noncomputable def minWorstCaseErrorQMC (q : ℝ≥0∞) (N d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ pts : Fin N → Fin d → ℝ,
    (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = worstCaseError d q pts (qmcWeights N)}

/-- Inverse extreme $L_p$ discrepancy $N_p^{\mathrm{disc}}(\varepsilon, d)$ in `ℕ∞`. -/
noncomputable def inverseExtremeDiscrepancy (p : ℝ≥0∞) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : minExtremeDiscrepancy p N d ≤ ε * initialExtremeLpDiscrepancy p d),
    (N : ℕ∞)

/-- Inverse extreme $L_p$ discrepancy $N_p^{\mathrm{disc},+}(\varepsilon, d)$
for non-negative weights in `ℕ∞`. -/
noncomputable def inverseExtremeDiscrepancyNonneg (p : ℝ≥0∞) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : minExtremeDiscrepancyNonneg p N d ≤ ε * initialExtremeLpDiscrepancy p d),
    (N : ℕ∞)

/-- Inverse extreme $L_p$ discrepancy $N_p^{\mathrm{disc},\mathrm{QMC}}(\varepsilon, d)$
for QMC rules in `ℕ∞`. -/
noncomputable def inverseExtremeDiscrepancyQMC (p : ℝ≥0∞) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : minExtremeDiscrepancyQMC p N d ≤ ε * initialExtremeLpDiscrepancy p d),
    (N : ℕ∞)

/-- Information complexity $N_q^{\mathrm{int}}(\varepsilon, d)$ in `ℕ∞`. -/
noncomputable def infoComplexity (q : ℝ≥0∞) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : minWorstCaseError q N d ≤ ε * initialError d q), (N : ℕ∞)

/-- Information complexity $N_q^{\mathrm{int},+}(\varepsilon, d)$
for non-negative weights in `ℕ∞`. -/
noncomputable def infoComplexityNonneg (q : ℝ≥0∞) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : minWorstCaseErrorNonneg q N d ≤ ε * initialError d q), (N : ℕ∞)

/-- Information complexity $N_q^{\mathrm{int},\mathrm{QMC}}(\varepsilon, d)$
for QMC rules in `ℕ∞`. -/
noncomputable def infoComplexityQMC (q : ℝ≥0∞) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : minWorstCaseErrorQMC q N d ≤ ε * initialError d q), (N : ℕ∞)

end Papers.arxiv_2602_19760
