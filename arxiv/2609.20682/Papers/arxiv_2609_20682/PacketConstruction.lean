module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen,
   Sangwook Tae, "Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$",
   arXiv:2609.20682, https://arxiv.org/abs/2609.20682. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20682/README.md.
-/

public import Papers.arxiv_2609_20682.CharacteristicEstimates
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Spatial-Lattice Packet Construction and Nonlinear Plateau Inflation

Formalizes Section 3.1 (`\label{sec:packets}`, equations `\eqref{eq:cubes}`--`\eqref{eq:f-hr}`)
and Proposition 3 (`\label{prop:packets}`, equations `\eqref{eq:packet-basic}`--
`\eqref{eq:packet-output}`) of Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen, and Sangwook Tae,
*Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$* (`arXiv:2609.20682`):

1. **Spatial and velocity cutoffs**: predicates `IsSpatialCutoff` (`\eqref{eq:eta}`) and
   `IsVelocityCutoff` (`\eqref{eq:psi}`), together with explicit `ContDiffBump` witnesses
   `stdSpatialCutoff` and `stdVelocityCutoff` and the common compact spatial box
   `commonSpatialBox d = [-2, 3]^d` (`\eqref{eq:common-support}`).
2. **Finite spatial lattice $\Gamma_h = h \mathbb{Z}^d \cap [-1, 2]^d$** (`\eqref{eq:grid}`):
   `gridLattice`, separation bound `gridLattice_sep`, ball disjointness
   `gridLattice_ball_disjoint`, cardinality bound `card_gridLattice_le`, nearest grid point
   `nearestGridPoint` (`\eqref{eq:nearest-grid}`), and target velocity `targetVelocity`
   (`\eqref{eq:target-velocity}`, `\eqref{eq:target-velocity-bound}`).
3. **Packet profile $a_{h,r}$ and initial datum $f_0^{h,r}$** (`\eqref{eq:a-hr}`,
   `\eqref{eq:f-hr}`): admissibility (`isAdmissibleDatum_packetDatum`), mixed-norm decay
   (`packetDatum_xLpVInftyNorm_le`, `\eqref{eq:packet-Xp}`), mass decay
   (`packetDatum_integral_le`, `\eqref{eq:packet-mass}`), and nonlinear plateau inflation
   at observation time $h$ (`packet_solution_inflation`, Proposition 3).

## Main declarations

* `Papers.arxiv_2609_20682.commonSpatialBox`,
  `Papers.arxiv_2609_20682.isCompact_commonSpatialBox`,
  `Papers.arxiv_2609_20682.IsSpatialCutoff`,
  `Papers.arxiv_2609_20682.IsVelocityCutoff`,
  `Papers.arxiv_2609_20682.stdSpatialCutoff`,
  `Papers.arxiv_2609_20682.stdVelocityCutoff`
* `Papers.arxiv_2609_20682.gridLattice`,
  `Papers.arxiv_2609_20682.nearestGridPoint`,
  `Papers.arxiv_2609_20682.targetVelocity`,
  `Papers.arxiv_2609_20682.targetVelocity_spec`
* `Papers.arxiv_2609_20682.packetSpatialProfile`,
  `Papers.arxiv_2609_20682.packetDatum`,
  `Papers.arxiv_2609_20682.isAdmissibleDatum_packetDatum`,
  `Papers.arxiv_2609_20682.packetDatum_integral_le`,
  `Papers.arxiv_2609_20682.packetDatum_xLpVInftyNorm_le`,
  `Papers.arxiv_2609_20682.packet_solution_inflation`

## Source correspondence

Corresponds to `vp_norm_inflation_0918.tex`
(Section 3.1 and Proposition `\label{prop:packets}`):

* `\eqref{eq:eta}`, `\eqref{eq:psi}`: `IsSpatialCutoff`, `IsVelocityCutoff`,
  `stdSpatialCutoff`, `stdVelocityCutoff`
* `\eqref{eq:grid}`, `\eqref{eq:nearest-grid}`--`\eqref{eq:target-velocity-bound}`:
  `gridLattice`, `nearestGridPoint`, `targetVelocity`, `targetVelocity_spec`
* `\eqref{eq:a-hr}`, `\eqref{eq:f-hr}`, `\eqref{eq:common-support}`: `packetSpatialProfile`,
  `packetDatum`, `commonSpatialBox`, `isAdmissibleDatum_packetDatum`
* `\label{prop:packets}` (`\eqref{eq:packet-basic}`--`\eqref{eq:packet-output}`):
  `packetDatum_xLpVInftyNorm_le`, `packetDatum_integral_le`, `packet_solution_inflation`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_20682

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal BigOperators

/-! ### 1. Common Spatial Box and Smooth Cutoffs (`\eqref{eq:eta}`, `\eqref{eq:psi}`) -/

section CutoffsAndBox

/-- The common compact spatial box $K_x = [-2, 3]^d \subset \mathbb{R}^d$
(`\eqref{eq:common-support}`). -/
def commonSpatialBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-2 : ℝ) 3}

theorem mem_commonSpatialBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ commonSpatialBox d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-2 : ℝ) 3 := Iff.rfl

/-- Compactness of the common spatial box $K_x = [-2, 3]^d$. -/
theorem isCompact_commonSpatialBox (d : ℕ) : IsCompact (commonSpatialBox d) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-2 : ℝ) 3) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : commonSpatialBox d =
      (fun f : Fin d → ℝ ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm f) ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-2 : ℝ) 3) := by
    ext x
    simp only [mem_commonSpatialBox_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx
      refine ⟨fun i ↦ x i, hx, ?_⟩
      ext i; rfl
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i
  rw [heq]
  exact hpi.image (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous

/-- Predicate characterizing spatial packet cutoffs $\eta \in C_c^\infty(\mathbb{R}^d)$
satisfying `\eqref{eq:eta}`: $0 \le \eta \le 1$, $\eta = 1$ on $B_{1/2}$, and
$\mathrm{supp}\, \eta \subset B_1$. -/
def IsSpatialCutoff {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧
  HasCompactSupport η ∧
  (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
  (∀ x, ‖x‖ < 1 / 2 → η x = 1) ∧
  (∀ x, η x ≠ 0 → ‖x‖ < 1)

/-- Predicate characterizing velocity cutoffs $\psi \in C_c^\infty(\mathbb{R}^d)$
satisfying `\eqref{eq:psi}` for radius $R > 2\sqrt{d}$: $0 \le \psi \le 1$, $\psi = 1$ on
$B_{2\sqrt{d}}$, and $\mathrm{supp}\, \psi \subset B_R$. -/
def IsVelocityCutoff {d : ℕ} (R : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  2 * Real.sqrt d < R ∧
  ContDiff ℝ ∞ ψ ∧
  HasCompactSupport ψ ∧
  (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) ∧
  (∀ v, ‖v‖ ≤ 2 * Real.sqrt d → ψ v = 1) ∧
  (∀ v, ψ v ≠ 0 → ‖v‖ < R)

/-- Standard radial `ContDiffBump` witness for the spatial cutoff $\eta$. -/
def stdSpatialBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Explicit smooth radial spatial packet cutoff $\eta \in C_c^\infty(\mathbb{R}^d)$
satisfying `\eqref{eq:eta}`. -/
def stdSpatialCutoff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdSpatialBump d x

theorem isSpatialCutoff_stdSpatialCutoff (d : ℕ) : IsSpatialCutoff (stdSpatialCutoff d) := by
  refine ⟨(stdSpatialBump d).contDiff, (stdSpatialBump d).hasCompactSupport,
    fun x ↦ ⟨(stdSpatialBump d).nonneg, (stdSpatialBump d).le_one⟩, ?_, ?_⟩
  · intro x hx
    refine (stdSpatialBump d).one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    exact hx.le
  · intro x hne
    by_contra hge
    push Not at hge
    apply hne
    refine (stdSpatialBump d).zero_of_le_dist ?_
    rwa [dist_zero_right]

/-- Canonical velocity cutoff radius $R = 2\sqrt{d} + 1 > 2\sqrt{d}$. -/
def stdVelocityRadius (d : ℕ) : ℝ :=
  2 * Real.sqrt d + 1

theorem stdVelocityRadius_pos (d : ℕ) : 0 < stdVelocityRadius d := by
  dsimp [stdVelocityRadius]; positivity

/-- Standard radial `ContDiffBump` witness for the velocity cutoff $\psi$. -/
def stdVelocityBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 2 * Real.sqrt d + 1 / 2
  rOut := 2 * Real.sqrt d + 1
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Explicit smooth radial velocity cutoff $\psi \in C_c^\infty(\mathbb{R}^d)$
satisfying `\eqref{eq:psi}` with radius `stdVelocityRadius d`. -/
def stdVelocityCutoff (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdVelocityBump d v

theorem isVelocityCutoff_stdVelocityCutoff (d : ℕ) :
    IsVelocityCutoff (stdVelocityRadius d) (stdVelocityCutoff d) := by
  refine ⟨by dsimp [stdVelocityRadius]; linarith,
    (stdVelocityBump d).contDiff, (stdVelocityBump d).hasCompactSupport,
    fun v ↦ ⟨(stdVelocityBump d).nonneg, (stdVelocityBump d).le_one⟩, ?_, ?_⟩
  · intro v hv
    refine (stdVelocityBump d).one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    dsimp [stdVelocityBump]
    linarith
  · intro v hne
    by_contra hge
    push Not at hge
    apply hne
    refine (stdVelocityBump d).zero_of_le_dist ?_
    rw [dist_zero_right]
    exact hge

end CutoffsAndBox

/-! ### 2. Finite Spatial Lattice $\Gamma_h = h \mathbb{Z}^d \cap [-1, 2]^d$ (`\eqref{eq:grid}`) -/

section Lattice

/-- Integer coordinate range $\lceil -1/h \rceil \le k \le \lfloor 2/h \rfloor$ for
$h k \in [-1, 2]$. -/
def gridIntRange (h : ℝ) : Finset ℤ :=
  Finset.Icc ⌈-1 / h⌉ ⌊2 / h⌋

/-- Scaled lattice point $h \cdot k \in \mathbb{R}^d$ for $k \in \mathbb{Z}^d$. -/
def gridPoint {d : ℕ} (h : ℝ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ h * (k i : ℝ)

@[simp]
theorem gridPoint_apply {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (i : Fin d) :
    gridPoint h k i = h * (k i : ℝ) := rfl

/-- The finite spatial lattice $\Gamma_h = h \mathbb{Z}^d \cap [-1, 2]^d$ (`\eqref{eq:grid}`). -/
def gridLattice (d : ℕ) (h : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d ↦ gridIntRange h).image (gridPoint h)

theorem mem_gridLattice_iff {d : ℕ} {h : ℝ} (hh : 0 < h) {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ gridLattice d h ↔
      ∃ k : Fin d → ℤ, (∀ i, -1 ≤ h * (k i : ℝ) ∧ h * (k i : ℝ) ≤ 2) ∧ z = gridPoint h k := by
  simp only [gridLattice, Finset.mem_image, Fintype.mem_piFinset, gridIntRange, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, fun i ↦ ?_, rfl⟩
    have hlo : -1 / h ≤ (k i : ℝ) := Int.ceil_le.mp (hk i).1
    have hhi : (k i : ℝ) ≤ 2 / h := Int.le_floor.mp (hk i).2
    exact ⟨by rwa [div_le_iff₀' hh] at hlo, by rwa [le_div_iff₀' hh] at hhi⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, fun i ↦ ?_, rfl⟩
    exact ⟨Int.ceil_le.mpr ((div_le_iff₀' hh).mpr (hk i).1),
      Int.le_floor.mpr ((le_div_iff₀' hh).mpr (hk i).2)⟩

/-- Distinct points of $\Gamma_h$ are separated by at least $h$. -/
theorem gridLattice_sep {d : ℕ} {h : ℝ} (hh : 0 < h) {z₁ z₂ : EuclideanSpace ℝ (Fin d)}
    (hz₁ : z₁ ∈ gridLattice d h) (hz₂ : z₂ ∈ gridLattice d h) (hne : z₁ ≠ z₂) :
    h ≤ ‖z₁ - z₂‖ := by
  obtain ⟨k₁, _, rfl⟩ := (mem_gridLattice_iff hh).mp hz₁
  obtain ⟨k₂, _, rfl⟩ := (mem_gridLattice_iff hh).mp hz₂
  have hk_ne : k₁ ≠ k₂ := fun h_eq ↦ hne (congrArg (gridPoint h) h_eq)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk_ne
  have hdiff_ne : k₁ i - k₂ i ≠ 0 := sub_ne_zero.mpr hi
  have hone_le : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
    have hint : (1 : ℤ) ≤ |k₁ i - k₂ i| := Int.one_le_abs hdiff_ne
    exact_mod_cast hint
  have hcoord : h ≤ |(gridPoint h k₁ - gridPoint h k₂) i| := by
    rw [PiLp.sub_apply, gridPoint_apply, gridPoint_apply, ← mul_sub, abs_mul, abs_of_pos hh]
    exact le_mul_of_one_le_right hh.le hone_le
  exact hcoord.trans (PiLp.norm_apply_le (gridPoint h k₁ - gridPoint h k₂) i)

/-- Open balls of radius $r < h / 4$ centered at distinct points of $\Gamma_h$ are disjoint. -/
theorem gridLattice_ball_disjoint {d : ℕ} {h r : ℝ} (hh : 0 < h) (hrh : r < h / 4)
    {z₁ z₂ : EuclideanSpace ℝ (Fin d)} (hz₁ : z₁ ∈ gridLattice d h) (hz₂ : z₂ ∈ gridLattice d h)
    (hne : z₁ ≠ z₂) (x : EuclideanSpace ℝ (Fin d)) (hx₁ : ‖x - z₁‖ < r) :
    r ≤ ‖x - z₂‖ := by
  by_contra hlt
  push Not at hlt
  have hsep := gridLattice_sep hh hz₁ hz₂ hne
  have htri : ‖z₁ - z₂‖ ≤ ‖x - z₁‖ + ‖x - z₂‖ := by
    calc
      ‖z₁ - z₂‖ = ‖(x - z₂) - (x - z₁)‖ := by congr 1; abel
      _ ≤ ‖x - z₂‖ + ‖x - z₁‖ := norm_sub_le _ _
      _ = ‖x - z₁‖ + ‖x - z₂‖ := add_comm _ _
  linarith

/-- Cardinality bound $\#\Gamma_h \le (5 / h)^d$ for $0 < h \le 1$. -/
theorem card_gridLattice_le {d : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ((gridLattice d h).card : ℝ) ≤ (5 / h) ^ d := by
  have hreal : ((⌊2 / h⌋ + 1 - ⌈-1 / h⌉ : ℤ) : ℝ) ≤ 5 / h := by
    push_cast
    have h1 : (⌊2 / h⌋ : ℝ) ≤ 2 / h := Int.floor_le (2 / h)
    have h2 : -1 / h ≤ (⌈-1 / h⌉ : ℝ) := Int.le_ceil (-1 / h)
    have h3 : (1 : ℝ) ≤ 1 / h := (one_le_div hh0).mpr hh1
    have hpos : 0 ≤ 1 / h := by positivity
    linarith [show (2 : ℝ) / h = 2 * (1 / h) by ring,
      show (-1 : ℝ) / h = -(1 / h) by ring,
      show (5 : ℝ) / h = 5 * (1 / h) by ring]
  have hint_card : ((gridIntRange h).card : ℝ) ≤ 5 / h := by
    dsimp [gridIntRange]
    rw [Int.card_Icc]
    by_cases hnonneg : 0 ≤ ⌊2 / h⌋ + 1 - ⌈-1 / h⌉
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      exact hreal
    · push Not at hnonneg
      rw [Int.toNat_of_nonpos hnonneg.le, Nat.cast_zero]
      positivity
  have hpi_card :
      (((Fintype.piFinset fun _ : Fin d ↦ gridIntRange h).card : ℕ) : ℝ) ≤ (5 / h) ^ d := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hint_card d
  calc
    ((gridLattice d h).card : ℝ)
      ≤ (((Fintype.piFinset fun _ : Fin d ↦ gridIntRange h).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ ≤ (5 / h) ^ d := hpi_card

/-- Nearest lattice point $z_h(x) \in \Gamma_h$ obtained by coordinatewise rounding of $x / h$. -/
def nearestGridPoint (d : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gridPoint h fun i ↦ round (x i / h)

/-- For $x \in Q = (0, 1)^d$ and $0 < h < 1$, $z_h(x) \in \Gamma_h$ and
$\|x - z_h(x)\| \le \frac{\sqrt{d}}{2} h$ (`\eqref{eq:nearest-grid}`). -/
theorem nearestGridPoint_mem_and_dist {d : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    nearestGridPoint d h x ∈ gridLattice d h ∧
      ‖x - nearestGridPoint d h x‖ ≤ (Real.sqrt d / 2) * h := by
  have hcoord : ∀ i : Fin d, |x i - h * (round (x i / h) : ℝ)| ≤ h / 2 := by
    intro i
    have hr := abs_sub_round (x i / h)
    have hmul : |h * (x i / h - (round (x i / h) : ℝ))| ≤ h * (1 / 2) := by
      rw [abs_mul, abs_of_pos hh0]
      exact mul_le_mul_of_nonneg_left hr hh0.le
    have heq : h * (x i / h - (round (x i / h) : ℝ)) = x i - h * (round (x i / h) : ℝ) := by
      field_simp [hh0.ne']
    rw [heq] at hmul
    linarith
  refine ⟨(mem_gridLattice_iff hh0).mpr ⟨fun i ↦ round (x i / h), fun i ↦ ?_, rfl⟩, ?_⟩
  · have hxi := hx i
    have hci := abs_le.mp (hcoord i)
    constructor <;> linarith [hxi.1, hxi.2, hci.1, hci.2]
  · have hsq : ‖x - nearestGridPoint d h x‖ ^ 2 ≤ ((Real.sqrt d / 2) * h) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin d, ‖(x - nearestGridPoint d h x) i‖ ^ 2
          ≤ ∑ _i : Fin d, (h / 2) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr
              (by rw [abs_of_nonneg (by positivity : 0 ≤ h / 2), abs_abs]; exact hcoord i)
        _ = (d : ℝ) * (h / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((Real.sqrt d / 2) * h) ^ 2 := by
            have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
            nlinarith [sq_nonneg h]
    have hrhs_nonneg : 0 ≤ (Real.sqrt d / 2) * h := by positivity
    nlinarith [norm_nonneg (x - nearestGridPoint d h x)]

/-- Target velocity $v_h(x) = \frac{x - z_h(x)}{h}$ (`\eqref{eq:target-velocity}`). -/
def targetVelocity (d : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  h⁻¹ • (x - nearestGridPoint d h x)

/-- Free transport identity $x - h v_h(x) = z_h(x)$ and velocity bound
$\|v_h(x)\| \le \frac{\sqrt{d}}{2}$ (`\eqref{eq:target-velocity-bound}`). -/
theorem targetVelocity_spec {d : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    x - h • targetVelocity d h x = nearestGridPoint d h x ∧
      ‖targetVelocity d h x‖ ≤ Real.sqrt d / 2 := by
  have hdist := (nearestGridPoint_mem_and_dist hh0 hh1 hx).2
  refine ⟨?_, ?_⟩
  · dsimp [targetVelocity]
    rw [smul_smul, mul_inv_cancel₀ hh0.ne', one_smul, sub_sub_cancel]
  · dsimp [targetVelocity]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh0), inv_mul_le_iff₀ hh0]
    linarith

end Lattice

/-! ### 3. Spatial Packet Profile $a_{h,r}$ and Initial Datum $f_0^{h,r}$
(`\eqref{eq:a-hr}`, `\eqref{eq:f-hr}`) -/

section PacketEstimates

/-- Spatial packet profile $a_{h,r}(x) = \sum_{z \in \Gamma_h} \eta((x - z) / r)$
(`\eqref{eq:a-hr}`). -/
def packetSpatialProfile (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ z ∈ gridLattice d h, η (r⁻¹ • (x - z))

theorem packetSpatialProfile_def (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ) :
    packetSpatialProfile d η h r = fun x ↦ ∑ z ∈ gridLattice d h, η (r⁻¹ • (x - z)) := rfl

theorem packetSpatialProfile_apply (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    packetSpatialProfile d η h r x = ∑ z ∈ gridLattice d h, η (r⁻¹ • (x - z)) := rfl

/-- Phase-space packet initial datum $f_0^{h,r}(x, v) = a_{h,r}(x) \psi(v)$
(`\eqref{eq:f-hr}`). -/
def packetDatum (d : ℕ) (η ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (q : PhaseSpace d) : ℝ :=
  packetSpatialProfile d η h r q.1 * ψ q.2

theorem packetDatum_def (d : ℕ) (η ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ) :
    packetDatum d η ψ h r = fun q ↦ packetSpatialProfile d η h r q.1 * ψ q.2 := rfl

theorem packetDatum_apply (d : ℕ) (η ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (q : PhaseSpace d) :
    packetDatum d η ψ h r q = packetSpatialProfile d η h r q.1 * ψ q.2 := rfl

theorem packetSpatialProfile_range {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (hrh : r < h / 4)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ packetSpatialProfile d η h r x ∧ packetSpatialProfile d η h r x ≤ 1 := by
  rcases hη with ⟨_, _, hη01, _, hηsupp⟩
  refine ⟨Finset.sum_nonneg fun z _ ↦ (hη01 _).1, ?_⟩
  by_cases hex : ∃ z ∈ gridLattice d h, ‖x - z‖ < r
  · obtain ⟨z₀, hz₀, hxz₀⟩ := hex
    rw [packetSpatialProfile, Finset.sum_eq_single z₀]
    · exact (hη01 _).2
    · intro z hz hne
      have hdisj := gridLattice_ball_disjoint hh hrh hz₀ hz hne.symm x hxz₀
      by_contra hnz
      have hlt := hηsupp _ hnz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr] at hlt
      linarith
    · intro hnot; exact absurd hz₀ hnot
  · push Not at hex
    have hzero : packetSpatialProfile d η h r x = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      by_contra hnz
      have hlt := hηsupp _ hnz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr] at hlt
      linarith [hex z hz]
    linarith

theorem packetSpatialProfile_eq_one_of_ball {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (hrh : r < h / 4)
    {z₀ : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ gridLattice d h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - z₀‖ < r / 2) :
    packetSpatialProfile d η h r x = 1 := by
  rcases hη with ⟨_, _, _, hη1, hηsupp⟩
  have hxz₀ : ‖x - z₀‖ < r := by linarith
  rw [packetSpatialProfile, Finset.sum_eq_single z₀]
  · refine hη1 _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
    linarith
  · intro z hz hne
    have hdisj := gridLattice_ball_disjoint hh hrh hz₀ hz hne.symm x hxz₀
    by_contra hnz
    have hlt := hηsupp _ hnz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr] at hlt
    linarith
  · intro hnot; exact absurd hz₀ hnot

theorem packetSpatialProfile_eq_zero_of_notMem_box {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) {h r : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : 0 < r) (hrh : r < h / 4)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ commonSpatialBox d) :
    packetSpatialProfile d η h r x = 0 := by
  rcases hη with ⟨_, _, _, _, hηsupp⟩
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  by_contra hnz
  have hlt := hηsupp _ hnz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one] at hlt
  obtain ⟨k, hk, rfl⟩ := (mem_gridLattice_iff hh).mp hz
  apply hx
  intro i
  have hcoord : |x i - h * (k i : ℝ)| ≤ r :=
    (PiLp.norm_apply_le (x - gridPoint h k) i).trans hlt.le
  have hci := abs_le.mp hcoord
  have hki := hk i
  change -2 ≤ x i ∧ x i ≤ 3
  constructor <;> linarith [hci.1, hci.2, hki.1, hki.2]

/-- Every packet initial datum $f_0^{h,r}$ belongs to
$\mathcal{D} = \{g \in C_c^\infty(\mathbb{R}^{2d}) : g \ge 0\}$ and satisfies
$0 \le f_0^{h,r} \le 1$ and $\mathrm{supp}\, f_0^{h,r} \subset K_x \times B_R$
(`\eqref{eq:packet-basic}`, `\eqref{eq:common-support}`). -/
theorem isAdmissibleDatum_packetDatum {d : ℕ} {R : ℝ}
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : 0 < r) (hrh : r < h / 4) :
    IsAdmissibleDatum (packetDatum d η ψ h r) ∧
      (∀ q, 0 ≤ packetDatum d η ψ h r q ∧ packetDatum d η ψ h r q ≤ 1) ∧
      (∀ x v, packetDatum d η ψ h r (x, v) ≠ 0 → x ∈ commonSpatialBox d ∧ ‖v‖ < R) := by
  have hη_cd : ContDiff ℝ ∞ η := hη.1
  have hψ_cd : ContDiff ℝ ∞ ψ := hψ.2.1
  have hψ_cs : HasCompactSupport ψ := hψ.2.2.1
  have hψ01 : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1 := hψ.2.2.2.1
  have hψ_supp : ∀ v, ψ v ≠ 0 → ‖v‖ < R := hψ.2.2.2.2.2
  have ha_cd : ContDiff ℝ ∞ (packetSpatialProfile d η h r) := by
    unfold packetSpatialProfile
    refine ContDiff.sum fun z _ ↦ hη_cd.comp ?_
    fun_prop
  have hcd : ContDiff ℝ ∞ (packetDatum d η ψ h r) :=
    (ha_cd.comp contDiff_fst).mul (hψ_cd.comp contDiff_snd)
  have hsupp_sub : ∀ x v, packetDatum d η ψ h r (x, v) ≠ 0 →
      x ∈ commonSpatialBox d ∧ ‖v‖ < R := by
    intro x v hne
    dsimp [packetDatum] at hne
    have ha_ne : packetSpatialProfile d η h r x ≠ 0 := left_ne_zero_of_mul hne
    have hψ_ne : ψ v ≠ 0 := right_ne_zero_of_mul hne
    refine ⟨?_, hψ_supp v hψ_ne⟩
    by_contra hx
    exact ha_ne (packetSpatialProfile_eq_zero_of_notMem_box hη hh hh1 hr hrh hx)
  have hcs : HasCompactSupport (packetDatum d η ψ h r) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_commonSpatialBox d).prod hψ_cs.isCompact) fun ⟨x, v⟩ hne ↦ ?_
    obtain ⟨hx, _⟩ := hsupp_sub x v hne
    have hψ_ne : ψ v ≠ 0 := right_ne_zero_of_mul hne
    exact ⟨hx, subset_tsupport ψ hψ_ne⟩
  have h01 : ∀ q, 0 ≤ packetDatum d η ψ h r q ∧ packetDatum d η ψ h r q ≤ 1 := by
    rintro ⟨x, v⟩
    have ha := packetSpatialProfile_range hη hh hr hrh x
    have hv := hψ01 v
    exact ⟨mul_nonneg ha.1 hv.1,
      (mul_le_mul_of_nonneg_right ha.2 hv.1).trans (by simpa using hv.2)⟩
  exact ⟨⟨hcd, hcs, fun q ↦ (h01 q).1⟩, h01, hsupp_sub⟩

private def packetUnionBalls (d : ℕ) (h r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ z ∈ gridLattice d h, ball z r

private lemma measurableSet_packetUnionBalls (d : ℕ) (h r : ℝ) :
    MeasurableSet (packetUnionBalls d h r) :=
  (gridLattice d h).measurableSet_biUnion fun _ _ ↦ measurableSet_ball

private lemma volume_packetUnionBalls_le {d : ℕ} {h r : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hr : 0 < r) :
    volume (packetUnionBalls d h r) ≤
      ENNReal.ofReal
        (5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r / h) ^ d) := by
  by_cases hd0 : d = 0
  · subst hd0
    calc
      volume (packetUnionBalls 0 h r)
        ≤ ∑ z ∈ gridLattice 0 h, volume (ball z r) := measure_biUnion_finset_le _ _
      _ = (gridLattice 0 h).card * volume (ball (0 : EuclideanSpace ℝ (Fin 0)) r) := by
          simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]
      _ ≤ ENNReal.ofReal
            (5 ^ 0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) * (r / h) ^ 0) := by
          have hcard := card_gridLattice_le (d := 0) hh0 hh1
          have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 0)) r) =
              volume (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
            congr 1; ext x; simp [Subsingleton.elim x 0, hr, zero_lt_one]
          dsimp [Measure.real]
          rw [hball, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal measure_ball_lt_top.ne]
          simp only [pow_zero, ENNReal.ofReal_one, one_mul, mul_one]
          have hcard1 : (gridLattice 0 h).card ≤ 1 := by
            exact_mod_cast (by simpa using hcard : ((gridLattice 0 h).card : ℝ) ≤ 1)
          exact mul_le_of_le_one_left' (Nat.cast_le_one.mpr hcard1)
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    calc
      volume (packetUnionBalls d h r)
        ≤ ∑ z ∈ gridLattice d h, volume (ball z r) := measure_biUnion_finset_le _ _
      _ = (gridLattice d h).card *
            (ENNReal.ofReal (r ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          simp [Measure.addHaar_ball volume _ hr.le]
      _ ≤ ENNReal.ofReal ((5 / h) ^ d) *
            (ENNReal.ofReal (r ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          gcongr
          exact (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _) (by positivity)).mpr
            (by simpa using card_gridLattice_le hh0 hh1)
      _ = ENNReal.ofReal
            (5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r / h) ^ d) := by
          have hrew : 5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r / h) ^ d =
              ((5 / h) ^ d * r ^ d) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
            rw [div_pow, div_pow]
            ring
          rw [hrew]
          dsimp [Measure.real]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_assoc]

private lemma packetSpatialProfile_le_indicator {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (hrh : r < h / 4)
    (x : EuclideanSpace ℝ (Fin d)) :
    packetSpatialProfile d η h r x ≤
      (packetUnionBalls d h r).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ packetUnionBalls d h r
  · rw [Set.indicator_of_mem hx]
    exact (packetSpatialProfile_range hη hh hr hrh x).2
  · rw [Set.indicator_of_notMem hx]
    have hzero : packetSpatialProfile d η h r x = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      by_contra hnz
      have hlt := hη.2.2.2.2 _ hnz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        inv_mul_lt_iff₀ hr, mul_one] at hlt
      apply hx
      exact Set.mem_biUnion hz (mem_ball.mpr (by rwa [dist_eq_norm]))
    linarith

/-- Explicit constant $C_{d, \psi} > 0$ in the packet mass bound (`\eqref{eq:packet-mass}`). -/
def packetMassConst (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * max 1 (∫ v, ψ v)

theorem packetMassConst_pos (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 < packetMassConst d ψ := by
  dsimp [packetMassConst]
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.volume_real_unitBall_pos d
  have hmax : 0 < max 1 (∫ v, ψ v) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- **Packet mass bound (`\eqref{eq:packet-mass}`)**:
$M_{h,r} := \iint_{\mathbb{R}^{2d}} f_0^{h,r}\,dx\,dv \le C_{d,\psi} (r / h)^d$. -/
theorem packetDatum_integral_le {d : ℕ} {R : ℝ}
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hr : 0 < r) (hrh : r < h / 4) :
    ∫ q : PhaseSpace d, packetDatum d η ψ h r q ≤
      packetMassConst d ψ * (r / h) ^ d := by
  have ha_int : Integrable (packetSpatialProfile d η h r) volume := by
    have ha_cd : ContDiff ℝ ∞ (packetSpatialProfile d η h r) := by
      unfold packetSpatialProfile
      refine ContDiff.sum fun z _ ↦ hη.1.comp (by fun_prop)
    have hcs : HasCompactSupport (packetSpatialProfile d η h r) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_commonSpatialBox d) fun x hx ↦ by
        by_contra hbox
        exact hx (packetSpatialProfile_eq_zero_of_notMem_box hη hh0 hh1.le hr hrh hbox)
    exact ha_cd.continuous.integrable_of_hasCompactSupport hcs
  have hψ_int : Integrable ψ volume :=
    hψ.2.1.continuous.integrable_of_hasCompactSupport hψ.2.2.1
  have hψ_nonneg : 0 ≤ ∫ v, ψ v := integral_nonneg fun v ↦ (hψ.2.2.2.1 v).1
  have hind_int : Integrable ((packetUnionBalls d h r).indicator (fun _ ↦ (1 : ℝ))) volume := by
    refine (integrableOn_const (hs := ?_)).integrable_indicator
      (measurableSet_packetUnionBalls d h r)
    exact ((volume_packetUnionBalls_le hh0 hh1.le hr).trans_lt ENNReal.ofReal_lt_top).ne
  have ha_le : ∫ x, packetSpatialProfile d η h r x ≤
      5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r / h) ^ d := by
    calc
      ∫ x, packetSpatialProfile d η h r x
        ≤ ∫ x, (packetUnionBalls d h r).indicator (fun _ ↦ (1 : ℝ)) x :=
          integral_mono ha_int hind_int (packetSpatialProfile_le_indicator hη hh0 hr hrh)
      _ = volume.real (packetUnionBalls d h r) := by
          rw [integral_indicator (measurableSet_packetUnionBalls d h r)]
          simp [Measure.real]
      _ ≤ 5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r / h) ^ d := by
          have hvol := volume_packetUnionBalls_le (d := d) hh0 hh1.le hr
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
  have hprod_eq : ∫ q : PhaseSpace d, packetDatum d η ψ h r q =
      (∫ x, packetSpatialProfile d η h r x) * (∫ v, ψ v) :=
    integral_prod_mul (packetSpatialProfile d η h r) ψ
  rw [hprod_eq]
  calc
    (∫ x, packetSpatialProfile d η h r x) * (∫ v, ψ v)
      ≤ (5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (r / h) ^ d) *
          max 1 (∫ v, ψ v) :=
        mul_le_mul ha_le (le_max_right _ _) hψ_nonneg (by positivity)
    _ = packetMassConst d ψ * (r / h) ^ d := by
        dsimp [packetMassConst]
        ring

/-- Dimension-dependent constant in the packet $X_p$ bound (`\eqref{eq:packet-Xp}`). -/
def packetXpConst (d : ℕ) : ℝ :=
  max 1 (5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))

theorem one_le_packetXpConst (d : ℕ) : 1 ≤ packetXpConst d :=
  le_max_left _ _

/-- **Packet $X_p$ norm bound (`\eqref{eq:packet-Xp}`)**:
$\|f_0^{h,r}\|_{X_p} \le C_{d,p} (r / h)^{d/p}$ for all $1 \le p < \infty$. -/
theorem packetDatum_xLpVInftyNorm_le {d : ℕ} {R p : ℝ} (hp : 1 ≤ p)
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hr : 0 < r) (hrh : r < h / 4) :
    xLpVInftyNorm p (packetDatum d η ψ h r) ≤
      packetXpConst d ^ (1 / p) * (r / h) ^ ((d : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have hfin : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC_pos : 0 < packetXpConst d := lt_of_lt_of_le zero_lt_one (one_le_packetXpConst d)
  have hψ_meas : AEStronglyMeasurable ψ volume := hψ.2.1.continuous.aestronglyMeasurable
  have hψ_linfty : eLpNorm ψ ⊤ volume ≤ 1 := by
    rw [eLpNorm_exponent_top hψ_meas]
    refine (eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ))
      (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun v ↦ ?_)).trans (by simp)
    rw [Real.norm_of_nonneg (hψ.2.2.2.1 v).1]
    exact (hψ.2.2.2.1 v).2
  have ha_cont : Continuous (packetSpatialProfile d η h r) := by
    have ha_cd : ContDiff ℝ ∞ (packetSpatialProfile d η h r) := by
      unfold packetSpatialProfile
      refine ContDiff.sum fun z _ ↦ hη.1.comp (by fun_prop)
    exact ha_cd.continuous
  have hsec_eq : (fun x ↦ eLpNorm (fun v ↦ packetDatum d η ψ h r (x, v)) ⊤ volume) =
      fun x ↦ ENNReal.ofReal (packetSpatialProfile d η h r x) * eLpNorm ψ ⊤ volume := by
    ext x
    have ha_nonneg : 0 ≤ packetSpatialProfile d η h r x :=
      (packetSpatialProfile_range hη hh0 hr hrh x).1
    rw [show (fun v ↦ packetDatum d η ψ h r (x, v)) =
        packetSpatialProfile d η h r x • ψ from rfl,
      eLpNorm_const_smul (packetSpatialProfile d η h r x) ψ ⊤ volume,
      Real.eNorm_eq_ofReal ha_nonneg]
  have hmeas_lhs : Measurable
      (fun x ↦ ENNReal.ofReal (packetSpatialProfile d η h r x) * eLpNorm ψ ⊤ volume) :=
    (ENNReal.measurable_ofReal.comp ha_cont.measurable).mul_const _
  have he_le : xLpVInftyENorm p (packetDatum d η ψ h r) ≤
      ENNReal.ofReal (packetXpConst d ^ (1 / p) * (r / h) ^ ((d : ℝ) / p)) := by
    rw [xLpVInftyENorm_eq_eLpNorm, hsec_eq]
    calc
      eLpNorm (fun x ↦ ENNReal.ofReal (packetSpatialProfile d η h r x) * eLpNorm ψ ⊤ volume)
          (ENNReal.ofReal p) volume
        ≤ eLpNorm ((packetUnionBalls d h r).indicator (fun _ ↦ (1 : ℝ≥0∞)))
            (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_eNorm hmeas_lhs.aestronglyMeasurable fun x ↦ ?_
          rw [eNorm_eq_self]
          have ha_nonneg : 0 ≤ packetSpatialProfile d η h r x :=
            (packetSpatialProfile_range hη hh0 hr hrh x).1
          calc
            ENNReal.ofReal (packetSpatialProfile d η h r x) * eLpNorm ψ ⊤ volume
              ≤ ENNReal.ofReal (packetSpatialProfile d η h r x) * 1 := by gcongr
            _ = ENNReal.ofReal (packetSpatialProfile d η h r x) := mul_one _
            _ ≤ ENNReal.ofReal ((packetUnionBalls d h r).indicator (fun _ ↦ (1 : ℝ)) x) :=
                ENNReal.ofReal_le_ofReal (packetSpatialProfile_le_indicator hη hh0 hr hrh x)
            _ = (packetUnionBalls d h r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
                by_cases hx : x ∈ packetUnionBalls d h r <;> simp [hx]
      _ = volume (packetUnionBalls d h r) ^ (1 / p) := by
          rw [eLpNorm_indicator_const (measurableSet_packetUnionBalls d h r).nullMeasurableSet
            hfin htop, ENNReal.toReal_ofReal hp0.le]
          simp
      _ ≤ ENNReal.ofReal (5 ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            (r / h) ^ d) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (volume_packetUnionBalls_le hh0 hh1.le hr) (by positivity)
      _ ≤ ENNReal.ofReal (packetXpConst d * (r / h) ^ d) ^ (1 / p) := by
          gcongr
          exact le_max_right _ _
      _ = ENNReal.ofReal (packetXpConst d ^ (1 / p) * (r / h) ^ ((d : ℝ) / p)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow hC_pos.le (by positivity),
            ← Real.rpow_natCast (r / h) d, ← Real.rpow_mul (by positivity),
            show (d : ℝ) * (1 / p) = (d : ℝ) / p by ring]
  rw [xLpVInftyNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Upper bound on $X_p$ norms for any $[0, 1]$-valued continuous function supported in a
finite-measure spatial set $S$. -/
theorem xLpVInftyNorm_le_measure_rpow_of_support {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {g : PhaseSpace d → ℝ} (hg_cont : Continuous g)
    (h01 : ∀ z, 0 ≤ g z ∧ g z ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    (hsupp : ∀ x v, g (x, v) ≠ 0 → x ∈ S) :
    xLpVInftyENorm p g ≠ ⊤ ∧ xLpVInftyNorm p g ≤ volume.real S ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hfin : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsec_le : ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun v ↦ g (x, v)) ⊤ volume ≤ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ S
    · have hcont_v : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ g (x, v)) :=
        hg_cont.comp (continuous_const.prodMk continuous_id)
      rw [Set.indicator_of_mem hx, eLpNorm_exponent_top hcont_v.aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ))
        (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun v ↦ ?_)).trans (by simp)
      rw [Real.norm_of_nonneg (h01 (x, v)).1]
      exact (h01 (x, v)).2
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun v ↦ g (x, v)) = 0 := funext fun v ↦ by
        by_contra hne
        exact hx (hsupp x v hne)
      simp [hzero]
  have he_le : xLpVInftyENorm p g ≤ volume S ^ (1 / p) := by
    rw [xLpVInftyENorm_eq_eLpNorm]
    calc
      eLpNorm (fun x ↦ eLpNorm (fun v ↦ g (x, v)) ⊤ volume) (ENNReal.ofReal p) volume
        ≤ eLpNorm (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_eNorm hg_cont.aestronglyMeasurable.eLpNorm_prod_right fun x ↦ ?_
          rw [eNorm_eq_self]
          exact hsec_le x
      _ = volume S ^ (1 / p) := by
          rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet hfin htop,
            ENNReal.toReal_ofReal hp0.le]
          simp
  have he_ne_top : xLpVInftyENorm p g ≠ ⊤ :=
    (he_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_fin)).ne
  refine ⟨he_ne_top, ?_⟩
  rw [xLpVInftyNorm_def]
  dsimp [Measure.real]
  have htop_lt : volume S ^ (1 / p) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_fin
  exact (ENNReal.toReal_mono htop_lt.ne he_le).trans_eq
    (ENNReal.toReal_rpow (volume S) (1 / p)).symm

end PacketEstimates

/-! ### 4. Nonlinear Characteristic Plateau Inflation -/

section PropositionThree

/-- Maximum packet spacing $h_*(d, R, \psi) \in (0, 1]$ in Proposition 3. -/
def packetMaxSpacing (d : ℕ) (R : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  min 1 (1 / (4 * (charFieldConst d R * packetMassConst d ψ ^ ((1 : ℝ) / d))))

/-- Maximum packet radius threshold $r_*(d, R, \psi) > 0$ in Proposition 3. -/
def packetMaxRadius (d : ℕ) (R : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  min (charSmallnessConst d R / (2 * packetMassConst d ψ ^ ((1 : ℝ) / d)))
    (Real.sqrt d / (2 * (charFieldConst d R * packetMassConst d ψ ^ ((1 : ℝ) / d))))

theorem packetMaxSpacing_pos {d : ℕ} {R : ℝ} (hR : 0 < R)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 < packetMaxSpacing d R ψ := by
  dsimp [packetMaxSpacing]
  have hC₀ := charFieldConst_pos d hR
  have hM := packetMassConst_pos d ψ
  have hC₁ : 0 < packetMassConst d ψ ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hM _
  positivity

theorem packetMaxSpacing_le_one {d : ℕ} {R : ℝ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    packetMaxSpacing d R ψ ≤ 1 :=
  min_le_left _ _

theorem packetMaxRadius_pos {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 < packetMaxRadius d R ψ := by
  dsimp [packetMaxRadius]
  have hC₀ := charFieldConst_pos d hR
  have hc₀ := charSmallnessConst_pos d hR
  have hM := packetMassConst_pos d ψ
  have hC₁ : 0 < packetMassConst d ψ ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hM _
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  positivity

/-- **Proposition 3 (`\label{prop:packets}`, equations `\eqref{eq:packet-output-pointwise}` and
`\eqref{eq:packet-output}`)**: for $0 < h < h_*$ and $0 < r < \min\{h/4, r_*\}$, any classical
Vlasov--Poisson solution $f^{h,r}$ starting from $f_0^{h,r}$ satisfies
$\mathrm{ess\,sup}_{v \in \mathbb{R}^d} f^{h,r}(h, x, v) = 1$ for every $x \in Q = (0, 1)^d$,
and hence $\|f^{h,r}(h)\|_{X_p} \ge 1$ for every $1 \le p < \infty$. -/
theorem packet_solution_inflation {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ} (hσ : |σ| ≤ 1)
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℝ} (hh0 : 0 < h) (hh_star : h < packetMaxSpacing d R ψ)
    (hr0 : 0 < r) (hr_star : r < min (h / 4) (packetMaxRadius d R ψ))
    {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ (packetDatum d η ψ h r) f) :
    (∀ x ∈ unitCube d, eLpNorm (fun v ↦ f h (x, v)) ⊤ volume = 1) ∧
      (∀ p : ℝ, 1 ≤ p → 1 ≤ xLpVInftyNorm p (f h)) := by
  have hR : 0 < R := lt_trans (by positivity) hψ.1
  have hh1 : h < 1 := lt_of_lt_of_le hh_star (packetMaxSpacing_le_one ψ)
  have hrh : r < h / 4 := lt_of_lt_of_le hr_star (min_le_left _ _)
  have hr_rad : r < packetMaxRadius d R ψ := lt_of_lt_of_le hr_star (min_le_right _ _)
  obtain ⟨_, h01, hsupp⟩ := isAdmissibleDatum_packetDatum hη hψ hh0 hh1.le hr0 hrh
  set C₀ : ℝ := charFieldConst d R
  set c₀ : ℝ := charSmallnessConst d R
  set C₁ : ℝ := packetMassConst d ψ ^ ((1 : ℝ) / d)
  set C₃ : ℝ := C₀ * C₁
  have hC₀ : 0 < C₀ := charFieldConst_pos d hR
  have hc₀ : 0 < c₀ := charSmallnessConst_pos d hR
  have hM_pos : 0 < packetMassConst d ψ := packetMassConst_pos d ψ
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos hM_pos _
  have hC₃ : 0 < C₃ := mul_pos hC₀ hC₁
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hM_nonneg : 0 ≤ ∫ q : PhaseSpace d, packetDatum d η ψ h r q :=
    integral_nonneg fun q ↦ (h01 q).1
  have hM_le : ∫ q : PhaseSpace d, packetDatum d η ψ h r q ≤
      packetMassConst d ψ * (r / h) ^ d :=
    packetDatum_integral_le hη hψ hh0 hh1 hr0 hrh
  have hM_root : (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d) ≤
      C₁ * (r / h) := by
    calc
      (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d)
        ≤ (packetMassConst d ψ * (r / h) ^ d) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow hM_nonneg hM_le (by positivity)
      _ = C₁ * ((r / h) ^ d) ^ ((1 : ℝ) / d) :=
          Real.mul_rpow hM_pos.le (by positivity)
      _ = C₁ * (r / h) := by
          rw [← Real.rpow_natCast (r / h) d, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hh_bound : h < 1 / (4 * C₃) :=
    lt_of_lt_of_le hh_star (min_le_right _ _)
  have hr_bound₁ : r < c₀ / (2 * C₁) :=
    lt_of_lt_of_le hr_rad (min_le_left _ _)
  have hr_bound₂ : r < Real.sqrt d / (2 * C₃) :=
    lt_of_lt_of_le hr_rad (min_le_right _ _)
  have hC₃h : C₃ * h < 1 / 4 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * C₃)).mp hh_bound
    linarith
  have hC₁r : C₁ * r < c₀ / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C₁)).mp hr_bound₁
    linarith
  have hC₃r : C₃ * r < Real.sqrt d / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C₃)).mp hr_bound₂
    linarith
  have hsmall : h * (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d) ≤ c₀ := by
    calc
      h * (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d)
        ≤ h * (C₁ * (r / h)) := mul_le_mul_of_nonneg_left hM_root hh0.le
      _ = C₁ * r := by field_simp [hh0.ne']
      _ ≤ c₀ := by linarith
  obtain ⟨_, _, X, V, htrans, hV_err, hX_err⟩ :=
    characteristics_estimates hd hσ hh0 hR hf h01 (fun x v hne ↦ (hsupp x v hne).2) hsmall
  have hpt : ∀ x ∈ unitCube d, eLpNorm (fun v ↦ f h (x, v)) ⊤ volume = 1 := by
    intro x hx
    set z := nearestGridPoint d h x
    set v₀ := targetVelocity d h x
    obtain ⟨hz_grid, _⟩ := nearestGridPoint_mem_and_dist hh0 hh1 hx
    obtain ⟨hv₀_free, hv₀_norm⟩ := targetVelocity_spec hh0 hh1 hx
    have hV_dev : ‖V 0 h x v₀ - v₀‖ ≤ C₃ * r := by
      calc
        ‖V 0 h x v₀ - v₀‖
          ≤ C₀ * (h - 0) * (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d) :=
            hV_err h ⟨hh0.le, le_rfl⟩ x v₀ 0 ⟨le_rfl, hh0.le⟩
        _ ≤ C₀ * h * (C₁ * (r / h)) := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left hM_root (by positivity)
        _ = C₃ * r := by
            dsimp [C₃]
            field_simp [hh0.ne']
    have hX_dev : ‖X 0 h x v₀ - z‖ < r / 2 := by
      calc
        ‖X 0 h x v₀ - z‖
          = ‖X 0 h x v₀ - (x - h • v₀)‖ := by rw [hv₀_free]
        _ ≤ (C₀ / 2) * h ^ 2 *
              (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d) :=
            hX_err h ⟨hh0.le, le_rfl⟩ x v₀
        _ ≤ (C₀ / 2) * h ^ 2 * (C₁ * (r / h)) :=
            mul_le_mul_of_nonneg_left hM_root (by positivity)
        _ = (C₃ * h) * (r / 2) := by
            dsimp [C₃]
            field_simp [hh0.ne']
        _ < (1 / 4) * (r / 2) := mul_lt_mul_of_pos_right hC₃h (half_pos hr0)
        _ < r / 2 := by linarith
    have hV_norm : ‖V 0 h x v₀‖ ≤ 2 * Real.sqrt d := by
      calc
        ‖V 0 h x v₀‖ = ‖(V 0 h x v₀ - v₀) + v₀‖ := by congr 1; abel
        _ ≤ ‖V 0 h x v₀ - v₀‖ + ‖v₀‖ := norm_add_le _ _
        _ ≤ C₃ * r + Real.sqrt d / 2 := add_le_add hV_dev hv₀_norm
        _ ≤ 2 * Real.sqrt d := by linarith
    have hval1 : f h (x, v₀) = 1 := by
      rw [htrans h hh0.le x v₀]
      dsimp [packetDatum]
      rw [packetSpatialProfile_eq_one_of_ball hη hh0 hr0 hrh hz_grid hX_dev,
        hψ.2.2.2.2.1 _ hV_norm, mul_one]
    have hcont_v : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ f h (x, v)) :=
      hf.2.1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hle1 : eLpNorm (fun v ↦ f h (x, v)) ⊤ volume ≤ 1 := by
      rw [eLpNorm_exponent_top hcont_v.aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ))
        (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun v ↦ ?_)).trans
        ENNReal.ofReal_one.le
      have hfv := range_Icc_of_classicalSol hf h01 hh0.le (x, v)
      rw [Real.norm_of_nonneg hfv.1]
      exact hfv.2
    have hge1 : (1 : ℝ≥0∞) ≤ eLpNorm (fun v ↦ f h (x, v)) ⊤ volume := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      by_cases hε1 : (1 : ℝ) ≤ (ε : ℝ)
      · have h1le : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by exact_mod_cast hε1
        exact h1le.trans (le_add_self)
      · push Not at hε1
        have hopen : IsOpen {v | 1 - (ε : ℝ) < f h (x, v)} := isOpen_lt continuous_const hcont_v
        have hmem : v₀ ∈ {v | 1 - (ε : ℝ) < f h (x, v)} := by
          dsimp
          rw [hval1]
          have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
          linarith
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen v₀ hmem
        have hball_pos : volume (ball v₀ δ) ≠ 0 :=
          (Metric.measure_ball_pos volume v₀ hδ_pos).ne'
        have hsub_le : ENNReal.ofReal (1 - (ε : ℝ)) ≤ eLpNorm (fun v ↦ f h (x, v)) ⊤ volume := by
          rw [eLpNorm_exponent_top hcont_v.aestronglyMeasurable]
          by_contra hlt
          push Not at hlt
          have hae : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
              ‖f h (x, v)‖ₑ ≤ eLpNormEssSup (fun v ↦ f h (x, v)) volume := ae_le_eLpNormEssSup
          have hnull :
              volume {v | ¬ ‖f h (x, v)‖ₑ ≤ eLpNormEssSup (fun v ↦ f h (x, v)) volume} = 0 :=
            ae_iff.mp hae
          apply hball_pos
          refine measure_mono_null (fun v hv ↦ ?_) hnull
          simp only [Set.mem_ofPred_eq, not_le]
          have hv_gt : 1 - (ε : ℝ) < f h (x, v) := hball hv
          have hfv_nonneg : 0 ≤ f h (x, v) := (range_Icc_of_classicalSol hf h01 hh0.le (x, v)).1
          have hlt_enorm : ENNReal.ofReal (1 - (ε : ℝ)) < ‖f h (x, v)‖ₑ := by
            rw [Real.eNorm_eq_ofReal hfv_nonneg]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr hv_gt
          exact hlt.trans hlt_enorm
        have hadd : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - (ε : ℝ)) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε)]
          simp
        exact hadd.trans (add_le_add_left hsub_le _)
    exact le_antisymm hle1 hge1
  refine ⟨hpt, fun p hp ↦ ?_⟩
  obtain ⟨K, hK, hsupp_K⟩ := hf.2.2.1 h hh0.le
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : PhaseSpace d)
  have hcont_fh : Continuous (f h) := hf.2.1.comp (continuous_const.prodMk continuous_id)
  have hfin_top : xLpVInftyENorm p (f h) ≠ ⊤ := by
    refine (xLpVInftyNorm_le_measure_rpow_of_support hp hcont_fh
      (S := closedBall (0 : EuclideanSpace ℝ (Fin d)) B)
      (fun z ↦ range_Icc_of_classicalSol hf h01 hh0.le z)
      measurableSet_closedBall measure_closedBall_lt_top.ne fun x v hne ↦ ?_).1
    by_contra hxB
    apply hne
    refine hsupp_K h ⟨hh0.le, le_rfl⟩ (x, v) fun hzK ↦ hxB ?_
    have hnorm_le : ‖(x, v)‖ ≤ B := by
      simpa [dist_zero_right] using hB hzK
    rw [mem_closedBall_zero_iff]
    exact (le_max_left ‖x‖ ‖v‖).trans hnorm_le
  exact one_le_xLpVInftyNorm_of_unitCube hp hfin_top fun x hx ↦ (hpt x hx).ge

end PropositionThree

end Papers.arxiv_2609_20682
