module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04060.BCSFunctionals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lattice-Point Shell Bound and Thermodynamic Limit of BCS Functionals

Formalizes the lattice-point cardinality bound on the interacting momentum shell $\Omega_{L,\mu}$
(`eq:N-bound-fixedmu`), the thermodynamic limits of the free Fermi sea energy per unit volume
$E_{\mathrm{FS}}(L,\mu)/L^3 \to e_{\mathrm{FS}}(\mu)$ and the minimum BCS energy per unit volume
$E^{\mathrm{BCS}}_{L,\mu}/L^3 \to e_{\mathrm{BCS}}(\mu)$ (`eq:thermodynamic-limit`), the
positivity and discrete gap equation for large $L$ (`eq:form-finite-minimizers`), and the
convergence of finite-volume BCS gaps $\Delta_{L,\mu} \to \Delta_\mu$ (`prop:scalar-reduction`).

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 1
(`eq:thermodynamic-limit`), Section 2 (`prop:scalar-reduction`, `eq:form-finite-minimizers`), and
Section 5 (`eq:N-bound-fixedmu`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Lattice-Point Shell Bound and Riemann-Sum Discretization -/

/-- Lattice-point cardinality bound on the interacting shell $\Omega_{L,\mu}$
(`eq:N-bound-fixedmu`). -/
theorem shellFinset_card_le {μ : ℝ} (hμ : 1 < μ) :
    ∃ C > 0, ∃ L₀ > 0, ∀ L ≥ L₀, ((shellFinset L μ).card : ℝ) ≤ C * Real.sqrt μ * L ^ 3 := by
  refine ⟨729 * μ, by positivity, 1, zero_lt_one, fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsub : (shellFinset L μ).card ≤ (latticeBox L μ).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  set B : ℤ := latticeBoxBound L μ
  have hcard_box : (latticeBox L μ).card = (Finset.Icc (-B) B).card ^ 3 := by
    rw [latticeBox_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
  have hB_pos : 0 ≤ B := by dsimp only [B]; rw [latticeBoxBound_def]; positivity
  have hcard_icc : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
    rw [Int.card_Icc]; have : 0 ≤ B + 1 - -B := by linarith
    have hnat : ((B + 1 - -B).toNat : ℤ) = B + 1 - -B := Int.toNat_of_nonneg this
    exact_mod_cast hnat.trans (by ring)
  have hB_le : 2 * (B : ℝ) + 1 ≤ 9 * Real.sqrt μ * L := by
    have hceil : (Nat.ceil (|L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1))) : ℝ) ≤
        |L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : max 0 (μ + 1) = μ + 1 := max_eq_right (by linarith)
    have hsr : Real.sqrt (μ + 1) ≤ 2 * Real.sqrt μ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (by linarith); nlinarith
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hdiv : L / (2 * Real.pi) ≤ L := div_le_self hL_pos.le h2pi
    have hsr_ge : 1 ≤ Real.sqrt μ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ.le
    rw [abs_of_pos hL_pos, hmax] at hceil
    have hB_cast :
        (B : ℝ) = (Nat.ceil (|L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1))) : ℝ) + 1 := by
      dsimp only [B]; rw [latticeBoxBound_def]; push_cast; rfl
    rw [abs_of_pos hL_pos, hmax] at hB_cast
    have hprod : L / (2 * Real.pi) * Real.sqrt (μ + 1) ≤ L * (2 * Real.sqrt μ) :=
      mul_le_mul hdiv hsr (Real.sqrt_nonneg _) hL_pos.le
    set u := Real.sqrt μ * L
    have hu_eq : L * (2 * Real.sqrt μ) = 2 * u := by dsimp only [u]; ring
    have hu_ge : 1 ≤ u := by dsimp only [u]; nlinarith
    rw [show 9 * Real.sqrt μ * L = 9 * u by dsimp only [u]; ring]
    linarith
  have hcast_le : ((shellFinset L μ).card : ℝ) ≤ ((Finset.Icc (-B) B).card : ℝ) ^ 3 := by
    exact_mod_cast hsub.trans_eq hcard_box
  have hsqμ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (by linarith)
  calc ((shellFinset L μ).card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 3 := by
        rw [hcard_icc] at hcast_le; exact hcast_le
    _ ≤ (9 * Real.sqrt μ * L) ^ 3 := pow_le_pow_left₀ (by positivity) hB_le 3
    _ = 729 * (Real.sqrt μ ^ 2) * Real.sqrt μ * L ^ 3 := by ring
    _ = (729 * μ) * Real.sqrt μ * L ^ 3 := by rw [hsqμ]

private def momCube (L : ℝ) (n : Fin 3 → ℤ) : Set Momentum3 :=
  {p : Momentum3 | ∀ i : Fin 3,
    (2 * Real.pi / L) * (n i : ℝ) ≤ p i ∧ p i < (2 * Real.pi / L) * ((n i : ℝ) + 1)}

private def cellIndex (L : ℝ) (p : Momentum3) : Fin 3 → ℤ :=
  fun i ↦ ⌊(L / (2 * Real.pi)) * p i⌋

private lemma mem_momCube_iff {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) (p : Momentum3) :
    p ∈ momCube L n ↔ cellIndex L p = n := by
  have hc : 0 < 2 * Real.pi / L := by positivity
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hL_ne : L ≠ 0 := hL.ne'
  simp only [momCube, Set.mem_ofPred_eq, funext_iff, cellIndex]
  refine forall_congr' fun i ↦ ?_
  have h1 : (2 * Real.pi / L) * (n i : ℝ) ≤ p i ↔ n i ≤ ⌊(L / (2 * Real.pi)) * p i⌋ := by
    rw [Int.le_floor]
    constructor <;> intro h
    · have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L / (2 * Real.pi))
      have heq : (L / (2 * Real.pi)) * ((2 * Real.pi / L) * (n i : ℝ)) = (n i : ℝ) := by
        field_simp
      linarith
    · have h' := mul_le_mul_of_nonneg_left h hc.le
      have heq : (2 * Real.pi / L) * ((L / (2 * Real.pi)) * p i) = p i := by
        field_simp
      linarith
  have h2 : p i < (2 * Real.pi / L) * ((n i : ℝ) + 1) ↔ ⌊(L / (2 * Real.pi)) * p i⌋ ≤ n i := by
    have hlt_iff : ⌊(L / (2 * Real.pi)) * p i⌋ ≤ n i ↔ ⌊(L / (2 * Real.pi)) * p i⌋ < n i + 1 :=
      Int.lt_add_one_iff.symm
    rw [hlt_iff, Int.floor_lt, Int.cast_add, Int.cast_one]
    constructor <;> intro h
    · have h' := mul_lt_mul_of_pos_left h (by positivity : 0 < L / (2 * Real.pi))
      have heq : (L / (2 * Real.pi)) * ((2 * Real.pi / L) * ((n i : ℝ) + 1)) = (n i : ℝ) + 1 := by
        field_simp
      linarith
    · have h' := mul_lt_mul_of_pos_left h hc
      have heq : (2 * Real.pi / L) * ((L / (2 * Real.pi)) * p i) = p i := by
        field_simp
      linarith
  constructor
  · rintro ⟨ha, hb⟩; exact le_antisymm (h2.mp hb) (h1.mp ha)
  · intro heq; exact ⟨h1.mpr (heq ▸ le_rfl), h2.mpr (heq ▸ le_rfl)⟩

private lemma continuous_eval_momentum3 (i : Fin 3) :
    Continuous (fun p : Momentum3 ↦ p i) := by
  fun_prop

private lemma measurableSet_momCube (L : ℝ) (n : Fin 3 → ℤ) : MeasurableSet (momCube L n) := by
  have heq : momCube L n = ⋂ i : Fin 3, {p : Momentum3 |
      (2 * Real.pi / L) * (n i : ℝ) ≤ p i ∧ p i < (2 * Real.pi / L) * ((n i : ℝ) + 1)} := by
    ext p; simp [momCube]
  rw [heq]; refine MeasurableSet.iInter fun i ↦ ?_
  exact (isClosed_le continuous_const (continuous_eval_momentum3 i)).measurableSet.inter
    (isOpen_lt (continuous_eval_momentum3 i) continuous_const).measurableSet

private lemma volume_momCube {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) :
    MeasureTheory.volume (momCube L n) = ENNReal.ofReal ((2 * Real.pi / L) ^ 3) := by
  let s : Fin 3 → Set ℝ := fun i ↦
    Set.Ico ((2 * Real.pi / L) * (n i : ℝ)) ((2 * Real.pi / L) * ((n i : ℝ) + 1))
  have hpre : (WithLp.toLp 2) ⁻¹' (momCube L n) = Set.pi Set.univ s := by
    ext x; simp [momCube, s, Set.mem_pi]
  have hmp := (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
    (measurableSet_momCube L n).nullMeasurableSet
  rw [← hmp, hpre, MeasureTheory.volume_pi_pi]
  have hi : ∀ i : Fin 3, MeasureTheory.volume (s i) = ENNReal.ofReal (2 * Real.pi / L) := by
    intro i; dsimp only [s]; rw [Real.volume_Ico]; congr 1; ring
  simp only [hi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma integral_riemannStep_eq_sum_div_cube {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin 3 → ℤ)) (f : Momentum3 → ℝ) :
    ∫ p : Momentum3,
        (if cellIndex L p ∈ S then
          f (latticePoint L (cellIndex L p)) * (2 * Real.pi)⁻¹ ^ 3 else 0) =
      (∑ n ∈ S, f (latticePoint L n)) / L ^ 3 := by
  have hfun : (fun p : Momentum3 ↦
        if cellIndex L p ∈ S then f (latticePoint L (cellIndex L p)) * (2 * Real.pi)⁻¹ ^ 3 else 0) =
      fun p ↦ ∑ n ∈ S, (momCube L n).indicator
        (fun _ ↦ f (latticePoint L n) * (2 * Real.pi)⁻¹ ^ 3) p := by
    ext p; by_cases hp : cellIndex L p ∈ S
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single (cellIndex L p)
        (fun n _ hne ↦ Set.indicator_of_notMem (by rw [mem_momCube_iff hL]; exact hne.symm) _)
        (fun hnot ↦ absurd hp hnot),
        Set.indicator_of_mem ((mem_momCube_iff hL _ p).mpr rfl)]
    · simp only [hp, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem ?_ _
      rw [mem_momCube_iff hL]; intro heq; exact hp (heq ▸ hn)
  have hint_n : ∀ n : Fin 3 → ℤ, MeasureTheory.Integrable
      ((momCube L n).indicator (fun _ ↦ f (latticePoint L n) * (2 * Real.pi)⁻¹ ^ 3)) := fun n ↦
    (MeasureTheory.integrableOn_const
      (hs := by rw [volume_momCube hL]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      (measurableSet_momCube L n)
  have hsum_int :
      ∀ s : Finset (Fin 3 → ℤ),
        MeasureTheory.Integrable (fun p : Momentum3 ↦ ∑ n ∈ s,
          (momCube L n).indicator (fun _ ↦ f (latticePoint L n) * (2 * Real.pi)⁻¹ ^ 3) p) ∧
        ∫ p : Momentum3, ∑ n ∈ s,
          (momCube L n).indicator (fun _ ↦ f (latticePoint L n) * (2 * Real.pi)⁻¹ ^ 3) p =
        ∑ n ∈ s, ∫ p : Momentum3,
          (momCube L n).indicator (fun _ ↦ f (latticePoint L n) * (2 * Real.pi)⁻¹ ^ 3) p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_n a).add ih.1, by rw [MeasureTheory.integral_add (hint_n a) ih.1, ih.2]⟩
  rw [hfun, (hsum_int S).2]
  have hterm : ∀ n : Fin 3 → ℤ,
      ∫ p : Momentum3,
        (momCube L n).indicator (fun _ ↦ f (latticePoint L n) * (2 * Real.pi)⁻¹ ^ 3) p =
      f (latticePoint L n) / L ^ 3 := by
    intro n
    rw [MeasureTheory.integral_indicator_const _ (measurableSet_momCube L n),
      MeasureTheory.measureReal_def, volume_momCube hL, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, mul_comm, div_pow, ← mul_div_assoc, mul_assoc,
      ← mul_pow, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_pow, mul_one]
  simp_rw [hterm, ← Finset.sum_div]

private lemma norm_sub_latticePoint_cellIndex_le {L : ℝ} (hL : 0 < L) (p : Momentum3) :
    ‖p - latticePoint L (cellIndex L p)‖ ≤ 14 / L := by
  have hsq : ‖p - latticePoint L (cellIndex L p)‖ ^ 2 ≤ (14 / L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp : ∀ i : Fin 3,
        ‖(p - latticePoint L (cellIndex L p)) i‖ ^ 2 ≤ (2 * Real.pi / L) ^ 2 := by
      intro i; rw [Real.norm_eq_abs, sq_abs]
      have hmem := (mem_momCube_iff hL (cellIndex L p) p).mpr rfl i
      have hcoord : (latticePoint L (cellIndex L p)) i =
          (2 * Real.pi / L) * (cellIndex L p i : ℝ) := by rw [latticePoint_def]; simp
      rw [PiLp.sub_apply, hcoord]
      have h0 : 0 ≤ p i - (2 * Real.pi / L) * (cellIndex L p i : ℝ) := by linarith [hmem.1]
      have h1 : p i - (2 * Real.pi / L) * (cellIndex L p i : ℝ) ≤ 2 * Real.pi / L := by
        linarith [hmem.2]
      nlinarith [show 0 ≤ 2 * Real.pi / L by positivity]
    have hsum : ∑ i : Fin 3, ‖(p - latticePoint L (cellIndex L p)) i‖ ^ 2 ≤
        3 * (2 * Real.pi / L) ^ 2 := by
      calc _ ≤ ∑ _i : Fin 3, (2 * Real.pi / L) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
        _ = 3 * (2 * Real.pi / L) ^ 2 := by simp
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h3 : 3 * (2 * Real.pi / L) ^ 2 ≤ (14 / L) ^ 2 := by
      have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos.le]
      rw [div_pow, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
    exact hsum.trans h3
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma tendsto_latticePoint_cellIndex (p : Momentum3) :
    Filter.Tendsto (fun L : ℝ ↦ latticePoint L (cellIndex L p)) Filter.atTop (nhds p) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 1 (15 / ε), fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  rw [dist_comm, dist_eq_norm]
  have h1 := norm_sub_latticePoint_cellIndex_le hL_pos p
  have h3 : 14 / L < ε := by
    rw [div_lt_iff₀ hL_pos]; have : 15 ≤ L * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
    linarith
  linarith

private lemma volume_norm_sq_eq_zero {r : ℝ} :
    MeasureTheory.volume {p : Momentum3 | ‖p‖ ^ 2 = r} = 0 := by
  have hsub : {p : Momentum3 | ‖p‖ ^ 2 = r} ⊆
      Metric.closedBall (0 : Momentum3) (Real.sqrt r) \
        Metric.ball (0 : Momentum3) (Real.sqrt r) := by
    intro p hp; rw [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    have heq : ‖p‖ = Real.sqrt r := by rw [← hp, Real.sqrt_sq (norm_nonneg p)]
    exact ⟨heq.le, heq.ge⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    MeasureTheory.measure_ball_lt_top.ne,
    MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]

private lemma measurable_riemannStep {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℝ) :
    Measurable (fun p : Momentum3 ↦ if cellIndex L p ∈ S then g (cellIndex L p) else 0) := by
  have hfun : (fun p : Momentum3 ↦ if cellIndex L p ∈ S then g (cellIndex L p) else 0) =
      fun p ↦ ∑ n ∈ S, (momCube L n).indicator (fun _ ↦ g n) p := by
    ext p; by_cases hp : cellIndex L p ∈ S
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single (cellIndex L p)
        (fun n _ hne ↦ Set.indicator_of_notMem (by rw [mem_momCube_iff hL]; exact hne.symm) _)
        (fun hnot ↦ absurd hp hnot),
        Set.indicator_of_mem ((mem_momCube_iff hL _ p).mpr rfl)]
    · simp only [hp, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem ?_ _
      rw [mem_momCube_iff hL]; intro heq; exact hp (heq ▸ hn)
  rw [hfun]
  exact Finset.measurable_sum S fun n _ ↦ measurable_const.indicator (measurableSet_momCube L n)

/-! ### Thermodynamic Limits of Energies and BCS Gap -/

/-- Thermodynamic limit of the free Fermi sea energy per unit volume (`eq:thermodynamic-limit`). -/
theorem tendsto_fermiSeaEnergyFin_div_cube {μ : ℝ} (hμ : 1 < μ) :
    Filter.Tendsto (fun L : ℝ ↦ fermiSeaEnergyFin L μ / L ^ 3)
      Filter.atTop (nhds (fermiSeaEnergyDensity μ)) := by
  rw [fermiSeaEnergyDensity_def]
  have h_eq : ∀ᶠ L : ℝ in Filter.atTop, fermiSeaEnergyFin L μ / L ^ 3 =
      2 * ∫ p : Momentum3, (if cellIndex L p ∈ fermiSeaFinset L μ then
        (‖latticePoint L (cellIndex L p)‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 else 0) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL
    rw [fermiSeaEnergyFin_def, mul_div_assoc,
      integral_riemannStep_eq_sum_div_cube hL _ (fun p ↦ ‖p‖ ^ 2 - μ)]; rfl
  rw [Filter.tendsto_congr' h_eq]; refine Filter.Tendsto.const_mul 2 ?_
  have hset_meas : MeasurableSet {p : Momentum3 | ‖p‖ ^ 2 < μ} :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
  rw [← MeasureTheory.integral_indicator hset_meas]
  set R_b : ℝ := Real.sqrt μ + 14
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun p : Momentum3 ↦ (Metric.closedBall (0 : Momentum3) R_b).indicator
      (fun _ ↦ μ * (2 * Real.pi)⁻¹ ^ 3) p) ?_ ?_
    ((MeasureTheory.integrableOn_const (C := μ * (2 * Real.pi)⁻¹ ^ 3)
      (hs := MeasureTheory.measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall) ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    exact (measurable_riemannStep (lt_of_lt_of_le zero_lt_one hL) _
      (fun n ↦ (‖latticePoint L n‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3)).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    refine Filter.Eventually.of_forall fun p ↦ ?_
    by_cases hp : cellIndex L p ∈ fermiSeaFinset L μ
    · simp only [hp, ↓reduceIte]; rw [mem_fermiSeaFinset_iff hL_pos] at hp
      have hdist := norm_sub_latticePoint_cellIndex_le hL_pos p
      have h14 : 14 / L ≤ 14 := div_le_self (by norm_num) hL
      have hlat_le := Real.le_sqrt_of_sq_le hp.le
      have hp_mem : p ∈ Metric.closedBall (0 : Momentum3) R_b := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_sub_norm_le p (latticePoint L (cellIndex L p))
        dsimp only [R_b]; linarith
      rw [Set.indicator_of_mem hp_mem, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3), abs_of_neg (sub_neg.mpr hp)]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖latticePoint L (cellIndex L p)‖])
        (by positivity)
    · simp only [hp, ↓reduceIte, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  · have hae : ∀ᵐ p : Momentum3, ‖p‖ ^ 2 ≠ μ := by
      rw [MeasureTheory.ae_iff]; push Not; exact volume_norm_sq_eq_zero
    filter_upwards [hae] with p hp_ne
    have ht_sq : Filter.Tendsto (fun L : ℝ ↦ ‖latticePoint L (cellIndex L p)‖ ^ 2)
        Filter.atTop (nhds (‖p‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto p).comp (tendsto_latticePoint_cellIndex p)
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · rw [Set.indicator_of_mem hlt]
      have hev : ∀ᶠ L : ℝ in Filter.atTop, cellIndex L p ∈ fermiSeaFinset L μ := by
        filter_upwards [Filter.eventually_gt_atTop 0, ht_sq.eventually (gt_mem_nhds hlt)] with
          L hL h
        exact (mem_fermiSeaFinset_iff hL).mpr h
      refine ((Filter.Tendsto.sub_const ht_sq μ).mul_const _).congr' ?_
      filter_upwards [hev] with L h; simp [h]
    · rw [Set.indicator_of_notMem (not_lt.mpr hgt.le)]
      have hev : ∀ᶠ L : ℝ in Filter.atTop, cellIndex L p ∉ fermiSeaFinset L μ := by
        filter_upwards [Filter.eventually_gt_atTop 0, ht_sq.eventually (lt_mem_nhds hgt)] with
          L hL h
        rw [mem_fermiSeaFinset_iff hL]; exact not_lt.mpr h.le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with L h; simp [h]

private lemma tendsto_bcsScalarEnergyFin_div_cube {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) (Δ : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ bcsScalarEnergyFin L μ g (Δ : ℂ) / L ^ 3)
      Filter.atTop (nhds (bcsScalarEnergyInf μ g (Δ : ℂ))) := by
  have _ := hμ; have _ := hg
  have h_eq : ∀ᶠ L : ℝ in Filter.atTop, bcsScalarEnergyFin L μ g (Δ : ℂ) / L ^ 3 =
      (Real.sqrt μ / g) * Δ ^ 2 + ∫ p : Momentum3, (if cellIndex L p ∈ shellFinset L μ then
        (|‖latticePoint L (cellIndex L p)‖ ^ 2 - μ| -
          Real.sqrt (|‖latticePoint L (cellIndex L p)‖ ^ 2 - μ| ^ 2 + Δ ^ 2)) *
          (2 * Real.pi)⁻¹ ^ 3 else 0) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL
    rw [bcsScalarEnergyFin_def, add_div,
      integral_riemannStep_eq_sum_div_cube hL _
        (fun p ↦ |‖p‖ ^ 2 - μ| - Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ ^ 2))]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1; have hL_ne : L ≠ 0 := hL.ne'; field_simp
  rw [Filter.tendsto_congr' h_eq, bcsScalarEnergyInf_def]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine Filter.Tendsto.add tendsto_const_nhds ?_
  rw [← MeasureTheory.integral_indicator (measurableSet_shellCont μ)]
  set R_b : ℝ := Real.sqrt (μ + 1) + 14
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun p : Momentum3 ↦ (Metric.closedBall (0 : Momentum3) R_b).indicator
      (fun _ ↦ (1 + Real.sqrt (1 + Δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3) p) ?_ ?_
    ((MeasureTheory.integrableOn_const (C := (1 + Real.sqrt (1 + Δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
      (hs := MeasureTheory.measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall) ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    exact (measurable_riemannStep (lt_of_lt_of_le zero_lt_one hL) (shellFinset L μ)
      (fun (n : Fin 3 → ℤ) ↦ (|‖latticePoint L n‖ ^ 2 - μ| -
        Real.sqrt ((‖latticePoint L n‖ ^ 2 - μ) ^ 2 + Δ ^ 2)) *
        (2 * Real.pi)⁻¹ ^ 3)).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    refine Filter.Eventually.of_forall fun p ↦ ?_
    by_cases hp : cellIndex L p ∈ shellFinset L μ
    · simp only [hp, ↓reduceIte]; rw [mem_shellFinset_iff hL_pos] at hp
      have hdist := norm_sub_latticePoint_cellIndex_le hL_pos p
      have h14 : 14 / L ≤ 14 := div_le_self (by norm_num) hL
      have hlat_le : ‖latticePoint L (cellIndex L p)‖ ≤ Real.sqrt (μ + 1) :=
        Real.le_sqrt_of_sq_le (by linarith [le_abs_self (‖latticePoint L (cellIndex L p)‖ ^ 2 - μ)])
      have hp_mem : p ∈ Metric.closedBall (0 : Momentum3) R_b := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_sub_norm_le p (latticePoint L (cellIndex L p))
        dsimp only [R_b]; linarith
      rw [Set.indicator_of_mem hp_mem, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsq : |‖latticePoint L (cellIndex L p)‖ ^ 2 - μ| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (‖latticePoint L (cellIndex L p)‖ ^ 2 - μ)]
      have hsr := Real.sqrt_le_sqrt
        (by linarith : |‖latticePoint L (cellIndex L p)‖ ^ 2 - μ| ^ 2 + Δ ^ 2 ≤ 1 + Δ ^ 2)
      have hsub := abs_sub (|‖latticePoint L (cellIndex L p)‖ ^ 2 - μ|)
        (Real.sqrt (|‖latticePoint L (cellIndex L p)‖ ^ 2 - μ| ^ 2 + Δ ^ 2))
      simp only [abs_abs, sq_abs] at hsub hsr ⊢
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hsub
      linarith
    · simp only [hp, ↓reduceIte, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  · have hae : ∀ᵐ p : Momentum3, ‖p‖ ^ 2 ≠ μ - 1 ∧ ‖p‖ ^ 2 ≠ μ + 1 := by
      refine Filter.Eventually.and ?_ ?_
      · rw [MeasureTheory.ae_iff]; push Not; exact volume_norm_sq_eq_zero
      · rw [MeasureTheory.ae_iff]; push Not; exact volume_norm_sq_eq_zero
    filter_upwards [hae] with p ⟨hne1, hne2⟩
    have ht_abs : Filter.Tendsto (fun L : ℝ ↦ |‖latticePoint L (cellIndex L p)‖ ^ 2 - μ|)
        Filter.atTop (nhds (|‖p‖ ^ 2 - μ|)) :=
      ((continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const)).tendsto p).comp
        (tendsto_latticePoint_cellIndex p)
    have ht_sq : Filter.Tendsto (fun L : ℝ ↦ (‖latticePoint L (cellIndex L p)‖ ^ 2 - μ) ^ 2)
        Filter.atTop (nhds ((‖p‖ ^ 2 - μ) ^ 2)) :=
      ((((continuous_norm.pow 2).sub continuous_const).pow 2).tendsto p).comp
        (tendsto_latticePoint_cellIndex p)
    have habs_ne : |‖p‖ ^ 2 - μ| ≠ 1 := by
      intro heq; rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp heq with h | h
      · exact hne2 (by linarith)
      · exact hne1 (by linarith)
    rcases lt_or_gt_of_ne habs_ne with hlt | hgt
    · rw [Set.indicator_of_mem (mem_shellCont_iff.mpr hlt.le)]
      have hev : ∀ᶠ L : ℝ in Filter.atTop, cellIndex L p ∈ shellFinset L μ := by
        filter_upwards [Filter.eventually_gt_atTop 0, ht_abs.eventually (gt_mem_nhds hlt)] with
          L hL h
        exact (mem_shellFinset_iff hL).mpr h.le
      refine (((ht_abs.sub ((ht_sq.add_const (Δ ^ 2)).sqrt)).mul_const
        ((2 * Real.pi)⁻¹ ^ 3))).congr' ?_
      filter_upwards [hev] with L h; simp [h]
    · rw [Set.indicator_of_notMem (not_le.mpr hgt)]
      have hev : ∀ᶠ L : ℝ in Filter.atTop, cellIndex L p ∉ shellFinset L μ := by
        filter_upwards [Filter.eventually_gt_atTop 0,
          ht_abs.eventually (lt_mem_nhds hgt)] with L hL h
        rw [mem_shellFinset_iff hL]; exact not_le.mpr h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with L h; simp [h]

private lemma abs_sqrt_sq_add_sub_le (a t s : ℝ) :
    |Real.sqrt (a ^ 2 + t ^ 2) - Real.sqrt (a ^ 2 + s ^ 2)| ≤ |t - s| := by
  by_cases hts : t = s
  · simp [hts]
  · set r₁ := Real.sqrt (a ^ 2 + t ^ 2); set r₂ := Real.sqrt (a ^ 2 + s ^ 2)
    have hr_pos : 0 < r₁ + r₂ := by
      by_cases ht0 : t = 0
      · subst ht0; have : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
        linarith [Real.sqrt_nonneg (a ^ 2 + 0 ^ 2)]
      · have : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
        linarith [Real.sqrt_nonneg (a ^ 2 + s ^ 2)]
    have hprod : (r₁ - r₂) * (r₁ + r₂) = (t - s) * (t + s) := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + t ^ 2)
      have h2 := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + s ^ 2); nlinarith
    have habs_sum : |t + s| ≤ r₁ + r₂ := by
      have ht_le : |t| ≤ r₁ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have hs_le : |s| ≤ r₂ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      exact (abs_add_le t s).trans (add_le_add ht_le hs_le)
    rw [← mul_le_mul_iff_of_pos_right hr_pos, ← abs_of_pos hr_pos, ← abs_mul, hprod, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ r₁ + r₂)]
    exact mul_le_mul_of_nonneg_left habs_sum (abs_nonneg _)

private lemma uniform_tendsto_bcsScalarEnergyFin_div_cube {μ g R : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₁ ≥ 1, ∀ L ≥ L₁, ∀ t ∈ Set.Icc (0 : ℝ) R,
      |bcsScalarEnergyFin L μ g (t : ℂ) / L ^ 3 - bcsScalarEnergyInf μ g (t : ℂ)| < ε := by
  rcases shellFinset_card_le hμ with ⟨C, hC, L₀, hL₀, hcard⟩
  set N_u : ℝ := C * Real.sqrt μ + MeasureTheory.volume.real (shellCont μ) * (2 * Real.pi)⁻¹ ^ 3
  set K : ℝ := 2 * (Real.sqrt μ / g) * R + N_u
  have hK : 0 < K := by positivity
  have hquad_lip : ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ s ∈ Set.Icc (0 : ℝ) R,
      |(Real.sqrt μ / g) * (t ^ 2 - s ^ 2)| ≤ 2 * (Real.sqrt μ / g) * R * |t - s| := by
    intro t ht s hs; have hpos_c : 0 < Real.sqrt μ / g := by positivity
    rw [abs_mul, abs_of_pos hpos_c, show t ^ 2 - s ^ 2 = (t + s) * (t - s) by ring, abs_mul]
    have hts : |t + s| ≤ 2 * R := by
      rw [abs_of_nonneg (by linarith [ht.1, hs.1])]; linarith [ht.2, hs.2]
    calc (Real.sqrt μ / g) * (|t + s| * |t - s|) ≤ (Real.sqrt μ / g) * (2 * R * |t - s|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hts (abs_nonneg _)) hpos_c.le
      _ = 2 * (Real.sqrt μ / g) * R * |t - s| := by ring
  have hlip_fin : ∀ L ≥ max 1 L₀, ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ s ∈ Set.Icc (0 : ℝ) R,
      |bcsScalarEnergyFin L μ g (t : ℂ) / L ^ 3 - bcsScalarEnergyFin L μ g (s : ℂ) / L ^ 3| ≤
        K * |t - s| := by
    intro L hL t ht s hs
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
    have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
    have hdiff :
        bcsScalarEnergyFin L μ g (t : ℂ) / L ^ 3 - bcsScalarEnergyFin L μ g (s : ℂ) / L ^ 3 =
        (Real.sqrt μ / g) * (t ^ 2 - s ^ 2) +
          (∑ n ∈ shellFinset L μ,
            (Real.sqrt (|modeEnergy L μ n| ^ 2 + s ^ 2) -
              Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))) / L ^ 3 := by
      rw [bcsScalarEnergyFin_def, bcsScalarEnergyFin_def]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← sub_div, add_sub_add_comm, ← Finset.sum_sub_distrib]
      have hL_ne : L ≠ 0 := hL_pos.ne'; field_simp
      congr 2; refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hdiff]
    have h1 := hquad_lip t ht s hs
    have h2 : |(∑ n ∈ shellFinset L μ,
          (Real.sqrt (|modeEnergy L μ n| ^ 2 + s ^ 2) -
            Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))) / L ^ 3| ≤ N_u * |t - s| := by
      rw [abs_div, abs_of_pos hL3_pos, div_le_iff₀ hL3_pos]
      have hsum_le : |∑ n ∈ shellFinset L μ,
            (Real.sqrt (|modeEnergy L μ n| ^ 2 + s ^ 2) -
              Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))| ≤
          ((shellFinset L μ).card : ℝ) * |t - s| := by
        calc _ ≤ ∑ _n ∈ shellFinset L μ, |t - s| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun n _ ↦ by
                  rw [abs_sub_comm t s]; exact abs_sqrt_sq_add_sub_le _ s t)
          _ = ((shellFinset L μ).card : ℝ) * |t - s| := by simp
      have hcL := hcard L ((le_max_right _ _).trans hL)
      have : ((shellFinset L μ).card : ℝ) ≤ N_u * L ^ 3 := by
        dsimp only [N_u]
        have hvol_nn :
            0 ≤ MeasureTheory.volume.real (shellCont μ) * (2 * Real.pi)⁻¹ ^ 3 * L ^ 3 := by
          positivity
        nlinarith
      nlinarith [abs_nonneg (t - s)]
    exact (abs_add_le _ _).trans (by dsimp only [K]; nlinarith)
  have hlip_inf : ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ s ∈ Set.Icc (0 : ℝ) R,
      |bcsScalarEnergyInf μ g (t : ℂ) - bcsScalarEnergyInf μ g (s : ℂ)| ≤ K * |t - s| := by
    intro t ht s hs
    have hint_t : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
          (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
        (shellCont μ) := ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop)
    have hint_s : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
          (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
        (shellCont μ) := ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop)
    have hdiff : bcsScalarEnergyInf μ g (t : ℂ) - bcsScalarEnergyInf μ g (s : ℂ) =
        (Real.sqrt μ / g) * (t ^ 2 - s ^ 2) +
          ∫ p in shellCont μ,
            (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) -
              Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
      rw [bcsScalarEnergyInf_def, bcsScalarEnergyInf_def]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsub := MeasureTheory.integral_sub hint_t hint_s
      have hcongr : ∫ p in shellCont μ,
            ((|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 -
             (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2)) * (2 * Real.pi)⁻¹ ^ 3) =
          ∫ p in shellCont μ,
            (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) -
              Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ by ring
      linarith
    rw [hdiff]
    have h1 := hquad_lip t ht s hs
    have h2 : |∫ p in shellCont μ,
          (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) -
            Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) * (2 * Real.pi)⁻¹ ^ 3| ≤ N_u * |t - s| := by
      have hint_d : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
            (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) -
              Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) * (2 * Real.pi)⁻¹ ^ 3) (shellCont μ) :=
        ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop)
      have hmono := MeasureTheory.setIntegral_mono_on hint_d.norm
        (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne
          (C := |t - s| * (2 * Real.pi)⁻¹ ^ 3)) (measurableSet_shellCont μ) fun p _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3),
          abs_sub_comm t s]
        exact mul_le_mul_of_nonneg_right (abs_sqrt_sq_add_sub_le _ s t) (by positivity)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
      have hnonneg : 0 ≤ C * Real.sqrt μ * |t - s| := by positivity
      refine (MeasureTheory.abs_integral_le_integral_abs).trans (hmono.trans ?_)
      dsimp only [N_u]; nlinarith
    exact (abs_add_le _ _).trans (by dsimp only [K]; nlinarith)
  set δ : ℝ := ε / (3 * K); have hδ : 0 < δ := by positivity
  let M : ℕ := Nat.ceil (R / δ) + 1
  let grid : ℕ → ℝ := fun k ↦ min R ((k : ℝ) * δ)
  have hall : ∀ᶠ L : ℝ in Filter.atTop, ∀ k ∈ Finset.range (M + 1),
      |bcsScalarEnergyFin L μ g (grid k : ℂ) / L ^ 3 - bcsScalarEnergyInf μ g (grid k : ℂ)| <
        ε / 3 := by
    rw [Filter.eventually_all_finset]; intro k _
    exact Metric.tendsto_nhds.mp (tendsto_bcsScalarEnergyFin_div_cube hμ hg (grid k)) (ε / 3)
      (by positivity)
  rcases Filter.eventually_atTop.mp (hall.and (Filter.eventually_ge_atTop (max 1 L₀))) with
    ⟨L₁, hL₁⟩
  refine ⟨L₁, (le_max_left _ _).trans (hL₁ L₁ le_rfl).2, fun L hL t ht ↦ ?_⟩
  rcases hL₁ L hL with ⟨hgrid, hL_ge⟩
  let k : ℕ := Nat.floor (t / δ)
  have hk_lt : k < M + 1 := by
    have h1 : (k : ℝ) ≤ R / δ := (Nat.floor_le (div_nonneg ht.1 hδ.le)).trans
      (div_le_div_of_nonneg_right ht.2 hδ.le)
    have h2 : R / δ ≤ (Nat.ceil (R / δ) : ℝ) := Nat.le_ceil _
    have : (k : ℝ) < (M + 1 : ℕ) := by dsimp only [M]; push_cast; linarith
    exact_mod_cast this
  have hgk_mem : grid k ∈ Set.Icc (0 : ℝ) R :=
    ⟨le_min (ht.1.trans ht.2) (by positivity), min_le_left _ _⟩
  have hdist_g : |t - grid k| ≤ δ := by
    have hk_le : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht.1 hδ.le))
    have ht_lt : t < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have hgk_eq : grid k = (k : ℝ) * δ := min_eq_right (hk_le.trans ht.2)
    rw [hgk_eq, abs_of_nonneg (by linarith)]; linarith
  have h1 := hlip_fin L hL_ge t ht (grid k) hgk_mem
  have h2 := hgrid k (Finset.mem_range.mpr hk_lt)
  have h3 := hlip_inf t ht (grid k) hgk_mem
  have hKδ : K * |t - grid k| ≤ ε / 3 := by
    calc K * |t - grid k| ≤ K * δ := mul_le_mul_of_nonneg_left hdist_g hK.le
      _ = ε / 3 := by dsimp only [δ]; field_simp
  have htri : |bcsScalarEnergyFin L μ g (t : ℂ) / L ^ 3 - bcsScalarEnergyInf μ g (t : ℂ)| ≤
      |bcsScalarEnergyFin L μ g (t : ℂ) / L ^ 3 - bcsScalarEnergyFin L μ g (grid k : ℂ) / L ^ 3| +
      |bcsScalarEnergyFin L μ g (grid k : ℂ) / L ^ 3 - bcsScalarEnergyInf μ g (grid k : ℂ)| +
      |bcsScalarEnergyInf μ g (t : ℂ) - bcsScalarEnergyInf μ g (grid k : ℂ)| := by
    have := abs_sub_le (bcsScalarEnergyFin L μ g (t : ℂ) / L ^ 3)
      (bcsScalarEnergyFin L μ g (grid k : ℂ) / L ^ 3) (bcsScalarEnergyInf μ g (t : ℂ))
    have := abs_sub_le (bcsScalarEnergyFin L μ g (grid k : ℂ) / L ^ 3)
      (bcsScalarEnergyInf μ g (grid k : ℂ)) (bcsScalarEnergyInf μ g (t : ℂ))
    rw [abs_sub_comm (bcsScalarEnergyInf μ g (grid k : ℂ))] at this; linarith
  linarith

private lemma gapFin_le_of_min {L μ g C Δ : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    (hcard : ((shellFinset L μ).card : ℝ) ≤ C * Real.sqrt μ * L ^ 3)
    (hΔ_nonneg : 0 ≤ Δ) (hΔ_min : bcsScalarEnergyFin L μ g (Δ : ℂ) = bcsMinEnergyFin L μ g) :
    Δ ≤ max 1 ((C * Real.sqrt μ + 1) / (Real.sqrt μ / g)) := by
  by_contra hgt; push Not at hgt
  set c_inf : ℝ := Real.sqrt μ / g; have hc_inf : 0 < c_inf := by positivity
  have h0 : bcsScalarEnergyFin L μ g (Δ : ℂ) ≤ 0 :=
    hΔ_min.trans_le ((csInf_le (bddBelow_range_bcsScalarEnergyFin hL hμ hg) ⟨0, rfl⟩).trans_eq
      (bcsScalarEnergyFin_zero L μ g))
  have hquad := bcsScalarEnergyFin_lower_quad (L := L) hμ hg (Δ : ℂ)
  simp only [Complex.norm_real, Real.norm_of_nonneg hΔ_nonneg] at hquad
  have hc_eq : Real.sqrt μ * L ^ 3 / g = c_inf * L ^ 3 := by dsimp only [c_inf]; ring
  have hpos := quad_sub_linear_pos hc_inf ((le_max_left _ _).trans_lt hgt)
    ((le_max_right _ _).trans_lt hgt)
  have hL3_pos : 0 < L ^ 3 := pow_pos hL 3; have hΔ_pos : 0 < Δ := lt_trans (by positivity) hgt
  have hfac : c_inf * L ^ 3 * Δ ^ 2 - C * Real.sqrt μ * L ^ 3 * Δ =
      L ^ 3 * (c_inf * Δ ^ 2 - C * Real.sqrt μ * Δ) := by ring
  rw [hc_eq] at hquad; nlinarith

/-- Thermodynamic limit of the minimum BCS energy per unit volume (`eq:thermodynamic-limit`). -/
theorem tendsto_bcsMinEnergyFin_div_cube {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    Filter.Tendsto (fun L : ℝ ↦ bcsMinEnergyFin L μ g / L ^ 3)
      Filter.atTop (nhds (bcsMinEnergyInf μ g)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases shellFinset_card_le hμ with ⟨C, _, L₀, hL₀, hcard⟩
  rcases exists_gapInf hμ hg with ⟨Δ_inf, _, hΔ_inf_min, _⟩
  set R_u : ℝ := max 1 ((C * Real.sqrt μ + 1) / (Real.sqrt μ / g))
  have hR_u : 0 < R_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases uniform_tendsto_bcsScalarEnergyFin_div_cube hμ hg hR_u (ε := ε / 2) (by positivity) with
    ⟨L₁, _, hunif⟩
  rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (tendsto_bcsScalarEnergyFin_div_cube hμ hg Δ_inf) (ε / 2) (by positivity)) with ⟨L₂, hL₂⟩
  refine ⟨max (max L₀ L₁) L₂, fun L hL ↦ ?_⟩
  have hL_ge0 : L₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL_ge1 : L₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL_ge2 : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀ hL_ge0; have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · rcases exists_gapFin hL_pos hμ hg with ⟨Δ_L, hΔ_L_nonneg, hΔ_L_min⟩
    have hu := abs_lt.mp (hunif L hL_ge1 Δ_L ⟨hΔ_L_nonneg,
      gapFin_le_of_min hL_pos hμ hg (hcard L hL_ge0) hΔ_L_nonneg hΔ_L_min⟩)
    have hmin_le : bcsMinEnergyInf μ g ≤ bcsScalarEnergyInf μ g (Δ_L : ℂ) :=
      csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(Δ_L : ℂ), rfl⟩
    rw [← hΔ_L_min]; linarith
  · have h1 : bcsMinEnergyFin L μ g / L ^ 3 ≤ bcsScalarEnergyFin L μ g (Δ_inf : ℂ) / L ^ 3 :=
      div_le_div_of_nonneg_right
        (csInf_le (bddBelow_range_bcsScalarEnergyFin hL_pos hμ hg) ⟨(Δ_inf : ℂ), rfl⟩) hL3_pos.le
    have h3 := hL₂ L hL_ge2; rw [Real.dist_eq, hΔ_inf_min, abs_lt] at h3; linarith

/-- Positivity of $\Delta_{L,\mu}$, discrete gap equation, and phase classification of finite-volume
minimizers (`prop:scalar-reduction`, `eq:form-finite-minimizers`) for large $L$. -/
theorem gapFin_pos_and_eq_of_large_L {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    ∃ L₀ > 0, ∀ L ≥ L₀, ∀ Δ₀ : ℝ, 0 ≤ Δ₀ →
      bcsScalarEnergyFin L μ g (Δ₀ : ℂ) = bcsMinEnergyFin L μ g →
        0 < Δ₀ ∧
        1 = (g / (2 * Real.sqrt μ * L ^ 3)) *
          ∑ n ∈ shellFinset L μ, (Real.sqrt (|modeEnergy L μ n| ^ 2 + Δ₀ ^ 2))⁻¹ ∧
        ∀ γ α, IsAdmissibleDensityFin L μ γ α →
          bcsFunctionalFin L μ g γ α = bcsMinEnergyFin L μ g →
          ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ n ∈ shellFinset L μ,
            γ n = optGamma (modeEnergy L μ n) (Δ₀ : ℂ) ∧
            α n = Complex.exp ((θ : ℂ) * Complex.I) *
              optAlpha (modeEnergy L μ n) (Δ₀ : ℂ) := by
  have hlim := (tendsto_bcsMinEnergyFin_div_cube hμ hg).eventually
    (gt_mem_nhds (bcsMinEnergyInf_lt_zero hμ hg))
  rcases Filter.eventually_atTop.mp (hlim.and (Filter.eventually_ge_atTop 1)) with ⟨L₀, hL₀⟩
  refine ⟨L₀, lt_of_lt_of_le zero_lt_one (hL₀ L₀ le_rfl).2, fun L hL Δ₀ hΔ₀_nonneg hΔ₀_min ↦ ?_⟩
  rcases hL₀ L hL with ⟨hmin_div_neg, hL_ge1⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hmin_neg : bcsMinEnergyFin L μ g < 0 := by
    have hL3 : 0 < L ^ 3 := pow_pos hL_pos 3
    exact (div_neg_iff.mp hmin_div_neg).resolve_left (fun h ↦ by linarith) |>.1
  have hpos_and_gap : ∀ t : ℝ, 0 ≤ t →
      bcsScalarEnergyFin L μ g (t : ℂ) = bcsMinEnergyFin L μ g →
      0 < t ∧ 1 = (g / (2 * Real.sqrt μ * L ^ 3)) *
        ∑ n ∈ shellFinset L μ, (Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))⁻¹ := by
    intro t ht_nonneg ht_min
    have ht_pos : 0 < t := by
      refine lt_of_le_of_ne ht_nonneg ?_; rintro rfl
      rw [Complex.ofReal_zero, bcsScalarEnergyFin_zero] at ht_min; linarith
    refine ⟨ht_pos, ?_⟩
    let f : ℝ → ℝ := fun s ↦ bcsScalarEnergyFin L μ g (s : ℂ)
    have hloc : IsLocalMin f t := Filter.Eventually.of_forall fun s ↦ by
      dsimp only [f]
      rw [ht_min]; exact csInf_le (bddBelow_range_bcsScalarEnergyFin hL_pos hμ hg) ⟨(s : ℂ), rfl⟩
    have hd_sum : HasDerivAt
        (fun s : ℝ ↦ ∑ n ∈ shellFinset L μ,
          (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + s ^ 2)))
        (∑ n ∈ shellFinset L μ, (-(t / Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2)))) t := by
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      have h1 : HasDerivAt (fun s : ℝ ↦ |modeEnergy L μ n| ^ 2 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (|modeEnergy L μ n| ^ 2)
      convert (h1.sqrt (by positivity)).const_sub (|modeEnergy L μ n|) using 1
      have hsr_ne : Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2) ≠ 0 := by positivity
      field_simp
    have hd_f : HasDerivAt f
        (2 * (Real.sqrt μ * L ^ 3 / g) * t -
          t * ∑ n ∈ shellFinset L μ, (Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt μ * L ^ 3 / g) * s ^ 2)
          (2 * (Real.sqrt μ * L ^ 3 / g) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (Real.sqrt μ * L ^ 3 / g) using 1; ring
      have hpull : (∑ n ∈ shellFinset L μ, (-(t / Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2)))) =
          -(t * ∑ n ∈ shellFinset L μ, (Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))⁻¹) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      convert h1.add hd_sum using 1
      · ext s; dsimp only [f]; rw [bcsScalarEnergyFin_def]
        simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · rw [hpull]; ring
    have hzero := hloc.hasDerivAt_eq_zero hd_f
    have hfact : t * (2 * (Real.sqrt μ * L ^ 3 / g) -
        ∑ n ∈ shellFinset L μ, (Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))⁻¹) = 0 := by linarith
    have h2 : 2 * (Real.sqrt μ * L ^ 3 / g) =
        ∑ n ∈ shellFinset L μ, (Real.sqrt (|modeEnergy L μ n| ^ 2 + t ^ 2))⁻¹ := by
      rcases mul_eq_zero.mp hfact with h0 | h0
      · exact absurd h0 ht_pos.ne'
      · linarith
    have hg_ne : g ≠ 0 := hg.ne'; have hμ_ne : Real.sqrt μ ≠ 0 := by positivity
    have hL_ne : L ≠ 0 := hL_pos.ne'
    field_simp at h2 ⊢; linarith
  rcases hpos_and_gap Δ₀ hΔ₀_nonneg hΔ₀_min with ⟨hΔ₀_pos, hgap₀⟩
  refine ⟨hΔ₀_pos, hgap₀, fun γ α hadm hmin_fun ↦ ?_⟩
  set Δ_v : ℂ := ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) * ∑ n ∈ shellFinset L μ, α n
  have heq := bcsFunctionalFin_add_sq_of_pointwise hL_pos hμ hg γ α Δ_v
  simp only [Δ_v, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at heq
  have hle_sc : bcsScalarEnergyFin L μ g Δ_v ≤ bcsFunctionalFin L μ g γ α := by
    rw [bcsScalarEnergyFin_def, heq]
    refine add_le_add_right (Finset.sum_le_sum fun n hn ↦ ?_) _
    rw [sq_abs]; exact pointwise_bcs_lower_bound (modeEnergy L μ n) Δ_v (hadm n hn).1 (hadm n hn).2
  have hge_sc : bcsMinEnergyFin L μ g ≤ bcsScalarEnergyFin L μ g Δ_v :=
    csInf_le (bddBelow_range_bcsScalarEnergyFin hL_pos hμ hg) ⟨Δ_v, rfl⟩
  have hsc_eq : bcsScalarEnergyFin L μ g Δ_v = bcsMinEnergyFin L μ g := by linarith
  rcases hpos_and_gap ‖Δ_v‖ (norm_nonneg Δ_v) (by rw [bcsScalarEnergyFin_norm, hsc_eq]) with
    ⟨hΔv_pos, hgap_v⟩
  have hΔv_ne : Δ_v ≠ 0 := norm_ne_zero_iff.mp hΔv_pos.ne'
  have hnorm_eq : ‖Δ_v‖ = Δ₀ := by
    by_contra hne
    have hne_sh : (shellFinset L μ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      rw [hemp, Finset.sum_empty, mul_zero] at hgap₀; norm_num at hgap₀
    have hc_pos : 0 < g / (2 * Real.sqrt μ * L ^ 3) := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_sh fun n _ ↦
        inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_lt_sqrt (by positivity) (by nlinarith :
            |modeEnergy L μ n| ^ 2 + ‖Δ_v‖ ^ 2 < |modeEnergy L μ n| ^ 2 + Δ₀ ^ 2))
      nlinarith
    · have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_sh fun n _ ↦
        inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_lt_sqrt (by positivity) (by nlinarith :
            |modeEnergy L μ n| ^ 2 + Δ₀ ^ 2 < |modeEnergy L μ n| ^ 2 + ‖Δ_v‖ ^ 2))
      nlinarith
  have hsum_eq : ∑ n ∈ shellFinset L μ,
      (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖Δ_v‖ ^ 2)) =
      ∑ n ∈ shellFinset L μ,
        (2 * modeEnergy L μ n * (γ n - if modeEnergy L μ n < 0 then 1 else 0) -
          2 * RCLike.re (star Δ_v * α n)) := by
    have : bcsScalarEnergyFin L μ g Δ_v = bcsFunctionalFin L μ g γ α := hsc_eq.trans hmin_fun.symm
    rw [bcsScalarEnergyFin_def, heq] at this; linarith
  have hpt_all := (Finset.sum_eq_sum_iff_of_le fun n hn ↦ by
    rw [sq_abs]
    exact pointwise_bcs_lower_bound (modeEnergy L μ n) Δ_v (hadm n hn).1 (hadm n hn).2).mp hsum_eq
  let θ₀ := Complex.arg Δ_v; let θ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    have h1 := Complex.neg_pi_lt_arg Δ_v; have h2 := Complex.arg_le_pi Δ_v
    dsimp only [θ, θ₀]; split_ifs with h <;> constructor <;> linarith [Real.pi_pos]
  have hΔv_polar : Δ_v = Complex.exp ((θ : ℂ) * Complex.I) * (Δ₀ : ℂ) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I Δ_v; rw [hnorm_eq] at hpol
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      dsimp only [θ, θ₀]; split_ifs
      · rfl
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, ← hpol]; ring
  refine ⟨θ, hθ_mem, fun n hn ↦ ?_⟩
  rcases eq_optGamma_optAlpha_of_pointwise_eq hΔv_ne (hadm n hn).1 (hadm n hn).2
    (by simpa only [sq_abs] using hpt_all n hn) with ⟨hγn, hαn⟩
  refine ⟨?_, ?_⟩
  · rw [hγn, optGamma_of_ne_zero hΔv_ne,
      optGamma_of_ne_zero (Complex.ofReal_ne_zero.mpr hΔ₀_pos.ne'),
      hnorm_eq, Complex.norm_real, Real.norm_of_nonneg hΔ₀_pos.le]
  · rw [hαn, optAlpha_def, optAlpha_def, hnorm_eq, hΔv_polar, Complex.norm_real,
      Real.norm_of_nonneg hΔ₀_pos.le]
    ring

/-- Convergence of finite-volume BCS gaps $\Delta_{L,\mu} \to \Delta_\mu$ as $L \to \infty$
(`prop:scalar-reduction`). -/
theorem tendsto_gapFin {μ g L₀ : ℝ} (hμ : 1 < μ) (hg : 0 < g) {Δ_fin : ℝ → ℝ}
    (hΔ_nonneg : ∀ L, 0 ≤ Δ_fin L)
    (hΔ_min : ∀ L ≥ L₀, bcsScalarEnergyFin L μ g (Δ_fin L : ℂ) = bcsMinEnergyFin L μ g)
    {Δ_inf : ℝ} (hΔ_inf_pos : 0 < Δ_inf)
    (hΔ_inf_min : bcsScalarEnergyInf μ g (Δ_inf : ℂ) = bcsMinEnergyInf μ g) :
    Filter.Tendsto Δ_fin Filter.atTop (nhds Δ_inf) := by
  let f : ℝ → ℝ := fun t ↦ bcsScalarEnergyInf μ g (t : ℂ)
  have hf_cont : Continuous f := continuous_bcsScalarEnergyInf_ofReal μ g
  have hloc : IsLocalMin f Δ_inf := Filter.Eventually.of_forall fun t ↦ by
    change bcsScalarEnergyInf μ g (Δ_inf : ℂ) ≤ bcsScalarEnergyInf μ g (t : ℂ)
    rw [hΔ_inf_min]; exact csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(t : ℂ), rfl⟩
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_bcsScalarEnergyInf hμ hg hΔ_inf_pos)
  have hgap_inf : 2 * (Real.sqrt μ / g) =
      ∫ p in shellCont μ,
        (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ_inf ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    have hfact : Δ_inf * (2 * (Real.sqrt μ / g) - ∫ p in shellCont μ,
        (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ_inf ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h0 | h0
    · exact absurd h0 hΔ_inf_pos.ne'
    · linarith
  have hI_strictAnti : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      ∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₂ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 <
        ∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₁ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    intro t₁ t₂ ht₁ hlt
    have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
    let g₁ : Momentum3 → ℝ :=
      fun p ↦ (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₁ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3
    let g₂ : Momentum3 → ℝ :=
      fun p ↦ (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₂ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3
    have hg₁ : MeasureTheory.IntegrableOn g₁ (shellCont μ) :=
      ContinuousOn.integrableOn_compact (isCompact_shellCont μ)
        (((Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
          fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity))).mul continuous_const).continuousOn
    have hg₂ : MeasureTheory.IntegrableOn g₂ (shellCont μ) :=
      ContinuousOn.integrableOn_compact (isCompact_shellCont μ)
        (((Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
          fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity))).mul continuous_const).continuousOn
    let x₀ : Momentum3 := Real.sqrt μ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = Real.sqrt μ := by
      simp [x₀, norm_smul, PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg μ)]
    have hdiff_pos : 0 < g₁ x₀ - g₂ x₀ := by
      dsimp only [g₁, g₂]; rw [sub_pos]
      refine mul_lt_mul_of_pos_right (inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))) (by positivity)
    have hcont_diff : Continuous (fun p ↦ g₁ p - g₂ p) :=
      (((Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
        fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity))).mul continuous_const).sub
        (((Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
          fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity))).mul continuous_const)
    rcases Metric.continuousAt_iff.mp hcont_diff.continuousAt ((g₁ x₀ - g₂ x₀) / 2)
      (by positivity) with ⟨r₁, hr₁, hr₁_mem⟩
    set r : ℝ := min r₁ (1 / (4 * Real.sqrt μ))
    have hr : 0 < r := lt_min hr₁ (by positivity)
    have hb_sub : Metric.ball x₀ r ⊆ shellCont μ := by
      intro p hp; rw [mem_ball_iff_norm] at hp; rw [mem_shellCont_iff, abs_le]
      have h1 : ‖p - x₀‖ < 1 / (4 * Real.sqrt μ) := lt_of_lt_of_le hp (min_le_right _ _)
      have h2 : |‖p‖ - Real.sqrt μ| < 1 / (4 * Real.sqrt μ) := by
        rw [← hx₀_norm] at h1 ⊢; exact (abs_norm_sub_norm_le p x₀).trans_lt h1
      have h3 : ‖p‖ + Real.sqrt μ ≤ 3 * Real.sqrt μ := by
        have : 1 / (4 * Real.sqrt μ) ≤ Real.sqrt μ := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
        linarith [(abs_lt.mp h2).2]
      have h4 : ‖p‖ ^ 2 - μ = (‖p‖ - Real.sqrt μ) * (‖p‖ + Real.sqrt μ) := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
      have hprod1 : (1 / (4 * Real.sqrt μ)) * (3 * Real.sqrt μ) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        linarith [Real.sqrt_pos.mpr (by linarith : 0 < μ)]
      have hb1 := (abs_lt.mp h2).1; have hb2 := (abs_lt.mp h2).2
      constructor <;> [nlinarith [norm_nonneg p, Real.sqrt_nonneg μ];
        (rw [h4]; nlinarith [norm_nonneg p, Real.sqrt_nonneg μ])]
    have hsplit := MeasureTheory.setIntegral_union disjoint_sdiff_self_left
      measurableSet_ball ((hg₁.sub hg₂).mono_set Set.sdiff_subset) ((hg₁.sub hg₂).mono_set hb_sub)
    rw [Set.sdiff_union_of_subset hb_sub] at hsplit
    have hnonneg_rest : 0 ≤ ∫ p in shellCont μ \ Metric.ball x₀ r, (g₁ - g₂) p := by
      refine MeasureTheory.setIntegral_nonneg ((measurableSet_shellCont μ).diff measurableSet_ball)
        fun p _ ↦ sub_nonneg.mpr ?_
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith))) (by positivity)
    have hpos_ball : 0 < ∫ p in Metric.ball x₀ r, (g₁ - g₂) p := by
      have hmono := MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const
          (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x₀) (r := r)).ne
          (C := (g₁ x₀ - g₂ x₀) / 2))
        ((hg₁.sub hg₂).mono_set hb_sub) measurableSet_ball fun p hp ↦ ?_
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real] at hmono
        have hvol := ENNReal.toReal_pos
          ((Metric.isOpen_ball (x := x₀) (ε := r)).measure_pos _
            (Metric.nonempty_ball.mpr hr)).ne'
          (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x₀) (r := r)).ne
        nlinarith
      · have hp1 := hr₁_mem ((mem_ball_iff_norm.mp hp).trans_le (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at hp1; change (g₁ x₀ - g₂ x₀) / 2 ≤ g₁ p - g₂ p; linarith
    change ∫ p in shellCont μ, (g₁ p - g₂ p) = _ at hsplit
    rw [MeasureTheory.integral_sub hg₁ hg₂] at hsplit; linarith
  have hf_anti : StrictAntiOn f (Set.Icc 0 Δ_inf) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Δ_inf) hf_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    rw [(hasDerivAt_bcsScalarEnergyInf hμ hg ht.1).deriv]
    have hlt := hI_strictAnti t Δ_inf ht.1 ht.2; nlinarith [ht.1]
  have hf_mono : StrictMonoOn f (Set.Ici Δ_inf) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici Δ_inf) hf_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hasDerivAt_bcsScalarEnergyInf hμ hg (lt_trans hΔ_inf_pos ht)).deriv]
    have hlt := hI_strictAnti Δ_inf t hΔ_inf_pos ht; nlinarith [ht]
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' : ℝ := min ε (Δ_inf / 2); have hε' : 0 < ε' := by positivity
  set δ_gap : ℝ := min (f (Δ_inf - ε') - f Δ_inf) (f (Δ_inf + ε') - f Δ_inf)
  have hδ_gap : 0 < δ_gap := lt_min
    (sub_pos.mpr (hf_anti ⟨by linarith [min_le_right ε (Δ_inf / 2)], by linarith⟩
      ⟨hΔ_inf_pos.le, le_rfl⟩ (by linarith)))
    (sub_pos.mpr (hf_mono le_rfl (by simp only [Set.mem_Ici]; linarith) (by linarith)))
  rcases shellFinset_card_le hμ with ⟨C, _, L₁, hL₁, hcard⟩
  set R_u : ℝ := max 1 ((C * Real.sqrt μ + 1) / (Real.sqrt μ / g))
  have hR_u : 0 < R_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases uniform_tendsto_bcsScalarEnergyFin_div_cube hμ hg hR_u
      (ε := δ_gap / 3) (by positivity) with ⟨L₂, _, hunif⟩
  rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (tendsto_bcsMinEnergyFin_div_cube hμ hg) (δ_gap / 3) (by positivity)) with ⟨L₃, hL₃⟩
  refine ⟨max (max (max L₀ L₁) L₂) L₃, fun L hL ↦ ?_⟩
  have hL_ge0 : L₀ ≤ L :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_ge1 : L₁ ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_ge2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL_ge3 : L₃ ≤ L := (le_max_right _ _).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le hL₁ hL_ge1
  have hu := abs_lt.mp (hunif L hL_ge2 (Δ_fin L) ⟨hΔ_nonneg L,
    gapFin_le_of_min hL_pos hμ hg (hcard L hL_ge1) (hΔ_nonneg L) (hΔ_min L hL_ge0)⟩)
  have hm := abs_lt.mp (by simpa [Real.dist_eq] using hL₃ L hL_ge3)
  have hf_lt : f (Δ_fin L) < f Δ_inf + δ_gap := by
    have hmin_eq :
        bcsScalarEnergyFin L μ g (Δ_fin L : ℂ) / L ^ 3 = bcsMinEnergyFin L μ g / L ^ 3 := by
      rw [hΔ_min L hL_ge0]
    dsimp only [f]; linarith [hΔ_inf_min]
  rw [Real.dist_eq]
  refine lt_of_lt_of_le ?_ (min_le_left ε (Δ_inf / 2))
  by_contra hfar; push Not at hfar
  rcases le_or_gt (Δ_fin L) Δ_inf with hle | hgt
  · have hle' : Δ_fin L ≤ Δ_inf - ε' := by rw [abs_of_nonpos (by linarith)] at hfar; linarith
    have hge : f (Δ_inf - ε') ≤ f (Δ_fin L) :=
      hf_anti.antitoneOn ⟨hΔ_nonneg L, hle⟩
        ⟨by linarith [min_le_right ε (Δ_inf / 2)], by linarith⟩ hle'
    have : f (Δ_inf - ε') - f Δ_inf ≥ δ_gap := min_le_left _ _; linarith
  · have hge' : Δ_inf + ε' ≤ Δ_fin L := by rw [abs_of_pos (by linarith)] at hfar; linarith
    have hge : f (Δ_inf + ε') ≤ f (Δ_fin L) :=
      hf_mono.monotoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; linarith) hge'
    have : f (Δ_inf + ε') - f Δ_inf ≥ δ_gap := min_le_right _ _; linarith

end Papers.arxiv_2609_04060
