module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01420.TreeExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Protocol Diameters and Second-Order Diameter Asymptotics

Formalizes Section 8.1 (`\label{sec:bounds}`, lines 592–641) and Appendix E.1 (lines 1469–1526)
of Ratan Bahadur Thapa, "Local Second-Order Bounds for Aggregation-Order Variation in Density
Fusion" (`arXiv:2608.01420`). Context propagation, rotation upper bounds, lower bounds, and
scalar calibration live in `StabilityBounds.lean` and `ScalarCalibration.lean`.

## Main declarations

- `rootSecondCoeff`, `protocolAod`, `protocolAodQoI`, `secondOrderCoeffDiam`,
  `secondOrderQoIDiam`, `qoiSeminorm`: root second-order density coefficient `B_T`,
  protocol-specific density-level and quantity-of-interest diameters `AOD_{f,w}^𝒰`,
  `AOD_{f,w,QoI}^𝒰`, second-order coefficient diameters `Δ_2^𝒰`, `Δ_{2,QoI}^𝒰`, and the
  quantity-of-interest seminorm `‖·‖_{QoI}`.
- `finite_treeN`, `qoiSeminorm_smul`, `qoiSeminorm_add_pInfBounded`, `qoiSeminorm_le_pInfNorm`:
  finiteness of `TreeN n` and local-chart seminorm properties of `‖·‖_{QoI}`.
- `prop_diameter_asymptotic_density`, `prop_diameter_asymptotic_qoi`,
  `prop_diameter_asymptotic`, `prop_diameter_asymptotic_tvDist`: `ε^2` asymptotic expansions of
  `AOD_{f,w}^𝒰` and `AOD_{f,w,QoI}^𝒰`.

## Source correspondence

- Section 8 setup & diameters (lines 598–625): `rootSecondCoeff`, `protocolAod`,
  `protocolAodQoI`, `secondOrderCoeffDiam`, `secondOrderQoIDiam`, `qoiSeminorm`, `finite_treeN`.
- `\label{prop:diameter-asymptotic}` (lines 629–641, 1472–1526):
  `prop_diameter_asymptotic_density`, `prop_diameter_asymptotic_qoi`, `prop_diameter_asymptotic`,
  `prop_diameter_asymptotic_tvDist`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics BinaryTree

public section

/-! ### Protocol-Specific and Second-Order Coefficient Diameters (Lines 598–625) -/

/-- Root second-order density coefficient `B_T` of an `n`-leaf ordered tree `T : TreeN n`. -/
@[expose] noncomputable def rootSecondCoeff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) {n : ℕ} (T : TreeN n)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) : Ω → ℝ :=
  subtreeSecondCoeff μ f p T.1 (fun i ↦ G (Fin.cast T.2 i))
    (fun i ↦ h (Fin.cast T.2 i)) (fun i ↦ B (Fin.cast T.2 i))

theorem rootSecondCoeff_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) {n : ℕ} (T : TreeN n)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) :
    rootSecondCoeff μ f p T G h B =
      subtreeSecondCoeff μ f p T.1 (fun i ↦ G (Fin.cast T.2 i))
        (fun i ↦ h (Fin.cast T.2 i)) (fun i ↦ B (Fin.cast T.2 i)) := rfl

@[simp] theorem rootSecondCoeff_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) {n : ℕ} (T : TreeN n)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (ω : Ω) :
    rootSecondCoeff μ f p T G h B ω =
      subtreeSecondCoeff μ f p T.1 (fun i ↦ G (Fin.cast T.2 i))
        (fun i ↦ h (Fin.cast T.2 i)) (fun i ↦ B (Fin.cast T.2 i)) ω := rfl

/-- Protocol-specific density-level aggregation-order variation diameter
`AOD_{f,w}^𝒰(p_1^ε, ..., p_n^ε) = sup_{T, T' ∈ 𝒰} d(F_{T,w}^ε, F_{T',w}^ε)`
(Section 8, lines 598–602). -/
noncomputable def protocolAod {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (fam : Fin n → ℝ → Ω → ℝ)
    (U : Set (TreeN n)) (ε : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ T ∈ U, ∃ T' ∈ U,
    r = d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) }

theorem protocolAod_def {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (fam : Fin n → ℝ → Ω → ℝ)
    (U : Set (TreeN n)) (ε : ℝ) :
    protocolAod d μ f G fam U ε =
      sSup { r : ℝ | ∃ T ∈ U, ∃ T' ∈ U,
        r = d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) } := by
  unfold protocolAod; rfl

/-- Protocol-specific quantity-of-interest aggregation-order variation diameter
`AOD_{f,w,QoI}^𝒰(p_1^ε, ..., p_n^ε) =`
`sup_{φ ∈ QoI} sup_{T, T' ∈ 𝒰} |∫ φ (F_{T,w}^ε - F_{T',w}^ε) dμ|` (Section 8, lines 603–608). -/
noncomputable def protocolAodQoI {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) {n : ℕ} (G : Fin n → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (QoI : Set (Ω → ℝ))
    (U : Set (TreeN n)) (ε : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ φ ∈ QoI, ∃ T ∈ U, ∃ T' ∈ U,
    r = |∫ ω, φ ω * (protocolOutput μ f T G fam ε ω - protocolOutput μ f T' G fam ε ω) ∂μ| }

theorem protocolAodQoI_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) {n : ℕ} (G : Fin n → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (QoI : Set (Ω → ℝ))
    (U : Set (TreeN n)) (ε : ℝ) :
    protocolAodQoI μ f G fam QoI U ε =
      sSup { r : ℝ | ∃ φ ∈ QoI, ∃ T ∈ U, ∃ T' ∈ U,
        r = |∫ ω, φ ω * (protocolOutput μ f T G fam ε ω -
          protocolOutput μ f T' G fam ε ω) ∂μ| } := by
  unfold protocolAodQoI; rfl

/-- Second-order coefficient diameter `Δ_2^𝒰 = sup_{T, T' ∈ 𝒰} ‖B_T - B_{T'}‖`
(Section 8, lines 612–619). -/
noncomputable def secondOrderCoeffDiam {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (U : Set (TreeN n)) : ℝ :=
  sSup { r : ℝ | ∃ T ∈ U, ∃ T' ∈ U,
    r = normCoeff (fun ω ↦ rootSecondCoeff μ f p T G h B ω - rootSecondCoeff μ f p T' G h B ω) }

theorem secondOrderCoeffDiam_def {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (U : Set (TreeN n)) :
    secondOrderCoeffDiam normCoeff μ f p G h B U =
      sSup { r : ℝ | ∃ T ∈ U, ∃ T' ∈ U,
        r = normCoeff (fun ω ↦
          rootSecondCoeff μ f p T G h B ω - rootSecondCoeff μ f p T' G h B ω) } := by
  unfold secondOrderCoeffDiam; rfl

/-- Functional second-order coefficient diameter
`Δ_{2,QoI}^𝒰 = sup_{φ ∈ QoI} sup_{T, T' ∈ 𝒰} |∫ φ (B_T - B_{T'}) dμ|`
(Section 8, lines 620–625). -/
noncomputable def secondOrderQoIDiam {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (QoI : Set (Ω → ℝ)) (U : Set (TreeN n)) : ℝ :=
  sSup { r : ℝ | ∃ φ ∈ QoI, ∃ T ∈ U, ∃ T' ∈ U,
    r = |∫ ω, φ ω * (rootSecondCoeff μ f p T G h B ω - rootSecondCoeff μ f p T' G h B ω) ∂μ| }

theorem secondOrderQoIDiam_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (QoI : Set (Ω → ℝ)) (U : Set (TreeN n)) :
    secondOrderQoIDiam μ f p G h B QoI U =
      sSup { r : ℝ | ∃ φ ∈ QoI, ∃ T ∈ U, ∃ T' ∈ U,
        r = |∫ ω, φ ω * (rootSecondCoeff μ f p T G h B ω -
          rootSecondCoeff μ f p T' G h B ω) ∂μ| } := by
  unfold secondOrderQoIDiam; rfl

/-- Quantity-of-interest seminorm `‖g‖_{QoI} = sup_{φ ∈ QoI} |∫ φ g dμ|`
(Appendix E.1, lines 1497–1499). -/
noncomputable def qoiSeminorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (QoI : Set (Ω → ℝ)) (g : Ω → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * g ω ∂μ| }

theorem qoiSeminorm_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (QoI : Set (Ω → ℝ)) (g : Ω → ℝ) :
    qoiSeminorm μ QoI g = sSup { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * g ω ∂μ| } := by
  unfold qoiSeminorm; rfl

/-- For each `n : ℕ`, the subtype `TreeN n` of full ordered binary trees with `n` leaves is
finite (Section 8, lines 612–625). -/
theorem finite_treeN (n : ℕ) : Finite (TreeN n) := by
  have hsub : {T : BinaryTree Unit | T.numLeaves = n}.Finite := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hemp : {T : BinaryTree Unit | T.numLeaves = 0} = ∅ := by
          ext T; simp [Nat.ne_of_gt (BinaryTree.numLeaves_pos T)]
        rw [hemp]; exact Set.finite_empty
      · have hs : {T : BinaryTree Unit | T.numLeaves = n} ⊆
            ({BinaryTree.nil} : Set (BinaryTree Unit)) ∪
              ⋃ a ∈ Finset.Ico 1 n,
                (fun p : BinaryTree Unit × BinaryTree Unit ↦ BinaryTree.node () p.1 p.2) ''
                  ({l : BinaryTree Unit | l.numLeaves = a} ×ˢ
                    {r : BinaryTree Unit | r.numLeaves = n - a}) := by
          intro T hT; cases T with
          | nil => exact Or.inl rfl
          | node u l r =>
            cases u; right; change l.numLeaves + r.numLeaves = n at hT
            have hl : 0 < l.numLeaves := BinaryTree.numLeaves_pos l
            have hr : 0 < r.numLeaves := BinaryTree.numLeaves_pos r
            rw [Set.mem_iUnion₂]
            refine ⟨l.numLeaves, Finset.mem_Ico.mpr ⟨hl, by omega⟩,
              (l, r), ⟨rfl, show r.numLeaves = n - l.numLeaves by omega⟩, rfl⟩
        refine (Set.finite_singleton _ |>.union
          (Set.Finite.biUnion (Finset.Ico 1 n).finite_toSet fun a ha ↦ ?_)).subset hs
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha
        exact Set.Finite.image _ (Set.Finite.prod (ih a ha.2) (ih (n - a) (by omega)))
  exact Set.finite_coe_iff.mpr hsub

/-! ### Private Supremum and Integral Helpers -/

private lemma abs_sSup_range_sub_le {ι : Type*} [Nonempty ι]
    (f g : ι → ℝ) (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    {M : ℝ} (hfg : ∀ i, |f i - g i| ≤ M) :
    |sSup (Set.range f) - sSup (Set.range g)| ≤ M := by
  have h1 : sSup (Set.range f) ≤ sSup (Set.range g) + M := by
    refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨i, rfl⟩
    linarith [(abs_le.mp (hfg i)).2, le_csSup hg ⟨i, rfl⟩]
  have h2 : sSup (Set.range g) ≤ sSup (Set.range f) + M := by
    refine csSup_le (Set.range_nonempty g) ?_
    rintro _ ⟨i, rfl⟩
    linarith [(abs_le.mp (hfg i)).1, le_csSup hf ⟨i, rfl⟩]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sSup_range_const_mul {ι : Type*} [Nonempty ι]
    (c : ℝ) (hc : 0 ≤ c) (g : ι → ℝ) (hg : BddAbove (Set.range g)) :
    sSup (Set.range (fun i ↦ c * g i)) = c * sSup (Set.range g) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_mul]
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨_, rfl⟩; exact le_rfl))
      (le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ ⟨Classical.arbitrary ι, rfl⟩)
  · obtain ⟨B, hB⟩ := hg
    have hbdd' : BddAbove (Set.range (fun j ↦ c * g j)) := by
      refine ⟨c * B, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact mul_le_mul_of_nonneg_left (hB ⟨j, rfl⟩) hc
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨i, rfl⟩) hc
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      rw [le_div_iff₀' hpos]
      exact le_csSup hbdd' ⟨i, rfl⟩

private lemma integrable_meas_mul_of_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {φ g : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hφ_meas : Measurable φ) (hφ_bound : ∀ ω, |φ ω| ≤ M)
    (hg_int : Integrable g μ) :
    Integrable (fun ω ↦ φ ω * g ω) μ := by
  refine (hg_int.norm.const_mul M).mono'
    (hφ_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφ_bound ω) (abs_nonneg (g ω))

private lemma abs_integral_mul_le_of_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {φ g : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ_meas : Measurable φ) (hφ_bound : ∀ ω, |φ ω| ≤ M)
    (hg_int : Integrable g μ) :
    |∫ ω, φ ω * g ω ∂μ| ≤ M * tvNorm μ g := by
  have h_prod := integrable_meas_mul_of_bound μ hM hφ_meas hφ_bound hg_int
  calc |∫ ω, φ ω * g ω ∂μ|
      ≤ ∫ ω, |φ ω * g ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, M * |g ω| ∂μ := integral_mono h_prod.abs (hg_int.abs.const_mul M) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφ_bound ω) (abs_nonneg _)
    _ = M * tvNorm μ g := by rw [integral_const_mul, tvNorm_def]

/-! ### Seminorm Properties of `qoiSeminorm` on the Local Chart -/

theorem qoiSeminorm_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (QoI : Set (Ω → ℝ)) (g : Ω → ℝ) :
    0 ≤ qoiSeminorm μ QoI g := by
  rw [qoiSeminorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

theorem qoiSeminorm_smul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (QoI : Set (Ω → ℝ)) (c : ℝ) (g : Ω → ℝ) :
    qoiSeminorm μ QoI (fun ω ↦ c * g ω) = |c| * qoiSeminorm μ QoI g := by
  rcases QoI.eq_empty_or_nonempty with rfl | ⟨φ₀, hφ₀⟩
  · simp [qoiSeminorm_def]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_mul, abs_zero]
      rw [qoiSeminorm_def]
      have hset : { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * 0 ∂μ| } = {0} := by
        ext r; simp only [mul_zero, integral_zero, abs_zero, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨φ₀, hφ₀, rfl⟩⟩
      rw [hset, csSup_singleton]
    · let ι := { φ : Ω → ℝ // φ ∈ QoI }
      have : Nonempty ι := ⟨⟨φ₀, hφ₀⟩⟩
      have hr1 : { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * (c * g ω) ∂μ| } =
          Set.range (fun φ : ι ↦ |c| * |∫ ω, φ.1 ω * g ω ∂μ|) := by
        ext r; constructor
        · rintro ⟨φ, hφ, rfl⟩
          refine ⟨⟨φ, hφ⟩, ?_⟩
          have hmul : (fun ω ↦ φ ω * (c * g ω)) = fun ω ↦ c * (φ ω * g ω) := by ext ω; ring
          rw [hmul, integral_const_mul, abs_mul]
        · rintro ⟨⟨φ, hφ⟩, rfl⟩
          refine ⟨φ, hφ, ?_⟩
          have hmul : (fun ω ↦ φ ω * (c * g ω)) = fun ω ↦ c * (φ ω * g ω) := by ext ω; ring
          rw [hmul, integral_const_mul, abs_mul]
      have hr2 : { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * g ω ∂μ| } =
          Set.range (fun φ : ι ↦ |∫ ω, φ.1 ω * g ω ∂μ|) := by
        ext r; exact ⟨by rintro ⟨φ, hφ, rfl⟩; exact ⟨⟨φ, hφ⟩, rfl⟩,
          by rintro ⟨⟨φ, hφ⟩, rfl⟩; exact ⟨φ, hφ, rfl⟩⟩
      rw [qoiSeminorm_def, qoiSeminorm_def, hr1, hr2]
      by_cases hbdd : BddAbove (Set.range (fun φ : ι ↦ |∫ ω, φ.1 ω * g ω ∂μ|))
      · exact sSup_range_const_mul |c| (abs_nonneg c) _ hbdd
      · have hbdd' : ¬ BddAbove (Set.range (fun φ : ι ↦ |c| * |∫ ω, φ.1 ω * g ω ∂μ|)) := by
          rintro ⟨B₀, hB₀⟩
          refine hbdd ⟨B₀ / |c|, ?_⟩
          rintro _ ⟨φ, rfl⟩
          rw [le_div_iff₀' (abs_pos.mpr hc)]
          exact hB₀ ⟨φ, rfl⟩
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]

theorem qoiSeminorm_le_pInfNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} {QoI : Set (Ω → ℝ)} {M : ℝ}
    (hp : ProbDensity μ p) (hM : 0 ≤ M)
    (hQoI : ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M)
    {g : Ω → ℝ} (hg : PInfBounded μ p g) :
    qoiSeminorm μ QoI g ≤ M * pInfNorm μ p g := by
  rw [qoiSeminorm_def]
  refine Real.sSup_le ?_ (mul_nonneg hM (pInfNorm_nonneg μ p g))
  rintro _ ⟨φ, hφ, rfl⟩
  exact (abs_integral_mul_le_of_bound μ hM (hQoI φ hφ).1 (hQoI φ hφ).2
    (hg.integrable hp)).trans (mul_le_mul_of_nonneg_left (tvNorm_le_pInfNorm hp hg) hM)

theorem qoiSeminorm_add_pInfBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} {QoI : Set (Ω → ℝ)} {M : ℝ}
    (hp : ProbDensity μ p) (hM : 0 ≤ M)
    (hQoI : ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M)
    {g₁ g₂ : Ω → ℝ} (hg₁ : PInfBounded μ p g₁) (hg₂ : PInfBounded μ p g₂) :
    qoiSeminorm μ QoI (fun ω ↦ g₁ ω + g₂ ω) ≤
      qoiSeminorm μ QoI g₁ + qoiSeminorm μ QoI g₂ := by
  rw [qoiSeminorm_def]
  refine Real.sSup_le ?_ (add_nonneg (qoiSeminorm_nonneg μ QoI g₁) (qoiSeminorm_nonneg μ QoI g₂))
  have hbdd1 : BddAbove { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * g₁ ω ∂μ| } :=
    ⟨M * tvNorm μ g₁, by
      rintro _ ⟨φ, hφ, rfl⟩
      exact abs_integral_mul_le_of_bound μ hM (hQoI φ hφ).1 (hQoI φ hφ).2 (hg₁.integrable hp)⟩
  have hbdd2 : BddAbove { r : ℝ | ∃ φ ∈ QoI, r = |∫ ω, φ ω * g₂ ω ∂μ| } :=
    ⟨M * tvNorm μ g₂, by
      rintro _ ⟨φ, hφ, rfl⟩
      exact abs_integral_mul_le_of_bound μ hM (hQoI φ hφ).1 (hQoI φ hφ).2 (hg₂.integrable hp)⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hi₁ := integrable_meas_mul_of_bound μ hM (hQoI φ hφ).1 (hQoI φ hφ).2 (hg₁.integrable hp)
  have hi₂ := integrable_meas_mul_of_bound μ hM (hQoI φ hφ).1 (hQoI φ hφ).2 (hg₂.integrable hp)
  have hsplit : (fun ω ↦ φ ω * (g₁ ω + g₂ ω)) = fun ω ↦ φ ω * g₁ ω + φ ω * g₂ ω := by
    ext ω; ring
  rw [hsplit, integral_add hi₁ hi₂]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_csSup hbdd1 ⟨φ, hφ, rfl⟩
  · exact le_csSup hbdd2 ⟨φ, hφ, rfl⟩

/-! ### Asymptotic Expansion of Protocol Diameters -/

/-- Proposition (`\label{prop:diameter-asymptotic}`, part 1, lines 631 & 1474–1494):
when `𝒰` is nonempty, `d` is induced by a local-chart seminorm `normCoeff`, and the tree
expansions hold uniformly over `T ∈ 𝒰` in `normCoeff` and lie in `PInfBounded μ p`,
`AOD_{f,w}^𝒰(p_1^ε, ..., p_n^ε) = ε^2 Δ_2^𝒰 + o(ε^2)`. -/
theorem prop_diameter_asymptotic_density {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hh_bdd : ∀ i, PInfBounded μ p (h i))
    (hB_bdd : ∀ i, PInfBounded μ p (B i)) (hU : U.Nonempty)
    (hd_eq : ∀ q₁ q₂, d q₁ q₂ = normCoeff (fun ω ↦ q₁ ω - q₂ ω))
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    (hrem_bdd : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U,
      PInfBounded μ p (fun ω ↦ protocolOutput μ f T G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω)))
    (hrem_unif : ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U,
      normCoeff (fun ω ↦ protocolOutput μ f T G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω)) ≤ δ * ε ^ 2) :
    (fun ε ↦ protocolAod d μ f G fam U ε -
      ε ^ 2 * secondOrderCoeffDiam normCoeff μ f p G h B U) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have _ : Finite (TreeN n) := finite_treeN n
  let ι := { q : TreeN n × TreeN n // q.1 ∈ U ∧ q.2 ∈ U }
  obtain ⟨T₀, hT₀⟩ := hU
  have : Nonempty ι := ⟨⟨(T₀, T₀), hT₀, hT₀⟩⟩
  let H : Ω → ℝ := fun ω ↦ (∑ i, G i * h i ω) / (∑ i, G i)
  let rem : TreeN n → ℝ → Ω → ℝ := fun T ε ω ↦
    protocolOutput μ f T G fam ε ω - (p ω + ε * H ω + ε ^ 2 * rootSecondCoeff μ f p T G h B ω)
  have hroot_bdd : ∀ T : TreeN n, PInfBounded μ p (rootSecondCoeff μ f p T G h B) := fun T ↦ by
    rw [rootSecondCoeff_def]
    exact (subtreeCoeff_pInfBounded (f := f) hp T.1
      (G := fun i ↦ G (Fin.cast T.2 i))
      (fun i ↦ hh_bdd (Fin.cast T.2 i)) (fun i ↦ hB_bdd (Fin.cast T.2 i))).2
  have hnorm_neg : ∀ g, normCoeff (fun ω ↦ -g ω) = normCoeff g := fun g ↦ by
    have h1 : (fun ω ↦ -g ω) = (fun ω ↦ (-1 : ℝ) * g ω) := by ext ω; ring
    rw [h1, hnorm_smul, abs_neg, abs_one, one_mul]
  have hPInf_neg : ∀ {g}, PInfBounded μ p g → PInfBounded μ p (fun ω ↦ -g ω) := fun {g} hg ↦ by
    have h1 : (fun ω ↦ -g ω) = (fun ω ↦ (-1 : ℝ) * g ω) := by ext ω; ring
    rw [h1]; exact hg.smul hp (-1)
  have hnorm_rev : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      |normCoeff (fun ω ↦ g₁ ω + g₂ ω) - normCoeff g₁| ≤ normCoeff g₂ := by
    intro g₁ g₂ hg₁ hg₂
    have h2 : normCoeff g₁ ≤ normCoeff (fun ω ↦ g₁ ω + g₂ ω) + normCoeff g₂ := by
      have heq : g₁ = fun ω ↦ (g₁ ω + g₂ ω) + (-g₂ ω) := by ext ω; ring
      conv_lhs => rw [heq]
      exact (hnorm_add _ _ (hg₁.add hp hg₂) (hPInf_neg hg₂)).trans (by rw [hnorm_neg])
    exact abs_le.mpr ⟨by linarith, by linarith [hnorm_add g₁ g₂ hg₁ hg₂]⟩
  let gB : ι → ℝ := fun q ↦
    normCoeff (fun ω ↦ rootSecondCoeff μ f p q.1.1 G h B ω - rootSecondCoeff μ f p q.1.2 G h B ω)
  have hB_range : { r : ℝ | ∃ T ∈ U, ∃ T' ∈ U,
      r = normCoeff (fun ω ↦ rootSecondCoeff μ f p T G h B ω -
        rootSecondCoeff μ f p T' G h B ω) } = Set.range gB := by
    ext r; exact ⟨by rintro ⟨T, hT, T', hT', rfl⟩; exact ⟨⟨(T, T'), hT, hT'⟩, rfl⟩,
      by rintro ⟨⟨⟨T, T'⟩, hT, hT'⟩, rfl⟩; exact ⟨T, hT, T', hT', rfl⟩⟩
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [hrem_bdd, hrem_unif (δ / 2) (half_pos hδ)] with ε hε_b hε
  let gA : ι → ℝ := fun q ↦
    d (protocolOutput μ f q.1.1 G fam ε) (protocolOutput μ f q.1.2 G fam ε)
  have hA_range : { r : ℝ | ∃ T ∈ U, ∃ T' ∈ U,
      r = d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) } = Set.range gA := by
    ext r; exact ⟨by rintro ⟨T, hT, T', hT', rfl⟩; exact ⟨⟨(T, T'), hT, hT'⟩, rfl⟩,
      by rintro ⟨⟨⟨T, T'⟩, hT, hT'⟩, rfl⟩; exact ⟨T, hT, T', hT', rfl⟩⟩
  have hpair : ∀ q : ι, |gA q - ε ^ 2 * gB q| ≤ δ * ε ^ 2 := by
    intro q
    have hdiff : (fun ω ↦ protocolOutput μ f q.1.1 G fam ε ω -
        protocolOutput μ f q.1.2 G fam ε ω) =
        fun ω ↦ ε ^ 2 * (rootSecondCoeff μ f p q.1.1 G h B ω -
          rootSecondCoeff μ f p q.1.2 G h B ω) + (rem q.1.1 ε ω + (-rem q.1.2 ε ω)) := by
      ext ω; simp only [rem]; ring
    have hscale : ε ^ 2 * gB q = normCoeff (fun ω ↦
        ε ^ 2 * (rootSecondCoeff μ f p q.1.1 G h B ω -
          rootSecondCoeff μ f p q.1.2 G h B ω)) := by
      dsimp only [gB]; rw [hnorm_smul, abs_sq]
    have hg1 : PInfBounded μ p (fun ω ↦ ε ^ 2 * (rootSecondCoeff μ f p q.1.1 G h B ω -
        rootSecondCoeff μ f p q.1.2 G h B ω)) :=
      ((hroot_bdd q.1.1).sub hp (hroot_bdd q.1.2)).smul hp (ε ^ 2)
    have hr1 : PInfBounded μ p (rem q.1.1 ε) := hε_b q.1.1 q.2.1
    have hr2 : PInfBounded μ p (fun ω ↦ -rem q.1.2 ε ω) := hPInf_neg (hε_b q.1.2 q.2.2)
    dsimp only [gA]
    rw [hd_eq, hdiff, hscale]
    refine (hnorm_rev _ _ hg1 (hr1.add hp hr2)).trans ((hnorm_add _ _ hr1 hr2).trans ?_)
    rw [hnorm_neg]; linarith [hε q.1.1 q.2.1, hε q.1.2 q.2.2]
  rw [protocolAod_def, secondOrderCoeffDiam_def, hA_range, hB_range,
    ← sSup_range_const_mul (ε ^ 2) (sq_nonneg ε) gB (Set.finite_range gB).bddAbove]
  simp only [Real.norm_eq_abs, abs_sq]
  exact abs_sSup_range_sub_le gA _ (Set.finite_range _).bddAbove (Set.finite_range _).bddAbove hpair

private lemma qoi_range_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (F : TreeN n → Ω → ℝ) (QoI : Set (Ω → ℝ)) (U : Set (TreeN n))
    {M : ℝ} (hM : 0 ≤ M) (hQoI : ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M)
    (hF : ∀ T ∈ U, Integrable (F T) μ) :
    BddAbove (Set.range (fun q : { q : (Ω → ℝ) × TreeN n × TreeN n //
        q.1 ∈ QoI ∧ q.2.1 ∈ U ∧ q.2.2 ∈ U } ↦
      |∫ ω, q.1.1 ω * (F q.1.2.1 ω - F q.1.2.2 ω) ∂μ|)) := by
  have _ : Finite (TreeN n) := finite_treeN n
  obtain ⟨C, hC⟩ := (Set.finite_range (fun p₂ : { p₂ : TreeN n × TreeN n //
      p₂.1 ∈ U ∧ p₂.2 ∈ U } ↦ M * tvNorm μ (fun ω ↦ F p₂.1.1 ω - F p₂.1.2 ω))).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (abs_integral_mul_le_of_bound μ hM (hQoI q.1.1 q.2.1).1 (hQoI q.1.1 q.2.1).2
    ((hF q.1.2.1 q.2.2.1).sub (hF q.1.2.2 q.2.2.2))).trans
    (hC ⟨⟨(q.1.2.1, q.1.2.2), q.2.2.1, q.2.2.2⟩, rfl⟩)

/-- Proposition (`\label{prop:diameter-asymptotic}`, part 2, lines 635 & 1496–1526):
when `QoI` is uniformly bounded in `L^∞(μ)` and the tree expansions hold in `L^1(μ)` uniformly
over `T ∈ 𝒰`, `AOD_{f,w,QoI}^𝒰(p_1^ε, ..., p_n^ε) = ε^2 Δ_{2,QoI}^𝒰 + o(ε^2)`. -/
theorem prop_diameter_asymptotic_qoi {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (QoI : Set (Ω → ℝ)) (U : Set (TreeN n))
    (hU : U.Nonempty)
    (hQoI : ∃ M_QoI : ℝ, ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M_QoI)
    (hint_F : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U, Integrable (protocolOutput μ f T G fam ε) μ)
    (hint_B : ∀ T ∈ U, Integrable (rootSecondCoeff μ f p T G h B) μ)
    (hint_rem : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U,
      Integrable (fun ω ↦ protocolOutput μ f T G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω)) μ)
    (hrem_unif : ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U,
      tvNorm μ (fun ω ↦ protocolOutput μ f T G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω)) ≤ δ * ε ^ 2) :
    (fun ε ↦ protocolAodQoI μ f G fam QoI U ε -
      ε ^ 2 * secondOrderQoIDiam μ f p G h B QoI U) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  rcases QoI.eq_empty_or_nonempty with rfl | hQoI_ne
  · have hzero : (fun ε ↦ protocolAodQoI μ f G fam ∅ U ε -
        ε ^ 2 * secondOrderQoIDiam μ f p G h B ∅ U) = fun _ ↦ 0 := by
      ext ε; simp [protocolAodQoI_def, secondOrderQoIDiam_def]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  obtain ⟨M₀, hM₀⟩ := hQoI
  set M := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM : ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M := fun φ hφ ↦
    ⟨(hM₀ φ hφ).1, fun ω ↦ ((hM₀ φ hφ).2 ω).trans (le_max_left _ _)⟩
  let ι := { q : (Ω → ℝ) × TreeN n × TreeN n // q.1 ∈ QoI ∧ q.2.1 ∈ U ∧ q.2.2 ∈ U }
  obtain ⟨φ₀, hφ₀⟩ := hQoI_ne
  obtain ⟨T₀, hT₀⟩ := hU
  have : Nonempty ι := ⟨⟨(φ₀, T₀, T₀), hφ₀, hT₀, hT₀⟩⟩
  let H : Ω → ℝ := fun ω ↦ (∑ i, G i * h i ω) / (∑ i, G i)
  let rem : TreeN n → ℝ → Ω → ℝ := fun T ε ω ↦
    protocolOutput μ f T G fam ε ω - (p ω + ε * H ω + ε ^ 2 * rootSecondCoeff μ f p T G h B ω)
  let gB : ι → ℝ := fun q ↦
    |∫ ω, q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
      rootSecondCoeff μ f p q.1.2.2 G h B ω) ∂μ|
  have hB_range : { r : ℝ | ∃ φ ∈ QoI, ∃ T ∈ U, ∃ T' ∈ U,
      r = |∫ ω, φ ω * (rootSecondCoeff μ f p T G h B ω -
        rootSecondCoeff μ f p T' G h B ω) ∂μ| } = Set.range gB := by
    ext r; exact ⟨by rintro ⟨φ, hφ, T, hT, T', hT', rfl⟩; exact ⟨⟨(φ, T, T'), hφ, hT, hT'⟩, rfl⟩,
      by rintro ⟨⟨⟨φ, T, T'⟩, hφ, hT, hT'⟩, rfl⟩; exact ⟨φ, hφ, T, hT, T', hT', rfl⟩⟩
  have hB_bdd :=
    qoi_range_bddAbove μ (fun T ↦ rootSecondCoeff μ f p T G h B) QoI U hM_nonneg hM hint_B
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  have hδ' : 0 < δ / (2 * (M + 1)) := div_pos hδ (by linarith)
  filter_upwards [hint_F, hint_rem, hrem_unif (δ / (2 * (M + 1))) hδ'] with ε hε_F hε_r hε_n
  let gA : ι → ℝ := fun q ↦
    |∫ ω, q.1.1 ω * (protocolOutput μ f q.1.2.1 G fam ε ω -
      protocolOutput μ f q.1.2.2 G fam ε ω) ∂μ|
  have hA_range : { r : ℝ | ∃ φ ∈ QoI, ∃ T ∈ U, ∃ T' ∈ U,
      r = |∫ ω, φ ω * (protocolOutput μ f T G fam ε ω -
        protocolOutput μ f T' G fam ε ω) ∂μ| } = Set.range gA := by
    ext r; exact ⟨by rintro ⟨φ, hφ, T, hT, T', hT', rfl⟩; exact ⟨⟨(φ, T, T'), hφ, hT, hT'⟩, rfl⟩,
      by rintro ⟨⟨⟨φ, T, T'⟩, hφ, hT, hT'⟩, rfl⟩; exact ⟨φ, hφ, T, hT, T', hT', rfl⟩⟩
  have hA_bdd := qoi_range_bddAbove μ (fun T ↦ protocolOutput μ f T G fam ε) QoI U hM_nonneg hM hε_F
  obtain ⟨C, hC⟩ := hB_bdd
  have hBε_bdd : BddAbove (Set.range (fun q : ι ↦ ε ^ 2 * gB q)) :=
    ⟨ε ^ 2 * C, by rintro _ ⟨q, rfl⟩; exact mul_le_mul_of_nonneg_left (hC ⟨q, rfl⟩) (sq_nonneg ε)⟩
  have hpair : ∀ q : ι, |gA q - ε ^ 2 * gB q| ≤ δ * ε ^ 2 := by
    intro q
    obtain ⟨hφm, hφb⟩ := hM q.1.1 q.2.1
    have hint_dB : Integrable (fun ω ↦ rootSecondCoeff μ f p q.1.2.1 G h B ω -
        rootSecondCoeff μ f p q.1.2.2 G h B ω) μ :=
      (hint_B q.1.2.1 q.2.2.1).sub (hint_B q.1.2.2 q.2.2.2)
    have hint_dr : Integrable (fun ω ↦ rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) μ :=
      (hε_r q.1.2.1 q.2.2.1).sub (hε_r q.1.2.2 q.2.2.2)
    have hdecomp : (fun ω ↦ q.1.1 ω * (protocolOutput μ f q.1.2.1 G fam ε ω -
        protocolOutput μ f q.1.2.2 G fam ε ω)) =
        fun ω ↦ ε ^ 2 * (q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
          rootSecondCoeff μ f p q.1.2.2 G h B ω)) +
          q.1.1 ω * (rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) := by ext ω; simp only [rem]; ring
    have hint_eq : ∫ ω, q.1.1 ω * (protocolOutput μ f q.1.2.1 G fam ε ω -
        protocolOutput μ f q.1.2.2 G fam ε ω) ∂μ =
        ε ^ 2 * (∫ ω, q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
          rootSecondCoeff μ f p q.1.2.2 G h B ω) ∂μ) +
        ∫ ω, q.1.1 ω * (rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) ∂μ := by
      have hadd := integral_add
        ((integrable_meas_mul_of_bound μ hM_nonneg hφm hφb hint_dB).const_mul (ε ^ 2))
        (integrable_meas_mul_of_bound μ hM_nonneg hφm hφb hint_dr)
      rw [hdecomp, hadd, integral_const_mul]
    have htv_sub : tvNorm μ (fun ω ↦ rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) ≤
        tvNorm μ (rem q.1.2.1 ε) + tvNorm μ (rem q.1.2.2 ε) := by
      rw [tvNorm_def, tvNorm_def, tvNorm_def,
        ← integral_add (hε_r q.1.2.1 q.2.2.1).abs (hε_r q.1.2.2 q.2.2.2).abs]
      exact integral_mono hint_dr.abs ((hε_r q.1.2.1 q.2.2.1).abs.add (hε_r q.1.2.2 q.2.2.2).abs)
        fun ω ↦ abs_sub _ _
    have hrem_bd : |∫ ω, q.1.1 ω * (rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) ∂μ| ≤ δ * ε ^ 2 := by
      calc |∫ ω, q.1.1 ω * (rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) ∂μ|
          ≤ M * tvNorm μ (fun ω ↦ rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) :=
            abs_integral_mul_le_of_bound μ hM_nonneg hφm hφb hint_dr
        _ ≤ M * (δ / (2 * (M + 1)) * ε ^ 2 + δ / (2 * (M + 1)) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left (htv_sub.trans (add_le_add (hε_n q.1.2.1 q.2.2.1)
              (hε_n q.1.2.2 q.2.2.2))) hM_nonneg
        _ ≤ (M + 1) * (2 * (δ / (2 * (M + 1)) * ε ^ 2)) := by
            have hnn : 0 ≤ δ / (2 * (M + 1)) * ε ^ 2 := mul_nonneg (le_of_lt hδ') (sq_nonneg ε)
            nlinarith
        _ = δ * ε ^ 2 := by field_simp [show M + 1 ≠ 0 by linarith]
    dsimp only [gA, gB]
    have habs : |ε ^ 2 * ∫ ω, q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
        rootSecondCoeff μ f p q.1.2.2 G h B ω) ∂μ| =
        ε ^ 2 * |∫ ω, q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
          rootSecondCoeff μ f p q.1.2.2 G h B ω) ∂μ| := by
      rw [abs_mul, abs_sq]
    rw [hint_eq, ← habs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have heq : (ε ^ 2 * ∫ ω, q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
        rootSecondCoeff μ f p q.1.2.2 G h B ω) ∂μ) +
        (∫ ω, q.1.1 ω * (rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) ∂μ) -
        ε ^ 2 * ∫ ω, q.1.1 ω * (rootSecondCoeff μ f p q.1.2.1 G h B ω -
        rootSecondCoeff μ f p q.1.2.2 G h B ω) ∂μ =
        ∫ ω, q.1.1 ω * (rem q.1.2.1 ε ω - rem q.1.2.2 ε ω) ∂μ := by ring
    simpa [heq] using hrem_bd
  rw [protocolAodQoI_def, secondOrderQoIDiam_def, hA_range, hB_range,
    ← sSup_range_const_mul (ε ^ 2) (sq_nonneg ε) gB ⟨C, hC⟩]
  simp only [Real.norm_eq_abs, abs_sq]
  exact abs_sSup_range_sub_le gA _ hA_bdd hBε_bdd hpair

/-- Combined statement of Proposition `\label{prop:diameter-asymptotic}` (Section 8, lines 629–637)
derived from `thm_tree` when `normCoeff` is dominated by `‖·‖_{p,∞}` and `tvNorm μ` is dominated
by `‖·‖_{p,∞}`. -/
theorem prop_diameter_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (QoI : Set (Ω → ℝ)) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B i) (fam i))
    (hU : IsAdmissibleTreeSet μ p G h U)
    (hd_eq : ∀ q₁ q₂, d q₁ q₂ = normCoeff (fun ω ↦ q₁ ω - q₂ ω))
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    (hnorm_le_pInf : ∃ C : ℝ, ∀ g, PInfBounded μ p g → normCoeff g ≤ C * pInfNorm μ p g)
    (hQoI : ∃ M_QoI : ℝ, ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M_QoI) :
    (fun ε ↦ protocolAod d μ f G fam U ε -
      ε ^ 2 * secondOrderCoeffDiam normCoeff μ f p G h B U) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
    (fun ε ↦ protocolAodQoI μ f G fam QoI U ε -
      ε ^ 2 * secondOrderQoIDiam μ f p G h B QoI U) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hp' := (probDensity_iff μ p).mp hp
  have hU' := (isAdmissibleTreeSet_iff μ p G h U).mp hU
  have hh_bdd : ∀ i, PInfBounded μ p (h i) := fun i ↦
    ((localChartPerturbation_iff _ _ _ _ _).mp (hfam i)).1
  have hB_bdd : ∀ i, PInfBounded μ p (B i) := fun i ↦
    ((localChartPerturbation_iff _ _ _ _ _).mp (hfam i)).2.1
  obtain ⟨hchart, hbdd, hunif⟩ := thm_tree hp hf hG hfam hU
  obtain ⟨C₀, hC₀⟩ := hnorm_le_pInf
  set C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  refine ⟨prop_diameter_asymptotic_density d normCoeff μ f p G h B fam U hp hh_bdd hB_bdd hU'.1
      hd_eq hnorm_smul hnorm_add hbdd fun δ hδ ↦ ?_,
    prop_diameter_asymptotic_qoi μ f p G h B fam QoI U hU'.1 hQoI ?_ ?_ ?_ fun δ hδ ↦ ?_⟩
  · have hδ' : 0 < δ / (C + 1) := div_pos hδ (by linarith)
    filter_upwards [hbdd, hunif (δ / (C + 1)) hδ'] with ε hε_b hε_n T hT
    have hle := (hC₀ _ (hε_b T hT)).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (pInfNorm_nonneg μ p _))
    have hnn : 0 ≤ δ / (C + 1) * ε ^ 2 := mul_nonneg (le_of_lt hδ') (sq_nonneg ε)
    calc normCoeff _ ≤ C * (δ / (C + 1) * ε ^ 2) :=
          hle.trans (mul_le_mul_of_nonneg_left (hε_n T hT) hC0)
      _ ≤ (C + 1) * (δ / (C + 1) * ε ^ 2) := by nlinarith
      _ = δ * ε ^ 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  · filter_upwards [hbdd] with ε hε_b T hT
    have hc := hchart T hT; rw [localChartPerturbation_iff] at hc
    have hsum : Integrable (fun ω ↦
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω) +
        (protocolOutput μ f T G fam ε ω -
          (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
            ε ^ 2 * rootSecondCoeff μ f p T G h B ω))) μ :=
      ((hp'.2.2.1.add ((hc.1.integrable hp).const_mul ε)).add
        ((hc.2.1.integrable hp).const_mul (ε ^ 2))).add ((hε_b T hT).integrable hp)
    exact hsum.congr (Filter.Eventually.of_forall fun ω ↦ by ring)
  · intro T hT; have hc := hchart T hT; rw [localChartPerturbation_iff] at hc
    exact hc.2.1.integrable hp
  · filter_upwards [hbdd] with ε hε_b T hT
    exact (hε_b T hT).integrable hp
  · filter_upwards [hbdd, hunif δ hδ] with ε hε_b hε_n T hT
    exact (tvNorm_le_pInfNorm hp (hε_b T hT)).trans (hε_n T hT)

/-- Specialization of `prop_diameter_asymptotic` to the total-variation distance `d_TV`
and local-chart norm `(1 / 2) ‖·‖_1`. -/
theorem prop_diameter_asymptotic_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (QoI : Set (Ω → ℝ)) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B i) (fam i))
    (hU : IsAdmissibleTreeSet μ p G h U)
    (hQoI : ∃ M_QoI : ℝ, ∀ φ ∈ QoI, Measurable φ ∧ ∀ ω, |φ ω| ≤ M_QoI) :
    (fun ε ↦ protocolAod (tvDist μ) μ f G fam U ε -
      ε ^ 2 * secondOrderCoeffDiam (fun g ↦ (1 / 2 : ℝ) * tvNorm μ g) μ f p G h B U)
        =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
    (fun ε ↦ protocolAodQoI μ f G fam QoI U ε -
      ε ^ 2 * secondOrderQoIDiam μ f p G h B QoI U) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  prop_diameter_asymptotic (tvDist μ) (fun g ↦ (1 / 2 : ℝ) * tvNorm μ g) μ f p G h B fam QoI U
    hp hf hG hfam hU (fun _ _ ↦ rfl)
    (fun c g ↦ by simp only [tvNorm_def, abs_mul, integral_const_mul]; ring)
    (fun _ _ hg₁ hg₂ ↦ by linarith [tvNorm_add_pInfBounded hp hg₁ hg₂])
    ⟨1 / 2, fun g hg ↦ mul_le_mul_of_nonneg_left (tvNorm_le_pInfNorm hp hg) (by positivity)⟩
    hQoI

end

end Papers.arxiv_2608_01420
