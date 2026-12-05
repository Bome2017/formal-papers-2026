module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2602_18248.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Geometric Admissibility, Asymptotic Smoothness, and Convolution Continuity (`arXiv:2602.18248v1`)

Symmetry, monotonicity, and comparison properties of strong and Hausdorff cluster admissibility,
concrete asymptotically smooth singular convolution kernels, measurability and pointwise decay of
asymptotically smooth kernels, and continuity of the convolution integral operator on compact
domains `C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)` for *Neural-HSS: Hierarchical Semi-Separable Neural PDE Solver*
(`arXiv:2602.18248v1`), verified under standard Lean axioms.

## Main declarations

- **Admissibility analysis**: `setMinDist_symm`, `setHausdorffDist_symm`,
  `IsStrongAdmissible.symm`, `IsStrongAdmissible.mono`,
  `exists_isHausdorffAdmissible_not_disjoint`, `setHausdorffDist_le_max_diam_add_setMinDist`, and
  `IsHausdorffAdmissible.toStrongAdmissible`.
- **Asymptotic smoothness API and concrete singular witness**:
  `measurable_of_isAsymptoticallySmoothOn`, `abs_apply_le_of_isAsymptoticallySmoothOn`, and
  `isAsymptoticallySmoothOn_inv_coord`.
- **Convolution integral operator on `C(Ω, ℝ)`**: `continuousOn_convIntegralOp`,
  `convIntegralContinuousMap`, and `convIntegralLinearMap`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{def:strong_admissibility}`: `setMinDist_symm`, `setHausdorffDist_symm`,
  `IsStrongAdmissible.symm`, `IsStrongAdmissible.mono`,
  `exists_isHausdorffAdmissible_not_disjoint`, `setHausdorffDist_le_max_diam_add_setMinDist`,
  `IsHausdorffAdmissible.toStrongAdmissible`.
- `\label{def:asympt_smoothness}`: `measurable_of_isAsymptoticallySmoothOn`,
  `abs_apply_le_of_isAsymptoticallySmoothOn`, `isAsymptoticallySmoothOn_inv_coord`.
- `\label{prop:conv_is_hss}`: `continuousOn_convIntegralOp`, `convIntegralContinuousMap`,
  `convIntegralLinearMap`.
-/

public section

namespace Papers.arxiv_2602_18248

open MeasureTheory
open scoped Pointwise Topology Nat

/-! ### 1. Admissibility Analysis and Hausdorff vs. Minimum Set Distance -/

section Admissibility

private noncomputable def coord1Equiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma coord1Equiv_apply (z : EuclideanSpace ℝ (Fin 1)) : coord1Equiv z = z 0 := rfl

private lemma norm_fin_one (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_fin_one]; rfl

/-- Symmetry of minimum set distance `setMinDist X Y = setMinDist Y X`. -/
theorem setMinDist_symm {E : Type*} [PseudoMetricSpace E] (X Y : Set E) :
    setMinDist X Y = setMinDist Y X := by
  rw [setMinDist_def, setMinDist_def, ← Set.image2_swap]
  congr 1; ext d; simp [dist_comm]

/-- Symmetry of Hausdorff distance `setHausdorffDist X Y = setHausdorffDist Y X`. -/
theorem setHausdorffDist_symm {E : Type*} [PseudoMetricSpace E] (X Y : Set E) :
    setHausdorffDist X Y = setHausdorffDist Y X := by
  rw [setHausdorffDist_def, setHausdorffDist_def, max_comm]

/-- `IsStrongAdmissible η` is symmetric in the cluster pair `(X, Y)`. -/
theorem IsStrongAdmissible.symm {E : Type*} [PseudoMetricSpace E] {η : ℝ} {X Y : Set E}
    (h : IsStrongAdmissible η X Y) : IsStrongAdmissible η Y X := by
  rw [isStrongAdmissible_iff] at h ⊢
  rcases h with ⟨hX, hY, hbX, hbY, hle⟩
  exact ⟨hY, hX, hbY, hbX, by rwa [max_comm, setMinDist_symm]⟩

/-- Monotonicity of `IsStrongAdmissible η X Y` with respect to `η₁ ≤ η₂`. -/
theorem IsStrongAdmissible.mono {E : Type*} [PseudoMetricSpace E] {η₁ η₂ : ℝ} {X Y : Set E}
    (hη : η₁ ≤ η₂) (h : IsStrongAdmissible η₁ X Y) : IsStrongAdmissible η₂ X Y := by
  rw [isStrongAdmissible_iff] at h ⊢
  rcases h with ⟨hX, hY, hbX, hbY, hle⟩
  exact ⟨hX, hY, hbX, hbY, hle.trans (mul_le_mul_of_nonneg_right hη (setMinDist_nonneg X Y))⟩

/-- Compact intervals in `EuclideanSpace ℝ (Fin 1)` that intersect (`setMinDist X Y = 0`) yet
satisfy the literal Hausdorff admissibility inequality `IsHausdorffAdmissible η X Y` for every
`η ≥ 1`. -/
theorem exists_isHausdorffAdmissible_not_disjoint :
    ∃ X Y : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact X ∧ IsCompact Y ∧ (∀ η : ℝ, 1 ≤ η → IsHausdorffAdmissible η X Y) ∧
        IsHausdorffAdmissible 1 X Y ∧ ¬ Disjoint X Y ∧ setMinDist X Y = 0 := by
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := coord1Equiv.symm
  have hf_apply : ∀ t : ℝ, (f t) 0 = t := coord1Equiv.apply_symm_apply
  let X : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 0 1
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 1 2
  have hX_comp : IsCompact X := isCompact_Icc.image coord1Equiv.symm.continuous
  have hY_comp : IsCompact Y := isCompact_Icc.image coord1Equiv.symm.continuous
  have hx1 : f 1 ∈ X := ⟨1, Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hy1 : f 1 ∈ Y := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, rfl⟩
  have hndisj : ¬ Disjoint X Y := Set.not_disjoint_iff.mpr ⟨f 1, hx1, hy1⟩
  have hmin0 : setMinDist X Y = 0 := by
    refine le_antisymm ?_ (setMinDist_nonneg X Y)
    rw [setMinDist_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩ ⟨f 1, hx1, f 1, hy1, dist_self _⟩
  have hdiam : ∀ a : ℝ, Metric.diam (f '' Set.Icc a (a + 1)) ≤ 1 := fun a ↦ by
    refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Set.mem_Icc] at hs ht
    rw [dist_fin_one, hf_apply, hf_apply, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hbdd_sup : BddAbove ((fun x ↦ Metric.infDist x Y) '' X) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [Set.mem_Icc] at hs
    refine (Metric.infDist_le_dist_of_mem hy1).trans ?_
    rw [dist_fin_one, hf_apply, hf_apply, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  have h1_le_hd : 1 ≤ setHausdorffDist X Y := by
    have hx0 : f 0 ∈ X := ⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hinf0 : 1 ≤ Metric.infDist (f 0) Y := by
      rw [Metric.le_infDist ⟨f 1, hy1⟩]
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.mem_Icc] at ht
      rw [dist_fin_one, hf_apply, hf_apply, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      exact ht.1
    rw [setHausdorffDist_def]
    exact hinf0.trans ((le_csSup hbdd_sup ⟨f 0, hx0, rfl⟩).trans (le_max_left _ _))
  have hadm : ∀ η : ℝ, 1 ≤ η → IsHausdorffAdmissible η X Y := fun η hη ↦ by
    rw [isHausdorffAdmissible_iff]
    refine ⟨⟨f 1, hx1⟩, ⟨f 1, hy1⟩, hX_comp.isBounded, hY_comp.isBounded, ?_⟩
    have hX1 : Metric.diam X ≤ 1 := by simpa [X] using hdiam 0
    have hY1 : Metric.diam Y ≤ 1 := by
      simpa [Y, show (1 : ℝ) + 1 = 2 by norm_num] using hdiam 1
    calc
      max (Metric.diam X) (Metric.diam Y) ≤ 1 := max_le hX1 hY1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ η * setHausdorffDist X Y := mul_le_mul hη h1_le_hd zero_le_one (zero_le_one.trans hη)
  exact ⟨X, Y, hX_comp, hY_comp, hadm, hadm 1 le_rfl, hndisj, hmin0⟩

private lemma sSup_infDist_le_diam_add_setMinDist {E : Type*} [PseudoMetricSpace E]
    {X Y : Set E} (hX : X.Nonempty) (hY : Y.Nonempty) (hbX : Bornology.IsBounded X) :
    sSup ((fun x ↦ Metric.infDist x Y) '' X) ≤ Metric.diam X + setMinDist X Y := by
  refine csSup_le (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  suffices h : Metric.infDist x Y - Metric.diam X ≤ setMinDist X Y by linarith
  rw [setMinDist_def]
  refine le_csInf (hX.image2 hY) ?_
  rintro _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
  linarith [Metric.infDist_le_dist_of_mem hy₀ (x := x), dist_triangle x x₀ y₀,
    Metric.dist_le_diam_of_mem hbX hx hx₀]

/-- For nonempty bounded subsets `X` and `Y`, the symmetric Hausdorff distance is bounded above by
`max (Metric.diam X) (Metric.diam Y) + setMinDist X Y`. -/
theorem setHausdorffDist_le_max_diam_add_setMinDist {E : Type*} [PseudoMetricSpace E]
    {X Y : Set E} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    setHausdorffDist X Y ≤ max (Metric.diam X) (Metric.diam Y) + setMinDist X Y := by
  rw [setHausdorffDist_def]
  refine max_le ?_ ?_
  · linarith [sSup_infDist_le_diam_add_setMinDist hX hY hbX,
      le_max_left (Metric.diam X) (Metric.diam Y)]
  · rw [setMinDist_symm]
    linarith [sSup_infDist_le_diam_add_setMinDist hY hX hbY,
      le_max_right (Metric.diam X) (Metric.diam Y)]

/-- When `0 < η < 1`, Hausdorff admissibility `IsHausdorffAdmissible η X Y` implies standard
strong admissibility `IsStrongAdmissible (η / (1 - η)) X Y`. -/
theorem IsHausdorffAdmissible.toStrongAdmissible {E : Type*} [PseudoMetricSpace E]
    {η : ℝ} {X Y : Set E} (hη₀ : 0 < η) (hη₁ : η < 1) (h : IsHausdorffAdmissible η X Y) :
    IsStrongAdmissible (η / (1 - η)) X Y := by
  rw [isHausdorffAdmissible_iff] at h
  rcases h with ⟨hX, hY, hbX, hbY, hle⟩
  rw [isStrongAdmissible_iff]
  refine ⟨hX, hY, hbX, hbY, ?_⟩
  have hmul := hle.trans (mul_le_mul_of_nonneg_left
    (setHausdorffDist_le_max_diam_add_setMinDist hX hY hbX hbY) hη₀.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hη₁)]
  linarith

end Admissibility

/-! ### 2. Asymptotic Smoothness Properties and Concrete Singular Witness -/

section SmoothKernel

/-- Every kernel satisfying `IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ` is Borel measurable
on `EuclideanSpace ℝ (Fin D)`. -/
theorem measurable_of_isAsymptoticallySmoothOn {D : ℕ}
    {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ) : Measurable k := by
  rw [isAsymptoticallySmoothOn_iff] at hk
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hcont : ContinuousOn k ({0}ᶜ : Set (EuclideanSpace ℝ (Fin D))) := fun z hz ↦
    (hk.2.2.2.1 z trivial hz).continuousAt.continuousWithinAt
  rw [show k ⁻¹' V = ({0}ᶜ ∩ k ⁻¹' V) ∪ ({0} ∩ k ⁻¹' V) by
    ext z; by_cases hz : z = 0 <;> simp [hz]]
  refine (hcont.isOpen_inter_preimage isOpen_compl_singleton hV).measurableSet.union ?_
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin D)) ∈ k ⁻¹' V
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h0)]; exact measurableSet_singleton 0
  · rw [Set.singleton_inter_eq_empty.mpr h0]; exact MeasurableSet.empty

/-- Zeroth-order pointwise bound `|k z| ≤ C₀ * ‖z‖ ^ (-μ)` for `z ≠ 0` from asymptotic
smoothness. -/
theorem abs_apply_le_of_isAsymptoticallySmoothOn {D : ℕ}
    {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {z : EuclideanSpace ℝ (Fin D)} (hz : z ≠ 0) :
    |k z| ≤ C₀ * ‖z‖ ^ (-μ) := by
  rw [isAsymptoticallySmoothOn_iff] at hk
  simpa using hk.2.2.2.2 0 Fin.elim0 z trivial hz

private lemma iteratedFDeriv_comp_coord0 {f : ℝ → ℝ} (m : ℕ) (ι : Fin m → Fin 1)
    (z : EuclideanSpace ℝ (Fin 1)) :
    iteratedFDeriv ℝ m (fun w : EuclideanSpace ℝ (Fin 1) ↦ f (w 0)) z
        (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ)) =
      iteratedDeriv m f (z 0) := by
  have hcomp : (fun w : EuclideanSpace ℝ (Fin 1) ↦ f (w 0)) = f ∘ coord1Equiv := rfl
  rw [hcomp, coord1Equiv.iteratedFDeriv_comp_right f z m, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1; ext j
  simp [Subsingleton.elim (ι j) 0, coord1Equiv_apply]

private lemma iteratedDeriv_inv_real {z : ℝ} (hz : z ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun w : ℝ ↦ w⁻¹) z = (-1 : ℝ) ^ n * (n ! : ℝ) * z⁻¹ ^ (n + 1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun w : ℝ ↦ w⁻¹) =ᶠ[𝓝 z]
        fun w : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) * w⁻¹ ^ (n + 1) := by
      filter_upwards [eventually_ne_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hpow : HasDerivAt (fun w : ℝ ↦ w⁻¹ ^ (n + 1))
        (-((n + 1 : ℕ) : ℝ) * z⁻¹ ^ (n + 2)) z := by
      convert (hasDerivAt_inv hz).pow (n + 1) using 1
      rw [Nat.add_sub_cancel, pow_add]; field_simp [hz]
    rw [(hpow.const_mul ((-1 : ℝ) ^ n * (n ! : ℝ))).deriv, Nat.factorial_succ]
    push_cast; ring

/-- The singular one-dimensional Cauchy kernel `z ↦ (z 0)⁻¹` is asymptotically smooth on
`Set.univ` with constants `C₀ = 1`, `C₁ = 1`, and singularity order `μ = 1`. -/
theorem isAsymptoticallySmoothOn_inv_coord :
    IsAsymptoticallySmoothOn 1 Set.univ
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) 1 1 1 := by
  rw [isAsymptoticallySmoothOn_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_le_one, ?_, ?_⟩
  · intro z _ hz
    exact (coord1Equiv.contDiff.contDiffAt (x := z)).inv
      (fun h0 ↦ hz (by ext i; fin_cases i; exact h0))
  · intro m ι z _ hz
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i; exact h0)
    have hpos : 0 < |z 0| := abs_pos.mpr hz0
    rw [iteratedFDeriv_comp_coord0, iteratedDeriv_inv_real hz0 m, norm_fin_one]
    simp only [one_pow, one_mul, abs_mul, abs_pow, abs_neg, abs_one, abs_inv, Nat.abs_cast]
    rw [show -(1 : ℝ) - (m : ℝ) = -(((m + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]

end SmoothKernel

/-! ### 3. Continuity of the Convolution Integral Operator on `C(Ω, ℝ)` -/

section Continuity

/-- On a compact domain `Ω ⊆ ℝ^D`, if `k` is continuous on `Ω - Ω` and `f` is continuous on `Ω`,
then `convIntegralOp D Ω k f` is continuous on `Ω`. -/
theorem continuousOn_convIntegralOp {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {k f : EuclideanSpace ℝ (Fin D) → ℝ} (hΩ : IsCompact Ω)
    (hk : ContinuousOn k (Ω - Ω)) (hf : ContinuousOn f Ω) :
    ContinuousOn (convIntegralOp D Ω k f) Ω := by
  by_cases hne : Ω.Nonempty
  · have hmeasΩ : MeasurableSet Ω := hΩ.isClosed.measurableSet
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
    let F : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ :=
      fun p ↦ k (p.1 - p.2) * f p.2
    have hF_cont : ContinuousOn F (Ω ×ˢ Ω) :=
      (hk.comp (continuous_fst.sub continuous_snd).continuousOn
        (fun _ hp ↦ Set.sub_mem_sub (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2)).mul
        (hf.comp continuous_snd.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).2)
    obtain ⟨B, hB⟩ := (hΩ.prod hΩ).bddAbove_image hF_cont.norm
    intro x₀ hx₀
    rw [convIntegralOp_def]
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      exact ((hk.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ Set.sub_mem_sub hx hy).mul hf).aestronglyMeasurable hmeasΩ
    · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      filter_upwards [ae_restrict_mem hmeasΩ] with y hy
      exact hB ⟨(x, y), Set.mem_prod.mpr ⟨hx, hy⟩, rfl⟩
    · filter_upwards [ae_restrict_mem hmeasΩ] with y hy
      exact ((hk.comp (continuous_id.sub continuous_const).continuousOn
        fun x hx ↦ Set.sub_mem_sub hx hy).mul continuousOn_const) x₀ hx₀
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact continuousOn_empty _

/-- Bundled continuous function `C(Ω, ℝ)` produced by `convIntegralOp` from `f : C(Ω, ℝ)` when
`Ω` is compact and `k` is continuous on `Ω - Ω`. -/
noncomputable def convIntegralContinuousMap {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {k : EuclideanSpace ℝ (Fin D) → ℝ} (hΩ : IsCompact Ω) (hk : ContinuousOn k (Ω - Ω))
    (f : C(Ω, ℝ)) : C(Ω, ℝ) where
  toFun x := convIntegralOp D Ω k (Function.extend Subtype.val f 0) x.1
  continuous_toFun := by
    have hg_cont : ContinuousOn (Function.extend Subtype.val f 0) Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert f.continuous using 1
      ext y; exact Subtype.val_injective.extend_apply f 0 y
    exact (continuousOn_convIntegralOp hΩ hk hg_cont).comp_continuous
      continuous_subtype_val Subtype.prop

@[simp, grind =] theorem convIntegralContinuousMap_apply {D : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {k : EuclideanSpace ℝ (Fin D) → ℝ} (hΩ : IsCompact Ω)
    (hk : ContinuousOn k (Ω - Ω)) (f : C(Ω, ℝ)) (x : Ω) :
    convIntegralContinuousMap hΩ hk f x =
      convIntegralOp D Ω k (Function.extend Subtype.val f 0) x.1 := by rfl

/-- Evaluation of `convIntegralContinuousMap` on the restriction of an ambient function `F`
recovers `convIntegralOp D Ω k F` on `Ω`. -/
theorem convIntegralContinuousMap_apply_eq_convIntegralOp {D : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {k F : EuclideanSpace ℝ (Fin D) → ℝ}
    (hΩ : IsCompact Ω) (hk : ContinuousOn k (Ω - Ω)) (f : C(Ω, ℝ))
    (hF : ∀ y : Ω, f y = F y.1) (x : Ω) :
    convIntegralContinuousMap hΩ hk f x = convIntegralOp D Ω k F x.1 := by
  rw [convIntegralContinuousMap_apply, convIntegralOp_apply, convIntegralOp_apply]
  refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun y hy ↦ ?_
  rw [Subtype.val_injective.extend_apply f 0 ⟨y, hy⟩, hF ⟨y, hy⟩]

/-- Bundled `ℝ`-linear operator `T : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)` realizing the convolution integral
operator `(T f)(x) = ∫_Ω k(x - y) f(y) dy` on a compact domain `Ω` when `k` is continuous on
`Ω - Ω`. -/
noncomputable def convIntegralLinearMap {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {k : EuclideanSpace ℝ (Fin D) → ℝ} (hΩ : IsCompact Ω) (hk : ContinuousOn k (Ω - Ω)) :
    C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ) where
  toFun := convIntegralContinuousMap hΩ hk
  map_add' f₁ f₂ := by
    have hmeasΩ : MeasurableSet Ω := hΩ.isClosed.measurableSet
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
    let g₁ := Function.extend Subtype.val f₁ 0
    let g₂ := Function.extend Subtype.val f₂ 0
    have hg_cont : ∀ f : C(Ω, ℝ), ContinuousOn (Function.extend Subtype.val f 0) Ω := fun f ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      convert f.continuous using 1
      ext y; exact Subtype.val_injective.extend_apply f 0 y
    ext x
    simp only [convIntegralContinuousMap_apply, ContinuousMap.add_apply, convIntegralOp_apply]
    have hcongr : ∫ y in Ω, k (x.1 - y) * Function.extend Subtype.val (f₁ + f₂) 0 y =
        ∫ y in Ω, (k (x.1 - y) * g₁ y + k (x.1 - y) * g₂ y) :=
      setIntegral_congr_fun hmeasΩ fun y hy ↦ by
        have h12 : Function.extend Subtype.val (⇑f₁ + ⇑f₂) 0 y = f₁ ⟨y, hy⟩ + f₂ ⟨y, hy⟩ :=
          Subtype.val_injective.extend_apply (⇑f₁ + ⇑f₂) 0 ⟨y, hy⟩
        have h1 : Function.extend Subtype.val (⇑f₁) 0 y = f₁ ⟨y, hy⟩ :=
          Subtype.val_injective.extend_apply f₁ 0 ⟨y, hy⟩
        have h2 : Function.extend Subtype.val (⇑f₂) 0 y = f₂ ⟨y, hy⟩ :=
          Subtype.val_injective.extend_apply f₂ 0 ⟨y, hy⟩
        dsimp [g₁, g₂]
        rw [h12, h1, h2, mul_add]
    have hk_x : ContinuousOn (fun y ↦ k (x.1 - y)) Ω :=
      hk.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ Set.sub_mem_sub x.2 hy
    have hint : ∀ f : C(Ω, ℝ),
        IntegrableOn (fun y ↦ k (x.1 - y) * Function.extend Subtype.val f 0 y) Ω volume :=
      fun f ↦ by
        obtain ⟨B, hB⟩ := hΩ.bddAbove_image (hk_x.mul (hg_cont f)).norm
        refine (integrable_const B).mono' ((hk_x.mul (hg_cont f)).aestronglyMeasurable hmeasΩ) ?_
        filter_upwards [ae_restrict_mem hmeasΩ] with y hy
        exact hB ⟨y, hy, rfl⟩
    rw [hcongr, integral_add (hint f₁) (hint f₂)]
  map_smul' c f := by
    have hmeasΩ : MeasurableSet Ω := hΩ.isClosed.measurableSet
    ext x
    simp only [convIntegralContinuousMap_apply, ContinuousMap.smul_apply, convIntegralOp_apply,
      RingHom.id_apply, smul_eq_mul]
    have hcongr : ∫ y in Ω, k (x.1 - y) * Function.extend Subtype.val (c • f) 0 y =
        ∫ y in Ω, c * (k (x.1 - y) * Function.extend Subtype.val f 0 y) :=
      setIntegral_congr_fun hmeasΩ fun y hy ↦ by
        have hcf := Subtype.val_injective.extend_apply (c • f) 0 ⟨y, hy⟩
        have hf := Subtype.val_injective.extend_apply f 0 ⟨y, hy⟩
        rw [hcf, hf, ContinuousMap.smul_apply, smul_eq_mul]
        ring
    rw [hcongr, integral_const_mul]

end Continuity

end Papers.arxiv_2602_18248
