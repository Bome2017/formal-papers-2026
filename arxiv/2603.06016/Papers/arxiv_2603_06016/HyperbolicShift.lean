module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.TwoDimFormsShift
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hyperbolic Rotations and Lemma 3

Formalizes hyperbolic rotations $D_\tau = \mathrm{diag}(2^\tau, 2^{-\tau})$
(`hyperbolicDiag`, `hyperbolicShiftLattice`), their invariance of the regular and weak uniform
Diophantine exponents, and Lemma 3 (`ae_isLogBadlyApproximable_hyperbolicShiftLattice`,
`exists_tau_isLogBadlyApproximable_hyperbolicShiftLattice`) from Section 3 of Oleg N. German's
*On the spectrum of Diophantine exponents of lattices* (`arXiv:2603.06016v1`), under standard Lean
axioms.

## Source correspondence

* Section 3, Lemma 3,
  lines 486--545 of Oleg N. German, *On the spectrum of Diophantine exponents of lattices*,
  `arXiv:2603.06016v1`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_06016

/-! ### Hyperbolic rotations $D_\tau$ and Lemma 3 -/

/-- The unimodular diagonal hyperbolic rotation $D_\tau = \mathrm{diag}(2^\tau, 2^{-\tau})$ on
$\mathbb{R}^2$. -/
noncomputable def hyperbolicDiag (τ : ℝ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![(2 : ℝ) ^ τ * x 0, (2 : ℝ) ^ (-τ) * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun x := ![(2 : ℝ) ^ (-τ) * x 0, (2 : ℝ) ^ τ * x 1]
  left_inv x := by
    ext i; fin_cases i
    · simp [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    · simp [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  right_inv x := by
    ext i; fin_cases i
    · simp [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    · simp [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

@[simp, grind =]
theorem hyperbolicDiag_apply (τ : ℝ) (x : Fin 2 → ℝ) :
    hyperbolicDiag τ x = ![(2 : ℝ) ^ τ * x 0, (2 : ℝ) ^ (-τ) * x 1] := rfl

theorem coordGeomMean_hyperbolicDiag (τ : ℝ) (x : Fin 2 → ℝ) :
    coordGeomMean (hyperbolicDiag τ x) = coordGeomMean x := by
  rw [coordGeomMean_def, coordGeomMean_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [hyperbolicDiag_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, abs_mul]
  have hpow : |(2 : ℝ) ^ τ| * |(2 : ℝ) ^ (-τ)| = 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two τ),
      abs_of_pos (Real.rpow_pos_of_pos zero_lt_two (-τ)), ← Real.rpow_add zero_lt_two,
      add_neg_cancel, Real.rpow_zero]
  have hprod : (|(2 : ℝ) ^ τ| * |x 0|) * (|(2 : ℝ) ^ (-τ)| * |x 1|) = |x 0| * |x 1| := by
    calc (|(2 : ℝ) ^ τ| * |x 0|) * (|(2 : ℝ) ^ (-τ)| * |x 1|)
        = (|(2 : ℝ) ^ τ| * |(2 : ℝ) ^ (-τ)|) * (|x 0| * |x 1|) := by ring
      _ = |x 0| * |x 1| := by rw [hpow, one_mul]
  rw [hprod]

/-- The shifted lattice $D_\tau \Gamma \subseteq \mathbb{R}^2$. -/
noncomputable def hyperbolicShiftLattice (τ : ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    Submodule ℤ (Fin 2 → ℝ) :=
  Γ.map ((hyperbolicDiag τ).toLinearMap.restrictScalars ℤ)

theorem hyperbolicShiftLattice_def (τ : ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    hyperbolicShiftLattice τ Γ = Γ.map ((hyperbolicDiag τ).toLinearMap.restrictScalars ℤ) := rfl

theorem hyperbolicShiftLattice_discreteTopology (τ : ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ))
    [hdiscΓ : DiscreteTopology Γ] : DiscreteTopology (hyperbolicShiftLattice τ Γ) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := (hyperbolicDiag τ).toContinuousLinearEquiv
  have heq : (hyperbolicShiftLattice τ Γ : Set (Fin 2 → ℝ)) = e '' (Γ : Set (Fin 2 → ℝ)) := by
    ext y; simp [hyperbolicShiftLattice, e]
  let f : Γ ≃ₜ (hyperbolicShiftLattice τ Γ) :=
    { toFun := fun x ↦ ⟨e x, SetLike.mem_coe.mp (heq.symm ▸ Set.mem_image_of_mem e x.2)⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 ∈ e '' (Γ : Set (Fin 2 → ℝ)) := heq ▸ y.2
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
        have hy : y.1 ∈ e '' (Γ : Set (Fin 2 → ℝ)) := heq ▸ y.2
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx }
  exact f.discreteTopology

theorem hyperbolicShiftLattice_isZLattice (τ : ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology Γ] [hlat : IsZLattice ℝ Γ]
    [DiscreteTopology (hyperbolicShiftLattice τ Γ)] :
    IsZLattice ℝ (hyperbolicShiftLattice τ Γ) := by
  refine ⟨?_⟩
  rw [hyperbolicShiftLattice_def]
  have hspan : Submodule.span ℝ ((hyperbolicDiag τ).toLinearMap '' (Γ : Set (Fin 2 → ℝ))) = ⊤ := by
    rw [← Submodule.map_span]
    have htop : Submodule.span ℝ (Γ : Set (Fin 2 → ℝ)) = ⊤ := IsZLattice.span_top
    rw [htop, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (hyperbolicDiag τ).surjective
  simpa using hspan

@[simp]
theorem diophantineExponent_hyperbolicShiftLattice (τ : ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    diophantineExponent (hyperbolicShiftLattice τ Γ) = diophantineExponent Γ :=
  diophantineExponent_map_of_coordGeomMean_eq (hyperbolicDiag τ) (coordGeomMean_hyperbolicDiag τ) Γ

@[simp]
theorem weakUniformExponent_hyperbolicShiftLattice (τ : ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    weakUniformExponent (hyperbolicShiftLattice τ Γ) = weakUniformExponent Γ :=
  weakUniformExponent_map_of_coordGeomMean_eq (hyperbolicDiag τ) (coordGeomMean_hyperbolicDiag τ) Γ

private theorem integrableOn_one_div_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun q : ℕ ↦ 1 / (((q : ℝ) + 2) * (Real.log ((q : ℝ) + 2)) ^ (1 + ε))) := by
  let f : ℕ → ℝ := fun q ↦ 1 / (((q : ℝ) + 2) * (Real.log ((q : ℝ) + 2)) ^ (1 + ε))
  change Summable f
  rw [← summable_condensed_iff_of_nonneg]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let g : ℕ → ℝ := fun k ↦
      if k = 0 then f 1 else (1 / (Real.log 2) ^ (1 + ε)) * ((k : ℝ) ^ (1 + ε))⁻¹
    have hg_sum : Summable g := by
      rw [← summable_nat_add_iff 1]
      have hp_sum : Summable (fun k : ℕ ↦ (1 / (Real.log 2) ^ (1 + ε)) * ((k : ℝ) ^ (1 + ε))⁻¹) :=
        (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
      have hp_shift := (summable_nat_add_iff 1).mpr hp_sum
      refine hp_shift.congr fun k ↦ ?_
      simp [g]
    refine hg_sum.of_nonneg_of_le (fun k ↦ by
      dsimp [f]
      have hlogp : 0 < Real.log (((2 ^ k : ℕ) : ℝ) + 2) := Real.log_pos (by
        have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        linarith)
      positivity) (fun k ↦ ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simp [g]
    · simp only [g, hk, ↓reduceIte]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hpow_ge : ((2 : ℝ) ^ k : ℝ) ≤ (2 : ℝ) ^ k + 2 := by linarith
      have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ k + 2) := by
        calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
          _ ≤ Real.log ((2 : ℝ) ^ k + 2) := Real.log_le_log (by positivity) hpow_ge
      have hrpow_ge : ((k : ℝ) * Real.log 2) ^ (1 + ε) ≤
          (Real.log ((2 : ℝ) ^ k + 2)) ^ (1 + ε) :=
        Real.rpow_le_rpow (by positivity) hlog_ge (by positivity)
      have hrpow_mul : ((k : ℝ) * Real.log 2) ^ (1 + ε) =
          (k : ℝ) ^ (1 + ε) * (Real.log 2) ^ (1 + ε) :=
        Real.mul_rpow (Nat.cast_nonneg k) hlog2_pos.le
      dsimp [f]
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div, div_le_iff₀ (by
        have : 0 < Real.log ((2 : ℝ) ^ k + 2) := Real.log_pos (by
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          linarith)
        positivity)]
      have hden_ge : (2 : ℝ) ^ k * ((k : ℝ) ^ (1 + ε) * (Real.log 2) ^ (1 + ε)) ≤
          ((2 : ℝ) ^ k + 2) * (Real.log ((2 : ℝ) ^ k + 2)) ^ (1 + ε) :=
        mul_le_mul hpow_ge (hrpow_mul ▸ hrpow_ge) (by positivity) (by positivity)
      have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _
      have hl_pos : (0 : ℝ) < (Real.log 2) ^ (1 + ε) := Real.rpow_pos_of_pos hlog2_pos _
      calc (1 / (Real.log 2) ^ (1 + ε)) * ((k : ℝ) ^ (1 + ε))⁻¹ *
              (((2 : ℝ) ^ k + 2) * (Real.log ((2 : ℝ) ^ k + 2)) ^ (1 + ε))
          ≥ (1 / (Real.log 2) ^ (1 + ε)) * ((k : ℝ) ^ (1 + ε))⁻¹ *
              ((2 : ℝ) ^ k * ((k : ℝ) ^ (1 + ε) * (Real.log 2) ^ (1 + ε))) := by gcongr
        _ = (2 : ℝ) ^ k := by field_simp [hl_pos.ne', hk_pos.ne']
  · intro q
    dsimp [f]
    have hlogq : 0 < Real.log ((q : ℝ) + 2) := Real.log_pos (by linarith)
    positivity
  · intro m n hm hmn
    dsimp [f]
    have hlogm : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    have hmn_r : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 ≤ n + 2)
    have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by linarith) hmn_r
    have hpow_le : (Real.log ((m : ℝ) + 2)) ^ (1 + ε) ≤ (Real.log ((n : ℝ) + 2)) ^ (1 + ε) :=
      Real.rpow_le_rpow hlogm.le hlog_le (by positivity)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hmn_r hpow_le (by positivity) (by linarith))

private theorem null_preimage_of_injOn_hasDerivWithinAt {φ φ' : ℝ → ℝ} {S E : Set ℝ}
    (_hS : MeasurableSet S) (hS_closed : IsClosed S) (hφ_cont : ContinuousOn φ S)
    (hφ'_meas : Measurable φ')
    (hφ_deriv : ∀ x ∈ S, HasDerivWithinAt φ (φ' x) S x)
    (hφ'_ne : ∀ x ∈ S, φ' x ≠ 0) (hφ_inj : InjOn φ S)
    (hE : volume E = 0) :
    volume (S ∩ φ ⁻¹' E) = 0 := by
  obtain ⟨E', hEE', hE'_meas, hE'_zero⟩ := exists_measurable_superset_of_null hE
  refine measure_mono_null (inter_subset_inter_right S (preimage_mono hEE')) ?_
  let A : Set ℝ := S ∩ φ ⁻¹' E'
  have hA_meas : MeasurableSet A := by
    have h_meas_restrict : Measurable (S.domRestrict φ) := hφ_cont.domRestrict.measurable
    have h_pre : MeasurableSet (S.domRestrict φ ⁻¹' E') := h_meas_restrict hE'_meas
    have h_img : Subtype.val '' (S.domRestrict φ ⁻¹' E') = A := by
      ext x
      simp only [A, Set.mem_image, Set.mem_preimage, Set.domRestrict_apply, Set.mem_inter_iff,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hx, hmem⟩ ↦ ⟨hx, hmem⟩, fun ⟨hx, hmem⟩ ↦ ⟨hx, hmem⟩⟩
    rw [← h_img]
    exact hS_closed.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr h_pre
  have hA_sub : A ⊆ S := inter_subset_left
  have h_img_null : volume (φ '' A) = 0 :=
    measure_mono_null ((image_mono inter_subset_right).trans (image_preimage_subset φ E')) hE'_zero
  have h_eq := lintegral_image_eq_lintegral_abs_deriv_mul hA_meas
    (fun x hx ↦ (hφ_deriv x (hA_sub hx)).mono hA_sub) (hφ_inj.mono hA_sub) 1
  simp only [Pi.one_apply, mul_one, setLIntegral_one] at h_eq
  rw [h_img_null] at h_eq
  have h_ae : ∀ᵐ x ∂(volume.restrict A), ENNReal.ofReal |φ' x| = 0 :=
    (lintegral_eq_zero_iff (Measurable.ennreal_ofReal (continuous_abs.measurable.comp hφ'_meas))).1
      h_eq.symm
  have h_pos_ae : ∀ᵐ x ∂(volume.restrict A), ENNReal.ofReal |φ' x| ≠ 0 :=
    ae_restrict_of_forall_mem hA_meas fun x hx ↦
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hφ'_ne x (hA_sub hx)))).ne'
  have h_false : ∀ᵐ (_ : ℝ) ∂(volume.restrict A), False :=
    (h_ae.and h_pos_ae).mono fun x ⟨h0, hne⟩ ↦ hne h0
  simpa [ae_iff] using h_false

private theorem null_of_ae_on_compact_intervals {P : ℝ → Prop}
    (h : ∀ M : ℕ, ∃ F : Set ℝ, F.Finite ∧ ∀ p q : ℝ, p < q →
      Set.Icc p q ⊆ Set.Icc (-(M : ℝ)) M → Disjoint (Set.Icc p q) F →
      volume ({τ ∈ Set.Icc p q | ¬ P τ}) = 0) :
    ∀ᵐ τ : ℝ, P τ := by
  rw [ae_iff]
  have h_cover : {τ : ℝ | ¬ P τ} ⊆ ⋃ M : ℕ, {τ ∈ Set.Icc (-(M : ℝ)) (M : ℝ) | ¬ P τ} := by
    intro τ hτ
    obtain ⟨M, hM⟩ := exists_nat_ge |τ|
    refine mem_iUnion.mpr ⟨M, ⟨⟨?_, ?_⟩, hτ⟩⟩
    · linarith [neg_abs_le τ]
    · linarith [le_abs_self τ]
  refine measure_mono_null h_cover (measure_iUnion_null_iff.2 fun M ↦ ?_)
  obtain ⟨F, hF_fin, hF⟩ := h M
  let F' : Set ℝ := insert (-(M : ℝ)) (insert (M : ℝ) F)
  have hF'_fin : F'.Finite := (hF_fin.insert _).insert _
  have hF'_closed : IsClosed F' := hF'_fin.isClosed
  have h_sub_M : {τ ∈ Set.Icc (-(M : ℝ)) (M : ℝ) | ¬ P τ} ⊆
      F' ∪ ⋃ (a : ℚ) (b : ℚ)
        (_ : (a : ℝ) < b ∧ Set.Icc (a : ℝ) b ⊆ Set.Icc (-(M : ℝ)) M ∧
          Disjoint (Set.Icc (a : ℝ) b) F),
        {τ ∈ Set.Icc (a : ℝ) b | ¬ P τ} := by
    intro τ ⟨hτM, hτP⟩
    by_cases hτF' : τ ∈ F'
    · exact Or.inl hτF'
    · right
      have h_open : IsOpen (Set.Ioo (-(M : ℝ)) M ∩ F'ᶜ) :=
        isOpen_Ioo.inter hF'_closed.isOpen_compl
      have hτ_in : τ ∈ Set.Ioo (-(M : ℝ)) M ∩ F'ᶜ := by
        refine ⟨⟨?_, ?_⟩, hτF'⟩
        · exact lt_of_le_of_ne hτM.1 fun h0 ↦ hτF' (Or.inl h0.symm)
        · exact lt_of_le_of_ne hτM.2 fun h0 ↦ hτF' (Or.inr (Or.inl h0))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp h_open τ hτ_in
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show τ - δ < τ by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show τ < τ + δ by linarith)
      have hab : (a : ℝ) < b := ha2.trans hb1
      have h_Icc_sub : Set.Icc (a : ℝ) b ⊆ Set.Ioo (-(M : ℝ)) M ∩ F'ᶜ := fun x hx ↦ by
        refine hδ_ball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h_Icc_M : Set.Icc (a : ℝ) b ⊆ Set.Icc (-(M : ℝ)) M := fun x hx ↦
        Ioo_subset_Icc_self (h_Icc_sub hx).1
      have h_disj : Disjoint (Set.Icc (a : ℝ) b) F := by
        rw [Set.disjoint_left]
        intro x hx hxF
        exact (h_Icc_sub hx).2 (Or.inr (Or.inr hxF))
      refine mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨⟨hab, h_Icc_M, h_disj⟩, ?_⟩⟩⟩
      exact ⟨⟨ha2.le, hb1.le⟩, hτP⟩
  refine measure_mono_null h_sub_M (measure_union_null (hF'_fin.measure_zero volume) ?_)
  refine measure_iUnion_null_iff.2 fun a ↦ measure_iUnion_null_iff.2 fun b ↦ ?_
  refine measure_iUnion_null_iff.2 fun hcond ↦ hF a b hcond.1 hcond.2.1 hcond.2.2

private theorem ae_logBad_one_form_of_det_ne_zero {a₁₁ a₁₂ a₂₁ a₂₂ a b : ℝ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ τ : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ z₁ z₂ : ℤ, (z₁ ≠ 0 ∨ z₂ ≠ 0) →
      c / (max |(z₁ : ℝ)| |(z₂ : ℝ)| *
          (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + ε)) <
        |(z₁ : ℝ) * (a₁₁ * (2 : ℝ) ^ τ * a + a₂₁ * (2 : ℝ) ^ (-τ) * b) +
          (z₂ : ℝ) * (a₁₂ * (2 : ℝ) ^ τ * a + a₂₂ * (2 : ℝ) ^ (-τ) * b)| := by
  classical
  let A₁ : ℝ := a₁₁ * a
  let B₁ : ℝ := a₂₁ * b
  let A₂ : ℝ := a₁₂ * a
  let B₂ : ℝ := a₂₂ * b
  have hAB_det : A₁ * B₂ - A₂ * B₁ ≠ 0 := by
    have heq : A₁ * B₂ - A₂ * B₁ = (a₁₁ * a₂₂ - a₁₂ * a₂₁) * (a * b) := by
      dsimp [A₁, B₁, A₂, B₂]; ring
    rw [heq]
    exact mul_ne_zero hdet (mul_ne_zero ha hb)
  let α : ℝ → ℝ := fun τ ↦ a₁₁ * (2 : ℝ) ^ τ * a + a₂₁ * (2 : ℝ) ^ (-τ) * b
  let β : ℝ → ℝ := fun τ ↦ a₁₂ * (2 : ℝ) ^ τ * a + a₂₂ * (2 : ℝ) ^ (-τ) * b
  let u : ℝ → ℝ := fun τ ↦ A₁ * (4 : ℝ) ^ τ + B₁
  let v : ℝ → ℝ := fun τ ↦ A₂ * (4 : ℝ) ^ τ + B₂
  have h4_eq : ∀ τ : ℝ, (2 : ℝ) ^ (-τ) * (4 : ℝ) ^ τ = (2 : ℝ) ^ τ := fun τ ↦ by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  have hα_eq : ∀ τ : ℝ, α τ = (2 : ℝ) ^ (-τ) * u τ := fun τ ↦ by
    dsimp [α, u, A₁, B₁]
    calc a₁₁ * (2 : ℝ) ^ τ * a + a₂₁ * (2 : ℝ) ^ (-τ) * b
        = a₁₁ * a * ((2 : ℝ) ^ (-τ) * (4 : ℝ) ^ τ) + (2 : ℝ) ^ (-τ) * (a₂₁ * b) := by
          rw [h4_eq]; ring
      _ = (2 : ℝ) ^ (-τ) * (a₁₁ * a * (4 : ℝ) ^ τ + a₂₁ * b) := by ring
  have hβ_eq : ∀ τ : ℝ, β τ = (2 : ℝ) ^ (-τ) * v τ := fun τ ↦ by
    dsimp [β, v, A₂, B₂]
    calc a₁₂ * (2 : ℝ) ^ τ * a + a₂₂ * (2 : ℝ) ^ (-τ) * b
        = a₁₂ * a * ((2 : ℝ) ^ (-τ) * (4 : ℝ) ^ τ) + (2 : ℝ) ^ (-τ) * (a₂₂ * b) := by
          rw [h4_eq]; ring
      _ = (2 : ℝ) ^ (-τ) * (a₁₂ * a * (4 : ℝ) ^ τ + a₂₂ * b) := by ring
  let ψ : ℕ → ℝ := fun q ↦ 1 / (((q : ℝ) + 2) * (Real.log ((q : ℝ) + 2)) ^ (1 + ε))
  let W : Set ℝ := (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) ⁻¹' TauCeti.psiApproximableSet (Fin 1) ψ
  have hW_vol : volume W = 0 := by
    have hsum : Summable (fun q : ℕ ↦ ψ q ^ Fintype.card (Fin 1)) := by
      simpa [ψ] using integrableOn_one_div_mul_log_rpow hε
    have h_vol_fin1 := TauCeti.volume_psiApproximableSet_eq_zero
      (ι := Fin 1) (fun q _ ↦ by
        dsimp [ψ]
        have : 0 < Real.log ((q : ℝ) + 2) := Real.log_pos (by linarith)
        positivity) hsum
    obtain ⟨E', hEE', hE'_meas, hE'_zero⟩ := exists_measurable_superset_of_null h_vol_fin1
    let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have he_eq : W ⊆ e ⁻¹' E' := fun x hx ↦ hEE' hx
    refine measure_mono_null he_eq ?_
    have hmp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    rwa [hmp.measure_preimage hE'_meas.nullMeasurableSet]
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  let φ : ℝ → ℝ := fun τ ↦ u τ / v τ
  let φ' : ℝ → ℝ := fun τ ↦ Real.log 4 * (4 : ℝ) ^ τ * (A₁ * B₂ - A₂ * B₁) / (v τ) ^ 2
  have h_ae_ratio : ∀ᵐ τ : ℝ, v τ ≠ 0 ∧ -φ τ ∉ W := by
    have h_v_ne : ∀ᵐ τ : ℝ, v τ ≠ 0 := by
      refine null_of_ae_on_compact_intervals fun M ↦ ?_
      let F : Set ℝ := if A₂ ≠ 0 ∧ 0 < -B₂ / A₂ then
        {Real.log (-B₂ / A₂) / Real.log 4} else ∅
      refine ⟨F, by dsimp [F]; split_ifs <;> simp, fun p q hpq hpqM hdisj ↦ ?_⟩
      have h_empty : {τ ∈ Set.Icc p q | ¬ v τ ≠ 0} = ∅ := by
        ext τ
        simp only [mem_ofPred_eq, not_not, mem_empty_iff_false, iff_false, not_and]
        intro hτ hv
        have hA2 : A₂ ≠ 0 := by
          intro h0
          dsimp [v] at hv; rw [h0, zero_mul, zero_add] at hv
          rw [h0, hv, zero_mul, mul_zero, sub_zero] at hAB_det
          exact hAB_det rfl
        have h4_eq_root : (4 : ℝ) ^ τ = -B₂ / A₂ := by
          dsimp [v] at hv; field_simp [hA2]; linarith
        have h_pos_root : 0 < -B₂ / A₂ := by
          rw [← h4_eq_root]; exact Real.rpow_pos_of_pos (by norm_num) τ
        have h_tau : τ = Real.log (-B₂ / A₂) / Real.log 4 := by
          have h1 := congrArg Real.log h4_eq_root
          rw [Real.log_rpow (by norm_num)] at h1
          exact (eq_div_iff hlog4_pos.ne').mpr h1
        have hτF : τ ∈ F := by
          dsimp [F]; split_ifs with hcond
          · exact h_tau
          · exfalso; exact hcond ⟨hA2, h_pos_root⟩
        exact Set.disjoint_left.mp hdisj hτ hτF
      rw [h_empty, measure_empty]
    have h_W_null : ∀ᵐ τ : ℝ, v τ ≠ 0 → -φ τ ∉ W := by
      refine null_of_ae_on_compact_intervals fun M ↦ ?_
      let F : Set ℝ := if A₂ ≠ 0 ∧ 0 < -B₂ / A₂ then
        {Real.log (-B₂ / A₂) / Real.log 4} else ∅
      refine ⟨F, by dsimp [F]; split_ifs <;> simp, fun p q hpq hpqM hdisj ↦ ?_⟩
      have hv_ne_on : ∀ τ ∈ Set.Icc p q, v τ ≠ 0 := fun τ hτ hv ↦ by
        have hA2 : A₂ ≠ 0 := by
          intro h0
          dsimp [v] at hv; rw [h0, zero_mul, zero_add] at hv
          rw [h0, hv, zero_mul, mul_zero, sub_zero] at hAB_det
          exact hAB_det rfl
        have h4_eq_root : (4 : ℝ) ^ τ = -B₂ / A₂ := by
          dsimp [v] at hv; field_simp [hA2]; linarith
        have h_pos_root : 0 < -B₂ / A₂ := h4_eq_root ▸ Real.rpow_pos_of_pos (by norm_num) τ
        have hτF : τ ∈ F := by
          dsimp [F]; split_ifs with hcond
          · have h1 := congrArg Real.log h4_eq_root
            rw [Real.log_rpow (by norm_num)] at h1
            exact (eq_div_iff hlog4_pos.ne').mpr h1
          · exfalso; exact hcond ⟨hA2, h_pos_root⟩
        exact Set.disjoint_left.mp hdisj hτ hτF
      have hu_deriv : ∀ τ : ℝ, HasDerivAt u (A₁ * Real.log 4 * (4 : ℝ) ^ τ) τ := fun τ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (4 : ℝ) ^ t) ((4 : ℝ) ^ τ * Real.log 4) τ :=
          (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 4) τ).hasDerivAt
        have h2 := (h1.const_mul A₁).add_const B₁
        have heq : A₁ * ((4 : ℝ) ^ τ * Real.log 4) = A₁ * Real.log 4 * (4 : ℝ) ^ τ := by ring
        rw [heq] at h2
        exact h2
      have hv_deriv : ∀ τ : ℝ, HasDerivAt v (A₂ * Real.log 4 * (4 : ℝ) ^ τ) τ := fun τ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (4 : ℝ) ^ t) ((4 : ℝ) ^ τ * Real.log 4) τ :=
          (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 4) τ).hasDerivAt
        have h2 := (h1.const_mul A₂).add_const B₂
        have heq : A₂ * ((4 : ℝ) ^ τ * Real.log 4) = A₂ * Real.log 4 * (4 : ℝ) ^ τ := by ring
        rw [heq] at h2
        exact h2
      have hφ_deriv : ∀ τ ∈ Set.Icc p q, HasDerivWithinAt (fun t ↦ -φ t) (-φ' τ) (Set.Icc p q) τ :=
        fun τ hτ ↦ by
        have hd := ((hu_deriv τ).div (hv_deriv τ) (hv_ne_on τ hτ)).neg
        have hcalc : -((A₁ * Real.log 4 * (4 : ℝ) ^ τ * v τ -
            u τ * (A₂ * Real.log 4 * (4 : ℝ) ^ τ)) / (v τ) ^ 2) = -φ' τ := by
          dsimp [u, v, φ']; ring
        rw [hcalc] at hd
        exact hd.hasDerivWithinAt
      have hφ_cont : ContinuousOn (fun t ↦ -φ t) (Set.Icc p q) := by
        refine ContinuousOn.neg (ContinuousOn.div ?_ ?_ hv_ne_on)
        · exact ((continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦
            Or.inl (by norm_num))).add continuous_const).continuousOn
        · exact ((continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦
            Or.inl (by norm_num))).add continuous_const).continuousOn
      have hφ'_meas : Measurable (fun t ↦ -φ' t) := by
        have h4m : Measurable (fun t : ℝ ↦ (4 : ℝ) ^ t) :=
          (continuous_const.rpow continuous_id fun _ ↦ Or.inl (by norm_num)).measurable
        exact (((measurable_const.mul h4m).mul measurable_const).div
          ((measurable_const.mul h4m |>.add measurable_const).pow_const 2)).neg
      have hφ'_ne : ∀ τ ∈ Set.Icc p q, -φ' τ ≠ 0 := fun τ hτ ↦ by
        dsimp [φ']
        intro h0
        have hpos_div := neg_eq_zero.mp h0
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hlog4_pos.ne'
          (Real.rpow_pos_of_pos (by norm_num) τ).ne') hAB_det)
          (pow_ne_zero 2 (hv_ne_on τ hτ)) hpos_div
      have hφ_inj : InjOn (fun t ↦ -φ t) (Set.Icc p q) := fun τ₁ hτ₁ τ₂ hτ₂ h_eq ↦ by
        have h_eq' : u τ₁ / v τ₁ = u τ₂ / v τ₂ := neg_inj.mp h_eq
        have h1 : u τ₁ * v τ₂ = u τ₂ * v τ₁ :=
          (div_eq_div_iff (hv_ne_on τ₁ hτ₁) (hv_ne_on τ₂ hτ₂)).mp h_eq'
        have hdiff : (A₁ * B₂ - A₂ * B₁) * ((4 : ℝ) ^ τ₁ - (4 : ℝ) ^ τ₂) = 0 := by
          dsimp [u, v] at h1; linarith
        have h4eq : (4 : ℝ) ^ τ₁ = (4 : ℝ) ^ τ₂ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hAB_det)
        have hlog := congrArg Real.log h4eq
        rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
        exact mul_right_cancel₀ hlog4_pos.ne' hlog
      have h_null_pre := null_preimage_of_injOn_hasDerivWithinAt measurableSet_Icc isClosed_Icc
        hφ_cont hφ'_meas hφ_deriv hφ'_ne hφ_inj hW_vol
      refine measure_mono_null (fun τ ⟨hτ, hnot⟩ ↦ ?_) h_null_pre
      push Not at hnot
      exact ⟨hτ, hnot.2⟩
    filter_upwards [h_v_ne, h_W_null] with τ h1 h2
    exact ⟨h1, h2 h1⟩
  refine h_ae_ratio.mono fun τ ⟨hv_ne, hnotW⟩ ↦ ?_
  have hβ_ne : β τ ≠ 0 := by
    rw [hβ_eq]; exact mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two (-τ)).ne' hv_ne
  have h_ratio_eq : α τ / β τ = φ τ := by
    rw [hα_eq, hβ_eq, mul_div_mul_left _ _ (Real.rpow_pos_of_pos zero_lt_two (-τ)).ne']
  have h_not_in_psi : (fun _ : Fin 1 ↦ -φ τ) ∉ TauCeti.psiApproximableSet (Fin 1) ψ := hnotW
  rw [TauCeti.mem_psiApproximableSet_iff_infinite] at h_not_in_psi
  have h_fin : {q : ℕ | 0 < q ∧
      ∃ p : Fin 1 → ℤ, ∀ _i : Fin 1, |(q : ℝ) * (-φ τ) - p 0| ≤ ψ q}.Finite := by
    simpa [Subsingleton.elim _ (0 : Fin 1)] using Set.not_infinite.mp h_not_in_psi
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, ∀ q ≥ Q, 0 < q → ∀ p : ℤ, ψ q < |(q : ℝ) * φ τ + p| := by
    rcases h_fin.bddAbove with ⟨Q₀, hQ₀⟩
    refine ⟨Q₀ + 1, fun q hq hq0 p ↦ ?_⟩
    by_contra! hle
    have hq_mem : q ∈ {q : ℕ | 0 < q ∧
        ∃ p' : Fin 1 → ℤ, ∀ _i : Fin 1, |(q : ℝ) * (-φ τ) - p' 0| ≤ ψ q} := by
      refine ⟨hq0, fun _ ↦ p, fun _ ↦ ?_⟩
      have heq : |(q : ℝ) * (-φ τ) - (p : ℝ)| = |(q : ℝ) * φ τ + p| := by
        rw [← abs_neg]; congr 1; ring
      rwa [heq]
    have hq_le := hQ₀ hq_mem
    omega
  -- Now collect the finite minimum over `0 < max |z₁| |z₂| < Q`!
  have h_phi_pos : ∀ z₁ z₂ : ℤ, (z₁ ≠ 0 ∨ z₂ ≠ 0) → 0 < |(z₁ : ℝ) * φ τ + z₂| := by
    intro z₁ z₂ hz
    by_contra! h0_le
    have h0 : (z₁ : ℝ) * φ τ + z₂ = 0 := abs_eq_zero.mp (le_antisymm h0_le (abs_nonneg _))
    have hz1_ne : z₁ ≠ 0 := by
      rintro rfl; simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
      exact hz.resolve_left (fun h ↦ h rfl) h0
    have h_abs_eq : |((z₁.natAbs : ℕ) : ℝ) * φ τ + (if 0 ≤ z₁ then z₂ else -z₂ : ℤ)| = 0 := by
      rcases le_or_gt 0 z₁ with hge | hlt
      · have hz1_abs : ((z₁.natAbs : ℕ) : ℝ) = (z₁ : ℝ) := by
          rw [← Int.cast_natCast]; exact congrArg Int.cast (Int.natAbs_of_nonneg hge)
        simp only [hge, ↓reduceIte, hz1_abs, h0, abs_zero]
      · have hz1_abs : ((z₁.natAbs : ℕ) : ℝ) = -(z₁ : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]
        simp only [not_le.mpr hlt, ↓reduceIte, Int.cast_neg, hz1_abs]
        rw [show -(z₁ : ℝ) * φ τ + -(z₂ : ℝ) = -((z₁ : ℝ) * φ τ + z₂) by ring,
          abs_neg, h0, abs_zero]
    have h_mul : ∃ k : ℕ, 1 ≤ k ∧ Q ≤ k * z₁.natAbs := ⟨Q + 1, by omega, by
      have : 1 ≤ z₁.natAbs := Int.natAbs_pos.mpr hz1_ne
      nlinarith⟩
    obtain ⟨k, hk1, hkz⟩ := h_mul
    let q := k * z₁.natAbs
    have hq_pos : 0 < q := mul_pos hk1 (Int.natAbs_pos.mpr hz1_ne)
    let p : ℤ := (k : ℤ) * (if 0 ≤ z₁ then z₂ else -z₂)
    have h_eq0 : |(q : ℝ) * φ τ + p| = 0 := by
      have hfact : (q : ℝ) * φ τ + p =
          (k : ℝ) * ((z₁.natAbs : ℝ) * φ τ + (if 0 ≤ z₁ then z₂ else -z₂ : ℤ)) := by
        dsimp [q, p]; push_cast; ring
      rw [hfact, abs_mul, h_abs_eq, mul_zero]
    have hlt_ψ := hQ q hkz hq_pos p
    have hψ_pos : 0 < ψ q := by
      dsimp [ψ]
      have hlogq : 0 < Real.log ((q : ℝ) + 2) := Real.log_pos (by linarith)
      positivity
    linarith
  let B : ℕ := max Q (Nat.ceil ((Q : ℝ) * |φ τ| + 2)) + 2
  let F_box : Set (ℤ × ℤ) :=
    {p : ℤ × ℤ | (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ max p.1.natAbs p.2.natAbs ≤ B}
  have hF_fin : F_box.Finite := by
    refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
    rintro ⟨z₁, z₂⟩ ⟨_, hm⟩
    have h1 : z₁.natAbs ≤ B := (le_max_left _ _).trans hm
    have h2 : z₂.natAbs ≤ B := (le_max_right _ _).trans hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  let denom_fn : ℤ × ℤ → ℝ := fun p ↦
    max |(p.1 : ℝ)| |(p.2 : ℝ)| *
      (Real.log (1 + max |(p.1 : ℝ)| |(p.2 : ℝ)|)) ^ (1 + ε)
  have h_denom_pos : ∀ z₁ z₂ : ℤ, (z₁ ≠ 0 ∨ z₂ ≠ 0) → 0 < denom_fn (z₁, z₂) := by
    intro z₁ z₂ hz
    have hm1 : (1 : ℝ) ≤ max |(z₁ : ℝ)| |(z₂ : ℝ)| := by
      rcases hz with h | h
      · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
      · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_right _ _)
    have hlp : 0 < Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|) := Real.log_pos (by linarith)
    dsimp [denom_fn]; positivity
  obtain ⟨c_fin, hc_fin_pos, hc_fin⟩ :
      ∃ c_fin : ℝ, 0 < c_fin ∧ ∀ p ∈ F_box,
        c_fin < |(p.1 : ℝ) * φ τ + p.2| * denom_fn p := by
    rcases F_box.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, zero_lt_one, fun p hp ↦ by simp [hempty] at hp⟩
    · obtain ⟨w, hw, hwmin⟩ := Set.exists_min_image F_box
        (fun p ↦ |(p.1 : ℝ) * φ τ + p.2| * denom_fn p) hF_fin hne
      have hw_pos : 0 < |(w.1 : ℝ) * φ τ + w.2| * denom_fn w :=
        mul_pos (h_phi_pos w.1 w.2 hw.1) (h_denom_pos w.1 w.2 hw.1)
      exact ⟨(|(w.1 : ℝ) * φ τ + w.2| * denom_fn w) / 2, half_pos hw_pos,
        fun p hp ↦ lt_of_lt_of_le (half_lt_self hw_pos) (hwmin p hp)⟩
  let S_rat : ℝ := 2 + |φ τ|
  let K_bern : ℕ := Nat.ceil S_rat + 1
  have hS_pos : 0 < S_rat := by positivity
  have hK_ge_S : S_rat ≤ K_bern := (Nat.le_ceil S_rat).trans (by exact_mod_cast Nat.le_succ _)
  have hK_pos : (0 : ℝ) < K_bern := hS_pos.trans_le hK_ge_S
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := min c_fin (min ((1 / 4) * (Real.log 2) ^ (1 + ε))
    ((1 / 2) * (1 / (K_bern : ℝ) ^ (1 + ε) / S_rat)))
  have hc₀ : 0 < c₀ := lt_min hc_fin_pos (lt_min (by positivity) (by positivity))
  refine ⟨c₀ * |β τ|, mul_pos hc₀ (abs_pos.mpr hβ_ne), fun z₁ z₂ hz ↦ ?_⟩
  have h_prod_eq : |(z₁ : ℝ) * α τ + (z₂ : ℝ) * β τ| =
      |β τ| * |(z₁ : ℝ) * φ τ + z₂| := by
    have heq : (z₁ : ℝ) * α τ + (z₂ : ℝ) * β τ = β τ * ((z₁ : ℝ) * φ τ + z₂) := by
      rw [← h_ratio_eq]; field_simp [hβ_ne]
    rw [heq, abs_mul]
  have h_lhs_eq : c₀ * |β τ| / denom_fn (z₁, z₂) = |β τ| * (c₀ / denom_fn (z₁, z₂)) := by ring
  rw [h_prod_eq, h_lhs_eq]
  refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr hβ_ne)
  rw [div_lt_iff₀ (h_denom_pos z₁ z₂ hz)]
  by_cases hmB : max z₁.natAbs z₂.natAbs ≤ B
  · exact (min_le_left _ _).trans_lt (hc_fin (z₁, z₂) ⟨hz, hmB⟩)
  · push Not at hmB
    have hm_ge1 : (1 : ℝ) ≤ max |(z₁ : ℝ)| |(z₂ : ℝ)| := by
      rcases hz with h | h
      · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
      · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_right _ _)
    have hdenom_ge_log2 : (Real.log 2) ^ (1 + ε) ≤ denom_fn (z₁, z₂) := by
      have hlog_le : Real.log 2 ≤ Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|) :=
        Real.log_le_log zero_lt_two (by linarith)
      have hpow_le : (Real.log 2) ^ (1 + ε) ≤
          (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + ε) :=
        Real.rpow_le_rpow hlog2_pos.le hlog_le (by positivity)
      dsimp [denom_fn]
      calc (Real.log 2) ^ (1 + ε)
          = 1 * (Real.log 2) ^ (1 + ε) := (one_mul _).symm
        _ ≤ max |(z₁ : ℝ)| |(z₂ : ℝ)| *
              (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + ε) :=
            mul_le_mul hm_ge1 hpow_le (by positivity) (by positivity)
    by_cases h_ge_half : (1 / 2 : ℝ) ≤ |(z₁ : ℝ) * φ τ + z₂|
    · have hc0_lt : c₀ < (1 / 2) * (Real.log 2) ^ (1 + ε) :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by
          have : 0 < (Real.log 2) ^ (1 + ε) := by positivity
          linarith)
      exact hc0_lt.trans_le (mul_le_mul h_ge_half hdenom_ge_log2 (by positivity) (abs_nonneg _))
    · push Not at h_ge_half
      have hz2_le : |(z₂ : ℝ)| ≤ |(z₁ : ℝ)| * |φ τ| + 1 / 2 := by
        have htri : |(z₂ : ℝ)| - |(z₁ : ℝ) * φ τ| ≤ |(z₁ : ℝ) * φ τ + z₂| := by
          have := abs_sub_abs_le_abs_add ((z₂ : ℝ)) ((z₁ : ℝ) * φ τ)
          rw [add_comm] at this; exact this
        rw [abs_mul] at htri
        linarith
      have hz1_ge : Q ≤ z₁.natAbs := by
        by_contra! hz1_lt
        have hz2_r : ((z₂.natAbs : ℕ) : ℝ) ≤ (Q : ℝ) * |φ τ| + 2 := by
          have hz1_r : |(z₁ : ℝ)| ≤ (Q : ℝ) := by
            have h1 : (z₁.natAbs : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hz1_lt.le
            simpa [Int.cast_abs] using (by exact_mod_cast h1 : ((z₁.natAbs : ℤ) : ℝ) ≤ (Q : ℝ))
          have h1 : |(z₁ : ℝ)| * |φ τ| ≤ (Q : ℝ) * |φ τ| :=
            mul_le_mul_of_nonneg_right hz1_r (abs_nonneg _)
          have h2 : ((z₂.natAbs : ℕ) : ℝ) = |(z₂ : ℝ)| := by simp [Int.cast_abs]
          linarith
        have hz2_le_B : z₂.natAbs ≤ B := by
          have hceil : ((z₂.natAbs : ℕ) : ℝ) ≤ (Nat.ceil ((Q : ℝ) * |φ τ| + 2) : ℝ) :=
            hz2_r.trans (Nat.le_ceil _)
          have hceil_nat : z₂.natAbs ≤ Nat.ceil ((Q : ℝ) * |φ τ| + 2) := by exact_mod_cast hceil
          omega
        exact absurd (max_le (by omega) hz2_le_B) (not_le_of_gt hmB)
      have hz1_pos : 0 < z₁.natAbs := by
        by_contra! h0
        have hz10 : z₁ = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hz2ne : z₂ ≠ 0 := hz.resolve_left (not_not.mpr hz10)
        have h1 : (1 : ℝ) ≤ |(z₁ : ℝ) * φ τ + z₂| := by
          rw [hz10, Int.cast_zero, zero_mul, zero_add]
          exact_mod_cast Int.one_le_abs hz2ne
        linarith
      have h_abs_eq : |(z₁ : ℝ) * φ τ + z₂| =
          |((z₁.natAbs : ℕ) : ℝ) * φ τ + (if 0 ≤ z₁ then z₂ else -z₂ : ℤ)| := by
        rcases le_or_gt 0 z₁ with hge | hlt
        · have hz1_abs : ((z₁.natAbs : ℕ) : ℝ) = (z₁ : ℝ) := by
            rw [← Int.cast_natCast]; exact congrArg Int.cast (Int.natAbs_of_nonneg hge)
          simp only [hge, ↓reduceIte, hz1_abs]
        · have hz1_abs : ((z₁.natAbs : ℕ) : ℝ) = -(z₁ : ℝ) := by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]
          simp only [not_le.mpr hlt, ↓reduceIte, Int.cast_neg, hz1_abs]
          rw [← abs_neg]; congr 1; ring
      have h_psi_lt : ψ z₁.natAbs < |(z₁ : ℝ) * φ τ + z₂| := by
        rw [h_abs_eq]
        exact hQ z₁.natAbs hz1_ge hz1_pos (if 0 ≤ z₁ then z₂ else -z₂)
      have h_z1p2_le : ((z₁.natAbs : ℕ) : ℝ) + 2 ≤ 3 * max |(z₁ : ℝ)| |(z₂ : ℝ)| := by
        have h1 : ((z₁.natAbs : ℕ) : ℝ) = |(z₁ : ℝ)| := by simp [Int.cast_abs]
        have h2 : |(z₁ : ℝ)| ≤ max |(z₁ : ℝ)| |(z₂ : ℝ)| := le_max_left _ _
        have h3 : (1 : ℝ) ≤ |(z₁ : ℝ)| := by
          rw [← h1]; exact_mod_cast hz1_pos
        linarith
      have h_z1p2_bern : ((z₁.natAbs : ℕ) : ℝ) + 2 ≤ (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|) ^ K_bern := by
        have h1 : ((z₁.natAbs : ℕ) : ℝ) + 2 ≤ 1 + (K_bern : ℝ) * max |(z₁ : ℝ)| |(z₂ : ℝ)| := by
          have h2 : (3 : ℝ) ≤ (K_bern : ℝ) := by
            have : (2 : ℝ) ≤ S_rat := by dsimp [S_rat]; linarith [abs_nonneg (φ τ)]
            have : (3 : ℝ) ≤ S_rat + 1 := by linarith
            have : (Nat.ceil S_rat : ℝ) + 1 ≤ (K_bern : ℝ) := by dsimp [K_bern]; push_cast; linarith
            linarith [Nat.le_ceil S_rat]
          calc ((z₁.natAbs : ℕ) : ℝ) + 2 ≤ 3 * max |(z₁ : ℝ)| |(z₂ : ℝ)| := h_z1p2_le
            _ ≤ (K_bern : ℝ) * max |(z₁ : ℝ)| |(z₂ : ℝ)| :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ 1 + (K_bern : ℝ) * max |(z₁ : ℝ)| |(z₂ : ℝ)| := by linarith
        exact h1.trans (one_add_mul_le_pow (by linarith) K_bern)
      have h_log_le : Real.log (((z₁.natAbs : ℕ) : ℝ) + 2) ≤
          (K_bern : ℝ) * Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|) := by
        have h_z1_nn : (0 : ℝ) ≤ (z₁.natAbs : ℕ) := Nat.cast_nonneg _
        have hpos_arg : 0 < ((z₁.natAbs : ℕ) : ℝ) + 2 := by linarith
        have h1 := Real.log_le_log hpos_arg h_z1p2_bern
        rwa [Real.log_pow] at h1
      have h_log_pow : (Real.log (((z₁.natAbs : ℕ) : ℝ) + 2)) ^ (1 + ε) ≤
          (K_bern : ℝ) ^ (1 + ε) * (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + ε) := by
        have h_z1_nn : (0 : ℝ) ≤ (z₁.natAbs : ℕ) := Nat.cast_nonneg _
        have hlog_pos1 : 0 < Real.log (((z₁.natAbs : ℕ) : ℝ) + 2) :=
          Real.log_pos (by linarith : 1 < ((z₁.natAbs : ℕ) : ℝ) + 2)
        have hlog_pos2 : 0 ≤ Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|) :=
          Real.log_nonneg (by linarith)
        have h1 := Real.rpow_le_rpow hlog_pos1.le h_log_le (by positivity : 0 ≤ 1 + ε)
        rwa [Real.mul_rpow hK_pos.le hlog_pos2] at h1
      have h_psi_denom : ((1 : ℝ) / (3 * (K_bern : ℝ) ^ (1 + ε))) ≤
          ψ z₁.natAbs * denom_fn (z₁, z₂) := by
        have h_z1_nn : (0 : ℝ) ≤ (z₁.natAbs : ℕ) := Nat.cast_nonneg _
        have hlogp : 0 < Real.log (((z₁.natAbs : ℕ) : ℝ) + 2) := Real.log_pos (by linarith)
        have hden_pos_psi : 0 < (((z₁.natAbs : ℕ) : ℝ) + 2) *
            (Real.log (((z₁.natAbs : ℕ) : ℝ) + 2)) ^ (1 + ε) := by positivity
        have hlog_m_nn : 0 ≤ Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|) :=
          Real.log_nonneg (by linarith)
        have hprod_le : (((z₁.natAbs : ℕ) : ℝ) + 2) *
            (Real.log (((z₁.natAbs : ℕ) : ℝ) + 2)) ^ (1 + ε) ≤
            (3 * (K_bern : ℝ) ^ (1 + ε)) * denom_fn (z₁, z₂) := by
          dsimp [denom_fn]
          calc (((z₁.natAbs : ℕ) : ℝ) + 2) * (Real.log (((z₁.natAbs : ℕ) : ℝ) + 2)) ^ (1 + ε)
              ≤ (3 * max |(z₁ : ℝ)| |(z₂ : ℝ)|) *
                  ((K_bern : ℝ) ^ (1 + ε) *
                    (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + ε)) :=
                mul_le_mul h_z1p2_le h_log_pow (Real.rpow_nonneg hlogp.le _) (by positivity)
            _ = (3 * (K_bern : ℝ) ^ (1 + ε)) * (max |(z₁ : ℝ)| |(z₂ : ℝ)| *
                  (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + ε)) := by ring
        dsimp [ψ]
        rw [one_div_mul_eq_div, le_div_iff₀ hden_pos_psi, one_div_mul_eq_div,
          div_le_iff₀ (by positivity)]
        linarith
      have hc0_le_scale : c₀ ≤ (1 / 2) * (1 / (K_bern : ℝ) ^ (1 + ε) / S_rat) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h_scale_lt : c₀ ≤ 1 / (3 * (K_bern : ℝ) ^ (1 + ε)) := by
        have hS2 : (2 : ℝ) ≤ S_rat := by dsimp [S_rat]; linarith [abs_nonneg (φ τ)]
        have hK_rpow_pos : (0 : ℝ) < (K_bern : ℝ) ^ (1 + ε) := by positivity
        have h1 : (1 / 2) * (1 / (K_bern : ℝ) ^ (1 + ε) / S_rat) ≤
            1 / (4 * (K_bern : ℝ) ^ (1 + ε)) := by
          have heq_l : (1 / 2 : ℝ) * (1 / (K_bern : ℝ) ^ (1 + ε) / S_rat) =
              1 / (2 * S_rat * (K_bern : ℝ) ^ (1 + ε)) := by ring_nf
          rw [heq_l]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have h2 : 1 / (4 * (K_bern : ℝ) ^ (1 + ε)) ≤ 1 / (3 * (K_bern : ℝ) ^ (1 + ε)) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
        exact hc0_le_scale.trans (h1.trans h2)
      have h_mul_lt := mul_lt_mul_of_pos_right h_psi_lt (h_denom_pos z₁ z₂ hz)
      exact (h_scale_lt.trans h_psi_denom).trans_lt h_mul_lt

/-- **Lemma 3**: Let $\Gamma \subseteq \mathbb{R}^2$ be a
full-rank lattice and let $\mathbf{L} = (\ell_1, \dots, \ell_n)$ have nonzero coefficients. Then
for Lebesgue-almost every $\tau \in \mathbb{R}$, $\mathbf{L}$ is logarithmically badly
approximable with respect to $D_\tau \Gamma$. -/
theorem ae_isLogBadlyApproximable_hyperbolicShiftLattice {n : ℕ}
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (hcoeffs : HasNonzeroCoeffs L) :
    ∀ᵐ τ : ℝ, IsLogBadlyApproximable L (hyperbolicShiftLattice τ Γ) := by
  classical
  let b := (IsZLattice.basis Γ).ofZLatticeBasis ℝ
  let A₀ : ℝ := b 0 0
  let A₁ : ℝ := b 1 0
  let B₀ : ℝ := b 0 1
  let B₁ : ℝ := b 1 1
  have hdet : A₀ * B₁ - A₁ * B₀ ≠ 0 := by
    intro h0
    have hlindep : LinearIndependent ℝ (⇑b) := b.linearIndependent
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun j i : Fin 2 ↦ b i j)
    have hdet_mat : M.det = 0 := by
      rw [Matrix.det_fin_two]; dsimp [M, A₀, A₁, B₀, B₁] at h0 ⊢; linarith
    rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_mat
    obtain ⟨w, hw0, hmul⟩ := hdet_mat
    have hcomb : ∑ i : Fin 2, w i • b i = 0 := by
      ext j
      have hj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply, M,
        Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hj ⊢
      exact hj
    exact hw0 (funext (Fintype.linearIndependent_iff.mp hlindep w hcomb))
  have hε_one : ∀ i : Fin n, ∀ᵐ τ : ℝ, ∃ c : ℝ, 0 < c ∧
      ∀ z₁ z₂ : ℤ, (z₁ ≠ 0 ∨ z₂ ≠ 0) →
        c / (max |(z₁ : ℝ)| |(z₂ : ℝ)| *
            (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + (1 : ℝ))) <
          |(z₁ : ℝ) * (A₀ * (2 : ℝ) ^ τ * L i (Pi.single 0 1) +
              B₀ * (2 : ℝ) ^ (-τ) * L i (Pi.single 1 1)) +
            (z₂ : ℝ) * (A₁ * (2 : ℝ) ^ τ * L i (Pi.single 0 1) +
              B₁ * (2 : ℝ) ^ (-τ) * L i (Pi.single 1 1))| := by
    intro i
    have h := ae_logBad_one_form_of_det_ne_zero (a₁₁ := A₀) (a₁₂ := A₁) (a₂₁ := B₀) (a₂₂ := B₁)
      hdet (hcoeffs i 0) (hcoeffs i 1) zero_lt_one
    refine h.mono fun τ ⟨c, hc, hbd⟩ ↦ ⟨c, hc, fun z₁ z₂ hz ↦ ?_⟩
    simpa [mul_assoc, mul_left_comm, mul_comm] using hbd z₁ z₂ hz
  have hall : ∀ᵐ τ : ℝ, ∀ i : Fin n, ∃ c : ℝ, 0 < c ∧
      ∀ z₁ z₂ : ℤ, (z₁ ≠ 0 ∨ z₂ ≠ 0) →
        c / (max |(z₁ : ℝ)| |(z₂ : ℝ)| *
            (Real.log (1 + max |(z₁ : ℝ)| |(z₂ : ℝ)|)) ^ (1 + (1 : ℝ))) <
          |(z₁ : ℝ) * (A₀ * (2 : ℝ) ^ τ * L i (Pi.single 0 1) +
              B₀ * (2 : ℝ) ^ (-τ) * L i (Pi.single 1 1)) +
            (z₂ : ℝ) * (A₁ * (2 : ℝ) ^ τ * L i (Pi.single 0 1) +
              B₁ * (2 : ℝ) ^ (-τ) * L i (Pi.single 1 1))| :=
    ae_all_iff.mpr hε_one
  refine hall.mono fun τ hτ ↦ ?_
  choose ci hci_pos hci using hτ
  let K_inv : ℝ := max (|B₁| + |A₁|) (|A₀| + |B₀|) * max ((2 : ℝ) ^ (-τ)) ((2 : ℝ) ^ τ) /
    |A₀ * B₁ - B₀ * A₁| + 1
  have hK_inv_pos : 0 < K_inv := by positivity
  let K_bern : ℕ := Nat.ceil K_inv + 1
  have hK_ge_Kinv : K_inv ≤ K_bern := (Nat.le_ceil K_inv).trans (by exact_mod_cast Nat.le_succ _)
  have hK_bern_ge1 : (1 : ℝ) ≤ K_bern := by exact_mod_cast (by omega : 1 ≤ K_bern)
  have hc_min_ex : ∃ c_raw : ℝ, 0 < c_raw ∧ ∀ i : Fin n, c_raw ≤ ci i := by
    rcases n with _ | m
    · exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ ci hne
      exact ⟨ci i₀, hci_pos i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨c_raw, hc_raw_pos, hc_raw_le⟩ := hc_min_ex
  let c : ℝ := c_raw / (2 * K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ)))
  refine ⟨1, zero_lt_one, c, by positivity, fun i x hx_mem hx0 ↦ ?_⟩
  rw [hyperbolicShiftLattice_def, Submodule.mem_map] at hx_mem
  obtain ⟨y, hyΓ, rfl⟩ := hx_mem
  have hy_ne : y ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
  have hy_span : y ∈ Submodule.span ℤ (Set.range (⇑b)) := by
    have hlat : Submodule.span ℤ (Set.range (⇑b)) = Γ := by
      dsimp [b]; exact (IsZLattice.basis Γ).ofZLatticeBasis_span ℝ
    exact hlat.symm ▸ hyΓ
  rw [Submodule.mem_span_range_iff_exists_fun] at hy_span
  obtain ⟨z, rfl⟩ := hy_span
  let z₁ : ℤ := z 0
  let z₂ : ℤ := z 1
  have hz_ne : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra! h0
    apply hy_ne
    rw [Fin.sum_univ_two, show z 0 = 0 from h0.1, show z 1 = 0 from h0.2]
    simp
  have hx_eq_vec : (hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1) =
      ![(2 : ℝ) ^ τ * ((z₁ : ℝ) * A₀ + (z₂ : ℝ) * A₁),
        (2 : ℝ) ^ (-τ) * ((z₁ : ℝ) * B₀ + (z₂ : ℝ) * B₁)] := by
    ext j; fin_cases j
    · simp [hyperbolicDiag_apply, Fin.sum_univ_two, zsmul_eq_mul, z₁, z₂, A₀, A₁]
    · simp [hyperbolicDiag_apply, Fin.sum_univ_two, zsmul_eq_mul, z₁, z₂, B₀, B₁]
  have hLi_eq : L i ((hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)) =
      (z₁ : ℝ) * (A₀ * (2 : ℝ) ^ τ * L i (Pi.single 0 1) +
          B₀ * (2 : ℝ) ^ (-τ) * L i (Pi.single 1 1)) +
        (z₂ : ℝ) * (A₁ * (2 : ℝ) ^ τ * L i (Pi.single 0 1) +
          B₁ * (2 : ℝ) ^ (-τ) * L i (Pi.single 1 1)) := by
    have hvec_decomp : ∀ v : Fin 2 → ℝ, v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 1 := by
      intro v; ext k; fin_cases k <;> simp
    rw [hx_eq_vec]
    rw [hvec_decomp ![(2 : ℝ) ^ τ * ((z₁ : ℝ) * A₀ + (z₂ : ℝ) * A₁),
      (2 : ℝ) ^ (-τ) * ((z₁ : ℝ) * B₀ + (z₂ : ℝ) * B₁)]]
    simp only [map_add, map_smul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have h_ci_lt := hci i z₁ z₂ hz_ne
  rw [← hLi_eq] at h_ci_lt
  let M_z : ℝ := max |(z₁ : ℝ)| |(z₂ : ℝ)|
  have hM_ge1 : (1 : ℝ) ≤ M_z := by
    rcases hz_ne with h | h
    · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
    · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_right _ _)
  let x₀ := (hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1) 0
  let x₁ := (hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1) 1
  have h_y0_eq : (z₁ : ℝ) * A₀ + (z₂ : ℝ) * A₁ = (2 : ℝ) ^ (-τ) * x₀ := by
    change _ = (2 : ℝ) ^ (-τ) * ((hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1) 0)
    rw [hx_eq_vec, Matrix.cons_val_zero, ← mul_assoc, ← Real.rpow_add zero_lt_two,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have h_y1_eq : (z₁ : ℝ) * B₀ + (z₂ : ℝ) * B₁ = (2 : ℝ) ^ τ * x₁ := by
    change _ = (2 : ℝ) ^ τ * ((hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1) 1)
    rw [hx_eq_vec]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
  have h_cramer1 : (A₀ * B₁ - B₀ * A₁) * (z₁ : ℝ) =
      B₁ * ((2 : ℝ) ^ (-τ) * x₀) - A₁ * ((2 : ℝ) ^ τ * x₁) := by
    rw [← h_y0_eq, ← h_y1_eq]; ring
  have h_cramer2 : (A₀ * B₁ - B₀ * A₁) * (z₂ : ℝ) =
      A₀ * ((2 : ℝ) ^ τ * x₁) - B₀ * ((2 : ℝ) ^ (-τ) * x₀) := by
    rw [← h_y0_eq, ← h_y1_eq]; ring
  have h_det_pos : 0 < |A₀ * B₁ - B₀ * A₁| := abs_pos.mpr (by intro h; apply hdet; linarith)
  have h_x0_le : |x₀| ≤ ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ :=
    norm_le_pi_norm ((hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)) 0
  have h_x1_le : |x₁| ≤ ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ :=
    norm_le_pi_norm ((hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)) 1
  have hM_le_Kinv : M_z ≤ K_inv * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
    let D := max ((2 : ℝ) ^ (-τ)) ((2 : ℝ) ^ τ)
    have hD_nn : 0 ≤ D := by positivity
    have hx0D : |(2 : ℝ) ^ (-τ) * x₀| ≤
        D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two (-τ))]
      exact mul_le_mul (le_max_left _ _) h_x0_le (abs_nonneg _) hD_nn
    have hx1D : |(2 : ℝ) ^ τ * x₁| ≤ D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two τ)]
      exact mul_le_mul (le_max_right _ _) h_x1_le (abs_nonneg _) hD_nn
    have h_mz_det : |A₀ * B₁ - B₀ * A₁| * M_z ≤
        max (|B₁| + |A₁|) (|A₀| + |B₀|) * D *
          ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
      rw [mul_max_of_nonneg _ _ h_det_pos.le]
      refine max_le ?_ ?_
      · calc |A₀ * B₁ - B₀ * A₁| * |(z₁ : ℝ)|
            = |(A₀ * B₁ - B₀ * A₁) * (z₁ : ℝ)| := (abs_mul _ _).symm
          _ = |B₁ * ((2 : ℝ) ^ (-τ) * x₀) - A₁ * ((2 : ℝ) ^ τ * x₁)| := by rw [h_cramer1]
          _ ≤ |B₁ * ((2 : ℝ) ^ (-τ) * x₀)| + |A₁ * ((2 : ℝ) ^ τ * x₁)| := abs_sub _ _
          _ = |B₁| * |(2 : ℝ) ^ (-τ) * x₀| + |A₁| * |(2 : ℝ) ^ τ * x₁| := by
              rw [abs_mul B₁ ((2 : ℝ) ^ (-τ) * x₀), abs_mul A₁ ((2 : ℝ) ^ τ * x₁)]
          _ ≤ |B₁| * (D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) +
                |A₁| * (D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) := by gcongr
          _ = (|B₁| + |A₁|) * D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by ring
          _ ≤ max (|B₁| + |A₁|) (|A₀| + |B₀|) * D *
                ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
              gcongr; exact le_max_left _ _
      · calc |A₀ * B₁ - B₀ * A₁| * |(z₂ : ℝ)|
            = |(A₀ * B₁ - B₀ * A₁) * (z₂ : ℝ)| := (abs_mul _ _).symm
          _ = |A₀ * ((2 : ℝ) ^ τ * x₁) - B₀ * ((2 : ℝ) ^ (-τ) * x₀)| := by rw [h_cramer2]
          _ ≤ |A₀ * ((2 : ℝ) ^ τ * x₁)| + |B₀ * ((2 : ℝ) ^ (-τ) * x₀)| := abs_sub _ _
          _ = |A₀| * |(2 : ℝ) ^ τ * x₁| + |B₀| * |(2 : ℝ) ^ (-τ) * x₀| := by
              rw [abs_mul A₀ ((2 : ℝ) ^ τ * x₁), abs_mul B₀ ((2 : ℝ) ^ (-τ) * x₀)]
          _ ≤ |A₀| * (D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) +
                |B₀| * (D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) := by gcongr
          _ = (|A₀| + |B₀|) * D * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by ring
          _ ≤ max (|B₁| + |A₁|) (|A₀| + |B₀|) * D *
                ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
              gcongr; exact le_max_right _ _
    have hdiv : M_z ≤ (max (|B₁| + |A₁|) (|A₀| + |B₀|) * D / |A₀ * B₁ - B₀ * A₁|) *
        ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by
      rw [← mul_div_right_comm]
      exact (le_div_iff₀' h_det_pos).mpr h_mz_det
    exact hdiv.trans (mul_le_mul_of_nonneg_right (by dsimp [K_inv, D]; linarith) (norm_nonneg _))
  have hnorm_pos_x : 0 < ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ :=
    norm_pos_iff.mpr hx0
  have h1pM_bern :
      1 + M_z ≤ (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) ^ K_bern := by
    calc 1 + M_z ≤ 1 + K_inv * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by linarith
      _ ≤ 1 + (K_bern : ℝ) * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ := by gcongr
      _ ≤ (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) ^ K_bern :=
          one_add_mul_le_pow
            (by linarith [norm_nonneg ((hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1))]) K_bern
  have hlog_le : Real.log (1 + M_z) ≤
      (K_bern : ℝ) * Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) := by
    have h1 := Real.log_le_log (by linarith) h1pM_bern
    rwa [Real.log_pow] at h1
  have hlog_pow :
      (Real.log (1 + M_z)) ^ (1 + (1 : ℝ)) ≤ (K_bern : ℝ) ^ (1 + (1 : ℝ)) *
        (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^ (1 + (1 : ℝ)) := by
    have hlogx_nn : 0 ≤ Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) :=
      Real.log_nonneg (by linarith)
    have h1 := Real.rpow_le_rpow (Real.log_pos (by linarith)).le hlog_le
      (by norm_num : 0 ≤ (1 : ℝ) + 1)
    rwa [Real.mul_rpow (by positivity) hlogx_nn] at h1
  have hden_M_le : M_z * (Real.log (1 + M_z)) ^ (1 + (1 : ℝ)) ≤
      (K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ))) *
        (‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
          (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^
            (1 + (1 : ℝ))) := by
    have hlogM_nn : 0 ≤ Real.log (1 + M_z) := Real.log_nonneg (by linarith)
    have hlogx_nn : 0 ≤ Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) :=
      Real.log_nonneg (by linarith)
    calc M_z * (Real.log (1 + M_z)) ^ (1 + (1 : ℝ))
        ≤ (K_inv * ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖) *
            ((K_bern : ℝ) ^ (1 + (1 : ℝ)) *
              (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^
                (1 + (1 : ℝ))) :=
          mul_le_mul hM_le_Kinv hlog_pow (Real.rpow_nonneg hlogM_nn _) (by positivity)
      _ = (K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ))) *
            (‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
              (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^
                (1 + (1 : ℝ))) := by ring
  have hden_M_pos : 0 < M_z * (Real.log (1 + M_z)) ^ (1 + (1 : ℝ)) := by
    have := Real.log_pos (by linarith : 1 < 1 + M_z)
    positivity
  have hden_x_pos : 0 < ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
      (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^ (1 + (1 : ℝ)) := by
    have := Real.log_pos (by linarith : 1 < 1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)
    positivity
  have h_left_le :
      c / (‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
          (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^ (1 + (1 : ℝ))) ≤
        ci i / (M_z * (Real.log (1 + M_z)) ^ (1 + (1 : ℝ))) := by
    have hc_mul : c * (K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ))) ≤ ci i := by
      have h1 : c_raw ≤ ci i := hc_raw_le i
      have hden_pos : 0 < K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ)) := by positivity
      calc c * (K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ))) = c_raw / 2 := by
            dsimp [c]; field_simp [hden_pos.ne']
        _ ≤ ci i := by linarith
    rw [div_le_div_iff₀ hden_x_pos hden_M_pos]
    calc c * (M_z * (Real.log (1 + M_z)) ^ (1 + (1 : ℝ)))
        ≤ c * ((K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ))) *
            (‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
              (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^
                (1 + (1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hden_M_le (by positivity)
      _ = (c * (K_inv * (K_bern : ℝ) ^ (1 + (1 : ℝ)))) *
            (‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
              (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^
                (1 + (1 : ℝ))) := by ring
      _ ≤ ci i * (‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖ *
            (Real.log (1 + ‖(hyperbolicDiag τ) (∑ i_1 : Fin 2, z i_1 • b i_1)‖)) ^
              (1 + (1 : ℝ))) :=
          mul_le_mul_of_nonneg_right hc_mul hden_x_pos.le
  exact h_left_le.trans_lt h_ci_lt

theorem exists_tau_isLogBadlyApproximable_hyperbolicShiftLattice {n : ℕ}
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (hcoeffs : HasNonzeroCoeffs L) :
    ∃ τ : ℝ, IsLogBadlyApproximable L (hyperbolicShiftLattice τ Γ) :=
  (ae_isLogBadlyApproximable_hyperbolicShiftLattice Γ L hcoeffs).exists

end Papers.arxiv_2603_06016
