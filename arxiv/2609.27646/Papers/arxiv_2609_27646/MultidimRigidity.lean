module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.HomogeneousClassification
public import Papers.arxiv_2609_27646.VrsWitnesses

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2609_27646.AffineLogSections
import Papers.arxiv_2609_27646.HomogeneousPowerClass
import Papers.arxiv_2609_27646.HomogeneousSharpness
import Papers.arxiv_2609_27646.TwoDimLogRigidity

/-!
# Higher-Dimensional Rigidity and Variable-Returns-to-Scale Classification

Formalization of Section 5.4 and Corollary 6.2 of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
Turki, Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph
Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`):

1. **Main rigidity theorem and homogeneity**:
   `Papers.arxiv_2609_27646.const_localReturnToScaleIndex_of_isFlatGraphOn` and
   `Papers.arxiv_2609_27646.exists_isHomogeneousOn_of_isFlatGraphOn`.
2. **Local classification of flat variable-returns-to-scale production functions**:
   `Papers.arxiv_2609_27646.vrs_flat_classification`.
3. **Intended-domain `n = 3` non-vacuity checks**: nonconstancy and joint application of the
   headline rigidity and classification theorems to `witnessDomain3` with non-constant exponents
   `witnessExpSq3` and `witnessExpDegOne3`, including rank-one locus inhabitation.

## Main declarations

- `Papers.arxiv_2609_27646.const_localReturnToScaleIndex_of_isFlatGraphOn`,
  `Papers.arxiv_2609_27646.exists_isHomogeneousOn_of_isFlatGraphOn`,
  `Papers.arxiv_2609_27646.vrs_flat_classification`,
  `Papers.arxiv_2609_27646.not_const_witnessPowerLinear3`,
  `Papers.arxiv_2609_27646.not_const_witnessDegOne3`,
  `Papers.arxiv_2609_27646.jointWitness_vrs_powerLinear3`,
  `Papers.arxiv_2609_27646.jointWitness_vrs_degOne3`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`:
- Section 5.4 (`\label{thm:main-rigidity}`, lines 1274–1360):
  `Papers.arxiv_2609_27646.const_localReturnToScaleIndex_of_isFlatGraphOn`,
  `Papers.arxiv_2609_27646.exists_isHomogeneousOn_of_isFlatGraphOn`.
- Section 6 (`\label{cor:local-classification-production}`, lines 1607–1657):
  `Papers.arxiv_2609_27646.vrs_flat_classification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Filter Set Topology
open TauCeti.PDE (hessianMatrix hessianMatrix_apply)
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### Main rigidity theorem and homogeneity (Section 5.4) -/

section MainRigidity

private lemma fderiv_logReturnToScale_eq_zero {n : ℕ} (hn : 2 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (hFlat : IsFlatGraphOn U Y)
    {u0 : EuclideanSpace ℝ (Fin (n - 1))}
    (hu0 : u0 ∈ logRatioDomain (lt_trans Nat.zero_lt_two hn) U) :
    fderiv ℝ (logReturnToScale U f) u0 = 0 := by
  let hn1 : 1 < n := lt_trans Nat.one_lt_two hn
  let hn0 : 0 < n := lt_trans Nat.zero_lt_one hn1
  let D : Set (EuclideanSpace ℝ (Fin (n - 1))) := logRatioDomain hn0 U
  have hD_open : IsOpen D := isOpen_logRatioDomain hn0 hY.isOpen hY.subset_posOrthant
  have hH_cd : ContDiffOn ℝ 2 (logBaseFun U A f) D :=
    contDiffOn_logBaseFun hn0 hY.isOpen hY.subset_posOrthant A hY.contDiffOn_f
      hY.isHomogeneousOn_f
  have hR_cd : ContDiffOn ℝ 2 (logReturnToScale U f) D :=
    contDiffOn_logReturnToScale hn0 hY.isOpen hY.subset_posOrthant hY.contDiffOn_f
      hY.isHomogeneousOn_f
  obtain ⟨v0, hv0⟩ := (mem_logRatioDomain_iff hn0 hY.subset_posOrthant).mp hu0
  have huv_dom : (u0, v0) ∈ logCoordDomain hn0 U :=
    (mem_logCoordDomain_iff hn0 hY.subset_posOrthant).mpr hv0
  have hCoordZero : ∀ i : Fin (n - 1),
      fderiv ℝ (logReturnToScale U f) u0 (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro i
    let L := affineLogSection u0 i
    let V := affineLogSectionDomain U u0 i
    let p0 : EuclideanSpace ℝ (Fin 2) := !₂[Real.exp (u0 i + v0), Real.exp v0]
    let J := coordLineComponent D u0 i
    obtain ⟨W₀, hW₀_open, hW₀_conn, hp0W₀, hW₀V, hIW₀J, hdet, hrep⟩ :=
      exists_affineLogSection_nhd hn1 hY hFlat huv_dom i
    let I : Set ℝ := (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' W₀
    have hW₀_pos : ∀ p ∈ W₀, ∀ k : Fin 2, 0 < p k := fun p hp ↦ (hW₀V hp).2
    have hL_cd : ContDiffOn ℝ 2 (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)) W₀ := by
      have hEq : (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)) =
          ⇑(affineLogSectionLinear u0 i).toContinuousLinearMap := rfl
      rw [hEq]
      exact (affineLogSectionLinear u0 i).toContinuousLinearMap.contDiff.contDiffOn
    have hYL_cd : ContDiffOn ℝ 2 (Y ∘ L) W₀ :=
      hY.contDiffOn.comp hL_cd fun p hp ↦ (hW₀V hp).1
    have hYL_pos : ∀ p ∈ W₀, 0 < (Y ∘ L) p := fun p hp ↦ hY.pos (hW₀V hp).1
    have hH_comp_cd : ContDiffOn ℝ 2 (logBaseFun U A f ∘ coordLine u0 i) I :=
      (hH_cd.comp ((contDiff_coordLine u0 i).of_le (by simp)).contDiffOn
        (mapsTo_coordLine_coordLineComponent D u0 i)).mono hIW₀J
    have hR_comp_cd : ContDiffOn ℝ 2 (logReturnToScale U f ∘ coordLine u0 i) I :=
      (contDiffOn_comp_coordLine hR_cd u0 i).mono hIW₀J
    have hdet' : ∀ p ∈ W₀,
        (Matrix.of fun a b : Fin 2 ↦
          fderiv ℝ (fderiv ℝ (Y ∘ L)) p
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)).det = 0 := by
      intro p hp
      have hM : (Matrix.of fun a b : Fin 2 ↦
          fderiv ℝ (fderiv ℝ (Y ∘ L)) p
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) =
          hessianMatrix (Y ∘ L) p := by
        ext a b
        simp [hessianMatrix_apply]
      rw [hM]
      exact hdet p hp
    obtain ⟨c, hc⟩ := const_of_det_hessian_eq_zero_of_logRepresentation hW₀_open hW₀_conn hW₀_pos
      hYL_cd hYL_pos hH_comp_cd hR_comp_cd hrep hdet'
    have hI_open : IsOpen I := isOpen_logRatioImage2D hW₀_open hW₀_pos
    have hu0i_I : u0 i ∈ I := by
      refine ⟨p0, hp0W₀, ?_⟩
      change Real.log (Real.exp (u0 i + v0) / Real.exp v0) = u0 i
      rw [← Real.exp_sub, add_sub_cancel_right, Real.log_exp]
    have hEv : (logReturnToScale U f ∘ coordLine u0 i) =ᶠ[𝓝 (u0 i)] fun _ ↦ c :=
      Filter.eventually_of_mem (hI_open.mem_nhds hu0i_I) hc
    have hDeriv0 : deriv (logReturnToScale U f ∘ coordLine u0 i) (u0 i) = 0 := by
      rw [hEv.deriv_eq, deriv_const]
    rw [← deriv_comp_coordLine_self hD_open hR_cd hu0 i]
    exact hDeriv0
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv_expand : v = ∑ i : Fin (n - 1), v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.inner_single_left] using
      (EuclideanSpace.basisFun (Fin (n - 1)) ℝ).sum_repr' v |>.symm
  rw [hv_expand, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, hCoordZero i, smul_zero]

/-- **Main rigidity theorem**: if `n > 2` and a variable-returns-to-scale Cobb--Douglas production
function `Y` on a connected open set `U ⊆ posOrthant n` has a flat graph hypersurface on `U`, then
its local return-to-scale index `∑ α, f α x` is a constant `β ∈ ℝ` throughout `U`. -/
theorem const_localReturnToScaleIndex_of_isFlatGraphOn {n : ℕ} (hn : 2 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (hFlat : IsFlatGraphOn U Y) :
    ∃ β : ℝ, ∀ x ∈ U, localReturnToScaleIndex f x = β := by
  let hn0 : 0 < n := lt_trans Nat.zero_lt_two hn
  let D : Set (EuclideanSpace ℝ (Fin (n - 1))) := logRatioDomain hn0 U
  have hD_open : IsOpen D := isOpen_logRatioDomain hn0 hY.isOpen hY.subset_posOrthant
  have hD_conn : IsPreconnected D :=
    isPreconnected_logRatioDomain hn0 hY.isPreconnected hY.subset_posOrthant
  have hR_cd : ContDiffOn ℝ 2 (logReturnToScale U f) D :=
    contDiffOn_logReturnToScale hn0 hY.isOpen hY.subset_posOrthant hY.contDiffOn_f
      hY.isHomogeneousOn_f
  have hR_diff : DifferentiableOn ℝ (logReturnToScale U f) D :=
    hR_cd.differentiableOn (by decide)
  have hR_deriv : D.EqOn (fderiv ℝ (logReturnToScale U f)) 0 :=
    fun _ hu ↦ fderiv_logReturnToScale_eq_zero hn hY hFlat hu
  obtain ⟨β, hβ⟩ := hD_open.exists_is_const_of_fderiv_eq_zero hD_conn hR_diff hR_deriv
  refine ⟨β, fun x hx ↦ ?_⟩
  rw [← logReturnToScale_comp_logRatioCoord hn0 hY.subset_posOrthant hY.isHomogeneousOn_f hx]
  exact hβ _ (logRatioCoord_mem_logRatioDomain hn0 hx)

/-- **Homogeneity corollary**: every flat variable-returns-to-scale Cobb--Douglas production
function with `n > 2` inputs is homogeneous of some constant degree `β` on `U`. -/
theorem exists_isHomogeneousOn_of_isFlatGraphOn {n : ℕ} (hn : 2 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (hFlat : IsFlatGraphOn U Y) :
    ∃ β : ℝ, IsHomogeneousOn U β Y :=
  (isHomogeneousOn_iff_const_localReturnToScaleIndex hY).mpr
    (const_localReturnToScaleIndex_of_isFlatGraphOn hn hY hFlat)

end MainRigidity

/-! ### Local classification of flat VRS production functions (Corollary 6.2) -/

section VrsClassification

/-- **Local classification of flat variable-returns-to-scale Cobb--Douglas production functions**:
for `n > 2`, if `Y` is a nonconstant variable-returns-to-scale Cobb--Douglas production function on
a connected open set `U ⊆ posOrthant n` with a flat graph hypersurface, then its local
return-to-scale index is a nonzero constant `β`, and:
1. if `β ≠ 1`, then `Y x = C * ⟪c, x⟫_ℝ ^ β` on `U` for some `c ≠ 0` and `C > 0` with
   `∀ x ∈ U, 0 < ⟪c, x⟫_ℝ`;
2. if `β = 1`, then every point of the rank-one Hessian locus `rankOneSet U Y` has a neighborhood
   admitting a `C¹` regular-curve envelope `Y x = ⟪a (τ x), x⟫_ℝ` with `⟪deriv a (τ x), x⟫_ℝ = 0`,
   and `Y` is linear on every connected open region where `hessianMatrix Y = 0`.
Conversely, every power-linear form `C * ⟪c, x⟫_ℝ ^ β` has a flat graph, every local `C¹` envelope
region over an open set `I ⊆ ℝ` has a flat graph on that neighborhood, and every linear functional
`x ↦ ⟪c, x⟫_ℝ` has a flat graph on every open set. -/
theorem vrs_flat_classification {n : ℕ} (hn : 2 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (hNonConst : ¬ ∃ C : ℝ, ∀ x ∈ U, Y x = C) :
    (IsFlatGraphOn U Y →
      ∃ β : ℝ, β ≠ 0 ∧ (∀ x ∈ U, localReturnToScaleIndex f x = β) ∧
        (β ≠ 1 →
          ∃ (c : EuclideanSpace ℝ (Fin n)) (C : ℝ),
            c ≠ 0 ∧ 0 < C ∧ (∀ x ∈ U, 0 < ⟪c, x⟫_ℝ) ∧
              ∀ x ∈ U, Y x = C * ⟪c, x⟫_ℝ ^ β) ∧
        (β = 1 →
          IsOpen (rankOneSet U Y) ∧
          (∀ p ∈ rankOneSet U Y,
            ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (a₀ b₀ : ℝ)
              (a : ℝ → EuclideanSpace ℝ (Fin n)) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
              IsOpen V ∧ p ∈ V ∧ V ⊆ rankOneSet U Y ∧ a₀ < b₀ ∧
              ContDiffOn ℝ 1 a (Ioo a₀ b₀) ∧ (∀ t ∈ Ioo a₀ b₀, deriv a t ≠ 0) ∧
              ContDiffOn ℝ 1 τ V ∧ Set.MapsTo τ V (Ioo a₀ b₀) ∧
              (∀ x ∈ V, Y x = ⟪a (τ x), x⟫_ℝ) ∧
              ∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0) ∧
          (∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → IsPreconnected V → V ⊆ U →
            (∀ x ∈ V, hessianMatrix Y x = 0) →
            ∃ c : EuclideanSpace ℝ (Fin n), ∀ x ∈ V, Y x = ⟪c, x⟫_ℝ))) ∧
    ((∀ (c : EuclideanSpace ℝ (Fin n)) (C β : ℝ),
        (∀ x ∈ U, 0 < ⟪c, x⟫_ℝ) → IsFlatGraphOn U (fun x ↦ C * ⟪c, x⟫_ℝ ^ β)) ∧
      (∀ (V : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
        (a : ℝ → EuclideanSpace ℝ (Fin n)) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V → V ⊆ U → IsOpen I →
        ContDiffOn ℝ 1 a I → ContDiffOn ℝ 1 τ V → Set.MapsTo τ V I →
        (∀ x ∈ V, Y x = ⟪a (τ x), x⟫_ℝ) → (∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0) →
        IsFlatGraphOn V Y) ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)),
        IsOpen V → IsFlatGraphOn V (fun x ↦ ⟪c, x⟫_ℝ)) := by
  let hn0 : 0 < n := lt_trans Nat.zero_lt_two hn
  refine ⟨fun hFlat ↦ ?_, ?_⟩
  · obtain ⟨β, hβ_rts⟩ := const_localReturnToScaleIndex_of_isFlatGraphOn hn hY hFlat
    have hHom : IsHomogeneousOn U β Y :=
      (hY.isHomogeneousOn_deg_iff β).mpr hβ_rts
    have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hNonConst (const_of_isHomogeneousOn_zero_of_isFlatGraphOn hY.isOpen
        hY.isPreconnected hY.contDiffOn hHom hFlat)
    have hClass := homogeneous_flat_classification hn0 hY.isOpen hY.isPreconnected hβ0
      hY.contDiffOn (fun x hx ↦ hY.pos hx) hHom
    refine ⟨β, hβ0, hβ_rts, ?_, ?_⟩
    · intro hβ1
      exact (hClass.1 hβ1).mp hFlat
    · intro hβ1
      exact (hClass.2 hβ1).1 hFlat
  · refine ⟨fun c C β hDot ↦ isFlatGraphOn_power_linear hY.isOpen hDot, ?_, ?_⟩
    · intro V I a τ hV hVU hI ha hτ hMaps hRep hEnv
      exact isFlatGraphOn_of_envelope_rep hV (hY.contDiffOn.mono hVU) hI ha hτ hMaps hRep hEnv
    · intro V c hV
      exact isFlatGraphOn_inner_const hV c

end VrsClassification

/-! ### Joint `n = 3` VRS non-vacuity and headline-theorem witnesses -/

section JointWitnesses

/-- The power-linear function `Y(x) = (x₀ + x₁ + x₂)²` is non-constant on `witnessDomain3`. -/
theorem not_const_witnessPowerLinear3 :
    ¬ ∃ C : ℝ, ∀ x ∈ witnessDomain3, (x 0 + x 1 + x 2) ^ 2 = C := by
  rintro ⟨C, hC⟩
  let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 1]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[3, 1, 1]
  have hxMem : x ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [x]
    · simp [x]
  have hyMem : y ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [y]
    · simp [y]
  have hxVal : (x 0 + x 1 + x 2) ^ 2 = 16 := by
    simp [x]
    norm_num
  have hyVal : (y 0 + y 1 + y 2) ^ 2 = 25 := by
    simp [y]
    norm_num
  have h1 := hC x hxMem
  have h2 := hC y hyMem
  rw [hxVal] at h1
  rw [hyVal] at h2
  linarith

/-- The degree-one effective two-input function `Y(x) = √(x₀² + x₁²)` is non-constant on
`witnessDomain3`. -/
theorem not_const_witnessDegOne3 :
    ¬ ∃ C : ℝ, ∀ x ∈ witnessDomain3, √(x 0 ^ 2 + x 1 ^ 2) = C := by
  rintro ⟨C, hC⟩
  let x : EuclideanSpace ℝ (Fin 3) := !₂[3, 4, 1]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[5, 12, 1]
  have hxMem : x ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [x]
    · simp [x]
  have hyMem : y ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [y]
    · simp [y]
  have hxVal : √(x 0 ^ 2 + x 1 ^ 2) = 5 := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 5 ^ 2 := by
      simp [x]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hyVal : √(y 0 ^ 2 + y 1 ^ 2) = 13 := by
    have hsq : y 0 ^ 2 + y 1 ^ 2 = 13 ^ 2 := by
      simp [y]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have h1 := hC x hxMem
  have h2 := hC y hyMem
  rw [hxVal] at h1
  rw [hyVal] at h2
  linarith

/-- **Joint `n = 3` non-constant VRS rigidity & classification witness (`β = 2`)**: on
`witnessDomain3` (with `2 < 3`), `(x₀ + x₁ + x₂)²` has genuine non-constant exponents
`witnessExpSq3`, satisfies `IsVrsCobbDouglas`, is non-constant with a flat graph hypersurface, and
exercises both `Papers.arxiv_2609_27646.const_localReturnToScaleIndex_of_isFlatGraphOn` and
`Papers.arxiv_2609_27646.vrs_flat_classification`. -/
theorem jointWitness_vrs_powerLinear3 :
    let Y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 + x 1 + x 2) ^ 2
    IsVrsCobbDouglas witnessDomain3 1 witnessExpSq3 Y ∧
    (¬ ∃ c : ℝ, ∀ x ∈ witnessDomain3, witnessExpSq3 0 x = c) ∧
    (¬ ∃ C : ℝ, ∀ x ∈ witnessDomain3, Y x = C) ∧
    IsFlatGraphOn witnessDomain3 Y ∧
    (∃ β : ℝ, β ≠ 0 ∧ β ≠ 1 ∧
      (∀ x ∈ witnessDomain3, localReturnToScaleIndex witnessExpSq3 x = β) ∧
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (C : ℝ),
        c ≠ 0 ∧ 0 < C ∧ (∀ x ∈ witnessDomain3, 0 < ⟪c, x⟫_ℝ) ∧
          ∀ x ∈ witnessDomain3, Y x = C * ⟪c, x⟫_ℝ ^ β) := by
  let Y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 + x 1 + x 2) ^ 2
  have hW := witnessPowerLinear3_flat_and_form
  have hY : IsVrsCobbDouglas witnessDomain3 1 witnessExpSq3 Y := hW.1
  have hFlat : IsFlatGraphOn witnessDomain3 Y := hW.2.1
  have hClass := (vrs_flat_classification (by decide : 2 < 3) hY
    not_const_witnessPowerLinear3).1 hFlat
  rcases hClass with ⟨β, hβ0, hβ_rts, hNonOne, _⟩
  have hβ_eq : β = 2 := by
    obtain ⟨x0, hx0⟩ := witnessDomain3_nonempty
    have h1 := hβ_rts x0 hx0
    rw [localReturnToScaleIndex_witnessExpSq3_apply] at h1
    exact h1.symm
  have hβ1 : β ≠ 1 := by
    rw [hβ_eq]
    norm_num
  exact ⟨hY, not_const_witnessExpSq3_zero, not_const_witnessPowerLinear3, hFlat,
    ⟨β, hβ0, hβ1, hβ_rts, hNonOne hβ1⟩⟩

/-- **Joint `n = 3` non-constant VRS rigidity & degree-one witness (`β = 1`)**: on
`witnessDomain3` (with `2 < 3`), `√(x₀² + x₁²)` has genuine non-constant exponents
`witnessExpDegOne3`, satisfies `IsVrsCobbDouglas`, is non-constant with a flat graph hypersurface,
nonempty open `rankOneSet`, and exercises `Papers.arxiv_2609_27646.vrs_flat_classification` in
the degree-one (`β = 1`) branch. -/
theorem jointWitness_vrs_degOne3 :
    let Y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ √(x 0 ^ 2 + x 1 ^ 2)
    IsVrsCobbDouglas witnessDomain3 1 witnessExpDegOne3 Y ∧
    (¬ ∃ c : ℝ, ∀ x ∈ witnessDomain3, witnessExpDegOne3 0 x = c) ∧
    (¬ ∃ C : ℝ, ∀ x ∈ witnessDomain3, Y x = C) ∧
    IsFlatGraphOn witnessDomain3 Y ∧
    (∀ x ∈ witnessDomain3, localReturnToScaleIndex witnessExpDegOne3 x = 1) ∧
    IsOpen (rankOneSet witnessDomain3 Y) ∧
    (rankOneSet witnessDomain3 Y).Nonempty := by
  let Y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ √(x 0 ^ 2 + x 1 ^ 2)
  have hDeg := isFlatGraphOn_sqrt_two_coords (n := 3) (by decide : 2 ≤ 3)
  have hFlat : IsFlatGraphOn witnessDomain3 Y := by
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    simpa only [Y, h0, h1] using hDeg.2.2.2.mono_set witnessDomain3_subset_posOrthant
  have hClass := (vrs_flat_classification (by decide : 2 < 3)
    isVrsCobbDouglas_witnessDegOne3 not_const_witnessDegOne3).1 hFlat
  rcases hClass with ⟨β, _, hβ_rts, _, hOne⟩
  have hβ_eq : β = 1 := by
    obtain ⟨x0, hx0⟩ := witnessDomain3_nonempty
    have h1 := hβ_rts x0 hx0
    rw [localReturnToScaleIndex_witnessDegOne3_apply] at h1
    exact h1.symm
  refine ⟨isVrsCobbDouglas_witnessDegOne3, not_const_witnessExpDegOne3_zero,
    not_const_witnessDegOne3, hFlat, fun x _ ↦ localReturnToScaleIndex_witnessDegOne3_apply x,
    (hOne hβ_eq).1, ⟨!₂[2, 1, 1], mem_rankOneSet_witnessDegOne3⟩⟩

end JointWitnesses

end

end Papers.arxiv_2609_27646
