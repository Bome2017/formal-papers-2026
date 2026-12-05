module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08882.OneCarbonMTHFR

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Pleiotropic vs. Coincidental Homeostasis in Hepatic One-Carbon Metabolism

Formalizes the pleiotropic vs. coincidental dichotomy at the end of Subsection 4.4
(`\label{sec:sexdiff}`, Definition `\label{definition_classification_homeostasis_pleio_coinc}`,
Figures 13–15) of Xinni Lin, Fernando Antoneli, and Yangyang Wang, *Automated Classification of
Homeostasis Structure in Input-Output Networks* (`arXiv:2603.08882v1`), under standard Lean axioms:

- **Choline (`cho`, pleiotropic)**: both shared blocks `A₁ = {bet-ald}` (`X_{bet-ald, bet-ald}`)
  and `L'(pc, cho)` (`X_{cho, pc}`) are irreducible common factors dividing both components of
  `misoVectorDet` (for `met` and `MTHFR`), witnessed by the linearly stable admissible system
  `oneCarbonChoPleiotropicField` exhibiting strict pleiotropic homeostasis
  (`¬ ExhibitsCoincidentalHomeostasis`).
- **Homocysteine (`hcy`, purely coincidental)**: no irreducible polynomial divides both components
  of `misoVectorDet` (for `met` and `MTHFR`), proving `¬ ExhibitsPleiotropicHomeostasis` for every
  system on `oneCarbonDigraph`, witnessed by the linearly stable admissible coincidental system
  `oneCarbonHcyCoincidentalField` (`oneCarbon_cho_pleiotropic_and_hcy_coincidental`).
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation
open scoped Topology

section WitnessFields

/-- Linearly stable 2-parameter MISO vector field on `oneCarbonDigraph` exhibiting strict
pleiotropic homeostasis of `cho` via vanishing of the shared structural block `L'(pc, cho)`
(`J_{cho, pc} = 0`), while `met` and `MTHFR` both actively drive `sam` and `pc`. -/
noncomputable def oneCarbonChoPleiotropicField :
    EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 17) :=
  fun p ↦ WithLp.toLp 2 fun i : Fin 17 ↦
    if i = oc_met then p.2 0 - p.1 oc_met
    else if i = oc_sam then p.1 oc_met + p.1 oc_mthf - p.1 oc_sam
    else if i = oc_mthf then p.2 1 - p.1 oc_mthf
    else if i = oc_pc then p.1 oc_sam - p.1 oc_pc
    else - p.1 i

/-- Definitional unfolding of `oneCarbonChoPleiotropicField`. -/
theorem oneCarbonChoPleiotropicField_def :
    oneCarbonChoPleiotropicField = fun p ↦ WithLp.toLp 2 fun i : Fin 17 ↦
      if i = oc_met then p.2 0 - p.1 oc_met
      else if i = oc_sam then p.1 oc_met + p.1 oc_mthf - p.1 oc_sam
      else if i = oc_mthf then p.2 1 - p.1 oc_mthf
      else if i = oc_pc then p.1 oc_sam - p.1 oc_pc
      else - p.1 i := by rfl

/-- Coordinate evaluation of `oneCarbonChoPleiotropicField`. -/
@[simp] theorem oneCarbonChoPleiotropicField_apply
    (x : EuclideanSpace ℝ (Fin 17)) (I : EuclideanSpace ℝ (Fin 2)) (i : Fin 17) :
    oneCarbonChoPleiotropicField (x, I) i =
      if i = oc_met then I 0 - x oc_met
      else if i = oc_sam then x oc_met + x oc_mthf - x oc_sam
      else if i = oc_mthf then I 1 - x oc_mthf
      else if i = oc_pc then x oc_sam - x oc_pc
      else - x i := by rfl

/-- Linearly stable 2-parameter MISO vector field on `oneCarbonDigraph` exhibiting coincidental
homeostasis of `hcy` with active input sensitivities at `met` (`I 0`) and `mthf` (`I 1`). -/
noncomputable def oneCarbonHcyCoincidentalField :
    EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 17) :=
  fun p ↦ WithLp.toLp 2 fun i : Fin 17 ↦
    if i = oc_met then p.2 0 - p.1 oc_met
    else if i = oc_mthf then p.2 1 - p.1 oc_mthf
    else - p.1 i

/-- Definitional unfolding of `oneCarbonHcyCoincidentalField`. -/
theorem oneCarbonHcyCoincidentalField_def :
    oneCarbonHcyCoincidentalField = fun p ↦ WithLp.toLp 2 fun i : Fin 17 ↦
      if i = oc_met then p.2 0 - p.1 oc_met
      else if i = oc_mthf then p.2 1 - p.1 oc_mthf
      else - p.1 i := by rfl

/-- Coordinate evaluation of `oneCarbonHcyCoincidentalField`. -/
@[simp] theorem oneCarbonHcyCoincidentalField_apply
    (x : EuclideanSpace ℝ (Fin 17)) (I : EuclideanSpace ℝ (Fin 2)) (i : Fin 17) :
    oneCarbonHcyCoincidentalField (x, I) i =
      if i = oc_met then I 0 - x oc_met
      else if i = oc_mthf then I 1 - x oc_mthf
      else - x i := by rfl

end WitnessFields

section PleiotropyDichotomy

private lemma irreducible_mvPolynomial_X {σ : Type*} (x : σ) :
    Irreducible (MvPolynomial.X x : MvPolynomial σ ℤ) := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
    have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
    have hdeg := congrArg MvPolynomial.totalDegree hq
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero x) hq0,
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one] at hdeg
    omega
  · obtain ⟨r, hr, ha | ha⟩ :=
      MvPolynomial.dvd_X_iff_exists.mp (⟨b, hab⟩ : a ∣ MvPolynomial.X x)
    · left; rw [ha]; exact RingHom.isUnit_map MvPolynomial.C hr
    · right
      have hb : MvPolynomial.C r * b = 1 := by
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero x)
        calc MvPolynomial.X x * (MvPolynomial.C r * b)
            = (r • MvPolynomial.X x) * b := by rw [Algebra.smul_def]; simp; ring
          _ = a * b := by rw [← ha]
          _ = MvPolynomial.X x * 1 := by rw [← hab, mul_one]
      exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C r, by rw [mul_comm, hb]⟩

private lemma irreducible_mvPolynomial_C {σ R : Type*} [CommRing R] [IsDomain R] {p : R}
    (hp : Irreducible p) : Irreducible (MvPolynomial.C p : MvPolynomial σ R) := by
  refine ⟨fun hu ↦ hp.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · simpa using RingHom.isUnit_map (MvPolynomial.eval (0 : σ → R)) hu
  · have hp0 : (MvPolynomial.C p : MvPolynomial σ R) ≠ 0 := by
      intro h; exact hp.ne_zero (MvPolynomial.C_injective σ R (by simpa using h))
    have ha0 : a ≠ 0 := fun h ↦ hp0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h ↦ hp0 (by simp [hab, h])
    have hdeg := congrArg MvPolynomial.totalDegree hab
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0] at hdeg
    have hda : a.totalDegree = 0 := by omega
    have hdb : b.totalDegree = 0 := by omega
    have haC : a = MvPolynomial.C (a.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hda
    have hbC : b = MvPolynomial.C (b.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdb
    have hp_mul : p = a.coeff 0 * b.coeff 0 := by
      apply MvPolynomial.C_injective σ R
      rw [map_mul, ← haC, ← hbC, hab]
    rcases hp.isUnit_or_isUnit hp_mul with h | h
    · exact .inl (haC ▸ RingHom.isUnit_map MvPolynomial.C h)
    · exact .inr (hbC ▸ RingHom.isUnit_map MvPolynomial.C h)

private lemma irreducible_rename_inl {α β : Type*} {p : MvPolynomial α ℤ}
    (hp : Irreducible p) :
    Irreducible (MvPolynomial.rename (Sum.inl : α → α ⊕ β) p) := by
  let e : MvPolynomial (α ⊕ β) ℤ ≃ₐ[ℤ] MvPolynomial β (MvPolynomial α ℤ) :=
    (MvPolynomial.renameEquiv ℤ (Equiv.sumComm α β)).trans (MvPolynomial.sumAlgEquiv ℤ β α)
  have he : e (MvPolynomial.rename Sum.inl p) = MvPolynomial.C p := by
    let φ₁ : MvPolynomial α ℤ →+* MvPolynomial β (MvPolynomial α ℤ) :=
      e.toRingHom.comp (MvPolynomial.rename Sum.inl).toRingHom
    have hEq : φ₁ = MvPolynomial.C := MvPolynomial.ringHom_ext
      (fun n ↦ by simp [φ₁, e])
      (fun a ↦ by simp [φ₁, e, MvPolynomial.sumAlgEquiv_X_inr])
    exact RingHom.congr_fun hEq p
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  simpa [he] using irreducible_mvPolynomial_C (σ := β) hp

private lemma dvd_det_of_row_single_nonzero {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (r₀ c₀ : V) (hrow : ∀ c : V, c ≠ c₀ → M r₀ c = 0) :
    M r₀ c₀ ∣ M.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  by_cases hσ : σ c₀ = r₀
  · rw [Units.smul_def, zsmul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    simpa [hσ] using Finset.dvd_prod_of_mem (fun c ↦ M (σ c) c) (Finset.mem_univ c₀)
  · have hne : σ.symm r₀ ≠ c₀ := fun h ↦ hσ (by rw [← h, Equiv.apply_symm_apply])
    have hzero : ∏ c : V, M (σ c) c = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm r₀)) (by simpa using hrow (σ.symm r₀) hne)
    simp [hzero]

private lemma misoVectorDet_eq_det_generalizedHomeostasisMatrix_of_univ
    {V InIdx ParamIdx : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx)
    (hUniv : misoCoreVertexSet G ι (S M) o = Set.univ) :
    misoVectorDet G ι S o M =
      (generalizedHomeostasisMatrix (formalMISOJacobian G ι S)
        (formalMISOInputSensitivity G ι S M) o).det := by
  classical
  have hNonempty : (misoCoreVertexSet G ι (S M) o).Nonempty := by
    rw [hUniv]; exact ⟨o, Set.mem_univ o⟩
  rw [misoVectorDet_def]
  simp only [hNonempty, ↓reduceDIte]
  let e : misoCoreVertexSet G ι (S M) o ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hUniv ▸ Set.mem_univ v⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  refine congrArg Matrix.det ?_
  apply Matrix.ext; intro r c
  rw [Matrix.submatrix_apply]
  change generalizedHomeostasisMatrix ((formalMISOJacobian G ι S).submatrix Subtype.val Subtype.val)
      (formalMISOInputSensitivity G ι S M ∘ Subtype.val)
      ⟨o, mem_misoCoreVertexSet_output_of_nonempty hNonempty⟩ r c =
    generalizedHomeostasisMatrix (formalMISOJacobian G ι S)
      (formalMISOInputSensitivity G ι S M) o r.1 c.1
  by_cases hc : c.1 = o
  · have hceq : c = ⟨o, mem_misoCoreVertexSet_output_of_nonempty hNonempty⟩ := Subtype.ext hc
    subst hceq
    rw [generalizedHomeostasisMatrix_apply_same, generalizedHomeostasisMatrix_apply_same]; rfl
  · have hcne : c ≠ ⟨o, mem_misoCoreVertexSet_output_of_nonempty hNonempty⟩ :=
      fun h ↦ hc (congrArg Subtype.val h)
    rw [generalizedHomeostasisMatrix_apply_ne _ _ hcne,
      generalizedHomeostasisMatrix_apply_ne _ _ hc]; rfl

private lemma oneCarbon_misoVectorDet_met_eq_pm_X_mul_rename (o : Fin 17)
    (hUniv : misoCoreVertexSet oneCarbonDigraph oneCarbonMisoInputs
      (oneCarbonMisoSupports 0) o = Set.univ) :
    let G := oneCarbonDigraph; let ι := oneCarbonMisoInputs; let S := oneCarbonMisoSupports
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      misoVectorDet G ι S o 0 =
        (ε : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) *
          MvPolynomial.X (Sum.inr ⟨(0, oc_met), ⟨0, rfl, rfl⟩⟩) *
          MvPolynomial.rename Sum.inl
            ((sisoHomeostasisMatrix (formalJacobian G) oc_met o).det) := by
  intro G ι S
  rw [misoVectorDet_eq_det_generalizedHomeostasisMatrix_of_univ G ι S o 0 hUniv]
  let ι₀ : Fin 1 → Fin 17 := fun _ ↦ oc_met
  have hι₀ : Function.Injective ι₀ := fun a b _ ↦ Subsingleton.elim a b
  have hb0 : ∀ j : Fin 17, j ∉ Set.range ι₀ → formalMISOInputSensitivity G ι S 0 j = 0 := by
    intro j hj
    refine formalMISOInputSensitivity_apply_neg G ι S 0 fun ⟨m, hm, hmj⟩ ↦ hj ?_
    have hm0 : m = 0 := by simpa [S, oneCarbonMisoSupports_def] using hm
    exact ⟨0, by simpa [ι₀, ι, oneCarbonMisoInputs_def, hm0] using hmj⟩
  rw [det_generalizedHomeostasisMatrix_eq_sum_partial _ ι₀ _ o hι₀ hb0, Fintype.sum_unique]
  have hmem0 : oc_met ∈ ι '' S 0 := ⟨0, rfl, rfl⟩
  have hb_val : formalMISOInputSensitivity G ι S 0 oc_met =
      MvPolynomial.X (Sum.inr ⟨(0, oc_met), hmem0⟩) :=
    formalMISOInputSensitivity_apply_pos G ι S 0 hmem0
  let inlMap : FormalEntryVar G → FormalMISOEntryVar G ι S := Sum.inl
  have hren_det : (sisoHomeostasisMatrix (formalMISOJacobian G ι S) oc_met o).det =
      MvPolynomial.rename inlMap ((sisoHomeostasisMatrix (formalJacobian G) oc_met o).det) := by
    rw [formalMISOJacobian_def]
    have hmat : sisoHomeostasisMatrix ((formalJacobian G).map (MvPolynomial.rename inlMap))
        oc_met o = (MvPolynomial.rename (R := ℤ) inlMap).toRingHom.mapMatrix
          (sisoHomeostasisMatrix (formalJacobian G) oc_met o) := by
      ext r c; simp [sisoHomeostasisMatrix_apply]
    rw [hmat, ← RingHom.map_det]; rfl
  refine ⟨- (Equiv.Perm.sign (Equiv.swap oc_met o) : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap oc_met o)) with h | h <;> simp [h]
  · simp only [ι₀, default, hb_val, hren_det, inlMap, Int.cast_neg]

private lemma isLinearlyStableMatrix_neg_one (J : Matrix (Fin 17) (Fin 17) ℝ)
    (hJ : ∀ i j : Fin 17, J i j = if i = j then -1 else 0) :
    IsLinearlyStableMatrix J := by
  rw [isLinearlyStableMatrix_iff]
  intro μ hμ
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_eq, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  rw [Module.End.mem_eigenspace_iff] at hv_eq
  have hμ_eq : μ = -1 := by
    by_contra hne
    have hμ1 : μ + 1 ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
    apply hv_ne; ext i
    have hc : ∑ j : Fin 17, ((J i j : ℝ) : ℂ) * v j = μ * v i := by
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] using
        congrFun hv_eq i
    have hsum : ∑ j : Fin 17, ((J i j : ℝ) : ℂ) * v j = - v i := by
      rw [Finset.sum_eq_single i]
      · simp [hJ i i]
      · intro j _ hji; simp [hJ i j, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hc
    have h0 : (μ + 1) * v i = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h0).resolve_left hμ1
  rw [hμ_eq]; norm_num

private lemma isLinearlyStableMatrix_of_dag_neg_one (J : Matrix (Fin 17) (Fin 17) ℝ)
    (h1 : ∀ i : Fin 17, i ≠ oc_sam → i ≠ oc_pc → ∀ j : Fin 17, J i j = if i = j then -1 else 0)
    (hsam : ∀ j : Fin 17, J oc_sam j =
      if j = oc_sam then -1 else if j = oc_met ∨ j = oc_mthf then 1 else 0)
    (hpc : ∀ j : Fin 17, J oc_pc j =
      if j = oc_pc then -1 else if j = oc_sam then 1 else 0) :
    IsLinearlyStableMatrix J := by
  rw [isLinearlyStableMatrix_iff]
  intro μ hμ
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_eq, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  rw [Module.End.mem_eigenspace_iff] at hv_eq
  have hcoord : ∀ i : Fin 17, ∑ j : Fin 17, ((J i j : ℝ) : ℂ) * v j = μ * v i := fun i ↦ by
    have h := congrFun hv_eq i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] using h
  have hμ_eq : μ = -1 := by
    by_contra hne
    have hμ1 : μ + 1 ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
    have hother : ∀ i : Fin 17, i ≠ oc_sam → i ≠ oc_pc → v i = 0 := fun i hi1 hi16 ↦ by
      have hc := hcoord i
      have hsum : ∑ j : Fin 17, ((J i j : ℝ) : ℂ) * v j = - v i := by
        rw [Finset.sum_eq_single i]
        · simp [h1 i hi1 hi16 i]
        · intro j _ hji; simp [h1 i hi1 hi16 j, hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hc
      have h0 : (μ + 1) * v i = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp h0).resolve_left hμ1
    have hv0 : v oc_met = 0 := hother oc_met (by decide) (by decide)
    have hv9 : v oc_mthf = 0 := hother oc_mthf (by decide) (by decide)
    have hv1 : v oc_sam = 0 := by
      have hc := hcoord oc_sam
      have hsum : ∑ j : Fin 17, ((J oc_sam j : ℝ) : ℂ) * v j = - v oc_sam := by
        rw [Finset.sum_eq_single oc_sam]
        · simp [hsam oc_sam]
        · intro j _ hj1
          by_cases hj0 : j = oc_met
          · subst hj0; simp [hv0]
          · by_cases hj9 : j = oc_mthf
            · subst hj9; simp [hv9]
            · simp [hsam j, hj1, hj0, hj9]
        · intro h; exact absurd (Finset.mem_univ oc_sam) h
      rw [hsum] at hc
      have h0 : (μ + 1) * v oc_sam = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp h0).resolve_left hμ1
    have hv16 : v oc_pc = 0 := by
      have hc := hcoord oc_pc
      have hsum : ∑ j : Fin 17, ((J oc_pc j : ℝ) : ℂ) * v j = - v oc_pc := by
        rw [Finset.sum_eq_single oc_pc]
        · simp [hpc oc_pc]
        · intro j _ hj16
          by_cases hj1 : j = oc_sam
          · subst hj1; simp [hv1]
          · simp [hpc j, hj16, hj1]
        · intro h; exact absurd (Finset.mem_univ oc_pc) h
      rw [hsum] at hc
      have h0 : (μ + 1) * v oc_pc = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp h0).resolve_left hμ1
    apply hv_ne; ext i
    by_cases hi1 : i = oc_sam
    · exact hi1 ▸ hv1
    · by_cases hi16 : i = oc_pc
      · exact hi16 ▸ hv16
      · exact hother i hi1 hi16
  rw [hμ_eq]; norm_num

private noncomputable def coordProj17 (i : Fin 17) : EuclideanSpace ℝ (Fin 17) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 17 ↦ ℝ) i

private lemma misoJacobian_and_sens_of_linear
    (L : EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 17)) :
    (∀ i j : Fin 17,
      misoSpatialJacobian L 0 0 i j = L (EuclideanSpace.basisFun (Fin 17) ℝ j, 0) i) ∧
    (∀ M : Fin 2, ∀ j : Fin 17,
      misoInputSensitivity L 0 0 M j = L (0, EuclideanSpace.basisFun (Fin 2) ℝ M) j) := by
  have hStrict : HasStrictFDerivAt L L
      ((0 : EuclideanSpace ℝ (Fin 17)), (0 : EuclideanSpace ℝ (Fin 2))) :=
    L.hasStrictFDerivAt
  have hFX := hStrict.comp (f := fun x : EuclideanSpace ℝ (Fin 17) ↦
    (x, (0 : EuclideanSpace ℝ (Fin 2)))) 0
    ((hasStrictFDerivAt_id (0 : EuclideanSpace ℝ (Fin 17))).prodMk
      (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 17))))
  have hFI := hStrict.comp (f := fun I : EuclideanSpace ℝ (Fin 2) ↦
    ((0 : EuclideanSpace ℝ (Fin 17)), I)) 0
    ((hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 17)) (0 : EuclideanSpace ℝ (Fin 2))).prodMk
      (hasStrictFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))))
  refine ⟨fun i j ↦ ?_, fun M j ↦ ?_⟩
  · rw [misoSpatialJacobian_apply]
    have hf : (fun x : EuclideanSpace ℝ (Fin 17) ↦ (L (x, 0)).ofLp i) =
        (fun x ↦ coordProj17 i (L (x, 0))) := rfl
    rw [hf, ((coordProj17 i).hasStrictFDerivAt.comp
      (f := fun x ↦ L (x, (0 : EuclideanSpace ℝ (Fin 2)))) 0 hFX).hasFDerivAt.fderiv]; rfl
  · rw [misoInputSensitivity_apply]
    have hf : (fun I : EuclideanSpace ℝ (Fin 2) ↦ (L (0, I)).ofLp j) =
        (fun I ↦ coordProj17 j (L (0, I))) := rfl
    rw [hf, ((coordProj17 j).hasStrictFDerivAt.comp
      (f := fun I ↦ L ((0 : EuclideanSpace ℝ (Fin 17)), I)) 0 hFI).hasFDerivAt.fderiv]; rfl

private noncomputable def oneCarbonChoPleiotropicCLM :
    EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 17) :=
  ({ toFun := oneCarbonChoPleiotropicField
     map_add' := fun ⟨x, I⟩ ⟨y, J⟩ ↦ by
       ext i
       simp only [Prod.mk_add_mk, PiLp.add_apply, oneCarbonChoPleiotropicField_apply]
       split_ifs <;> ring
     map_smul' := fun c ⟨x, I⟩ ↦ by
       ext i
       simp only [Prod.smul_mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
         oneCarbonChoPleiotropicField_apply]
       split_ifs <;> ring } :
    (EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 17)).toContinuousLinearMap

private noncomputable def oneCarbonHcyCoincidentalCLM :
    EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 17) :=
  ({ toFun := oneCarbonHcyCoincidentalField
     map_add' := fun ⟨x, I⟩ ⟨y, J⟩ ↦ by
       ext i
       simp only [Prod.mk_add_mk, PiLp.add_apply, oneCarbonHcyCoincidentalField_apply]
       split_ifs <;> ring
     map_smul' := fun c ⟨x, I⟩ ↦ by
       ext i
       simp only [Prod.smul_mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
         oneCarbonHcyCoincidentalField_apply]
       split_ifs <;> ring } :
    (EuclideanSpace ℝ (Fin 17) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 17)).toContinuousLinearMap

private lemma associated_of_irreducible_dvd_prod_five {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {q a b c d e : R}
    (hq : Irreducible q) (ha : Irreducible a) (hb : Irreducible b) (hc : Irreducible c)
    (hd : Irreducible d) (he : Irreducible e) (hdvd : q ∣ a * b * c * d * e) :
    Associated q a ∨ Associated q b ∨ Associated q c ∨ Associated q d ∨ Associated q e := by
  have hp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  rcases hp.dvd_or_dvd hdvd with h4 | he'
  · rcases hp.dvd_or_dvd h4 with h3 | hd'
    · rcases hp.dvd_or_dvd h3 with h2 | hc'
      · rcases hp.dvd_or_dvd h2 with ha' | hb'
        · exact .inl (hq.associated_of_dvd ha ha')
        · exact .inr (.inl (hq.associated_of_dvd hb hb'))
      · exact .inr (.inr (.inl (hq.associated_of_dvd hc hc')))
    · exact .inr (.inr (.inr (.inl (hq.associated_of_dvd hd hd'))))
  · exact .inr (.inr (.inr (.inr (hq.associated_of_dvd he he'))))

private lemma associated_of_irreducible_dvd_prod_three {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {q a b c : R}
    (hq : Irreducible q) (ha : Irreducible a) (hb : Irreducible b) (hc : Irreducible c)
    (hdvd : q ∣ a * b * c) :
    Associated q a ∨ Associated q b ∨ Associated q c := by
  have hp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  rcases hp.dvd_or_dvd hdvd with h2 | hc'
  · rcases hp.dvd_or_dvd h2 with ha' | hb'
    · exact .inl (hq.associated_of_dvd ha ha')
    · exact .inr (.inl (hq.associated_of_dvd hb hb'))
  · exact .inr (.inr (hq.associated_of_dvd hc hc'))

private lemma oneCarbon_hcy_no_common_irreducible :
    let G := oneCarbonDigraph; let ι := oneCarbonMisoInputs; let S := oneCarbonMisoSupports
    ∀ p : MvPolynomial (FormalMISOEntryVar G ι S) ℤ, Irreducible p →
      ¬ (p ∣ misoVectorDet G ι S oc_hcy 0 ∧ p ∣ misoVectorDet G ι S oc_hcy 1) := by
  classical
  intro G ι S p hp ⟨hdvd0, hdvd1⟩
  have hCoreHcy := oneCarbon_coreVertexSet_all.2.1.1
  have hUniv0 : misoCoreVertexSet G ι (S 0) oc_hcy = Set.univ :=
    oneCarbon_coreVertexSet_all.2.2.2.2.2.2.2 0
  have hUniv1 : misoCoreVertexSet G ι (S 1) oc_hcy = Set.univ :=
    oneCarbon_coreVertexSet_all.2.2.2.2.2.2.2 1
  obtain ⟨_, _, hq, _, _, _, hNoCyc, j₀, j₁, _, _, hj0, hj1, _, _, _, _, _, hV0, hV1⟩ :=
    oneCarbon_met_hcy_classification
  have hne : oc_met ≠ oc_hcy := by decide
  have hdown : IsDownstream G oc_met oc_hcy := (hCoreHcy oc_hcy).1
  obtain ⟨ε₀, hε₀, hdet0⟩ := oneCarbon_misoVectorDet_met_eq_pm_X_mul_rename oc_hcy hUniv0
  let _ : Fintype {K : AppendageComponent G oc_met oc_hcy //
      SatisfiesNoCycleCondition G oc_met oc_hcy K} := Fintype.ofFinite _
  obtain ⟨ε₁, hε₁, hfac⟩ :=
    det_formalHomeostasisMatrix_eq_pm_prod_blocks G oc_met oc_hcy hne hdown
  have hAppEmpty : IsEmpty {K : AppendageComponent G oc_met oc_hcy //
      SatisfiesNoCycleCondition G oc_met oc_hcy K} := ⟨fun ⟨K, hK⟩ ↦ hNoCyc K hK⟩
  have hAppProd : (∏ K : {K : AppendageComponent G oc_met oc_hcy //
      SatisfiesNoCycleCondition G oc_met oc_hcy K},
      (appendageBlockMatrix (formalJacobian G) G oc_met oc_hcy K.1).det) = 1 :=
    Finset.prod_eq_one fun K _ ↦ (hAppEmpty.false K).elim
  have hFin2 : (Finset.univ : Finset (Fin (superSimpleOrderCount G oc_met oc_hcy))) =
      {j₀, j₁} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hjlt : j.1 < 2 := hq ▸ j.2
    omega
  have hj01 : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
  rw [hAppProd, mul_one, hFin2, Finset.prod_pair hj01] at hfac
  let X0I0 : MvPolynomial (FormalMISOEntryVar G ι S) ℤ :=
    MvPolynomial.X (Sum.inr ⟨(0, oc_met), ⟨0, rfl, rfl⟩⟩)
  let B₀ := (structuralBlockMatrix G (formalJacobian G) oc_met oc_hcy j₀).det
  let B₁ := (structuralBlockMatrix G (formalJacobian G) oc_met oc_hcy j₁).det
  have hIrrX0 : Irreducible X0I0 := irreducible_mvPolynomial_X _
  have hIrrB0 : Irreducible (MvPolynomial.rename Sum.inl B₀ :
      MvPolynomial (FormalMISOEntryVar G ι S) ℤ) :=
    irreducible_rename_inl (irreducible_det_formalStructuralBlock G hne hdown j₀)
  have hIrrB1 : Irreducible (MvPolynomial.rename Sum.inl B₁ :
      MvPolynomial (FormalMISOEntryVar G ι S) ℤ) :=
    irreducible_rename_inl (irreducible_det_formalStructuralBlock G hne hdown j₁)
  have hε₀u : IsUnit (ε₀ : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) := by
    rcases hε₀ with rfl | rfl <;> simp
  have hε₁u : IsUnit (ε₁ : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) := by
    rcases hε₁ with rfl | rfl <;> simp
  have hdvd_prod : p ∣ X0I0 * MvPolynomial.rename Sum.inl B₀ * MvPolynomial.rename Sum.inl B₁ := by
    rw [hdet0, hfac, map_mul, map_mul, map_intCast] at hdvd0
    have hmul : (ε₀ : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) * X0I0 *
        ((ε₁ : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) *
          (MvPolynomial.rename Sum.inl B₀ * MvPolynomial.rename Sum.inl B₁)) =
        ((ε₀ : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) *
          (ε₁ : MvPolynomial (FormalMISOEntryVar G ι S) ℤ)) *
          (X0I0 * MvPolynomial.rename Sum.inl B₀ * MvPolynomial.rename Sum.inl B₁) := by ring
    rw [hmul] at hdvd0
    exact (IsUnit.dvd_mul_left (hε₀u.mul hε₁u)).mp hdvd0
  -- Test valuation: J = -I + E_{hcy, mthf}, b₀ = 0, b₁ = e_{mthf}
  let Jtest : Matrix (Fin 17) (Fin 17) ℤ := Matrix.of fun i j ↦
    if i = j then -1 else if i = oc_hcy ∧ j = oc_mthf then 1 else 0
  let btest : Fin 2 → Fin 17 → ℤ := fun M i ↦ if M = 1 ∧ i = oc_mthf then 1 else 0
  let val : FormalMISOEntryVar G ι S → ℤ :=
    Sum.elim (fun e ↦ Jtest e.1.1 e.1.2) (fun e ↦ btest e.1.1 e.1.2)
  have hEvalJ : (MvPolynomial.eval val).mapMatrix (formalMISOJacobian G ι S) = Jtest := by
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases h : i = j ∨ G.Adj j i
    · rw [formalMISOJacobian_apply_pos G ι S h, MvPolynomial.eval_X]; rfl
    · rw [formalMISOJacobian_apply_neg G ι S h, map_zero]
      push Not at h
      have hne39 : ¬ (i = oc_hcy ∧ j = oc_mthf) := by
        rintro ⟨rfl, rfl⟩; exact h.2 (show G.Adj oc_mthf oc_hcy by decide)
      simp [Jtest, h.1, hne39]
  have hEvalB1 : MvPolynomial.eval val ∘ formalMISOInputSensitivity G ι S 1 = btest 1 := by
    ext i; simp only [Function.comp_apply]
    by_cases hi : i ∈ ι '' S 1
    · rw [formalMISOInputSensitivity_apply_pos G ι S 1 hi, MvPolynomial.eval_X]; rfl
    · rw [formalMISOInputSensitivity_apply_neg G ι S 1 hi, map_zero]
      have h9 : i ≠ oc_mthf := fun h ↦ hi (h ▸ ⟨2, by simp [S, oneCarbonMisoSupports_def], rfl⟩)
      simp [btest, h9]
  have hEvalDet1_ne : MvPolynomial.eval val (misoVectorDet G ι S oc_hcy 1) ≠ 0 := by
    rw [misoVectorDet_eq_det_generalizedHomeostasisMatrix_of_univ G ι S oc_hcy 1 hUniv1]
    have hMat : (MvPolynomial.eval val).mapMatrix
        (generalizedHomeostasisMatrix (formalMISOJacobian G ι S)
          (formalMISOInputSensitivity G ι S 1) oc_hcy) =
        generalizedHomeostasisMatrix Jtest (btest 1) oc_hcy := by
      ext r c; simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      by_cases hc : c = oc_hcy
      · subst hc
        rw [generalizedHomeostasisMatrix_apply_same, generalizedHomeostasisMatrix_apply_same,
          map_neg]
        exact congrArg Neg.neg (congrFun hEvalB1 r)
      · rw [generalizedHomeostasisMatrix_apply_ne _ _ hc,
          generalizedHomeostasisMatrix_apply_ne _ _ hc]
        exact congrFun (congrFun hEvalJ r) c
    rw [RingHom.map_det, hMat]
    let H := generalizedHomeostasisMatrix Jtest (btest 1) oc_hcy
    let σ : Equiv.Perm (Fin 17) := Equiv.swap oc_hcy oc_mthf
    have hUT : (H.submatrix σ id).BlockTriangular id := fun i j hij ↦ by
      change H (σ i) j = 0
      dsimp only [H]
      by_cases hj3 : j = oc_hcy
      · subst hj3
        rw [generalizedHomeostasisMatrix_apply_same]
        have hσi : σ i ≠ oc_mthf := fun h ↦ by
          have hi3 : i = oc_hcy := by
            have := congrArg σ h; simpa [σ] using this
          exact (lt_irrefl _ (hi3 ▸ hij))
        simp [btest, hσi]
      · rw [generalizedHomeostasisMatrix_apply_ne _ _ hj3]
        have hne_ij : σ i ≠ j := by
          intro hEq
          by_cases hi3 : i = oc_hcy
          · subst hi3; rw [Equiv.swap_apply_left] at hEq; subst hEq
            exact absurd hij (by decide)
          · by_cases hi9 : i = oc_mthf
            · rw [hi9, Equiv.swap_apply_right] at hEq; exact hj3 hEq.symm
            · rw [Equiv.swap_apply_of_ne_of_ne hi3 hi9] at hEq; exact (ne_of_gt hij) hEq
        have hnot39 : ¬ (σ i = oc_hcy ∧ j = oc_mthf) := by
          rintro ⟨h1, rfl⟩
          have hi9 : i = oc_mthf := by
            have := congrArg σ h1; simpa [σ] using this
          exact (lt_irrefl _ (hi9 ▸ hij))
        simp [Jtest, hne_ij, hnot39]
    have hdetσ : (H.submatrix σ id).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hUT]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      change H (σ i) i ≠ 0
      dsimp only [H]
      by_cases hi3 : i = oc_hcy
      · subst hi3; simp [σ, btest, generalizedHomeostasisMatrix_apply_same]
      · by_cases hi9 : i = oc_mthf
        · subst hi9
          rw [generalizedHomeostasisMatrix_apply_ne _ _ (by decide : oc_mthf ≠ oc_hcy)]
          simp [σ, Jtest, show oc_hcy ≠ oc_mthf by decide]
        · rw [generalizedHomeostasisMatrix_apply_ne _ _ hi3, Equiv.swap_apply_of_ne_of_ne hi3 hi9]
          simp [Jtest]
    intro h0; apply hdetσ
    rw [Matrix.det_permute, h0, mul_zero]
  have hEvalRen : ∀ f : MvPolynomial (FormalEntryVar G) ℤ,
      MvPolynomial.eval val (MvPolynomial.rename Sum.inl f) =
        MvPolynomial.eval (fun e : FormalEntryVar G ↦ Jtest e.1.1 e.1.2) f := fun f ↦ by
    rw [MvPolynomial.eval_rename]; rfl
  have hEvalJ0 : (MvPolynomial.eval fun e : FormalEntryVar G ↦ Jtest e.1.1 e.1.2).mapMatrix
      (formalJacobian G) = Jtest := by
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases h : i = j ∨ G.Adj j i
    · rw [formalJacobian_apply_pos G h, MvPolynomial.eval_X]
    · rw [formalJacobian_apply_neg G h, map_zero]
      push Not at h
      have hne39 : ¬ (i = oc_hcy ∧ j = oc_mthf) := by
        rintro ⟨rfl, rfl⟩; exact h.2 (show G.Adj oc_mthf oc_hcy by decide)
      simp [Jtest, h.1, hne39]
  have hEvalP0 : MvPolynomial.eval val p = 0 := by
    rcases associated_of_irreducible_dvd_prod_three hp hIrrX0 hIrrB0 hIrrB1 hdvd_prod with
      hA | hA | hA
    · obtain ⟨u, rfl⟩ := hA.symm
      have h0 : MvPolynomial.eval val X0I0 = 0 := by simp [X0I0, val, btest]
      rw [map_mul, h0, zero_mul]
    · obtain ⟨u, rfl⟩ := hA.symm
      have hB0_zero : MvPolynomial.eval val (MvPolynomial.rename Sum.inl B₀) = 0 := by
        rw [hEvalRen, RingHom.map_det]
        have hmap : (MvPolynomial.eval fun e : FormalEntryVar G ↦ Jtest e.1.1 e.1.2).mapMatrix
            (structuralBlockMatrix G (formalJacobian G) oc_met oc_hcy j₀) =
            structuralBlockMatrix G Jtest oc_met oc_hcy j₀ := by
          ext r c; simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
            structuralBlockMatrix_def, sisoHomeostasisMatrix_apply, Matrix.submatrix_apply]
          exact congrFun (congrFun hEvalJ0 r.1.1) _
        rw [hmap]
        have hj0_in : (superSimpleStructuralInput G oc_met oc_hcy j₀ : Fin 17) = oc_met := by
          rw [coe_superSimpleStructuralInput, show j₀.castSucc = 0 from Fin.ext hj0,
            superSimpleSeq_zero hne hdown]
        have hj0_out : (superSimpleStructuralOutput G oc_met oc_hcy j₀ : Fin 17) = oc_sam := by
          rw [coe_superSimpleStructuralOutput]
          have hmem : superSimpleSeq G oc_met oc_hcy j₀.succ ∈
              superSimpleStructuralVertexSet G oc_met oc_hcy j₀ := .inr (.inl rfl)
          rw [hV0] at hmem
          have hne_in : superSimpleSeq G oc_met oc_hcy j₀.succ ≠ oc_met := fun h ↦
            (superSimpleSeq_injective hne hdown).ne j₀.castSucc_lt_succ.ne'
              (h.trans (hj0_in.symm.trans (coe_superSimpleStructuralInput G oc_met oc_hcy j₀)))
          exact hmem.resolve_left hne_in
        have h1_mem : oc_sam ∈ superSimpleStructuralVertexSet G oc_met oc_hcy j₀ := by
          rw [hV0]; simp
        have hrow0 : ∀ c, structuralBlockMatrix G Jtest oc_met oc_hcy j₀
            ⟨⟨oc_sam, h1_mem⟩,
              fun h ↦ (by decide : oc_sam ≠ oc_met) (congrArg Subtype.val h |>.trans hj0_in)⟩
            c = 0 := fun c ↦ by
          have hc_eq_out : c.1 = superSimpleStructuralOutput G oc_met oc_hcy j₀ := by
            apply Subtype.ext; rw [hj0_out]
            have hc_mem : c.1.1 ∈ ({oc_met, oc_sam} : Set (Fin 17)) := hV0 ▸ c.1.2
            have hc_ne : c.1.1 ≠ oc_met := fun h ↦ c.2 (Subtype.ext (h.trans hj0_in.symm))
            exact hc_mem.resolve_left hc_ne
          rw [structuralBlockMatrix_def, sisoHomeostasisMatrix_apply, hc_eq_out,
            Equiv.swap_apply_right, Matrix.submatrix_apply]
          change Jtest oc_sam (superSimpleStructuralInput G oc_met oc_hcy j₀ : Fin 17) = 0
          rw [hj0_in]; simp [Jtest, show oc_sam ≠ oc_hcy by decide]
        exact Matrix.det_eq_zero_of_row_eq_zero _ hrow0
      rw [map_mul, hB0_zero, zero_mul]
    · obtain ⟨u, rfl⟩ := hA.symm
      have hB1_zero : MvPolynomial.eval val (MvPolynomial.rename Sum.inl B₁) = 0 := by
        rw [hEvalRen, RingHom.map_det]
        have hmap : (MvPolynomial.eval fun e : FormalEntryVar G ↦ Jtest e.1.1 e.1.2).mapMatrix
            (structuralBlockMatrix G (formalJacobian G) oc_met oc_hcy j₁) =
            structuralBlockMatrix G Jtest oc_met oc_hcy j₁ := by
          ext r c; simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
            structuralBlockMatrix_def, sisoHomeostasisMatrix_apply, Matrix.submatrix_apply]
          exact congrFun (congrFun hEvalJ0 r.1.1) _
        rw [hmap]
        have hj1_out : (superSimpleStructuralOutput G oc_met oc_hcy j₁ : Fin 17) = oc_hcy := by
          rw [coe_superSimpleStructuralOutput,
            show j₁.succ = ⟨superSimpleOrderCount G oc_met oc_hcy, Nat.lt_succ_self _⟩ from
              Fin.ext (by simp only [Fin.val_succ, hj1]; exact hq.symm),
            superSimpleSeq_last hne hdown]
        have hj1_in : (superSimpleStructuralInput G oc_met oc_hcy j₁ : Fin 17) = oc_sam := by
          rw [coe_superSimpleStructuralInput]
          have hmem : superSimpleSeq G oc_met oc_hcy j₁.castSucc ∈
              superSimpleStructuralVertexSet G oc_met oc_hcy j₀ := by
            have heq : j₁.castSucc = j₀.succ := Fin.ext (by simp [hj0, hj1])
            rw [heq]; exact .inr (.inl rfl)
          rw [hV0] at hmem
          have hne0 : superSimpleSeq G oc_met oc_hcy j₁.castSucc ≠ oc_met := fun h ↦
            (superSimpleSeq_injective hne hdown).ne
              (by intro he; have := congrArg Fin.val he; simp [hj1] at this)
              (h.trans (superSimpleSeq_zero hne hdown).symm)
          exact hmem.resolve_left hne0
        let c_out : {w : superSimpleStructuralVertexSet G oc_met oc_hcy j₁ //
            w ≠ superSimpleStructuralInput G oc_met oc_hcy j₁} :=
          ⟨superSimpleStructuralOutput G oc_met oc_hcy j₁,
            fun h ↦ absurd (hj1_out.symm.trans (congrArg Subtype.val h |>.trans hj1_in))
              (by decide)⟩
        have hcol0 : ∀ r, structuralBlockMatrix G Jtest oc_met oc_hcy j₁ r c_out = 0 := fun r ↦ by
          have hr_ne : r.1.1 ≠ oc_sam := fun h ↦ r.2 (Subtype.ext (h.trans hj1_in.symm))
          rw [structuralBlockMatrix_def, sisoHomeostasisMatrix_apply]
          dsimp only [c_out]
          rw [Equiv.swap_apply_right, Matrix.submatrix_apply, hj1_in]
          simp [Jtest, hr_ne, show oc_sam ≠ oc_mthf by decide]
        exact Matrix.det_eq_zero_of_column_eq_zero c_out hcol0
      rw [map_mul, hB1_zero, zero_mul]
  obtain ⟨r, hr⟩ := hdvd1
  exact hEvalDet1_ne (by rw [hr, map_mul, hEvalP0, zero_mul])

/-- **Pleiotropic vs. Coincidental Homeostasis Dichotomy for Hepatic One-Carbon Metabolism
(`\label{sec:sexdiff}`, Definition `\label{definition_classification_homeostasis_pleio_coinc}`,
Figs. 13–15)**:
1. **Choline (`cho`, pleiotropic)**: both shared blocks `A₁ = {bet-ald}` (`X_{bet-ald, bet-ald}`)
   and `L'(pc, cho)` (`X_{cho, pc}`) are irreducible common factors dividing both components of the
   formal vector determinant `misoVectorDet` (for `met` and `MTHFR`), and
   `oneCarbonChoPleiotropicField` is a linearly stable admissible MISO system exhibiting strict
   pleiotropic homeostasis of `cho` (`ExhibitsPleiotropicHomeostasis`,
   `¬ ExhibitsCoincidentalHomeostasis`, and an explicit equilibrium branch with
   `ExhibitsMISOInfinitesimalHomeostasis`).
2. **Homocysteine (`hcy`, purely coincidental)**: no irreducible factor divides both components
   of `misoVectorDet` (for `met` and `MTHFR`), so `¬ ExhibitsPleiotropicHomeostasis` holds for
   every system `(F, X₀, I₀)`, while `oneCarbonHcyCoincidentalField` is a linearly stable
   admissible MISO system exhibiting coincidental homeostasis of `hcy` with an explicit
   equilibrium branch satisfying `ExhibitsMISOInfinitesimalHomeostasis`. -/
theorem oneCarbon_cho_pleiotropic_and_hcy_coincidental :
    let G := oneCarbonDigraph
    let ι := oneCarbonMisoInputs
    let S := oneCarbonMisoSupports
    let WVar := FormalMISOEntryVar G ι S
    let X_betald : MvPolynomial WVar ℤ :=
      MvPolynomial.X (Sum.inl ⟨(oc_betald, oc_betald), .inl rfl⟩)
    let X_cho_pc : MvPolynomial WVar ℤ :=
      MvPolynomial.X (Sum.inl ⟨(oc_cho, oc_pc), .inr (by decide)⟩)
    (Irreducible X_betald ∧ Irreducible X_cho_pc ∧
      (∀ M : Fin 2, X_betald ∣ misoVectorDet G ι S oc_cho M) ∧
      (∀ M : Fin 2, X_cho_pc ∣ misoVectorDet G ι S oc_cho M) ∧
      IsAdmissibleMISO G ι oneCarbonChoPleiotropicField 0 0 ∧
      (∀ M : Fin 2, ∀ j : Fin 17, j ∉ ι '' S M →
        misoInputSensitivity oneCarbonChoPleiotropicField 0 0 M j = 0) ∧
      IsLinearlyStableMatrix (misoSpatialJacobian oneCarbonChoPleiotropicField 0 0) ∧
      misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 oc_cho oc_pc = 0 ∧
      ExhibitsPleiotropicHomeostasis G ι S oc_cho oneCarbonChoPleiotropicField 0 0 ∧
      ¬ ExhibitsCoincidentalHomeostasis G ι S oc_cho oneCarbonChoPleiotropicField 0 0 ∧
      ∃ X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 17),
        X 0 = 0 ∧ (∀ I, oneCarbonChoPleiotropicField (X I, I) = 0) ∧
        ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I oc_cho) 0) ∧
    ((∀ p : MvPolynomial WVar ℤ, Irreducible p →
        ¬ (p ∣ misoVectorDet G ι S oc_hcy 0 ∧ p ∣ misoVectorDet G ι S oc_hcy 1)) ∧
      (∀ F X₀ I₀, ¬ ExhibitsPleiotropicHomeostasis G ι S oc_hcy F X₀ I₀) ∧
      IsAdmissibleMISO G ι oneCarbonHcyCoincidentalField 0 0 ∧
      (∀ M : Fin 2, ∀ j : Fin 17, j ∉ ι '' S M →
        misoInputSensitivity oneCarbonHcyCoincidentalField 0 0 M j = 0) ∧
      IsLinearlyStableMatrix (misoSpatialJacobian oneCarbonHcyCoincidentalField 0 0) ∧
      ExhibitsCoincidentalHomeostasis G ι S oc_hcy oneCarbonHcyCoincidentalField 0 0 ∧
      ∃ X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 17),
        X 0 = 0 ∧ (∀ I, oneCarbonHcyCoincidentalField (X I, I) = 0) ∧
        ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I oc_hcy) 0) := by
  classical
  intro G ι S WVar X_betald X_cho_pc
  have hIrrBet : Irreducible X_betald := irreducible_mvPolynomial_X _
  have hIrrChoPc : Irreducible X_cho_pc := irreducible_mvPolynomial_X _
  have hUnivCho : ∀ M : Fin 2, misoCoreVertexSet G ι (S M) oc_cho = Set.univ :=
    oneCarbon_coreVertexSet_all.2.2.2.2.2.2.1
  have hUnivHcy : ∀ M : Fin 2, misoCoreVertexSet G ι (S M) oc_hcy = Set.univ :=
    oneCarbon_coreVertexSet_all.2.2.2.2.2.2.2
  -- Shared divisibility for `cho`: rows `14` (`bet-ald`) and `15` (`cho`) each have 1 nonzero entry
  have hDvdBet : ∀ M : Fin 2, X_betald ∣ misoVectorDet G ι S oc_cho M := fun M ↦ by
    rw [misoVectorDet_eq_det_generalizedHomeostasisMatrix_of_univ G ι S oc_cho M (hUnivCho M)]
    have hEntry : generalizedHomeostasisMatrix (formalMISOJacobian G ι S)
        (formalMISOInputSensitivity G ι S M) oc_cho oc_betald oc_betald = X_betald := by
      rw [generalizedHomeostasisMatrix_apply_ne _ _ (by decide : oc_betald ≠ oc_cho),
        formalMISOJacobian_apply_pos G ι S (.inl rfl)]
    rw [← hEntry]
    refine dvd_det_of_row_single_nonzero _ oc_betald oc_betald fun c hc ↦ ?_
    by_cases hco : c = oc_cho
    · subst hco; rw [generalizedHomeostasisMatrix_apply_same]
      have h14_not : oc_betald ∉ ι '' S M := by
        rintro ⟨m, _, hm⟩
        have hhm : oneCarbonMisoInputs m = oc_betald := hm
        rw [oneCarbonMisoInputs_def] at hhm
        fin_cases m <;> exact absurd hhm (by decide)
      rw [formalMISOInputSensitivity_apply_neg G ι S M h14_not, neg_zero]
    · rw [generalizedHomeostasisMatrix_apply_ne _ _ hco]
      refine formalMISOJacobian_apply_neg G ι S ?_
      push Not; refine ⟨hc.symm, ?_⟩
      revert hco hc; fin_cases c <;> decide
  have hDvdChoPc : ∀ M : Fin 2, X_cho_pc ∣ misoVectorDet G ι S oc_cho M := fun M ↦ by
    rw [misoVectorDet_eq_det_generalizedHomeostasisMatrix_of_univ G ι S oc_cho M (hUnivCho M)]
    have hEntry : generalizedHomeostasisMatrix (formalMISOJacobian G ι S)
        (formalMISOInputSensitivity G ι S M) oc_cho oc_cho oc_pc = X_cho_pc := by
      rw [generalizedHomeostasisMatrix_apply_ne _ _ (by decide : oc_pc ≠ oc_cho),
        formalMISOJacobian_apply_pos G ι S (.inr (by decide))]
    rw [← hEntry]
    refine dvd_det_of_row_single_nonzero _ oc_cho oc_pc fun c hc ↦ ?_
    by_cases hco : c = oc_cho
    · subst hco; rw [generalizedHomeostasisMatrix_apply_same]
      have h15_not : oc_cho ∉ ι '' S M := by
        rintro ⟨m, _, hm⟩
        have hhm : oneCarbonMisoInputs m = oc_cho := hm
        rw [oneCarbonMisoInputs_def] at hhm
        fin_cases m <;> exact absurd hhm (by decide)
      rw [formalMISOInputSensitivity_apply_neg G ι S M h15_not, neg_zero]
    · rw [generalizedHomeostasisMatrix_apply_ne _ _ hco]
      refine formalMISOJacobian_apply_neg G ι S ?_
      push Not; refine ⟨Ne.symm hco, ?_⟩
      revert hco hc; fin_cases c <;> decide
  -- Witness 1: `oneCarbonChoPleiotropicField`
  obtain ⟨hJP, hSensP⟩ := misoJacobian_and_sens_of_linear oneCarbonChoPleiotropicCLM
  have hJP_val : ∀ i j : Fin 17, misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 i j =
      if i = oc_sam then
        (if j = oc_sam then -1 else if j = oc_met ∨ j = oc_mthf then 1 else 0)
      else if i = oc_pc then
        (if j = oc_pc then -1 else if j = oc_sam then 1 else 0)
      else if i = j then -1 else 0 := fun i j ↦ by
    change misoSpatialJacobian oneCarbonChoPleiotropicCLM 0 0 i j = _
    rw [hJP i j]
    change oneCarbonChoPleiotropicField (EuclideanSpace.basisFun (Fin 17) ℝ j, 0) i = _
    rw [oneCarbonChoPleiotropicField_apply]
    simp only [PiLp.zero_apply, EuclideanSpace.basisFun_apply]
    by_cases hi0 : i = oc_met
    · subst hi0
      simp only [↓reduceIte, show oc_met ≠ oc_sam by decide, show oc_met ≠ oc_pc by decide,
        zero_sub]
      by_cases hj : oc_met = j <;> simp [hj]
    · by_cases hi1 : i = oc_sam
      · subst hi1
        simp only [show oc_sam ≠ oc_met by decide, ↓reduceIte]
        by_cases hj1 : j = oc_sam
        · subst hj1
          simp [show oc_met ≠ oc_sam by decide, show oc_mthf ≠ oc_sam by decide]
        · by_cases hj0 : j = oc_met
          · subst hj0
            simp [show oc_mthf ≠ oc_met by decide, show oc_sam ≠ oc_met by decide]
          · by_cases hj9 : j = oc_mthf
            · subst hj9
              simp [hj1, show oc_met ≠ oc_mthf by decide, show oc_sam ≠ oc_mthf by decide]
            · simp [hj1, hj0, hj9, Ne.symm hj1, Ne.symm hj0, Ne.symm hj9]
      · by_cases hi9 : i = oc_mthf
        · subst hi9
          simp only [show oc_mthf ≠ oc_met by decide, show oc_mthf ≠ oc_sam by decide,
            show oc_mthf ≠ oc_pc by decide, ↓reduceIte, zero_sub]
          by_cases hj : oc_mthf = j <;> simp [hj]
        · by_cases hi16 : i = oc_pc
          · subst hi16
            simp only [show oc_pc ≠ oc_met by decide, show oc_pc ≠ oc_sam by decide,
              show oc_pc ≠ oc_mthf by decide, ↓reduceIte]
            by_cases hj16 : j = oc_pc
            · subst hj16; simp [show oc_sam ≠ oc_pc by decide]
            · by_cases hj1 : j = oc_sam
              · subst hj1; simp [hj16, show oc_pc ≠ oc_sam by decide]
              · simp [hj16, hj1, Ne.symm hj16, Ne.symm hj1]
          · simp only [hi0, hi1, hi9, hi16, ↓reduceIte]
            by_cases hij : i = j <;> simp [hij]
  have hSensP_val : ∀ M : Fin 2, ∀ j : Fin 17,
      misoInputSensitivity oneCarbonChoPleiotropicField 0 0 M j =
        if (M = 0 ∧ j = oc_met) ∨ (M = 1 ∧ j = oc_mthf) then 1 else 0 := fun M j ↦ by
    change misoInputSensitivity oneCarbonChoPleiotropicCLM 0 0 M j = _
    rw [hSensP M j]
    change oneCarbonChoPleiotropicField (0, EuclideanSpace.basisFun (Fin 2) ℝ M) j = _
    rw [oneCarbonChoPleiotropicField_apply]
    simp only [PiLp.zero_apply, EuclideanSpace.basisFun_apply]
    by_cases hj0 : j = oc_met
    · subst hj0
      simp only [↓reduceIte, sub_zero, show oc_met ≠ oc_mthf by decide, and_false, or_false,
        and_true]
      by_cases hM : M = 0 <;> simp [hM, eq_comm]
    · by_cases hj9 : j = oc_mthf
      · subst hj9
        simp only [hj0, show oc_mthf ≠ oc_sam by decide, ↓reduceIte, sub_zero, and_false, false_or,
          and_true]
        by_cases hM : M = 1 <;> simp [hM, eq_comm]
      · simp only [hj0, hj9, ↓reduceIte, and_false, or_self]
        split_ifs <;> ring
  have hSuppP : ∀ M : Fin 2, ∀ j : Fin 17, j ∉ ι '' S M →
      misoInputSensitivity oneCarbonChoPleiotropicField 0 0 M j = 0 := fun M j hj ↦ by
    rw [hSensP_val M j]
    have hnot : ¬ ((M = 0 ∧ j = oc_met) ∨ (M = 1 ∧ j = oc_mthf)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hj ⟨0, by simp [S, oneCarbonMisoSupports_def], rfl⟩
      · exact hj ⟨2, by simp [S, oneCarbonMisoSupports_def], rfl⟩
    simp [hnot]
  have hAdmP : IsAdmissibleMISO G ι oneCarbonChoPleiotropicField 0 0 := by
    refine (isAdmissibleMISO_iff ..).mpr ⟨by ext i; simp,
      ⟨oneCarbonChoPleiotropicCLM, oneCarbonChoPleiotropicCLM.hasStrictFDerivAt⟩,
      fun i j hij hnadj ↦ ?_, fun M j hj ↦ hSuppP M j fun ⟨m, _, hm⟩ ↦ hj ⟨m, hm⟩⟩
    rw [hJP_val i j]
    have hnot1 : ¬ (i = oc_sam ∧ (j = oc_met ∨ j = oc_mthf)) := by
      rintro ⟨rfl, rfl | rfl⟩
      · exact hnadj (show G.Adj oc_met oc_sam by decide)
      · exact hnadj (show G.Adj oc_mthf oc_sam by decide)
    have hnot16 : ¬ (i = oc_pc ∧ j = oc_sam) := by
      rintro ⟨rfl, rfl⟩; exact hnadj (show G.Adj oc_sam oc_pc by decide)
    split_ifs <;> simp_all
  have hStabP : IsLinearlyStableMatrix (misoSpatialJacobian oneCarbonChoPleiotropicField 0 0) :=
    isLinearlyStableMatrix_of_dag_neg_one _
      (fun i hi1 hi16 j ↦ by rw [hJP_val i j]; simp [hi1, hi16])
      (fun j ↦ by rw [hJP_val oc_sam j]; simp)
      (fun j ↦ by rw [hJP_val oc_pc j]; simp [show oc_pc ≠ oc_sam by decide])
  have hJP_cho_pc : misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 oc_cho oc_pc = 0 := by
    rw [hJP_val]; simp [show oc_cho ≠ oc_sam by decide, show oc_cho ≠ oc_pc by decide]
  have hPleioP : ExhibitsPleiotropicHomeostasis G ι S oc_cho oneCarbonChoPleiotropicField 0 0 :=
    exhibitsPleiotropicHomeostasis_iff.mpr ⟨X_cho_pc, hIrrChoPc, hDvdChoPc, by
      rw [MvPolynomial.aeval_X, misoEvalVal_inl]; exact hJP_cho_pc⟩
  have hNotCoincP :
      ¬ ExhibitsCoincidentalHomeostasis G ι S oc_cho oneCarbonChoPleiotropicField 0 0 := by
    intro hC
    obtain ⟨q, hqIrr, hqDvd0, hqNotAll, hq0⟩ := (exhibitsCoincidentalHomeostasis_iff.mp hC) 0
    obtain ⟨_, _, hq_cnt, _, _, _, j₀, j₁, j₂, K_bet, K_dhf, hj0, hj1, hj2, hKbet, hSatBet,
      _, hNotDhf, hKall, _, _, hV0, hV1, hV2⟩ := oneCarbon_met_cho_classification
    have hne : oc_met ≠ oc_cho := by decide
    have hdown : IsDownstream G oc_met oc_cho := (oneCarbon_coreVertexSet_all.1.1 oc_cho).1
    obtain ⟨ε₀, hε₀, hdet0⟩ := oneCarbon_misoVectorDet_met_eq_pm_X_mul_rename oc_cho (hUnivCho 0)
    let _ : Fintype {K : AppendageComponent G oc_met oc_cho //
        SatisfiesNoCycleCondition G oc_met oc_cho K} := Fintype.ofFinite _
    obtain ⟨ε₁, hε₁, hfac⟩ :=
      det_formalHomeostasisMatrix_eq_pm_prod_blocks G oc_met oc_cho hne hdown
    let Ksub : {K : AppendageComponent G oc_met oc_cho //
        SatisfiesNoCycleCondition G oc_met oc_cho K} := ⟨K_bet, hSatBet⟩
    have hAppSing : (Finset.univ : Finset {K : AppendageComponent G oc_met oc_cho //
        SatisfiesNoCycleCondition G oc_met oc_cho K}) = {Ksub} := by
      ext ⟨K, hK⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext ((hKall K).resolve_right fun h ↦ hNotDhf (h ▸ hK))
    have hFin3 : (Finset.univ : Finset (Fin (superSimpleOrderCount G oc_met oc_cho))) =
        {j₀, j₁, j₂} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hjlt : j.1 < 3 := hq_cnt ▸ j.2; omega
    have hj01 : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
    have hj02 : j₀ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; omega
    have hj12 : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; omega
    rw [hAppSing, Finset.prod_singleton, hFin3, Finset.prod_insert (by simp [hj01, hj02]),
      Finset.prod_pair hj12] at hfac
    let X0I0 : MvPolynomial WVar ℤ := MvPolynomial.X (Sum.inr ⟨(0, oc_met), ⟨0, rfl, rfl⟩⟩)
    let A0 := (appendageBlockMatrix (formalJacobian G) G oc_met oc_cho K_bet).det
    let B0 := (structuralBlockMatrix G (formalJacobian G) oc_met oc_cho j₀).det
    let B1 := (structuralBlockMatrix G (formalJacobian G) oc_met oc_cho j₁).det
    let B2 := (structuralBlockMatrix G (formalJacobian G) oc_met oc_cho j₂).det
    have hIrrA0 : Irreducible (MvPolynomial.rename Sum.inl A0 : MvPolynomial WVar ℤ) :=
      irreducible_rename_inl (irreducible_det_formalAppendageBlock G oc_met oc_cho K_bet)
    have hIrrB0 : Irreducible (MvPolynomial.rename Sum.inl B0 : MvPolynomial WVar ℤ) :=
      irreducible_rename_inl (irreducible_det_formalStructuralBlock G hne hdown j₀)
    have hIrrB1 : Irreducible (MvPolynomial.rename Sum.inl B1 : MvPolynomial WVar ℤ) :=
      irreducible_rename_inl (irreducible_det_formalStructuralBlock G hne hdown j₁)
    have hIrrB2 : Irreducible (MvPolynomial.rename Sum.inl B2 : MvPolynomial WVar ℤ) :=
      irreducible_rename_inl (irreducible_det_formalStructuralBlock G hne hdown j₂)
    have hε₀u : IsUnit (ε₀ : MvPolynomial WVar ℤ) := by rcases hε₀ with rfl | rfl <;> simp
    have hε₁u : IsUnit (ε₁ : MvPolynomial WVar ℤ) := by rcases hε₁ with rfl | rfl <;> simp
    have hq_prod : q ∣ X0I0 * MvPolynomial.rename Sum.inl A0 * MvPolynomial.rename Sum.inl B0 *
        MvPolynomial.rename Sum.inl B1 * MvPolynomial.rename Sum.inl B2 := by
      rw [hdet0, hfac, map_mul, map_mul, map_mul, map_mul, map_intCast] at hqDvd0
      have hmul : (ε₀ : MvPolynomial WVar ℤ) * X0I0 *
          ((ε₁ : MvPolynomial WVar ℤ) * MvPolynomial.rename Sum.inl A0 *
            (MvPolynomial.rename Sum.inl B0 *
              (MvPolynomial.rename Sum.inl B1 * MvPolynomial.rename Sum.inl B2))) =
          ((ε₀ : MvPolynomial WVar ℤ) * (ε₁ : MvPolynomial WVar ℤ)) *
            (X0I0 * MvPolynomial.rename Sum.inl A0 * MvPolynomial.rename Sum.inl B0 *
              MvPolynomial.rename Sum.inl B1 * MvPolynomial.rename Sum.inl B2) := by ring
      rw [hmul] at hqDvd0
      exact (IsUnit.dvd_mul_left (hε₀u.mul hε₁u)).mp hqDvd0
    let valP := misoEvalVal G ι S oneCarbonChoPleiotropicField 0 0
    let JP := misoSpatialJacobian oneCarbonChoPleiotropicField 0 0
    have hAevalRen : ∀ f : MvPolynomial (FormalEntryVar G) ℤ,
        MvPolynomial.aeval valP (MvPolynomial.rename Sum.inl f) =
          MvPolynomial.aeval (fun e : FormalEntryVar G ↦ JP e.1.1 e.1.2) f := fun f ↦ by
      rw [MvPolynomial.aeval_rename]; rfl
    have hAevalJ :
        (MvPolynomial.aeval fun e : FormalEntryVar G ↦ JP e.1.1 e.1.2).toRingHom.mapMatrix
          (formalJacobian G) = JP := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      by_cases h : i = j ∨ G.Adj j i
      · rw [formalJacobian_apply_pos G h, MvPolynomial.aeval_X]
      · rw [formalJacobian_apply_neg G h, map_zero]
        push Not at h; exact (hAdmP.2.2.1 i j h.1.symm h.2).symm
    have haeval_of_assoc : ∀ {a : MvPolynomial WVar ℤ}, Associated q a →
        MvPolynomial.aeval valP a = 0 := fun {a} hA ↦ by
      obtain ⟨u, rfl⟩ := hA; rw [map_mul, hq0, zero_mul]
    have hA0_eq : MvPolynomial.rename Sum.inl A0 = X_betald := by
      let u14 : K_bet.vertexSet := ⟨oc_betald, by rw [hKbet]; rfl⟩
      let _ : Unique K_bet.vertexSet :=
        { default := u14, uniq := fun x ↦ Subtype.ext (by simpa [hKbet] using x.2) }
      have hdetA : A0 = (formalJacobian G) oc_betald oc_betald := by
        dsimp [A0]; rw [Matrix.det_unique]; rfl
      rw [hdetA, formalJacobian_apply_pos G (.inl rfl), MvPolynomial.rename_X]
    have hj0_in : (superSimpleStructuralInput G oc_met oc_cho j₀ : Fin 17) = oc_met := by
      rw [coe_superSimpleStructuralInput, show j₀.castSucc = 0 from Fin.ext hj0,
        superSimpleSeq_zero hne hdown]
    have hj0_out : (superSimpleStructuralOutput G oc_met oc_cho j₀ : Fin 17) = oc_sam := by
      rw [coe_superSimpleStructuralOutput]
      have hmem : superSimpleSeq G oc_met oc_cho j₀.succ ∈
          superSimpleStructuralVertexSet G oc_met oc_cho j₀ := .inr (.inl rfl)
      rw [hV0] at hmem
      have hne_in : superSimpleSeq G oc_met oc_cho j₀.succ ≠ oc_met := fun h ↦
        (superSimpleSeq_injective hne hdown).ne j₀.castSucc_lt_succ.ne'
          (h.trans (hj0_in.symm.trans (coe_superSimpleStructuralInput G oc_met oc_cho j₀)))
      exact hmem.resolve_left hne_in
    have hj2_out : (superSimpleStructuralOutput G oc_met oc_cho j₂ : Fin 17) = oc_cho := by
      rw [coe_superSimpleStructuralOutput,
        show j₂.succ = ⟨superSimpleOrderCount G oc_met oc_cho, Nat.lt_succ_self _⟩ from
          Fin.ext (by simp only [Fin.val_succ, hj2]; exact hq_cnt.symm),
        superSimpleSeq_last hne hdown]
    have hj2_in : (superSimpleStructuralInput G oc_met oc_cho j₂ : Fin 17) = oc_pc := by
      rw [coe_superSimpleStructuralInput]
      have hmem : superSimpleSeq G oc_met oc_cho j₂.castSucc ∈
          superSimpleStructuralVertexSet G oc_met oc_cho j₂ := .inl rfl
      rw [hV2] at hmem
      have hne_out : superSimpleSeq G oc_met oc_cho j₂.castSucc ≠ oc_cho := fun h ↦
        (superSimpleSeq_injective hne hdown).ne j₂.castSucc_lt_succ.ne
          (h.trans (hj2_out.symm.trans (coe_superSimpleStructuralOutput G oc_met oc_cho j₂)))
      exact hmem.resolve_right hne_out
    have hB2_eq : MvPolynomial.rename Sum.inl B2 = X_cho_pc := by
      let r15 : {w : superSimpleStructuralVertexSet G oc_met oc_cho j₂ //
          w ≠ superSimpleStructuralInput G oc_met oc_cho j₂} :=
        ⟨superSimpleStructuralOutput G oc_met oc_cho j₂,
          fun h ↦ absurd (hj2_out.symm.trans (congrArg Subtype.val h |>.trans hj2_in))
            (by decide)⟩
      let _ : Unique {w : superSimpleStructuralVertexSet G oc_met oc_cho j₂ //
          w ≠ superSimpleStructuralInput G oc_met oc_cho j₂} :=
        { default := r15
          uniq := fun x ↦ Subtype.ext <| Subtype.ext <| by
            rw [hj2_out]
            have hm : x.1.1 ∈ ({oc_pc, oc_cho} : Set (Fin 17)) := hV2 ▸ x.1.2
            exact hm.resolve_left fun h ↦ x.2 (Subtype.ext (h.trans hj2_in.symm)) }
      have hdetB2 : B2 = (formalJacobian G) oc_cho oc_pc := by
        dsimp [B2]
        rw [Matrix.det_unique, structuralBlockMatrix_def, sisoHomeostasisMatrix_apply]
        change (formalJacobian G) (superSimpleStructuralOutput G oc_met oc_cho j₂ : Fin 17)
          (Equiv.swap (superSimpleStructuralInput G oc_met oc_cho j₂)
            (superSimpleStructuralOutput G oc_met oc_cho j₂)
            (superSimpleStructuralOutput G oc_met oc_cho j₂) : Fin 17) = _
        rw [Equiv.swap_apply_right, hj2_out, hj2_in]
      rw [hdetB2, formalJacobian_apply_pos G (.inr (by decide)), MvPolynomial.rename_X]
    rcases associated_of_irreducible_dvd_prod_five hqIrr (irreducible_mvPolynomial_X _)
        hIrrA0 hIrrB0 hIrrB1 hIrrB2 hq_prod with hA | hA | hA | hA | hA
    · have hv : MvPolynomial.aeval valP X0I0 = 1 := by
        rw [MvPolynomial.aeval_X]; change misoInputSensitivity _ 0 0 0 oc_met = 1
        rw [hSensP_val]; simp
      exact one_ne_zero (hv ▸ haeval_of_assoc hA)
    · have hv : MvPolynomial.aeval valP (MvPolynomial.rename Sum.inl A0) = -1 := by
        rw [hA0_eq, MvPolynomial.aeval_X]
        change misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 oc_betald oc_betald = -1
        rw [hJP_val]; simp [show oc_betald ≠ oc_sam by decide, show oc_betald ≠ oc_pc by decide]
      exact (by norm_num : (-1 : ℝ) ≠ 0) (hv ▸ haeval_of_assoc hA)
    · have hB0_eq : MvPolynomial.aeval valP (MvPolynomial.rename Sum.inl B0) = 1 := by
        rw [hAevalRen]
        change (MvPolynomial.aeval fun e : FormalEntryVar G ↦ JP e.1.1 e.1.2).toRingHom B0 = 1
        rw [RingHom.map_det]
        have hmap :
            (MvPolynomial.aeval fun e : FormalEntryVar G ↦ JP e.1.1 e.1.2).toRingHom.mapMatrix
              (structuralBlockMatrix G (formalJacobian G) oc_met oc_cho j₀) =
            structuralBlockMatrix G JP oc_met oc_cho j₀ := by
          ext r c; simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
            structuralBlockMatrix_def, sisoHomeostasisMatrix_apply, Matrix.submatrix_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact congrFun (congrFun hAevalJ r.1.1) _
        rw [hmap]
        let r1 : {w : superSimpleStructuralVertexSet G oc_met oc_cho j₀ //
            w ≠ superSimpleStructuralInput G oc_met oc_cho j₀} :=
          ⟨superSimpleStructuralOutput G oc_met oc_cho j₀,
            fun h ↦ absurd (hj0_out.symm.trans (congrArg Subtype.val h |>.trans hj0_in))
              (by decide)⟩
        let _ : Unique {w : superSimpleStructuralVertexSet G oc_met oc_cho j₀ //
            w ≠ superSimpleStructuralInput G oc_met oc_cho j₀} :=
          { default := r1
            uniq := fun x ↦ Subtype.ext <| Subtype.ext <| by
              rw [hj0_out]
              have hm : x.1.1 ∈ ({oc_met, oc_sam} : Set (Fin 17)) := hV0 ▸ x.1.2
              exact hm.resolve_left fun h ↦ x.2 (Subtype.ext (h.trans hj0_in.symm)) }
        rw [Matrix.det_unique, structuralBlockMatrix_def, sisoHomeostasisMatrix_apply]
        change JP (superSimpleStructuralOutput G oc_met oc_cho j₀ : Fin 17)
          (Equiv.swap (superSimpleStructuralInput G oc_met oc_cho j₀)
            (superSimpleStructuralOutput G oc_met oc_cho j₀)
            (superSimpleStructuralOutput G oc_met oc_cho j₀) : Fin 17) = 1
        rw [Equiv.swap_apply_right, hj0_out, hj0_in]
        change misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 oc_sam oc_met = 1
        rw [hJP_val]; simp [show oc_met ≠ oc_sam by decide]
      exact one_ne_zero (hB0_eq ▸ haeval_of_assoc hA)
    · have hB1_ne : MvPolynomial.aeval valP (MvPolynomial.rename Sum.inl B1) ≠ 0 := by
        rw [hAevalRen]
        change (MvPolynomial.aeval fun e : FormalEntryVar G ↦ JP e.1.1 e.1.2).toRingHom B1 ≠ 0
        rw [RingHom.map_det]
        have hmap :
            (MvPolynomial.aeval fun e : FormalEntryVar G ↦ JP e.1.1 e.1.2).toRingHom.mapMatrix
              (structuralBlockMatrix G (formalJacobian G) oc_met oc_cho j₁) =
            structuralBlockMatrix G JP oc_met oc_cho j₁ := by
          ext r c; simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
            structuralBlockMatrix_def, sisoHomeostasisMatrix_apply, Matrix.submatrix_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact congrFun (congrFun hAevalJ r.1.1) _
        rw [hmap]
        have hj1_in : (superSimpleStructuralInput G oc_met oc_cho j₁ : Fin 17) = oc_sam := by
          rw [coe_superSimpleStructuralInput]
          have heq : j₁.castSucc = j₀.succ := Fin.ext (by simp [hj0, hj1])
          rw [heq]; exact hj0_out
        have hj1_out : (superSimpleStructuralOutput G oc_met oc_cho j₁ : Fin 17) = oc_pc := by
          rw [coe_superSimpleStructuralOutput]
          have heq : j₁.succ = j₂.castSucc := Fin.ext (by simp [hj1, hj2])
          rw [heq]; exact hj2_in
        let RIdx := {w : superSimpleStructuralVertexSet G oc_met oc_cho j₁ //
          w ≠ superSimpleStructuralInput G oc_met oc_cho j₁}
        have hdiag : structuralBlockMatrix G JP oc_met oc_cho j₁ =
            Matrix.diagonal (fun r : RIdx ↦ if r.1.1 = oc_pc then (1 : ℝ) else -1) := by
          ext r c
          rw [structuralBlockMatrix_def, sisoHomeostasisMatrix_apply, Matrix.submatrix_apply]
          have hr1 : r.1.1 ≠ oc_sam := fun h ↦ r.2 (Subtype.ext (h.trans hj1_in.symm))
          have hc1 : c.1.1 ≠ oc_sam := fun h ↦ c.2 (Subtype.ext (h.trans hj1_in.symm))
          by_cases hrc : r = c
          · subst hrc
            by_cases hr16 : r.1.1 = oc_pc
            · have hr_out : r.1 = superSimpleStructuralOutput G oc_met oc_cho j₁ :=
                Subtype.ext (hr16.trans hj1_out.symm)
              rw [hr_out, Equiv.swap_apply_right, hj1_in, hj1_out, Matrix.diagonal_apply_eq]
              simp only [hr16, ↓reduceIte]
              change misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 oc_pc oc_sam = 1
              rw [hJP_val]; simp [show oc_pc ≠ oc_sam by decide, show oc_sam ≠ oc_pc by decide]
            · have hr_ne_out : r.1 ≠ superSimpleStructuralOutput G oc_met oc_cho j₁ :=
                fun h ↦ hr16 (congrArg Subtype.val h |>.trans hj1_out)
              rw [Equiv.swap_apply_of_ne_of_ne r.2 hr_ne_out, Matrix.diagonal_apply_eq]
              simp only [hr16, ↓reduceIte]
              change misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 r.1.1 r.1.1 = -1
              rw [hJP_val]; simp [hr1, hr16]
          · rw [Matrix.diagonal_apply_ne _ hrc]
            have hval_ne : r.1.1 ≠ c.1.1 := fun h ↦ hrc (Subtype.ext (Subtype.ext h))
            by_cases hc16 : c.1.1 = oc_pc
            · have hc_out : c.1 = superSimpleStructuralOutput G oc_met oc_cho j₁ :=
                Subtype.ext (hc16.trans hj1_out.symm)
              have hr16 : r.1.1 ≠ oc_pc := fun h ↦ hval_ne (h.trans hc16.symm)
              rw [hc_out, Equiv.swap_apply_right, hj1_in]
              change misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 r.1.1 oc_sam = 0
              rw [hJP_val]; simp [hr1, hr16]
            · have hc_ne_out : c.1 ≠ superSimpleStructuralOutput G oc_met oc_cho j₁ :=
                fun h ↦ hc16 (congrArg Subtype.val h |>.trans hj1_out)
              rw [Equiv.swap_apply_of_ne_of_ne c.2 hc_ne_out]
              change misoSpatialJacobian oneCarbonChoPleiotropicField 0 0 r.1.1 c.1.1 = 0
              by_cases hr16 : r.1.1 = oc_pc
              · rw [hJP_val]; simp [hr16, hc16, hc1, show oc_pc ≠ oc_sam by decide]
              · rw [hJP_val]; simp [hr1, hr16, hval_ne]
        rw [hdiag, Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ by split_ifs <;> norm_num
      exact hB1_ne (haeval_of_assoc hA)
    · exact hqNotAll fun M ↦ dvd_trans (hA.dvd.trans (by rw [hB2_eq])) (hDvdChoPc M)
  -- Explicit equilibrium curve for `oneCarbonChoPleiotropicField`
  let XP : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 17) := fun I ↦
    WithLp.toLp 2 fun i : Fin 17 ↦
      if i = oc_met then I 0
      else if i = oc_mthf then I 1
      else if i = oc_sam ∨ i = oc_pc then I 0 + I 1
      else 0
  have hXP0 : XP 0 = 0 := by ext i; simp [XP]
  have hXP_eq : ∀ I, oneCarbonChoPleiotropicField (XP I, I) = 0 := fun I ↦ by
    ext i; simp only [oneCarbonChoPleiotropicField_apply, XP, PiLp.zero_apply]
    by_cases hi0 : i = oc_met
    · subst hi0; simp
    · by_cases hi1 : i = oc_sam
      · subst hi1
        simp [show oc_sam ≠ oc_met by decide, show oc_sam ≠ oc_mthf by decide,
          show oc_mthf ≠ oc_met by decide]
      · by_cases hi9 : i = oc_mthf
        · subst hi9; simp [show oc_mthf ≠ oc_met by decide, show oc_mthf ≠ oc_sam by decide]
        · by_cases hi16 : i = oc_pc
          · subst hi16
            simp [show oc_pc ≠ oc_met by decide, show oc_pc ≠ oc_sam by decide,
              show oc_pc ≠ oc_mthf by decide, show oc_sam ≠ oc_met by decide,
              show oc_sam ≠ oc_mthf by decide]
          · simp [hi0, hi1, hi9, hi16]
  have hXP_hom : ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ XP I oc_cho) 0 := by
    have hconst : (fun I : EuclideanSpace ℝ (Fin 2) ↦ XP I oc_cho) = fun _ ↦ (0 : ℝ) := by
      ext I
      simp only [XP, show oc_cho ≠ oc_met by decide, show oc_cho ≠ oc_mthf by decide,
        show oc_cho ≠ oc_sam by decide, show oc_cho ≠ oc_pc by decide, or_self, ↓reduceIte]
    rw [hconst, exhibitsMISOInfinitesimalHomeostasis_iff]
    exact ⟨differentiableAt_const _, fderiv_const_apply 0⟩
  -- Witness 2: `oneCarbonHcyCoincidentalField`
  have hNoCommonHcy := oneCarbon_hcy_no_common_irreducible
  have hNoPleioHcy : ∀ F X₀ I₀, ¬ ExhibitsPleiotropicHomeostasis G ι S oc_hcy F X₀ I₀ := by
    intro F X₀ I₀ hP
    obtain ⟨p, hpIrr, hpAll, _⟩ := exhibitsPleiotropicHomeostasis_iff.mp hP
    exact hNoCommonHcy p hpIrr ⟨hpAll 0, hpAll 1⟩
  obtain ⟨hJC, hSensC⟩ := misoJacobian_and_sens_of_linear oneCarbonHcyCoincidentalCLM
  have hJC_val : ∀ i j : Fin 17, misoSpatialJacobian oneCarbonHcyCoincidentalField 0 0 i j =
      if i = j then -1 else 0 := fun i j ↦ by
    change misoSpatialJacobian oneCarbonHcyCoincidentalCLM 0 0 i j = _
    rw [hJC i j]
    change oneCarbonHcyCoincidentalField (EuclideanSpace.basisFun (Fin 17) ℝ j, 0) i = _
    rw [oneCarbonHcyCoincidentalField_apply]
    simp only [PiLp.zero_apply, EuclideanSpace.basisFun_apply]
    by_cases hi0 : i = oc_met
    · subst hi0; simp only [↓reduceIte, zero_sub]
      by_cases hj : oc_met = j <;> simp [hj]
    · by_cases hi9 : i = oc_mthf
      · subst hi9; simp only [hi0, ↓reduceIte, zero_sub]
        by_cases hj : oc_mthf = j <;> simp [hj]
      · simp only [hi0, hi9, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij]
  have hSensC_val : ∀ M : Fin 2, ∀ j : Fin 17,
      misoInputSensitivity oneCarbonHcyCoincidentalField 0 0 M j =
        if (M = 0 ∧ j = oc_met) ∨ (M = 1 ∧ j = oc_mthf) then 1 else 0 := fun M j ↦ by
    change misoInputSensitivity oneCarbonHcyCoincidentalCLM 0 0 M j = _
    rw [hSensC M j]
    change oneCarbonHcyCoincidentalField (0, EuclideanSpace.basisFun (Fin 2) ℝ M) j = _
    rw [oneCarbonHcyCoincidentalField_apply]
    simp only [PiLp.zero_apply, EuclideanSpace.basisFun_apply]
    by_cases hj0 : j = oc_met
    · subst hj0
      simp only [↓reduceIte, sub_zero, show oc_met ≠ oc_mthf by decide, and_false, or_false,
        and_true]
      by_cases hM : M = 0 <;> simp [hM, eq_comm]
    · by_cases hj9 : j = oc_mthf
      · subst hj9
        simp only [hj0, ↓reduceIte, sub_zero, and_false, false_or, and_true]
        by_cases hM : M = 1 <;> simp [hM, eq_comm]
      · simp only [hj0, hj9, ↓reduceIte, and_false, or_self, neg_zero]
  have hSuppC : ∀ M : Fin 2, ∀ j : Fin 17, j ∉ ι '' S M →
      misoInputSensitivity oneCarbonHcyCoincidentalField 0 0 M j = 0 := fun M j hj ↦ by
    rw [hSensC_val M j]
    have hnot : ¬ ((M = 0 ∧ j = oc_met) ∨ (M = 1 ∧ j = oc_mthf)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hj ⟨0, by simp [S, oneCarbonMisoSupports_def], rfl⟩
      · exact hj ⟨2, by simp [S, oneCarbonMisoSupports_def], rfl⟩
    simp [hnot]
  have hAdmC : IsAdmissibleMISO G ι oneCarbonHcyCoincidentalField 0 0 := by
    refine (isAdmissibleMISO_iff ..).mpr ⟨by ext i; simp,
      ⟨oneCarbonHcyCoincidentalCLM, oneCarbonHcyCoincidentalCLM.hasStrictFDerivAt⟩,
      fun i j hij _ ↦ by rw [hJC_val i j]; simp [hij.symm],
      fun M j hj ↦ hSuppC M j fun ⟨m, _, hm⟩ ↦ hj ⟨m, hm⟩⟩
  have hStabC : IsLinearlyStableMatrix (misoSpatialJacobian oneCarbonHcyCoincidentalField 0 0) :=
    isLinearlyStableMatrix_neg_one _ hJC_val
  let XC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 17) := fun I ↦
    WithLp.toLp 2 fun i : Fin 17 ↦
      if i = oc_met then I 0 else if i = oc_mthf then I 1 else 0
  have hXC0 : XC 0 = 0 := by ext i; simp [XC]
  have hXC_eq : ∀ I, oneCarbonHcyCoincidentalField (XC I, I) = 0 := fun I ↦ by
    ext i; simp only [oneCarbonHcyCoincidentalField_apply, XC, PiLp.zero_apply]
    by_cases hi0 : i = oc_met
    · subst hi0; simp
    · by_cases hi9 : i = oc_mthf
      · subst hi9; simp [show oc_mthf ≠ oc_met by decide]
      · simp [hi0, hi9]
  have hXC_lin : DifferentiableAt ℝ XC 0 := by
    let LX : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 17) :=
      ({ toFun := XC
         map_add' := fun p q ↦ by ext i; simp only [XC, PiLp.add_apply]; split_ifs <;> ring
         map_smul' := fun c p ↦ by
           ext i
           simp only [XC, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
           split_ifs <;> ring } :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 17)).toContinuousLinearMap
    exact LX.differentiableAt
  have hXC_hom : ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ XC I oc_hcy) 0 := by
    have hconst : (fun I : EuclideanSpace ℝ (Fin 2) ↦ XC I oc_hcy) = fun _ ↦ (0 : ℝ) := by
      ext I
      simp only [XC, show oc_hcy ≠ oc_met by decide, show oc_hcy ≠ oc_mthf by decide, ↓reduceIte]
    rw [hconst, exhibitsMISOInfinitesimalHomeostasis_iff]
    exact ⟨differentiableAt_const _, fderiv_const_apply 0⟩
  have hCoincC :
      ExhibitsCoincidentalHomeostasis G ι S oc_hcy oneCarbonHcyCoincidentalField 0 0 := by
    have hNonemptyHcy : ∀ M : Fin 2, (specializedCoreVertexSet G ι S oc_hcy M).Nonempty :=
      fun M ↦ by
        rw [specializedCoreVertexSet_def, hUnivHcy M]; exact ⟨oc_hcy, Set.mem_univ _⟩
    have hdich := (thm_zero_set_and_pleiotropic_dichotomy S oc_hcy hAdmC hStabC hSuppC
      hNonemptyHcy hXC0 (Filter.Eventually.of_forall hXC_eq) hXC_lin).2.2
    exact (hdich.mp hXC_hom).resolve_left (hNoPleioHcy _ _ _)
  exact ⟨⟨hIrrBet, hIrrChoPc, hDvdBet, hDvdChoPc, hAdmP, hSuppP, hStabP, hJP_cho_pc, hPleioP,
      hNotCoincP, XP, hXP0, hXP_eq, hXP_hom⟩,
    ⟨hNoCommonHcy, hNoPleioHcy, hAdmC, hSuppC, hStabC, hCoincC, XC, hXC0, hXC_eq, hXC_hom⟩⟩

end PleiotropyDichotomy

end Papers.arxiv_2603_08882
