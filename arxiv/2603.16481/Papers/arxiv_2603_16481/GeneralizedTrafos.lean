module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import Papers.arxiv_2603_16481.GeneralizedDefs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Invexity Under Coordinate Transformations and Exemplary Radial Maps (Appendix E.3 & E.6)

This module formalizes Appendix E.3 (Lemma 3 `\label{thm:invexity_invertible_jacobian}` and the
matrix-invertibility equivalence for `\label{ass:invexity_coordinate_trafo}`) and Appendix E.6
(Lemma 4 `\label{thm:app_trafo_thm1}` and Lemma 5 `\label{lem:app_trafo_log}`) of Lahr et al.
(2026), *Optimal uncertainty bounds for multivariate kernel regression under bounded noise: A
Gaussian process-based dual function* (`arXiv:2603.16481v3`), under standard Lean axioms.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2603_16481

/-! ### Invexity Under Coordinate Transformations (Lemma 3) -/

section InvexityTransform

/-- If `U` is open, `V` is convex, `ψ` maps `U` into `V`, `d` is differentiable and convex on `V`,
`ψ` is differentiable on `U`, and `fderiv ℝ ψ x` is surjective at every `x ∈ U`, then `d ∘ ψ`
is differentiably invex on `U`. -/
theorem isDiffInvexOn_comp_of_convexOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F} {d : F → ℝ} {ψ : E → F}
    (hU : IsOpen U) (hV : Convex ℝ V) (hmaps : Set.MapsTo ψ U V)
    (hd_diff : DifferentiableOn ℝ d V) (hd_conv : ConvexOn ℝ V d)
    (hψ_diff : DifferentiableOn ℝ ψ U)
    (hsurj : ∀ x ∈ U, Function.Surjective (fderiv ℝ ψ x)) :
    VariationalAnalysis.IsDiffInvexOn U (d ∘ ψ) := by
  rw [VariationalAnalysis.isDiffInvexOn_iff]
  refine ⟨hd_diff.comp hψ_diff hmaps, fun x hx hcrit y hy ↦ ?_⟩
  have hψ_at : DifferentiableAt ℝ ψ x := hψ_diff.differentiableAt (hU.mem_nhds hx)
  have hd_within : HasFDerivWithinAt d (fderivWithin ℝ d V (ψ x)) V (ψ x) :=
    (hd_diff (ψ x) (hmaps hx)).hasFDerivWithinAt
  have hcomp_within : HasFDerivWithinAt (d ∘ ψ)
      ((fderivWithin ℝ d V (ψ x)).comp (fderiv ℝ ψ x)) U x :=
    hd_within.comp x hψ_at.hasFDerivAt.hasFDerivWithinAt hmaps
  have hcomp_at : HasFDerivAt (d ∘ ψ) ((fderivWithin ℝ d V (ψ x)).comp (fderiv ℝ ψ x)) x :=
    hcomp_within.hasFDerivAt (hU.mem_nhds hx)
  have hD_zero : fderivWithin ℝ d V (ψ x) = 0 := by
    ext w
    obtain ⟨v, rfl⟩ := hsurj x hx w
    change ((fderivWithin ℝ d V (ψ x)).comp (fderiv ℝ ψ x)) v = 0
    rw [← hcomp_at.fderiv, hcrit, zero_apply]
  have hd0 : HasFDerivWithinAt d (0 : F →L[ℝ] ℝ) V (ψ x) := hD_zero ▸ hd_within
  let γ : ℝ → F := fun t ↦ ψ x + t • (ψ y - ψ x)
  have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) V := fun t ht ↦ by
    have hpt : γ t = (1 - t) • ψ x + t • ψ y := by dsimp [γ]; module
    rw [hpt]
    exact hV (hmaps hx) (hmaps hy) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : HasDerivWithinAt γ (ψ y - ψ x) (Set.Icc 0 1) 0 := by
    simpa only [γ, one_smul, id] using
      ((hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 1)).smul_const (ψ y - ψ x)).const_add (ψ x)
  have hd0' : HasFDerivWithinAt d (0 : F →L[ℝ] ℝ) V (γ 0) := by
    simpa only [γ, zero_smul, add_zero] using hd0
  have hdγ : HasDerivWithinAt (d ∘ γ) 0 (Set.Ioo 0 1) 0 := by
    simpa only [zero_apply] using
      (hd0'.comp_hasDerivWithinAt 0 hγ_deriv hγ_maps).mono Set.Ioo_subset_Icc_self
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (d (γ t) - d (ψ x))) (𝓝[>] 0) (𝓝 0) := by
    have hfilt : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ioo (0 : ℝ) 1 \ {0}] (0 : ℝ) :=
      nhdsWithin_le_of_mem (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact ⟨ht, ne_of_gt ht.1⟩)
    convert (hasDerivWithinAt_iff_tendsto_slope.mp hdγ).mono_left hfilt using 2 with t
    simp [slope_def_module, γ]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (d (γ t) - d (ψ x)) ≤ d (ψ y) - d (ψ x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : γ t = (1 - t) • ψ x + t • ψ y := by dsimp [γ]; module
    have hcv := hd_conv.2 (hmaps hx) (hmaps hy) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  exact sub_nonneg.mp (le_of_tendsto htend hle)

/-- Invertibility of the Jacobian matrix `Matrix.of fun i j ↦ L (Pi.single j 1) i` of a linear
operator `L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)` is equivalent to bijectivity of `L`. -/
theorem isUnit_linearMapMatrix_iff_bijective {m : ℕ}
    (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    IsUnit (Matrix.of fun i j ↦ L (Pi.single j 1) i) ↔ Function.Bijective L := by
  have hmat : (Matrix.of fun i j ↦ L (Pi.single j 1) i) =
      LinearMap.toMatrix' (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    ext i j
    simp [LinearMap.toMatrix'_apply]
  rw [hmat, ← Matrix.isUnit_toLin'_iff, Matrix.toLin'_toMatrix']
  exact Module.End.isUnit_iff (L : Module.End ℝ (Fin m → ℝ))

/-- Invertibility of the Jacobian matrix `Matrix.of fun i j ↦ fderiv ℝ ψ x (Pi.single j 1) i` is
equivalent to bijectivity of `fderiv ℝ ψ x`. -/
theorem isUnit_jacobianMatrix_iff_bijective {m : ℕ}
    (ψ : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    IsUnit (Matrix.of fun i j ↦ fderiv ℝ ψ x (Pi.single j 1) i) ↔
      Function.Bijective (fderiv ℝ ψ x) :=
  isUnit_linearMapMatrix_iff_bijective (fderiv ℝ ψ x)

/-- **Lemma 3** (`\label{thm:invexity_invertible_jacobian}`, `main.tex:1391–1397`):
If `d : (Fin m → ℝ) → ℝ` is globally differentiable and convex, and `ψ : (Fin m → ℝ) → (Fin m → ℝ)`
is globally differentiable with bijective Jacobian `fderiv ℝ ψ x` at every `x`, then `d ∘ ψ` is
globally differentiably invex. -/
theorem isDiffInvex_comp_of_convexOn {m : ℕ} {d : (Fin m → ℝ) → ℝ}
    {ψ : (Fin m → ℝ) → (Fin m → ℝ)}
    (hd_diff : Differentiable ℝ d) (hd_conv : ConvexOn ℝ Set.univ d)
    (hψ_diff : Differentiable ℝ ψ)
    (hψ_bij : ∀ x, Function.Bijective (fderiv ℝ ψ x)) :
    VariationalAnalysis.IsDiffInvex (d ∘ ψ) := by
  rw [← VariationalAnalysis.isDiffInvexOn_univ (hd_diff.comp hψ_diff)]
  exact isDiffInvexOn_comp_of_convexOn isOpen_univ convex_univ
    (Set.mapsTo_univ ψ Set.univ) hd_diff.differentiableOn hd_conv
    hψ_diff.differentiableOn fun x _ ↦ (hψ_bij x).surjective

/-- Matrix-invertibility form of Lemma 3. -/
theorem isDiffInvex_comp_of_convexOn_of_isUnit {m : ℕ} {d : (Fin m → ℝ) → ℝ}
    {ψ : (Fin m → ℝ) → (Fin m → ℝ)}
    (hd_diff : Differentiable ℝ d) (hd_conv : ConvexOn ℝ Set.univ d)
    (hψ_diff : Differentiable ℝ ψ)
    (hψ_unit : ∀ x, IsUnit (Matrix.of fun i j ↦ fderiv ℝ ψ x (Pi.single j 1) i)) :
    VariationalAnalysis.IsDiffInvex (d ∘ ψ) :=
  isDiffInvex_comp_of_convexOn hd_diff hd_conv hψ_diff fun x ↦
    (isUnit_jacobianMatrix_iff_bijective ψ x).mp (hψ_unit x)

private theorem trafoJacobianMatrix_inl {m : ℕ} (ρ : (Fin (m - 1) → ℝ) → (Fin m → ℝ))
    (φ : Fin (m - 1) → ℝ) (i : Fin m) (z : Fin 1) :
    trafoJacobianMatrix ρ φ i (Sum.inl z) = ρ φ i := rfl

private theorem trafoJacobianMatrix_inr {m : ℕ} (ρ : (Fin (m - 1) → ℝ) → (Fin m → ℝ))
    (φ : Fin (m - 1) → ℝ) (i : Fin m) (k : Fin (m - 1)) :
    trafoJacobianMatrix ρ φ i (Sum.inr k) = fderiv ℝ ρ φ (Pi.single k 1) i := rfl

/-- Reindexing the augmented Jacobian `trafoJacobianMatrix ρ φ` along any equivalence
`e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m` produces an invertible `m × m` matrix if and only if the
linear map `(δκ, δφ) ↦ δκ • ρ φ + fderiv ℝ ρ φ δφ` is bijective. -/
theorem isUnit_reindex_trafoJacobianMatrix_iff_bijective {m : ℕ}
    (ρ : (Fin (m - 1) → ℝ) → (Fin m → ℝ)) (φ : Fin (m - 1) → ℝ)
    (e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m) :
    IsUnit (Matrix.reindex (Equiv.refl (Fin m)) e (trafoJacobianMatrix ρ φ)) ↔
      Function.Bijective (fun q : ℝ × (Fin (m - 1) → ℝ) ↦ q.1 • ρ φ + fderiv ℝ ρ φ q.2) := by
  let T : ℝ × (Fin (m - 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun q ↦ q.1 • ρ φ + fderiv ℝ ρ φ q.2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
      map_smul' := fun r q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
          smul_eq_mul, map_smul] }
  let E : (Fin m → ℝ) ≃ₗ[ℝ] ℝ × (Fin (m - 1) → ℝ) :=
    { toFun := fun v ↦ (v (e (Sum.inl 0)), fun k ↦ v (e (Sum.inr k)))
      invFun := fun q i ↦ match e.symm i with
        | Sum.inl _ => q.1
        | Sum.inr k => q.2 k
      left_inv := fun v ↦ by
        ext i
        dsimp only
        cases h : e.symm i with
        | inl j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj; simp [(Equiv.eq_symm_apply e).mp h.symm]
        | inr k => simp [(Equiv.eq_symm_apply e).mp h.symm]
      right_inv := fun ⟨c, w⟩ ↦ by ext <;> simp
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun r v ↦ by ext <;> simp }
  have hmat : Matrix.reindex (Equiv.refl (Fin m)) e (trafoJacobianMatrix ρ φ) =
      LinearMap.toMatrix' (T.comp E.toLinearMap) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
      LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, T,
      LinearMap.coe_mk, AddHom.coe_mk]
    cases hs : e.symm j with
    | inl z =>
      have hE : E (Pi.single j 1) = (1, 0) := by
        ext
        · have hj : e (Sum.inl 0) = j := by
            have hz : z = 0 := Subsingleton.elim z 0
            subst hz; exact (Equiv.eq_symm_apply e).mp hs.symm
          simp [E, hj]
        · rename_i k
          have hne : e (Sum.inr k) ≠ j := fun heq ↦ by
            have : e.symm (e (Sum.inr k)) = e.symm j := congrArg e.symm heq
            rw [Equiv.symm_apply_apply, hs] at this; cases this
          simp [E, hne]
      rw [hE, trafoJacobianMatrix_inl]
      simp [one_smul, map_zero, add_zero]
    | inr k =>
      have hE : E (Pi.single j 1) = (0, Pi.single k 1) := by
        ext
        · have hne : e (Sum.inl 0) ≠ j := fun heq ↦ by
            have : e.symm (e (Sum.inl 0)) = e.symm j := congrArg e.symm heq
            rw [Equiv.symm_apply_apply, hs] at this; cases this
          simp [E, hne]
        · rename_i l
          by_cases hlk : l = k
          · subst hlk; simp [E, (Equiv.eq_symm_apply e).mp hs.symm]
          · have hne : e (Sum.inr l) ≠ j := fun heq ↦ by
              have : e.symm (e (Sum.inr l)) = e.symm j := congrArg e.symm heq
              rw [Equiv.symm_apply_apply, hs] at this; exact hlk (Sum.inr.inj this)
            simp [E, hne, hlk]
      rw [hE, trafoJacobianMatrix_inr]
      simp [zero_smul, zero_add]
  rw [hmat, ← Matrix.isUnit_toLin'_iff, Matrix.toLin'_toMatrix', Module.End.isUnit_iff]
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · have heq : (T ∘ₗ E.toLinearMap) (E.symm x) = (T ∘ₗ E.toLinearMap) (E.symm y) := by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact hxy
      simpa using congrArg E (h.1 heq)
    · obtain ⟨z, hz⟩ := h.2 w
      exact ⟨E z, hz⟩
  · intro h
    exact h.comp E.bijective

/-- Invertibility of the augmented Jacobian matrix `trafoJacobianMatrix ρ φ` (under the canonical
column reindexing `Fin 1 ⊕ Fin (m - 1) ≃ Fin m` for `0 < m`) is equivalent to bijectivity of
`(δκ, δφ) ↦ δκ • ρ φ + fderiv ℝ ρ φ δφ`. -/
theorem isUnit_trafoJacobianMatrix_iff_bijective {m : ℕ} (hm : 0 < m)
    (ρ : (Fin (m - 1) → ℝ) → (Fin m → ℝ)) (φ : Fin (m - 1) → ℝ) :
    IsUnit (Matrix.reindex (Equiv.refl (Fin m))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))) (trafoJacobianMatrix ρ φ)) ↔
      Function.Bijective (fun q : ℝ × (Fin (m - 1) → ℝ) ↦ q.1 • ρ φ + fderiv ℝ ρ φ q.2) :=
  isUnit_reindex_trafoJacobianMatrix_iff_bijective ρ φ
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm)))

end InvexityTransform

/-! ### Exemplary Radial Coordinate Transformations (Appendix E.6) -/

section ExemplaryTrafos

/-- **Lemma 4** (`\label{thm:app_trafo_thm1}`, `main.tex:1983–2020`):
The radial coordinate transformation `ρ(φ) = [1, φ₁⁻², ..., φ_{n_con}⁻²]ᵀ` on `Ω = ℝ_{>0}^{n_con}`
with `κ_λ(λ) = λ₀` and `φ_λ(λ)_j = √(λ₀ / λ_{j+1})` satisfies Assumption 5. -/
@[expose] noncomputable def thm1Trafo (n_con : ℕ) :
    GenInvexTrafo (n_con + 1) (Nat.succ_pos n_con) where
  Ω := genPosOrthant n_con
  κ_lam := fun lam ↦ lam 0
  φ_lam := fun lam j ↦ Real.sqrt (lam 0 / lam j.succ)
  ρ := fun φ ↦ Fin.cons 1 (fun j ↦ (φ j)⁻¹ ^ 2)
  isOpen_Ω := by
    have heq : genPosOrthant n_con = ⋂ j : Fin n_con, { lam : Fin n_con → ℝ | 0 < lam j } := by
      ext lam; simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_genPosOrthant_iff]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  kappa_pos := fun _ hlam ↦ hlam 0
  phi_mem := fun _ hlam j ↦ Real.sqrt_pos.mpr (div_pos (hlam 0) (hlam j.succ))
  rho_pos := fun _ hφ i ↦ Fin.cases zero_lt_one (fun j ↦ sq_pos_of_pos (inv_pos.mpr (hφ j))) i
  kappa_diff := (differentiable_apply (0 : Fin (n_con + 1))).differentiableOn
  phi_diff := fun lam hlam ↦ by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun j ↦ ?_)
    have hid : DifferentiableAt ℝ (fun μ : Fin (n_con + 1) → ℝ ↦ μ) lam := differentiableAt_id
    have h0 : DifferentiableAt ℝ (fun μ : Fin (n_con + 1) → ℝ ↦ μ 0) lam :=
      differentiableAt_pi.mp hid 0
    have hj : DifferentiableAt ℝ (fun μ : Fin (n_con + 1) → ℝ ↦ μ j.succ) lam :=
      differentiableAt_pi.mp hid j.succ
    simp_rw [div_eq_mul_inv]
    exact (h0.mul (hj.inv (ne_of_gt (hlam j.succ)))).sqrt
      (ne_of_gt (div_pos (hlam 0) (hlam j.succ)))
  rho_diff := fun φ hφ ↦ by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr (Fin.cases ?_ ?_))
    · simp only [Fin.cons_zero]; exact differentiableAt_const 1
    · intro j
      simp only [Fin.cons_succ]
      have hid : DifferentiableAt ℝ (fun ψ : Fin n_con → ℝ ↦ ψ) φ := differentiableAt_id
      exact ((differentiableAt_pi.mp hid j).inv (ne_of_gt (hφ j))).pow 2
  recon := fun lam hlam ↦ by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ, inv_pow,
      Real.sq_sqrt (div_pos (hlam 0) (hlam j.succ)).le]
    field_simp [ne_of_gt (hlam 0), ne_of_gt (hlam j.succ)]
  jac_bijective := fun φ hφ ↦ by
    let ρ : (Fin n_con → ℝ) → (Fin (n_con + 1) → ℝ) :=
      fun ψ ↦ Fin.cons 1 (fun j ↦ (ψ j)⁻¹ ^ 2)
    have hρ_at : DifferentiableAt ℝ ρ φ := by
      rw [differentiableAt_pi]
      refine Fin.cases ?_ ?_
      · simp only [ρ, Fin.cons_zero]; exact differentiableAt_const 1
      · intro j
        simp only [ρ, Fin.cons_succ]
        have hid : DifferentiableAt ℝ (fun ψ : Fin n_con → ℝ ↦ ψ) φ := differentiableAt_id
        exact ((differentiableAt_pi.mp hid j).inv (ne_of_gt (hφ j))).pow 2
    let T : ℝ × (Fin n_con → ℝ) →ₗ[ℝ] (Fin (n_con + 1) → ℝ) :=
      { toFun := fun q ↦ q.1 • ρ φ + fderiv ℝ ρ φ q.2
        map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
        map_smul' := fun r q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
            smul_eq_mul, map_smul] }
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨δκ, δφ⟩ hzero
      have hproj : ∀ i : Fin (n_con + 1),
          fderiv ℝ ρ φ δφ i = fderiv ℝ (fun ψ ↦ ρ ψ i) φ δφ := fun i ↦ by
        have h1 : HasFDerivAt (fun ψ ↦ ρ ψ i)
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n_con + 1)) (φ := fun _ ↦ ℝ) i).comp
              (fderiv ℝ ρ φ)) φ :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n_con + 1))
            (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp φ hρ_at.hasFDerivAt
        rw [h1.fderiv]; rfl
      have h0_eq : T (δκ, δφ) 0 = 0 := congrFun hzero 0
      change δκ * ρ φ 0 + fderiv ℝ ρ φ δφ 0 = 0 at h0_eq
      have h0_deriv : fderiv ℝ ρ φ δφ 0 = 0 := by
        rw [hproj 0]
        have hconst : (fun ψ ↦ ρ ψ 0) = Function.const (Fin n_con → ℝ) (1 : ℝ) := by
          funext ψ; simp [ρ]
        rw [hconst, fderiv_const]; simp
      have hδκ : δκ = 0 := by
        have hρ0 : ρ φ 0 = 1 := rfl
        rw [hρ0, mul_one, h0_deriv, add_zero] at h0_eq
        exact h0_eq
      have hδφ : δφ = 0 := by
        ext j
        have hj_eq : T (δκ, δφ) j.succ = 0 := congrFun hzero j.succ
        change δκ * ρ φ j.succ + fderiv ℝ ρ φ δφ j.succ = 0 at hj_eq
        have hj_coord : (fun ψ ↦ ρ ψ j.succ) = fun ψ ↦ (ψ j)⁻¹ ^ 2 := by funext ψ; simp [ρ]
        have hj_fderiv : HasFDerivAt (fun ψ ↦ ρ ψ j.succ)
            ((2 * (φ j)⁻¹ ^ (2 - 1) * (-(φ j ^ 2)⁻¹)) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_con) (φ := fun _ ↦ ℝ) j) φ := by
          rw [hj_coord]
          exact ((hasDerivAt_inv (ne_of_gt (hφ j))).pow 2).comp_hasFDerivAt φ
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_con) (φ := fun _ ↦ ℝ) j).hasFDerivAt
        have hderiv_val : fderiv ℝ ρ φ δφ j.succ =
            (2 * (φ j)⁻¹ ^ (2 - 1) * (-(φ j ^ 2)⁻¹)) * δφ j := by
          rw [hproj j.succ, hj_fderiv.fderiv]; rfl
        have hp : 0 < φ j := hφ j
        have hcoeff_ne : (2 * (φ j)⁻¹ ^ (2 - 1) * (-(φ j ^ 2)⁻¹)) ≠ 0 :=
          mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity))
        rw [hδκ, zero_mul, zero_add, hderiv_val] at hj_eq
        exact (mul_eq_zero.mp hj_eq).resolve_left hcoeff_ne
      ext <;> simp [hδκ, hδφ]
    have hfin : Module.finrank ℝ (ℝ × (Fin n_con → ℝ)) =
        Module.finrank ℝ (Fin (n_con + 1) → ℝ) := by
      simp [Module.finrank_prod]; omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Domain `Ω` of `thm1Trafo`. -/
@[simp]
theorem thm1Trafo_Ω (n_con : ℕ) : (thm1Trafo n_con).Ω = genPosOrthant n_con := rfl

/-- Application of `(thm1Trafo n_con).κ_lam`. -/
@[simp]
theorem thm1Trafo_κ_lam (n_con : ℕ) (lam : Fin (n_con + 1) → ℝ) :
    (thm1Trafo n_con).κ_lam lam = lam 0 := rfl

/-- Application of `(thm1Trafo n_con).φ_lam`. -/
@[simp]
theorem thm1Trafo_φ_lam (n_con : ℕ) (lam : Fin (n_con + 1) → ℝ) (j : Fin n_con) :
    (thm1Trafo n_con).φ_lam lam j = Real.sqrt (lam 0 / lam j.succ) := rfl

/-- Application of `(thm1Trafo n_con).ρ`. -/
@[simp]
theorem thm1Trafo_ρ (n_con : ℕ) (φ : Fin n_con → ℝ) :
    (thm1Trafo n_con).ρ φ = Fin.cons 1 (fun j ↦ (φ j)⁻¹ ^ 2) := rfl

/-- **Lemma 5** (`\label{lem:app_trafo_log}`, `main.tex:2022–2079`):
The logarithmic radial coordinate transformation
`ρ(φ) = [exp(φ₁), ..., exp(φ_k), exp(-∑_{j=1}^k φ_j)]ᵀ` on `Ω = ℝ^k` with geometric-mean scaling
`κ_λ(λ) = exp((∑ j, log λ_j) / (k + 1))` and `φ_λ(λ)_j = log λ_j - (∑ i, log λ_i) / (k + 1)`
satisfies Assumption 5. -/
@[expose] noncomputable def logTrafo (k : ℕ) : GenInvexTrafo (k + 1) (Nat.succ_pos k) where
  Ω := Set.univ
  κ_lam := fun lam ↦ Real.exp ((∑ j : Fin (k + 1), Real.log (lam j)) / (k + 1 : ℝ))
  φ_lam := fun lam j ↦
    Real.log (lam j.castSucc) - (∑ i : Fin (k + 1), Real.log (lam i)) / (k + 1 : ℝ)
  ρ := fun φ ↦ Fin.snoc (fun j : Fin k ↦ Real.exp (φ j)) (Real.exp (-∑ j : Fin k, φ j))
  isOpen_Ω := isOpen_univ
  kappa_pos := fun _ _ ↦ Real.exp_pos _
  phi_mem := fun _ _ ↦ Set.mem_univ _
  rho_pos := fun φ _ i ↦ Fin.lastCases (by simp [Real.exp_pos])
    (fun j ↦ by simp [Real.exp_pos]) i
  kappa_diff := fun lam hlam ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hid : DifferentiableAt ℝ (fun μ : Fin (k + 1) → ℝ ↦ μ) lam := differentiableAt_id
    have hsum : DifferentiableAt ℝ (fun μ : Fin (k + 1) → ℝ ↦
        ∑ j : Fin (k + 1), Real.log (μ j)) lam :=
      DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_pi.mp hid j).log (ne_of_gt (hlam j))
    simp_rw [div_eq_mul_inv]
    exact (hsum.mul (differentiableAt_const ((k + 1 : ℝ)⁻¹))).exp
  phi_diff := fun lam hlam ↦ by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun j ↦ ?_)
    have hid : DifferentiableAt ℝ (fun μ : Fin (k + 1) → ℝ ↦ μ) lam := differentiableAt_id
    have hsum : DifferentiableAt ℝ (fun μ : Fin (k + 1) → ℝ ↦
        ∑ i : Fin (k + 1), Real.log (μ i)) lam :=
      DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_pi.mp hid i).log (ne_of_gt (hlam i))
    simp_rw [div_eq_mul_inv]
    exact ((differentiableAt_pi.mp hid j.castSucc).log (ne_of_gt (hlam j.castSucc))).sub
      (hsum.mul (differentiableAt_const ((k + 1 : ℝ)⁻¹)))
  rho_diff := fun φ _ ↦ by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr (Fin.lastCases ?_ ?_))
    · simp only [Fin.snoc_last]
      have hid : DifferentiableAt ℝ (fun ψ : Fin k → ℝ ↦ ψ) φ := differentiableAt_id
      exact (DifferentiableAt.fun_sum fun j _ ↦ differentiableAt_pi.mp hid j).neg.exp
    · intro j
      simp only [Fin.snoc_castSucc]
      have hid : DifferentiableAt ℝ (fun ψ : Fin k → ℝ ↦ ψ) φ := differentiableAt_id
      exact (differentiableAt_pi.mp hid j).exp
  recon := fun lam hlam ↦ by
    ext i
    let μ : ℝ := (∑ r : Fin (k + 1), Real.log (lam r)) / (k + 1 : ℝ)
    refine Fin.lastCases ?_ ?_ i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
      rw [← Real.exp_add]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hsum : ∑ j : Fin k, (Real.log (lam j.castSucc) - μ) =
          (∑ j : Fin k, Real.log (lam j.castSucc)) - (k : ℝ) * μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hmul : (k + 1 : ℝ) * μ = ∑ r : Fin (k + 1), Real.log (lam r) := mul_div_cancel₀ _ hk1
      have hsplit : ∑ r : Fin (k + 1), Real.log (lam r) =
          (∑ j : Fin k, Real.log (lam j.castSucc)) + Real.log (lam (Fin.last k)) :=
        Fin.sum_univ_castSucc (fun r ↦ Real.log (lam r))
      have hexp_arg : μ + -∑ j : Fin k, (Real.log (lam j.castSucc) - μ) =
          Real.log (lam (Fin.last k)) := by rw [hsum]; linarith [hmul, hsplit]
      rw [hexp_arg, Real.exp_log (hlam (Fin.last k))]
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
      rw [← Real.exp_add]
      have harg : μ + (Real.log (lam j.castSucc) - μ) = Real.log (lam j.castSucc) := by ring
      rw [harg, Real.exp_log (hlam j.castSucc)]
  jac_bijective := fun φ _ ↦ by
    let ρ : (Fin k → ℝ) → (Fin (k + 1) → ℝ) :=
      fun ψ ↦ Fin.snoc (fun j : Fin k ↦ Real.exp (ψ j)) (Real.exp (-∑ j : Fin k, ψ j))
    have hρ_at : DifferentiableAt ℝ ρ φ := by
      rw [differentiableAt_pi]
      refine Fin.lastCases ?_ ?_
      · simp only [ρ, Fin.snoc_last]
        have hid : DifferentiableAt ℝ (fun ψ : Fin k → ℝ ↦ ψ) φ := differentiableAt_id
        exact (DifferentiableAt.fun_sum fun j _ ↦ differentiableAt_pi.mp hid j).neg.exp
      · intro j
        simp only [ρ, Fin.snoc_castSucc]
        have hid : DifferentiableAt ℝ (fun ψ : Fin k → ℝ ↦ ψ) φ := differentiableAt_id
        exact (differentiableAt_pi.mp hid j).exp
    let T : ℝ × (Fin k → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun q ↦ q.1 • ρ φ + fderiv ℝ ρ φ q.2
        map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
        map_smul' := fun r q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
            smul_eq_mul, map_smul] }
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨δκ, δφ⟩ hzero
      have hproj : ∀ i : Fin (k + 1),
          fderiv ℝ ρ φ δφ i = fderiv ℝ (fun ψ ↦ ρ ψ i) φ δφ := fun i ↦ by
        have h1 : HasFDerivAt (fun ψ ↦ ρ ψ i)
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (k + 1)) (φ := fun _ ↦ ℝ) i).comp
              (fderiv ℝ ρ φ)) φ :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (k + 1))
            (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp φ hρ_at.hasFDerivAt
        rw [h1.fderiv]; rfl
      have hrow : ∀ j : Fin k, δφ j = -δκ := fun j ↦ by
        have hj_eq : T (δκ, δφ) j.castSucc = 0 := congrFun hzero j.castSucc
        change δκ * ρ φ j.castSucc + fderiv ℝ ρ φ δφ j.castSucc = 0 at hj_eq
        have hj_coord : (fun ψ ↦ ρ ψ j.castSucc) = fun ψ ↦ Real.exp (ψ j) := by
          funext ψ; simp [ρ]
        have hj_fderiv : HasFDerivAt (fun ψ ↦ ρ ψ j.castSucc)
            (Real.exp (φ j) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j) φ := by
          rw [hj_coord]
          exact (Real.hasDerivAt_exp (φ j)).comp_hasFDerivAt φ
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j).hasFDerivAt
        have hderiv_val : fderiv ℝ ρ φ δφ j.castSucc = Real.exp (φ j) * δφ j := by
          rw [hproj j.castSucc, hj_fderiv.fderiv]; rfl
        have hρj : ρ φ j.castSucc = Real.exp (φ j) := by simp [ρ]
        rw [hρj, hderiv_val] at hj_eq
        have hmul : Real.exp (φ j) * (δκ + δφ j) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero _)]
      have hlast_eq : T (δκ, δφ) (Fin.last k) = 0 := congrFun hzero (Fin.last k)
      change δκ * ρ φ (Fin.last k) + fderiv ℝ ρ φ δφ (Fin.last k) = 0 at hlast_eq
      have hlast_coord : (fun ψ ↦ ρ ψ (Fin.last k)) = fun ψ ↦ Real.exp (-∑ j : Fin k, ψ j) := by
        funext ψ; simp [ρ]
      have hsum_fderiv : HasFDerivAt (fun ψ : Fin k → ℝ ↦ -∑ j : Fin k, ψ j)
          (-∑ j : Fin k, ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j) φ :=
        (HasFDerivAt.fun_sum fun j _ ↦
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j).hasFDerivAt).neg
      have hlast_fderiv : HasFDerivAt (fun ψ ↦ ρ ψ (Fin.last k))
          (Real.exp (-∑ j : Fin k, φ j) • (-∑ j : Fin k,
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) j)) φ := by
        rw [hlast_coord]
        exact (Real.hasDerivAt_exp (-∑ j : Fin k, φ j)).comp_hasFDerivAt φ hsum_fderiv
      have hlast_val : fderiv ℝ ρ φ δφ (Fin.last k) =
          Real.exp (-∑ j : Fin k, φ j) * (-∑ j : Fin k, δφ j) := by
        rw [hproj (Fin.last k), hlast_fderiv.fderiv]; simp [smul_eq_mul]
      have hρlast : ρ φ (Fin.last k) = Real.exp (-∑ j : Fin k, φ j) := by simp [ρ]
      rw [hρlast, hlast_val] at hlast_eq
      have hlast_sum : δκ - ∑ j : Fin k, δφ j = 0 :=
        (mul_eq_zero.mp (by linarith : Real.exp (-∑ j : Fin k, φ j) * (δκ - ∑ j : Fin k, δφ j) =
          0)).resolve_left (Real.exp_ne_zero _)
      have hsum_val : ∑ j : Fin k, δφ j = -(k : ℝ) * δκ := by simp [hrow]
      have hδκ : δκ = 0 :=
        (mul_eq_zero.mp (by linarith : ((k : ℝ) + 1) * δκ = 0)).resolve_left (by positivity)
      have hδφ : δφ = 0 := by ext j; simp [hrow j, hδκ]
      ext <;> simp [hδκ, hδφ]
    have hfin : Module.finrank ℝ (ℝ × (Fin k → ℝ)) = Module.finrank ℝ (Fin (k + 1) → ℝ) := by
      simp [Module.finrank_prod]; omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Domain `Ω` of `logTrafo`. -/
@[simp]
theorem logTrafo_Ω (k : ℕ) : (logTrafo k).Ω = Set.univ := rfl

/-- Application of `(logTrafo k).κ_lam`. -/
@[simp]
theorem logTrafo_κ_lam (k : ℕ) (lam : Fin (k + 1) → ℝ) :
    (logTrafo k).κ_lam lam =
      Real.exp ((∑ j : Fin (k + 1), Real.log (lam j)) / (k + 1 : ℝ)) := rfl

/-- Application of `(logTrafo k).φ_lam`. -/
@[simp]
theorem logTrafo_φ_lam (k : ℕ) (lam : Fin (k + 1) → ℝ) (j : Fin k) :
    (logTrafo k).φ_lam lam j =
      Real.log (lam j.castSucc) - (∑ i : Fin (k + 1), Real.log (lam i)) / (k + 1 : ℝ) := rfl

/-- Application of `(logTrafo k).ρ`. -/
@[simp]
theorem logTrafo_ρ (k : ℕ) (φ : Fin k → ℝ) :
    (logTrafo k).ρ φ =
      Fin.snoc (fun j : Fin k ↦ Real.exp (φ j)) (Real.exp (-∑ j : Fin k, φ j)) := rfl

end ExemplaryTrafos

end Papers.arxiv_2603_16481
