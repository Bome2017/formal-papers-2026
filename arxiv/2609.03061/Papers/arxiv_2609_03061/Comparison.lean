module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_03061.CLMMaslov
public import Papers.arxiv_2609_03061.ConleyZehnderBlocks
public import Papers.arxiv_2609_03061.HZMaslov

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Comparison of `μ_HZ` and `μ_CLM`: Theorems `thmsame`, `thmgen1`, and Divergence Example

This module formalizes the endpoint-correction comparison between the Her–Zhong Maslov index
$\mu_{\mathrm{HZ}}(M)$ and the Cappell–Lee–Miller Maslov index
$\mu_{\mathrm{CLM}}(L_0, M \cdot L_0)$ via the Iwasawa deformation retraction $H(M, u)$ from
Section 6 of Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms:

* `hzEndpointCorrection`, `clmEndpointCorrection`, and their agreement on `K(A)` when `A ∈ U(n)`
  is complex symmetric (`Aᵀ = A`, including all `n = Fin 1` frames).
* Unconditional unitary-retraction and general comparison identities:
  `hzMaslovIndex_sub_hzMaslovIndex_unitaryRetract` and `hzMaslovIndex_sub_clmMaslovIndex_eq`.
* `Theorem \ref{thmsame}` and `Theorem \ref{thmgen1}` for symmetric endpoint frames (`Aᵀ = A`,
  in particular `Subsingleton n`), plus `n = Fin 2` non-symmetric unitary counterexamples
  (`thmsame_nonsymmetric_counterexample`, `thmgen1_nonsymmetric_counterexample`).
* The Section 6 divergence example `F(θ) = R(θ) M(S) R(θ)⁻¹` on `[-π/4, π/4]` (`S > 1`),
  showing `μ_HZ(F) = 0` while `μ_CLM(L₀, F·L₀) = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set Topology
open Matrix.UnitaryGroup (coe_detCircle coe_souriau detCircle detCircle_souriau souriau)
open scoped _root_.ContDiff Matrix.Norms.L2Operator Real unitInterval

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealCmp {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Endpoint Corrections `hzEndpointCorrection` and `clmEndpointCorrection` -/

section EndpointCorrections

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Her–Zhong spectral endpoint correction `∑_j θ#_j / (2π) + h#` for `M ∈ Sp(2n, ℝ)`. -/
def hzEndpointCorrection (M : Matrix.symplecticGroup n ℝ) : ℝ :=
  hzCanonicalAngleSum M / (2 * Real.pi) + (hzNormSqOneCount M : ℝ)

/-- CLM spectral endpoint correction `∑_j φ_j / (2π) + h` via `souriau A` for `A ∈ U(n)`. -/
def clmEndpointCorrection (A : Matrix.unitaryGroup n ℂ) : ℝ :=
  unitaryCanonicalAngleSum (souriau A) / (2 * Real.pi) +
    (unitaryOneEigenCount (souriau A) : ℝ)

theorem hzEndpointCorrection_def (M : Matrix.symplecticGroup n ℝ) :
    hzEndpointCorrection M =
      hzCanonicalAngleSum M / (2 * Real.pi) + (hzNormSqOneCount M : ℝ) := rfl

theorem clmEndpointCorrection_def (A : Matrix.unitaryGroup n ℂ) :
    clmEndpointCorrection A =
      unitaryCanonicalAngleSum (souriau A) / (2 * Real.pi) +
        (unitaryOneEigenCount (souriau A) : ℝ) := rfl

@[simp]
theorem hzEndpointCorrection_conj (N M : Matrix.symplecticGroup n ℝ) :
    hzEndpointCorrection (N * M * N⁻¹) = hzEndpointCorrection M := by
  simp only [hzEndpointCorrection, hzCanonicalAngleSum_def, hzNormSqOneCount_def,
    normFirstKindEigenvalues_conj]

theorem hzEndpointCorrection_symplecticDiamond {m : Type*} [Fintype m] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) :
    hzEndpointCorrection (symplecticDiamond M₁ M₂) =
      hzEndpointCorrection M₁ + hzEndpointCorrection M₂ := by
  simp only [hzEndpointCorrection, hzCanonicalAngleSum_def, hzNormSqOneCount_def,
    normFirstKindEigenvalues_symplecticDiamond, Multiset.map_add, Multiset.sum_add,
    Nat.cast_add]
  ring

theorem clmEndpointCorrection_eq_sq_of_isSymm {A : Matrix.unitaryGroup n ℂ}
    (hA : (A : Matrix n n ℂ).IsSymm) :
    clmEndpointCorrection A =
      unitarySqAngleSum A / (2 * Real.pi) + (unitarySqOneCount A : ℝ) := by
  rw [clmEndpointCorrection_def, unitaryCanonicalAngleSum_souriau_of_isSymm hA,
    unitaryOneEigenCount_souriau_of_isSymm hA]

theorem hzMaslovIndex_eq_integral_add_endpointCorrection {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    (hzMaslovIndex a b M : ℝ) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) +
        hzEndpointCorrection (M a) - hzEndpointCorrection (M b) := by
  rw [hzMaslovIndex_eq_integral_add_endpoint hab hM, hzEndpointCorrection_def,
    hzEndpointCorrection_def]
  ring

theorem clmMaslovIndex_eq_integral_add_endpointCorrection {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    (clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M t)) ^ 2) +
        clmEndpointCorrection (unitaryRetract (M a)) -
          clmEndpointCorrection (unitaryRetract (M b)) := by
  rw [clmMaslovIndex_refLagrangian_eq_souriau_formula hab hM, clmEndpointCorrection_def,
    clmEndpointCorrection_def]
  ring

private lemma unitaryOneEigenCount_eq_of_isConj {W₁ W₂ : Matrix.unitaryGroup n ℂ}
    (h : IsConj W₁ W₂) : unitaryOneEigenCount W₁ = unitaryOneEigenCount W₂ := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  let ui := (u⁻¹ : Matrix.unitaryGroup n ℂ).1
  have hu1 : u.1 * ui = 1 := congrArg Subtype.val (mul_inv_cancel u)
  have hu2 : ui * u.1 = 1 := congrArg Subtype.val (inv_mul_cancel u)
  have hconj1 : W₂.1 = u.1 * W₁.1 * ui := congrArg Subtype.val hu.symm
  have hconj2 : W₁.1 = ui * W₂.1 * u.1 := by
    have h' : u⁻¹ * W₂ * u = W₁ := by rw [← hu]; group
    exact congrArg Subtype.val h'.symm
  let e : LinearMap.ker ((W₁.1 - 1).mulVecLin) ≃ₗ[ℂ] LinearMap.ker ((W₂.1 - 1).mulVecLin) :=
    { toFun := fun v ↦ ⟨u.1 *ᵥ v.1, by
        have hv := v.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
          sub_eq_zero] at hv ⊢
        calc W₂.1 *ᵥ (u.1 *ᵥ v.1)
            = (u.1 * W₁.1 * ui * u.1) *ᵥ v.1 := by rw [hconj1, Matrix.mulVec_mulVec]
          _ = (u.1 * W₁.1 * (ui * u.1)) *ᵥ v.1 := by simp only [Matrix.mul_assoc]
          _ = (u.1 * W₁.1) *ᵥ v.1 := by rw [hu2, Matrix.mul_one]
          _ = u.1 *ᵥ (W₁.1 *ᵥ v.1) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = u.1 *ᵥ v.1 := by rw [hv]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_smul _ _ _)
      invFun := fun w ↦ ⟨ui *ᵥ w.1, by
        have hw := w.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
          sub_eq_zero] at hw ⊢
        calc W₁.1 *ᵥ (ui *ᵥ w.1)
            = (ui * W₂.1 * u.1 * ui) *ᵥ w.1 := by rw [hconj2, Matrix.mulVec_mulVec]
          _ = (ui * W₂.1 * (u.1 * ui)) *ᵥ w.1 := by simp only [Matrix.mul_assoc]
          _ = (ui * W₂.1) *ᵥ w.1 := by rw [hu1, Matrix.mul_one]
          _ = ui *ᵥ (W₂.1 *ᵥ w.1) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = ui *ᵥ w.1 := by rw [hw]⟩
      left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec, hu2])
      right_inv := fun w ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec, hu1]) }
  rw [unitaryOneEigenCount_eq_finrank_ker, unitaryOneEigenCount_eq_finrank_ker, e.finrank_eq]

private lemma clmEndpointCorrection_eq_of_isConj_souriau {A B : Matrix.unitaryGroup n ℂ}
    (h : IsConj (souriau A) (souriau B)) :
    clmEndpointCorrection A = clmEndpointCorrection B := by
  have hcnt : unitaryOneEigenCount (souriau A) = unitaryOneEigenCount (souriau B) :=
    unitaryOneEigenCount_eq_of_isConj h
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hsp : Matrix.spectralAngleSum (souriau B : Matrix n n ℂ) =
      Matrix.spectralAngleSum (souriau A : Matrix n n ℂ) := by
    rw [show (souriau B : Matrix n n ℂ) =
        (u : Matrix n n ℂ) * (souriau A : Matrix n n ℂ) * (u⁻¹ : Matrix.unitaryGroup n ℂ).1 from
      congrArg Subtype.val hu.symm]
    exact Matrix.spectralAngleSum_conj (congrArg Subtype.val (mul_inv_cancel u))
      (congrArg Subtype.val (inv_mul_cancel u)) _
  rw [spectralAngleSum_unitary_eq, spectralAngleSum_unitary_eq, hcnt] at hsp
  have hang : unitaryCanonicalAngleSum (souriau A) = unitaryCanonicalAngleSum (souriau B) := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hdiv : unitaryCanonicalAngleSum (souriau A) / (2 * Real.pi) =
        unitaryCanonicalAngleSum (souriau B) / (2 * Real.pi) := by linarith
    exact (div_left_inj₀ hpi).mp hdiv
  rw [clmEndpointCorrection_def, clmEndpointCorrection_def, hang, hcnt]

private lemma normFirstKindEigenvalues_unitaryTorusHom (w : n → Circle) :
    normFirstKindEigenvalues (unitaryInclusion (TauCeti.unitaryTorusHom n w)) =
      Finset.univ.val.map w := by
  have hroots :
      ((TauCeti.unitaryTorusHom n w : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ).charpoly.roots =
        Finset.univ.val.map (fun i ↦ (w i : ℂ)) := by
    rw [TauCeti.coe_unitaryTorusHom, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun i ↦ X - C (w i : ℂ)) =
        (Finset.univ.val.map fun i ↦ (w i : ℂ)).map (fun z : ℂ ↦ X - C z) by
          rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hinj := Subtype.val_injective (α := ℂ) (p := (· ∈ Submonoid.unitSphere ℂ))
  have hmap : (normFirstKindEigenvalues
      (unitaryInclusion (TauCeti.unitaryTorusHom n w))).map Subtype.val =
      (Finset.univ.val.map w).map Subtype.val := by
    rw [normFirstKindEigenvalues_unitaryInclusion, hroots]
    change _ = Multiset.map (fun z : Circle ↦ (z : ℂ)) (Finset.univ.val.map w)
    rw [Multiset.map_map]
    rfl
  exact Multiset.map_injective hinj hmap

/-- When `A ∈ U(n)` is complex symmetric (`Aᵀ = A`), `hzEndpointCorrection (K(A))` agrees with
`clmEndpointCorrection A`. -/
theorem hzEndpointCorrection_unitaryInclusion_of_isSymm {A : Matrix.unitaryGroup n ℂ}
    (hA : (A : Matrix n n ℂ).IsSymm) :
    hzEndpointCorrection (unitaryInclusion A) = clmEndpointCorrection A := by
  obtain ⟨z, hconj⟩ := TauCeti.exists_isConj_unitaryTorusHom A
  let D : Matrix.unitaryGroup n ℂ := TauCeti.unitaryTorusHom n z
  have hD_symm : (D : Matrix n n ℂ).IsSymm := by
    rw [show (D : Matrix n n ℂ) = Matrix.diagonal fun i ↦ (z i : ℂ) from
      TauCeti.coe_unitaryTorusHom z]
    exact Matrix.isSymm_diagonal _
  have hconj_eq : hzEndpointCorrection (unitaryInclusion A) =
      hzEndpointCorrection (unitaryInclusion D) := by
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    dsimp only [D]
    rw [← hu, map_mul, map_mul, map_inv, hzEndpointCorrection_conj]
  have hclm_eq : clmEndpointCorrection A = clmEndpointCorrection D := by
    refine clmEndpointCorrection_eq_of_isConj_souriau ?_
    rw [souriau_eq_sq_of_isSymm hA, souriau_eq_sq_of_isSymm hD_symm]
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    exact isConj_iff.mpr ⟨u, by
      rw [show u * A ^ 2 * u⁻¹ = (u * A * u⁻¹) ^ 2 by
        simp only [sq, mul_assoc, inv_mul_cancel_left], hu]⟩
  rw [hconj_eq, hclm_eq]
  let W : ℝ → Matrix.unitaryGroup n ℂ :=
    fun t ↦ TauCeti.unitaryTorusHom n fun i ↦ Circle.exp (t * Complex.arg (z i : ℂ))
  have hW_cont : ContinuousOn W (Icc (0 : ℝ) 1) :=
    (TauCeti.continuous_unitaryTorusHom.comp
      (continuous_pi fun i ↦ Circle.isCoveringMap_exp.continuous.comp
        (continuous_id.mul continuous_const))).continuousOn
  have hK_cont : ContinuousOn (fun t ↦ unitaryInclusion (W t)) (Icc (0 : ℝ) 1) :=
    continuous_unitaryInclusion.comp_continuousOn hW_cont
  have hW0 : W 0 = 1 := by
    dsimp [W]
    rw [show (fun i : n ↦ Circle.exp ((0 : ℝ) * Complex.arg (z i : ℂ))) = (1 : n → Circle) from
      funext fun _ ↦ by simp, map_one]
  have hW1 : W 1 = D := by
    dsimp [W, D]
    congr 1
    ext i
    simp [Circle.exp_arg]
  have hnf (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      normFirstKindEigenvalues (unitaryInclusion (W t)) =
        Finset.univ.val.map fun i ↦ Circle.exp (t * Complex.arg (z i : ℂ)) :=
    normFirstKindEigenvalues_unitaryTorusHom _
  have hsour_roots (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      (souriau (unitaryRetract (unitaryInclusion (W t))) : Matrix n n ℂ).charpoly.roots =
        Finset.univ.val.map fun i ↦
          ((Circle.exp (t * Complex.arg (z i : ℂ)) ^ 2 : Circle) : ℂ) := by
    rw [unitaryRetract_unitaryInclusion, souriau_eq_sq_of_isSymm (by
      rw [show (W t : Matrix n n ℂ) = Matrix.diagonal fun i ↦
        (Circle.exp (t * Complex.arg (z i : ℂ)) : ℂ) from TauCeti.coe_unitaryTorusHom _]
      exact Matrix.isSymm_diagonal _)]
    rw [show ((W t ^ 2 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        Matrix.diagonal fun i ↦
          ((Circle.exp (t * Complex.arg (z i : ℂ)) ^ 2 : Circle) : ℂ) by
      rw [SubmonoidClass.coe_pow, sq, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; rw [sq, Circle.coe_mul]]
    rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun i ↦
          X - C ((Circle.exp (t * Complex.arg (z i : ℂ)) ^ 2 : Circle) : ℂ)) =
        (Finset.univ.val.map fun i ↦
          ((Circle.exp (t * Complex.arg (z i : ℂ)) ^ 2 : Circle) : ℂ)).map
          (fun w : ℂ ↦ X - C w) by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hlam_cont : ∀ j : n,
      ContinuousOn (fun t ↦ Circle.exp (t * Complex.arg (z j : ℂ))) (Icc (0 : ℝ) 1) := fun j ↦
    (Circle.isCoveringMap_exp.continuous.comp (continuous_id.mul continuous_const)).continuousOn
  have hhz := hzMaslovIndex_eq_sum_circleCrossingNumber zero_le_one hK_cont hlam_cont hnf
  have hclm := clmMaslovIndex_eq_sum_souriau_crossing zero_le_one hK_cont
    (fun j ↦ (hlam_cont j).pow 2) hsour_roots
  have heq_idx : hzMaslovIndex 0 1 (fun t ↦ unitaryInclusion (W t)) =
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (unitaryInclusion (W t)).1 (refLagrangian n)) := by
    rw [hhz, hclm]
    rfl
  have heq_real : (hzMaslovIndex 0 1 (fun t ↦ unitaryInclusion (W t)) : ℝ) =
      (clmMaslovIndex 0 1 (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (unitaryInclusion (W t)).1 (refLagrangian n)) : ℝ) :=
    congrArg Int.cast heq_idx
  rw [hzMaslovIndex_eq_integral_add_endpointCorrection zero_le_one hK_cont,
    clmMaslovIndex_eq_integral_add_endpointCorrection zero_le_one hK_cont] at heq_real
  have hint : circlePullbackIntegral 0 1
        (fun t ↦ salamonZehnderRho (unitaryInclusion (W t)) ^ 2) =
      circlePullbackIntegral 0 1 (fun t ↦ detCircle (W t) ^ 2) :=
    circlePullbackIntegral_congr zero_le_one fun t _ ↦ by rw [salamonZehnderRho_unitaryInclusion]
  have h1_hz : hzEndpointCorrection (unitaryInclusion (1 : Matrix.unitaryGroup n ℂ)) =
      (Fintype.card n : ℝ) := by
    have hnf1 : normFirstKindEigenvalues (unitaryInclusion (1 : Matrix.unitaryGroup n ℂ)) =
        Finset.univ.val.map fun _ : n ↦ (1 : Circle) := by
      have h := normFirstKindEigenvalues_unitaryTorusHom (1 : n → Circle)
      rw [map_one] at h
      exact h
    rw [hzEndpointCorrection_def, hzCanonicalAngleSum_def, hzNormSqOneCount_def, hnf1,
      Multiset.map_map, Multiset.map_map]
    simp
  have h1_clm : clmEndpointCorrection (1 : Matrix.unitaryGroup n ℂ) = (Fintype.card n : ℝ) := by
    have hs1 : souriau (1 : Matrix.unitaryGroup n ℂ) = 1 := by
      ext i j; simp [coe_souriau]
    rw [clmEndpointCorrection_def, hs1, unitaryCanonicalAngleSum_one, unitaryOneEigenCount_one]
    simp
  simp only [unitaryRetract_unitaryInclusion, hW0, hW1] at heq_real
  linarith [heq_real, hint, h1_hz, h1_clm]

/-- In dimension `1` (or any `Subsingleton n`), `hzEndpointCorrection (K(A)) =
clmEndpointCorrection A` unconditionally. -/
theorem hzEndpointCorrection_unitaryInclusion_of_subsingleton [Subsingleton n]
    (A : Matrix.unitaryGroup n ℂ) :
    hzEndpointCorrection (unitaryInclusion A) = clmEndpointCorrection A :=
  hzEndpointCorrection_unitaryInclusion_of_isSymm (by ext i j; rw [Subsingleton.elim i j]; rfl)

end EndpointCorrections

/-! ### 2. Homotopy Comparison via `iwasawaDeform`, `thmsame`, and `thmgen1` -/

section HomotopyComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unconditional unitary-retraction identity for `μ_HZ`**:
`μ_HZ(M) - μ_HZ(K ∘ G[M]) = μ_HZ(u ↦ H(M a, u)) - μ_HZ(u ↦ H(M b, u))`. -/
theorem hzMaslovIndex_sub_hzMaslovIndex_unitaryRetract {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    (hzMaslovIndex a b M : ℝ) -
        (hzMaslovIndex a b (fun t ↦ unitaryInclusion (unitaryRetract (M t))) : ℝ) =
      (hzMaslovIndex 0 1 (iwasawaDeform (M a)) : ℝ) -
        (hzMaslovIndex 0 1 (iwasawaDeform (M b)) : ℝ) := by
  let S : ℝ × ℝ → Circle := fun p ↦ salamonZehnderRho (iwasawaDeform (M p.1) p.2) ^ 2
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ iwasawaDeform (M p.1) p.2) (Icc a b ×ˢ Icc 0 1) :=
    continuous_iwasawaDeform.comp_continuousOn
      ((hM.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) ↦
        hp.1).prodMk continuousOn_snd)
  have hS_cont : ContinuousOn S (Icc a b ×ˢ Icc 0 1) :=
    (continuous_salamonZehnderRho.comp_continuousOn hH_cont).pow 2
  have hrect := circlePullbackIntegral_rectangle hab zero_le_one hS_cont
  have hK_cont : ContinuousOn (fun t ↦ unitaryInclusion (unitaryRetract (M t))) (Icc a b) :=
    continuous_unitaryInclusion.comp_continuousOn (continuous_unitaryRetract.comp_continuousOn hM)
  have hHa_cont : ContinuousOn (iwasawaDeform (M a)) (Icc 0 1) :=
    (continuous_iwasawaDeform.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hHb_cont : ContinuousOn (iwasawaDeform (M b)) (Icc 0 1) :=
    (continuous_iwasawaDeform.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hbot : circlePullbackIntegral a b (fun t ↦ S (t, 0)) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) :=
    circlePullbackIntegral_congr hab fun t _ ↦ by simp [S]
  have htop : circlePullbackIntegral a b (fun t ↦ S (t, 1)) =
      circlePullbackIntegral a b
        (fun t ↦ salamonZehnderRho (unitaryInclusion (unitaryRetract (M t))) ^ 2) :=
    circlePullbackIntegral_congr hab fun t _ ↦ by simp [S]
  rw [hzMaslovIndex_eq_integral_add_endpointCorrection hab hM,
    hzMaslovIndex_eq_integral_add_endpointCorrection hab hK_cont,
    hzMaslovIndex_eq_integral_add_endpointCorrection zero_le_one hHa_cont,
    hzMaslovIndex_eq_integral_add_endpointCorrection zero_le_one hHb_cont]
  simp only [iwasawaDeform_zero, iwasawaDeform_one]
  dsimp only [S] at hbot htop hrect
  linarith

/-- **Unconditional exact `μ_HZ - μ_CLM` comparison formula**:
expresses `μ_HZ(M) - μ_CLM(L₀, M·L₀)` as the two Iwasawa endpoint integrals `μ_HZ(H(M a, ·))`
and `μ_HZ(H(M b, ·))` together with the two spectral endpoint discrepancies
`hzEndpointCorrection (K(G[M])) - clmEndpointCorrection G[M]` at `a` and `b`. -/
theorem hzMaslovIndex_sub_clmMaslovIndex_eq {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    (hzMaslovIndex a b M : ℝ) -
        (clmMaslovIndex a b (fun _ ↦ refLagrangian n)
          (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) : ℝ) =
      ((hzMaslovIndex 0 1 (iwasawaDeform (M a)) : ℝ) -
          (hzMaslovIndex 0 1 (iwasawaDeform (M b)) : ℝ)) +
        (hzEndpointCorrection (unitaryInclusion (unitaryRetract (M a))) -
          clmEndpointCorrection (unitaryRetract (M a))) -
        (hzEndpointCorrection (unitaryInclusion (unitaryRetract (M b))) -
          clmEndpointCorrection (unitaryRetract (M b))) := by
  have hK_cont : ContinuousOn (fun t ↦ unitaryInclusion (unitaryRetract (M t))) (Icc a b) :=
    continuous_unitaryInclusion.comp_continuousOn (continuous_unitaryRetract.comp_continuousOn hM)
  have hdiff := hzMaslovIndex_sub_hzMaslovIndex_unitaryRetract hab hM
  rw [hzMaslovIndex_eq_integral_add_endpointCorrection hab hK_cont] at hdiff
  rw [clmMaslovIndex_eq_integral_add_endpointCorrection hab hM]
  have hint :
      circlePullbackIntegral a b
          (fun t ↦ salamonZehnderRho (unitaryInclusion (unitaryRetract (M t))) ^ 2) =
        circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M t)) ^ 2) :=
    circlePullbackIntegral_congr hab fun t _ ↦ by rw [salamonZehnderRho_unitaryInclusion]
  linarith

/-- **`Theorem \ref{thmsame}` (symmetric-endpoint form)**: when `M a = K(A)` and `M b = K(B)`
with complex symmetric `A, B ∈ U(n)` (`Aᵀ = A`, `Bᵀ = B`), `μ_HZ(M) = μ_CLM(L₀, M·L₀)`. -/
theorem hzMaslovIndex_eq_clmMaslovIndex_of_isSymm {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    {A B : Matrix.unitaryGroup n ℂ} (ha : M a = unitaryInclusion A)
    (hb : M b = unitaryInclusion B) (ha_symm : (A : Matrix n n ℂ).IsSymm)
    (hb_symm : (B : Matrix n n ℂ).IsSymm) :
    hzMaslovIndex a b M =
      clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) := by
  have hretA : unitaryRetract (M a) = A := by rw [ha, unitaryRetract_unitaryInclusion]
  have hretB : unitaryRetract (M b) = B := by rw [hb, unitaryRetract_unitaryInclusion]
  have hHa : hzMaslovIndex 0 1 (iwasawaDeform (M a)) = 0 := by
    rw [ha, show iwasawaDeform (unitaryInclusion A) = fun _ ↦ unitaryInclusion A from
      funext (iwasawaDeform_unitaryInclusion A), hzMaslovIndex_const zero_le_one]
  have hHb : hzMaslovIndex 0 1 (iwasawaDeform (M b)) = 0 := by
    rw [hb, show iwasawaDeform (unitaryInclusion B) = fun _ ↦ unitaryInclusion B from
      funext (iwasawaDeform_unitaryInclusion B), hzMaslovIndex_const zero_le_one]
  apply Int.cast_injective (α := ℝ)
  have hmain := hzMaslovIndex_sub_clmMaslovIndex_eq hab hM
  rw [hHa, hHb, hretA, hretB, hzEndpointCorrection_unitaryInclusion_of_isSymm ha_symm,
    hzEndpointCorrection_unitaryInclusion_of_isSymm hb_symm] at hmain
  linarith

/-- **`Theorem \ref{thmsame}` (`Subsingleton n`, e.g. `Sp(2, ℝ)`)**: unconditional equality
`μ_HZ(M) = μ_CLM(L₀, M·L₀)` whenever `M a = K(A)` and `M b = K(B)` for `A, B ∈ U(n)`. -/
theorem hzMaslovIndex_eq_clmMaslovIndex_of_subsingleton [Subsingleton n] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    {A B : Matrix.unitaryGroup n ℂ} (ha : M a = unitaryInclusion A)
    (hb : M b = unitaryInclusion B) :
    hzMaslovIndex a b M =
      clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) :=
  hzMaslovIndex_eq_clmMaslovIndex_of_isSymm hab hM ha hb
    (by ext i j; rw [Subsingleton.elim i j]; rfl)
    (by ext i j; rw [Subsingleton.elim i j]; rfl)

/-- Unconditional unitary-retraction form of `Theorem \ref{thmsame}`: whenever `M a` and `M b`
lie in `K(U(n))`, `μ_HZ(M) = μ_HZ(K ∘ G[M])`. -/
theorem hzMaslovIndex_eq_hzMaslovIndex_unitaryRetract_of_mem_range {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    {A B : Matrix.unitaryGroup n ℂ} (ha : M a = unitaryInclusion A)
    (hb : M b = unitaryInclusion B) :
    hzMaslovIndex a b M = hzMaslovIndex a b (fun t ↦ unitaryInclusion (unitaryRetract (M t))) := by
  have hHa : hzMaslovIndex 0 1 (iwasawaDeform (M a)) = 0 := by
    rw [ha, show iwasawaDeform (unitaryInclusion A) = fun _ ↦ unitaryInclusion A from
      funext (iwasawaDeform_unitaryInclusion A), hzMaslovIndex_const zero_le_one]
  have hHb : hzMaslovIndex 0 1 (iwasawaDeform (M b)) = 0 := by
    rw [hb, show iwasawaDeform (unitaryInclusion B) = fun _ ↦ unitaryInclusion B from
      funext (iwasawaDeform_unitaryInclusion B), hzMaslovIndex_const zero_le_one]
  apply Int.cast_injective (α := ℝ)
  have hsub := hzMaslovIndex_sub_hzMaslovIndex_unitaryRetract hab hM
  rw [hHa, hHb] at hsub
  linarith

/-- **`Theorem \ref{thmgen1}` (symmetric-endpoint form)**: when `G[M a]` and `G[M b]` are complex
symmetric, `μ_HZ(M) - μ_CLM(L₀, M·L₀) = μ_HZ(u ↦ H(M a, u)) - μ_HZ(u ↦ H(M b, u))`. -/
theorem hzMaslovIndex_sub_clmMaslovIndex_of_isSymm {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (ha_symm : (unitaryRetract (M a) : Matrix n n ℂ).IsSymm)
    (hb_symm : (unitaryRetract (M b) : Matrix n n ℂ).IsSymm) :
    hzMaslovIndex a b M -
        clmMaslovIndex a b (fun _ ↦ refLagrangian n)
          (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) =
      hzMaslovIndex 0 1 (iwasawaDeform (M a)) -
        hzMaslovIndex 0 1 (iwasawaDeform (M b)) := by
  apply Int.cast_injective (α := ℝ)
  have hmain := hzMaslovIndex_sub_clmMaslovIndex_eq hab hM
  rw [hzEndpointCorrection_unitaryInclusion_of_isSymm ha_symm,
    hzEndpointCorrection_unitaryInclusion_of_isSymm hb_symm] at hmain
  push_cast
  linarith

/-- **`Theorem \ref{thmgen1}` (`Subsingleton n`, e.g. `Sp(2, ℝ)`)**: unconditional general
difference identity in dimension `2`. -/
theorem hzMaslovIndex_sub_clmMaslovIndex_of_subsingleton [Subsingleton n] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    hzMaslovIndex a b M -
        clmMaslovIndex a b (fun _ ↦ refLagrangian n)
          (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) =
      hzMaslovIndex 0 1 (iwasawaDeform (M a)) -
        hzMaslovIndex 0 1 (iwasawaDeform (M b)) :=
  hzMaslovIndex_sub_clmMaslovIndex_of_isSymm hab hM
    (by ext i j; rw [Subsingleton.elim i j]; rfl)
    (by ext i j; rw [Subsingleton.elim i j]; rfl)

end HomotopyComparison

/-! ### 3. Non-Symmetric Counterexamples for `thmsame` and `thmgen1` (`n = Fin 2`) -/

section NonSymmetricCounterexamples

private def rot2OrthC (α : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨rotMat2 α, by rw [mem_orthogonalGroup_iff]; exact rotMat2_mul_transpose α⟩

private def scalarUnitary1C (c : Circle) : Matrix.unitaryGroup (Fin 1) ℂ :=
  TauCeti.unitaryTorusHom (Fin 1) fun _ ↦ c

private lemma roots_fin2_rot2OrthC (α : ℝ) :
    (orthogonalToUnitary (rot2OrthC α) : Matrix (Fin 2) (Fin 2) ℂ).charpoly.roots =
      Finset.univ.val.map (fun j : Fin 2 ↦
        (if j = 0 then (Circle.exp α : ℂ) else (Circle.exp (-α) : ℂ))) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := orthogonalToUnitary (rot2OrthC α)
  have htr : A.trace = (Circle.exp α : ℂ) + (Circle.exp (-α) : ℂ) := by
    simp only [A, coe_orthogonalToUnitary, rot2OrthC, rotMat2_def, trace, diag, Fin.sum_univ_two,
      Matrix.map_apply, of_apply, cons_val_zero, cons_val_one, Circle.coe_exp,
      Complex.ofReal_neg, neg_mul]
    rw [show -(↑α * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hdet : A.det = (Circle.exp α : ℂ) * (Circle.exp (-α) : ℂ) := by
    rw [det_fin_two]
    simp only [A, coe_orthogonalToUnitary, rot2OrthC, rotMat2_def, Matrix.map_apply, of_apply,
      cons_val_zero, cons_val_one, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one]
    norm_cast
    linarith [Real.cos_sq_add_sin_sq α]
  have hcp : A.charpoly = ∏ j : Fin 2,
      (X - C (if j = 0 then (Circle.exp α : ℂ) else (Circle.exp (-α) : ℂ))) := by
    rw [charpoly_fin_two, Fin.prod_univ_two, htr, hdet]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [map_add, map_mul]
    ring
  rw [hcp, Finset.prod_eq_multiset_prod,
    show (Finset.univ.val.map fun j : Fin 2 ↦
        X - C (if j = 0 then (Circle.exp α : ℂ) else (Circle.exp (-α) : ℂ))) =
      (Finset.univ.val.map fun j : Fin 2 ↦
        if j = 0 then (Circle.exp α : ℂ) else (Circle.exp (-α) : ℂ)).map
        (fun z : ℂ ↦ X - C z) by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

private lemma normFirstKindEigenvalues_rot2OrthC (α : ℝ) :
    normFirstKindEigenvalues (unitaryInclusion (orthogonalToUnitary (rot2OrthC α))) =
      {Circle.exp α, Circle.exp (-α)} := by
  have hinj := Subtype.val_injective (α := ℂ) (p := (· ∈ Submonoid.unitSphere ℂ))
  have hmap : (normFirstKindEigenvalues
      (unitaryInclusion (orthogonalToUnitary (rot2OrthC α)))).map Subtype.val =
      ({Circle.exp α, Circle.exp (-α)} : Multiset Circle).map Subtype.val := by
    rw [normFirstKindEigenvalues_unitaryInclusion, roots_fin2_rot2OrthC α, Fin.univ_succ]
    change _ = Multiset.map (fun z : Circle ↦ (z : ℂ)) (Circle.exp α ::ₘ {Circle.exp (-α)})
    simp
  exact Multiset.map_injective hinj hmap

private lemma contDiff_of_entries_cmp {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → Matrix m m ℝ} (hf : ∀ i j, ContDiff ℝ ⊤ (fun t ↦ f t i j)) :
    ContDiff ℝ ⊤ f :=
  (({ toFun := fun g i j ↦ g (i, j), invFun := fun M p ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      (m × m → ℝ) ≃ₗ[ℝ] Matrix m m ℝ).toLinearMap.toContinuousLinearMap.contDiff
    (n := (⊤ : WithTop ℕ∞))).comp (contDiff_pi.mpr fun p ↦ hf p.1 p.2)

private lemma rot2_path_counterexample_data :
    ∃ M : ℝ → Matrix.symplecticGroup (Fin 2) ℝ,
      ∃ A B : Matrix.unitaryGroup (Fin 2) ℂ,
        ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
        M 0 = unitaryInclusion A ∧ M 1 = unitaryInclusion B ∧
        hzMaslovIndex 0 1 M = 1 ∧
        clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
          (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 0 ∧
        hzMaslovIndex 0 1 (iwasawaDeform (M 0)) - hzMaslovIndex 0 1 (iwasawaDeform (M 1)) = 0 := by
  let U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ :=
    fun t ↦ orthogonalToUnitary (rot2OrthC (t * (Real.pi / 3)))
  let M : ℝ → Matrix.symplecticGroup (Fin 2) ℝ := fun t ↦ unitaryInclusion (U t)
  let ζ : Fin 2 → ℝ → Circle := fun j t ↦
    if j = 0 then Circle.exp (t * (Real.pi / 3)) else Circle.exp (-(t * (Real.pi / 3)))
  have hM_cd : ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) :=
    contDiff_of_entries_cmp fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;> (fin_cases i <;> fin_cases j) <;>
        simp only [M, U, coe_unitaryInclusion, coe_orthogonalToUnitary, realify_apply_inl_inl,
          realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr, rot2OrthC,
          rotMat2_def, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re,
          Complex.ofReal_im, neg_zero, Fin.mk_zero, Fin.mk_one, Fin.isValue] <;> fun_prop
  have hM_cont : ContinuousOn M (Icc 0 1) :=
    (Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hM_cd.continuous.continuousOn)
  have hζ_cont : ∀ j : Fin 2, ContinuousOn (ζ j) (Icc (0 : ℝ) 1) := fun j ↦ by
    fin_cases j <;> exact (Circle.isCoveringMap_exp.continuous.comp (by fun_prop)).continuousOn
  have hroots : ∀ t ∈ Icc (0 : ℝ) 1,
      normFirstKindEigenvalues (M t) = Finset.univ.val.map (fun j ↦ ζ j t) := fun t _ ↦ by
    dsimp [M, U]
    rw [normFirstKindEigenvalues_rot2OrthC, Fin.univ_succ]
    simp [ζ]
  have hhz : hzMaslovIndex 0 1 M = 1 := by
    rw [hzMaslovIndex_eq_sum_circleCrossingNumber zero_le_one hM_cont hζ_cont hroots,
      Fin.sum_univ_two,
      circleCrossingNumber_eq_ceil_sub_ceil zero_le_one (θ := fun t ↦ 2 * (t * (Real.pi / 3)))
        (by fun_prop) (fun t _ ↦ by dsimp [ζ]; rw [sq, ← Circle.exp_add]; congr 1; ring),
      circleCrossingNumber_eq_ceil_sub_ceil zero_le_one (θ := fun t ↦ -(2 * (t * (Real.pi / 3))))
        (by fun_prop) (fun t _ ↦ by dsimp [ζ]; rw [sq, ← Circle.exp_add]; congr 1; ring),
      show 2 * (0 * (Real.pi / 3)) / (2 * Real.pi) = 0 by ring,
      show -(2 * (0 * (Real.pi / 3))) / (2 * Real.pi) = 0 by ring,
      show 2 * (1 * (Real.pi / 3)) / (2 * Real.pi) = 1 / 3 by field_simp [Real.pi_ne_zero],
      show -(2 * (1 * (Real.pi / 3))) / (2 * Real.pi) = -(1 / 3) by field_simp [Real.pi_ne_zero],
      show ⌈(1 / 3 : ℝ)⌉ = 1 from Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      show ⌈-(1 / 3 : ℝ)⌉ = 0 from Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
    norm_num
  have hfix (t : ℝ) : symplecticAct (M t).1 (refLagrangian (Fin 2)) = refLagrangian (Fin 2) := by
    simpa [M] using ((symplecticAct_unitaryInclusion_eq_iff 1 (U t)).2
      ⟨rot2OrthC (t * (Real.pi / 3)), (one_mul _).symm⟩).symm
  have hclm : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
      (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 0 := by
    rw [clmMaslovIndex_congr (fun _ _ ↦ rfl) (fun t _ ↦ hfix t), clmMaslovIndex_const]
  have hIw0 : hzMaslovIndex 0 1 (iwasawaDeform (M 0)) = 0 := by
    rw [show iwasawaDeform (M 0) = fun _ ↦ unitaryInclusion (U 0) from
      funext (iwasawaDeform_unitaryInclusion (U 0)), hzMaslovIndex_const zero_le_one]
  have hIw1 : hzMaslovIndex 0 1 (iwasawaDeform (M 1)) = 0 := by
    rw [show iwasawaDeform (M 1) = fun _ ↦ unitaryInclusion (U 1) from
      funext (iwasawaDeform_unitaryInclusion (U 1)), hzMaslovIndex_const zero_le_one]
  exact ⟨M, U 0, U 1, hM_cd, rfl, rfl, hhz, hclm, by rw [hIw0, hIw1, sub_self]⟩

/-- **Counterexample to `Theorem \ref{thmsame}` for non-symmetric `A, B ∈ U(n)`** (`n = Fin 2`):
`M(t) = K(R(tπ/3))` has `M(0) = K(1)` and `M(1) = K(R(π/3))` in `K(U(2))`, yet `μ_HZ = 1`
while `μ_CLM(L₀, M·L₀) = 0`. -/
theorem thmsame_nonsymmetric_counterexample :
    ∃ M : ℝ → Matrix.symplecticGroup (Fin 2) ℝ,
      ∃ A B : Matrix.unitaryGroup (Fin 2) ℂ,
        ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
        M 0 = unitaryInclusion A ∧ M 1 = unitaryInclusion B ∧
        hzMaslovIndex 0 1 M = 1 ∧
        clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
          (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 0 := by
  obtain ⟨M, A, B, hcd, h0, h1, hhz, hclm, _⟩ := rot2_path_counterexample_data
  exact ⟨M, A, B, hcd, h0, h1, hhz, hclm⟩

/-- **Counterexample to `Theorem \ref{thmgen1}` for non-symmetric `G[M]`** (`n = Fin 2`):
`M(t) = K(R(tπ/3))` has `μ_HZ(M) - μ_CLM(L₀, M·L₀) = 1`, whereas the Iwasawa endpoint term
`μ_HZ(H(M 0, ·)) - μ_HZ(H(M 1, ·))` vanishes. -/
theorem thmgen1_nonsymmetric_counterexample :
    ∃ M : ℝ → Matrix.symplecticGroup (Fin 2) ℝ,
      ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
      hzMaslovIndex 0 1 M -
          clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
            (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 1 ∧
      hzMaslovIndex 0 1 (iwasawaDeform (M 0)) - hzMaslovIndex 0 1 (iwasawaDeform (M 1)) = 0 := by
  obtain ⟨M, _, _, hcd, _, _, hhz, hclm, hiw⟩ := rot2_path_counterexample_data
  exact ⟨M, hcd, by omega, hiw⟩

end NonSymmetricCounterexamples

/-! ### 4. Section 6 Divergence Example `F(θ) = R(θ) M(S) R(θ)⁻¹` (`S > 1`) -/

section DivergenceExample

/-- Conjugated hyperbolic path `F(θ) = R(θ) · diag(S, S⁻¹) · R(θ)⁻¹ ∈ Sp(2, ℝ)` (`S > 1`) from
the end of Section 6. -/
def section6DivergencePath (S : ℝ) (hS : 1 < S) (θ : ℝ) : Matrix.symplecticGroup (Fin 1) ℝ :=
  planarRot θ * czHyperbolicBlock S (by linarith) * (planarRot θ)⁻¹

theorem coe_section6DivergencePath_blocks (S : ℝ) (hS : 1 < S) (θ : ℝ) :
    (section6DivergencePath S hS θ).1.toBlocks₁₁ 0 0 =
        S * Real.cos θ ^ 2 + S⁻¹ * Real.sin θ ^ 2 ∧
      (section6DivergencePath S hS θ).1.toBlocks₁₂ 0 0 =
        Real.cos θ * Real.sin θ * (S - S⁻¹) ∧
      (section6DivergencePath S hS θ).1.toBlocks₂₁ 0 0 =
        Real.cos θ * Real.sin θ * (S - S⁻¹) ∧
      (section6DivergencePath S hS θ).1.toBlocks₂₂ 0 0 =
        S * Real.sin θ ^ 2 + S⁻¹ * Real.cos θ ^ 2 := by
  simp only [section6DivergencePath, Submonoid.coe_mul, planarRot_inv, coe_planarRot,
    coe_czHyperbolicBlock, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Real.cos_neg, Real.sin_neg]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem contDiff_section6DivergencePath (S : ℝ) (hS : 1 < S) :
    ContDiff ℝ ⊤ (fun θ ↦
      (section6DivergencePath S hS θ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
  have heq : (fun θ ↦
      (section6DivergencePath S hS θ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
      fun θ ↦ (planarRot θ).1 * (czHyperbolicBlock S (by linarith)).1 *
        (planarRot (-θ)).1 := funext fun θ ↦ by
    simp only [section6DivergencePath, planarRot_inv, Submonoid.coe_mul]
  rw [heq]
  exact (contDiff_planarRot.mul contDiff_const).mul (contDiff_planarRot.comp contDiff_neg)

/-- The Section 6 example `F(θ)` satisfies `μ_HZ(F) = 0` on `[-π/4, π/4]`. -/
theorem hzMaslovIndex_section6DivergencePath (S : ℝ) (hS : 1 < S) :
    hzMaslovIndex (-Real.pi / 4) (Real.pi / 4) (section6DivergencePath S hS) = 0 := by
  have hpi : -Real.pi / 4 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hP_cont : ContinuousOn planarRot (Icc (-Real.pi / 4) (Real.pi / 4)) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr contDiff_planarRot.continuous.continuousOn
  rw [show section6DivergencePath S hS = fun θ ↦
      planarRot θ * czHyperbolicBlock S (by linarith) * (planarRot θ)⁻¹ from rfl,
    hzMaslovIndex_conj hpi continuousOn_const hP_cont, hzMaslovIndex_const hpi]

/-- Along `[-π/4, π/4]`, `L₀ ∩ (F(θ) · L₀)` equals `L₀` at `θ = 0` and `⊥` everywhere else. -/
theorem section6DivergencePath_inf_eq_top_iff (S : ℝ) (hS : 1 < S) {θ : ℝ}
    (hθ : θ ∈ Icc (-Real.pi / 4) (Real.pi / 4)) :
    refLagrangian (Fin 1) ⊓
        symplecticAct (section6DivergencePath S hS θ).1 (refLagrangian (Fin 1)) =
      if θ = 0 then refLagrangian (Fin 1) else ⊥ := by
  have hblocks := coe_section6DivergencePath_blocks S hS θ
  have hc_zero_iff : (section6DivergencePath S hS θ).1.toBlocks₂₁ 0 0 = 0 ↔ θ = 0 := by
    rw [hblocks.2.2.1]
    have hS_ne : S - S⁻¹ ≠ 0 := by
      have hinv_lt : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ hS
      linarith
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hsin_iff : Real.sin θ = 0 ↔ θ = 0 := by
      constructor
      · intro hs
        by_contra h0
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · have : Real.sin θ < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hθ.1, Real.pi_pos])
          linarith
        · have : 0 < Real.sin θ :=
            Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hθ.2, Real.pi_pos])
          linarith
      · rintro rfl; exact Real.sin_zero
    simp [mul_eq_zero, hcos_pos.ne', hS_ne, hsin_iff]
  have hfin : Module.finrank ℝ ↥(refLagrangian (Fin 1) ⊓
      symplecticAct (section6DivergencePath S hS θ).1 (refLagrangian (Fin 1))) =
      if θ = 0 then 1 else 0 := by
    rw [← finrank_ker_toBlocks₂₁_eq_inf]
    by_cases h0 : θ = 0
    · simp only [h0, ↓reduceIte]
      have hc0 : (section6DivergencePath S hS θ).1.toBlocks₂₁ = 0 := by
        ext i j; fin_cases i; fin_cases j; exact hc_zero_iff.mpr h0
      rw [hc0, show ((0 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) = 0 by ext; simp, LinearMap.ker_zero,
        finrank_top, Module.finrank_pi, Fintype.card_fin]
    · simp only [h0, ↓reduceIte]
      have hcne : (section6DivergencePath S hS θ).1.toBlocks₂₁ 0 0 ≠ 0 :=
        hc_zero_iff.not.mpr h0
      have hker : LinearMap.ker (section6DivergencePath S hS θ).1.toBlocks₂₁.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        have hv0 := congrFun hv 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
          Pi.zero_apply, mul_eq_zero, hcne, false_or] at hv0
        ext i; fin_cases i; exact hv0
      rw [hker, finrank_bot]
  by_cases h0 : θ = 0
  · subst h0
    simp only [↓reduceIte] at hfin ⊢
    refine Submodule.eq_of_le_of_finrank_eq inf_le_left ?_
    simp [hfin]
  · simp only [h0, ↓reduceIte] at hfin ⊢
    exact Submodule.finrank_eq_zero.mp hfin

/-- The Section 6 example `F(θ)` satisfies `μ_CLM(L₀, F(θ)·L₀) = 1` on `[-π/4, π/4]`. -/
theorem clmMaslovIndex_section6DivergencePath (S : ℝ) (hS : 1 < S) :
    clmMaslovIndex (-Real.pi / 4) (Real.pi / 4) (fun _ ↦ refLagrangian (Fin 1))
        (fun θ ↦ symplecticAct (section6DivergencePath S hS θ).1 (refLagrangian (Fin 1))) =
      1 := by
  have hpi : -Real.pi / 4 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hF_cd := contDiff_section6DivergencePath S hS
  have hF_cont : ContinuousOn (section6DivergencePath S hS) (Icc (-Real.pi / 4) (Real.pi / 4)) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hF_cd.continuous.continuousOn
  let a : ℝ → ℝ := fun θ ↦ (section6DivergencePath S hS θ).1.toBlocks₁₁ 0 0
  let c : ℝ → ℝ := fun θ ↦ (section6DivergencePath S hS θ).1.toBlocks₂₁ 0 0
  have ha_pos (θ : ℝ) : 0 < a θ := by
    dsimp [a]; rw [(coe_section6DivergencePath_blocks S hS θ).1]
    have hc1 := Real.cos_sq_add_sin_sq θ
    have hS0 : 0 < S := by linarith
    have hSinv0 : 0 < S⁻¹ := inv_pos.mpr hS0
    have hmin : min S S⁻¹ ≤ S ∧ min S S⁻¹ ≤ S⁻¹ := ⟨min_le_left _ _, min_le_right _ _⟩
    have hm_pos : 0 < min S S⁻¹ := lt_min hS0 hSinv0
    calc 0 < min S S⁻¹ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hc1, mul_one]; exact hm_pos
      _ ≤ S * Real.cos θ ^ 2 + S⁻¹ * Real.sin θ ^ 2 := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hmin.1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hmin.2 (sq_nonneg _))
  let φ : ℝ → ℝ := fun θ ↦ Real.arctan (c θ / a θ)
  let lam' : Fin 1 → ℝ → Circle := fun _ θ ↦ Circle.exp (2 * φ θ)
  have ha_cont : Continuous a := by
    rw [show a = fun θ ↦ S * Real.cos θ ^ 2 + S⁻¹ * Real.sin θ ^ 2 from
      funext fun θ ↦ (coe_section6DivergencePath_blocks S hS θ).1]
    fun_prop
  have hc_cont : Continuous c := by
    rw [show c = fun θ ↦ Real.cos θ * Real.sin θ * (S - S⁻¹) from
      funext fun θ ↦ (coe_section6DivergencePath_blocks S hS θ).2.2.1]
    fun_prop
  have hφ_cont : Continuous φ :=
    Real.continuous_arctan.comp (hc_cont.div ha_cont fun θ ↦ (ha_pos θ).ne')
  have hlam'_cont : ∀ j : Fin 1, ContinuousOn (lam' j) (Icc (-Real.pi / 4) (Real.pi / 4)) :=
    fun _ ↦ (Circle.isCoveringMap_exp.continuous.comp (continuous_const.mul hφ_cont)).continuousOn
  have hsour_val (θ : ℝ) : (souriau (unitaryRetract (section6DivergencePath S hS θ)) :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (Circle.exp (2 * φ θ) : ℂ) := by
    let r : ℝ := Real.sqrt (a θ ^ 2 + c θ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha_pos θ)) (sq_nonneg _))
    have hcos_φ : Real.cos (φ θ) = a θ / r := by
      rw [show φ θ = Real.arctan (c θ / a θ) from rfl, Real.cos_arctan, one_div]
      have hsq : Real.sqrt (1 + (c θ / a θ) ^ 2) = r / a θ := by
        rw [show 1 + (c θ / a θ) ^ 2 = (a θ ^ 2 + c θ ^ 2) / (a θ ^ 2) by
              field_simp [(ha_pos θ).ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq (ha_pos θ).le]
      rw [hsq, inv_div]
    have hsin_φ : Real.sin (φ θ) = c θ / r := by
      rw [show φ θ = Real.arctan (c θ / a θ) from rfl, Real.sin_arctan]
      have hsq : Real.sqrt (1 + (c θ / a θ) ^ 2) = r / a θ := by
        rw [show 1 + (c θ / a θ) ^ 2 = (a θ ^ 2 + c θ ^ 2) / (a θ ^ 2) by
              field_simp [(ha_pos θ).ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq (ha_pos θ).le]
      rw [hsq, div_div_div_cancel_right₀ (ha_pos θ).ne']
    let U₀ : Matrix.unitaryGroup (Fin 1) ℂ := scalarUnitary1C (Circle.exp (φ θ))
    have hmul_e : (section6DivergencePath S hS θ).1 *ᵥ Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0 =
        r • ((unitaryInclusion U₀).1 *ᵥ Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by
      have hcol : ∀ t : ℝ, (section6DivergencePath S hS t).1 *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0 =
          Sum.elim (fun _ : Fin 1 ↦ a t) (fun _ : Fin 1 ↦ c t) := fun t ↦ by
        ext (i | i) <;> rw [Subsingleton.elim i 0] <;>
          simp [a, c, toBlocks₁₁, toBlocks₂₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hcol θ]
      have hU₀_re : RCLike.re ((U₀ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = a θ / r := by
        simp [U₀, scalarUnitary1C, TauCeti.coe_unitaryTorusHom, Circle.coe_exp, hcos_φ]
      have hU₀_im : RCLike.im ((U₀ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = c θ / r := by
        simp [U₀, scalarUnitary1C, TauCeti.coe_unitaryTorusHom, Circle.coe_exp, hsin_φ]
      ext (i | i) <;> rw [Subsingleton.elim i 0]
      · simp only [coe_unitaryInclusion, realify_apply_inl_inl, realify_apply_inl_inr,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue,
          Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one,
          mul_zero, add_zero, hU₀_re]
        field_simp [hr_pos.ne']
      · simp only [coe_unitaryInclusion, realify_apply_inr_inl, realify_apply_inr_inr,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue,
          Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one,
          mul_zero, add_zero, hU₀_im]
        field_simp [hr_pos.ne']
    have hact : symplecticAct (unitaryInclusion U₀).1 (refLagrangian (Fin 1)) =
        symplecticAct (section6DivergencePath S hS θ).1 (refLagrangian (Fin 1)) := by
      ext v
      have hvec_smul (w : Fin 1 ⊕ Fin 1 → ℝ) (hw : w ∈ refLagrangian (Fin 1)) :
          w = w (.inl 0) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0 := by
        ext (i | i) <;> rw [Subsingleton.elim i 0]
        · simp
        · simpa using (mem_refLagrangian.mp hw) 0
      constructor
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_symplecticAct.mp hy
        refine mem_symplecticAct.mpr
          ⟨(r⁻¹ * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0,
            mem_refLagrangian.mpr (fun _ ↦ by simp), ?_⟩
        calc (section6DivergencePath S hS θ).1 *ᵥ
              ((r⁻¹ * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
            = (r⁻¹ * w (.inl 0)) • ((section6DivergencePath S hS θ).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := mulVec_smul _ _ _
          _ = (r⁻¹ * w (.inl 0)) • (r • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)) := by rw [hmul_e]
          _ = w (.inl 0) • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by
                rw [smul_smul, mul_comm r⁻¹ (w (.inl 0)), mul_assoc, inv_mul_cancel₀ hr_pos.ne',
                  mul_one]
          _ = (unitaryInclusion U₀).1 *ᵥ w := by
                conv_rhs => rw [hvec_smul w hw]
                rw [mulVec_smul]
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_symplecticAct.mp hy
        refine mem_symplecticAct.mpr
          ⟨(r * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0,
            mem_refLagrangian.mpr (fun _ ↦ by simp), ?_⟩
        calc (unitaryInclusion U₀).1 *ᵥ
              ((r * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
            = (r * w (.inl 0)) • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := mulVec_smul _ _ _
          _ = w (.inl 0) • (r • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)) := by
                rw [smul_smul, mul_comm r (w (.inl 0))]
          _ = w (.inl 0) • ((section6DivergencePath S hS θ).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by rw [hmul_e]
          _ = (section6DivergencePath S hS θ).1 *ᵥ w := by
                conv_rhs => rw [hvec_smul w hw]
                rw [mulVec_smul]
    have hsour_eq : souriau (unitaryRetract (section6DivergencePath S hS θ)) = souriau U₀ := by
      have hl1 := lagrangianSouriau_symplecticAct (section6DivergencePath S hS θ)
      have hl2 := lagrangianSouriau_eq_souriau
        (isLagrangian_symplecticAct (section6DivergencePath S hS θ).2
          (isLagrangian_refLagrangian (Fin 1))) hact
      exact hl1.symm.trans hl2
    rw [hsour_eq, coe_souriau]
    simp [U₀, scalarUnitary1C, TauCeti.coe_unitaryTorusHom, Circle.coe_exp,
      ← Complex.exp_add, two_mul]
  have hroots : ∀ t ∈ Icc (-Real.pi / 4) (Real.pi / 4),
      (souriau (unitaryRetract (section6DivergencePath S hS t)) :
        Matrix (Fin 1) (Fin 1) ℂ).charpoly.roots =
        Finset.univ.val.map (fun j ↦ (lam' j t : ℂ)) := fun t _ ↦ by
    have hmat : (souriau (unitaryRetract (section6DivergencePath S hS t)) :
        Matrix (Fin 1) (Fin 1) ℂ) =
        Matrix.diagonal (fun j : Fin 1 ↦ (lam' j t : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; exact hsour_val t
    have hcp : (souriau (unitaryRetract (section6DivergencePath S hS t)) :
        Matrix (Fin 1) (Fin 1) ℂ).charpoly =
        ∏ j : Fin 1, (X - C (lam' j t : ℂ)) := by
      rw [hmat, Matrix.charpoly_diagonal]
    rw [hcp, Finset.prod_eq_multiset_prod, ← Function.comp_def (fun z : ℂ ↦ X - C z),
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  rw [clmMaslovIndex_eq_sum_souriau_crossing hpi hF_cont hlam'_cont hroots, Fin.sum_univ_one,
    circleCrossingNumber_eq_ceil_sub_ceil hpi (θ := fun θ ↦ 2 * φ θ)
      (continuous_const.mul hφ_cont).continuousOn (fun _ _ ↦ rfl)]
  have hsq2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hS_diff : 0 < S - S⁻¹ := sub_pos.mpr (lt_trans (inv_lt_one_of_one_lt₀ hS) hS)
  have hlt0 : φ (-Real.pi / 4) < 0 := by
    dsimp [φ]
    rw [Real.arctan_lt_zero]
    refine div_neg_of_neg_of_pos ?_ (ha_pos _)
    dsimp [c]
    rw [(coe_section6DivergencePath_blocks S hS (-Real.pi / 4)).2.2.1,
      show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith
  have hgt0 : 0 < φ (Real.pi / 4) := by
    dsimp [φ]
    rw [Real.arctan_pos]
    refine div_pos ?_ (ha_pos _)
    dsimp [c]
    rw [(coe_section6DivergencePath_blocks S hS (Real.pi / 4)).2.2.1,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith
  have hneg_lb : -(Real.pi / 2) < φ (-Real.pi / 4) := Real.neg_pi_div_two_lt_arctan _
  have hpos_ub : φ (Real.pi / 4) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hceil_a : ⌈2 * φ (-Real.pi / 4) / (2 * Real.pi)⌉ = 0 := by
    rw [show 2 * φ (-Real.pi / 4) / (2 * Real.pi) = φ (-Real.pi / 4) / Real.pi by
      field_simp [Real.pi_ne_zero]]
    rw [Int.ceil_eq_iff]
    exact ⟨by simp only [Int.cast_zero, zero_sub]; rw [lt_div_iff₀ Real.pi_pos]; linarith,
      by simp only [Int.cast_zero]; exact (div_neg_of_neg_of_pos hlt0 Real.pi_pos).le⟩
  have hceil_b : ⌈2 * φ (Real.pi / 4) / (2 * Real.pi)⌉ = 1 := by
    rw [show 2 * φ (Real.pi / 4) / (2 * Real.pi) = φ (Real.pi / 4) / Real.pi by
      field_simp [Real.pi_ne_zero]]
    rw [Int.ceil_eq_iff]
    exact ⟨by simp only [Int.cast_one, sub_self]; exact div_pos hgt0 Real.pi_pos,
      by simp only [Int.cast_one]; rw [div_le_one Real.pi_pos]; linarith⟩
  rw [hceil_a, hceil_b]
  norm_num

/-- **Section 6 divergence theorem**: for every `S > 1`, `F(θ) = R(θ) M(S) R(θ)⁻¹` on
`[-π/4, π/4]` satisfies `μ_HZ(F) = 0` while `μ_CLM(L₀, F·L₀) = 1`. -/
theorem section6_divergence_example (S : ℝ) (hS : 1 < S) :
    ContDiff ℝ ⊤ (fun θ ↦
        (section6DivergencePath S hS θ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      (∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
        refLagrangian (Fin 1) ⊓
            symplecticAct (section6DivergencePath S hS θ).1 (refLagrangian (Fin 1)) =
          if θ = 0 then refLagrangian (Fin 1) else ⊥) ∧
      hzMaslovIndex (-Real.pi / 4) (Real.pi / 4) (section6DivergencePath S hS) = 0 ∧
      clmMaslovIndex (-Real.pi / 4) (Real.pi / 4) (fun _ ↦ refLagrangian (Fin 1))
        (fun θ ↦ symplecticAct (section6DivergencePath S hS θ).1 (refLagrangian (Fin 1))) = 1 :=
  ⟨contDiff_section6DivergencePath S hS,
    fun _ hθ ↦ section6DivergencePath_inf_eq_top_iff S hS hθ,
    hzMaslovIndex_section6DivergencePath S hS,
    clmMaslovIndex_section6DivergencePath S hS⟩

end DivergenceExample

end Papers.arxiv_2609_03061
