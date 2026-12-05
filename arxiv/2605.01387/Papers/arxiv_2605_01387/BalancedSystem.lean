module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.ReducedCentralizer

import Mathlib.Tactic.FinCases

/-!
# Balanced Matrix Systems, Transverse Certificates, and Initial Brick `E_{3,3}`

Formalizes Sections 4.3.1--4.3.2 of Ma\l{}gorzata Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, lines 1468--1559):

1. `BalancedMatrixSystem` and `TransverseCertificate`, together with
`BalancedMatrixSystem.isRealizable`.
2. The initial brick `E_{3,3}`, realizing `(3, 5, 3; 3)` over any field
   `K` (`isRealizableParamType_3_5_3_3`) and carrying a transverse certificate in characteristic
   zero (`E33_cert`).
-/

public section

namespace Papers.arxiv_2605_01387

open _root_.Matrix
open scoped Matrix

/-! ### 1. Balanced Matrix Systems and Transverse Certificates -/

/-- A rigid symmetric balanced matrix system of parameter type `(k, b, k; k)` with
`2 * b = k^2 + 1`. -/
structure BalancedMatrixSystem (K : Type*) [Field K] where
  /-- Dimension of `V = Z = K^k`. -/
  k : ℕ
  /-- Dimension of `W = K^b`, satisfying `2 * b = k^2 + 1`. -/
  b : ℕ
  /-- Positivity of `k`. -/
  hk : 1 ≤ k
  /-- Balanced dimension relation `2 * b = k^2 + 1`. -/
  hb : 2 * b = k ^ 2 + 1
  /-- Multiplication matrices `A_i : V → W`. -/
  A : Fin k → Matrix (Fin b) (Fin k) K
  /-- Dual multiplication matrices `B_i : W → Z`. -/
  B : Fin k → Matrix (Fin k) (Fin b) K
  /-- Linear independence of the generators `A_i`. -/
  A_inj : Function.Injective fun r : Fin k → K ↦ ∑ i, r i • A i
  /-- Pairwise commutativity `B_i A_j = B_j A_i`. -/
  comm : ∀ i j : Fin k, B i * A j = B j * A i
  /-- Symmetry of the multiplication map `(x, y) ↦ A_x y`. -/
  symm : ∀ x y : Fin k, A x *ᵥ Pi.single y 1 = A y *ᵥ Pi.single x 1
  /-- Surjectivity of `μ : V ⊗ V → W` (`W`-spanning). -/
  spanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
    Submodule.span K { A j *ᵥ v | (j : Fin k) (v : Fin k → K) }
  /-- Loewy top-layer spanning (`Z`-spanning). -/
  spanZ : ∀ i : Fin k, Pi.single i (1 : K) ∈
    Submodule.span K { (B j₁ * A j₂) *ᵥ v | (j₁ : Fin k) (j₂ : Fin k) (v : Fin k → K) }
  /-- Old rigidity condition `\eqref{oldrig}`: the reduced centralizer consists solely of
  linear combinations of `(A_i, B_i)`. -/
  oldrig : ∀ P S, (P, S) ∈ reducedCentralizer A B →
    ∃ r : Fin k → K, P = ∑ i, r i • A i ∧ S = ∑ i, r i • B i

section BalancedSystemAPI
variable {K : Type*} [Field K]

/-- The linear map `C_w : V → Z`, `C_w(x) = B_x w`, represented as a `k × k` matrix. -/
def BalancedMatrixSystem.Cmat (sys : BalancedMatrixSystem K) (w : Fin sys.b → K) :
    Matrix (Fin sys.k) (Fin sys.k) K :=
  Matrix.of fun i j ↦ (sys.B j *ᵥ w) i

/-- Definitional formula for `BalancedMatrixSystem.Cmat`. -/
theorem BalancedMatrixSystem.Cmat_def (sys : BalancedMatrixSystem K) (w : Fin sys.b → K) :
    sys.Cmat w = Matrix.of fun i j ↦ (sys.B j *ᵥ w) i := by rfl

@[simp, grind =]
theorem BalancedMatrixSystem.Cmat_apply (sys : BalancedMatrixSystem K) (w : Fin sys.b → K)
    (i j : Fin sys.k) : sys.Cmat w i j = (sys.B j *ᵥ w) i := by rfl

/-- Linearity of `Cmat` as a `K`-linear map `(Fin b → K) →ₗ[K] Matrix (Fin k) (Fin k) K`. -/
def BalancedMatrixSystem.CmatLin (sys : BalancedMatrixSystem K) :
    (Fin sys.b → K) →ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K where
  toFun := sys.Cmat
  map_add' u v := by ext i j; simp [Cmat_apply, Matrix.mulVec_add]
  map_smul' c u := by ext i j; simp [Cmat_apply, Matrix.mulVec_smul]

@[simp, grind =]
theorem BalancedMatrixSystem.CmatLin_apply (sys : BalancedMatrixSystem K) (w : Fin sys.b → K) :
    sys.CmatLin w = sys.Cmat w := by rfl

/-- The symmetric bilinear form `G(x, y) = φ(A_x y)` represented as a `k × k` matrix. -/
def BalancedMatrixSystem.Gmat (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K) :
    Matrix (Fin sys.k) (Fin sys.k) K :=
  Matrix.of fun i j ↦ φ (sys.A i *ᵥ Pi.single j 1)

/-- Definitional formula for `BalancedMatrixSystem.Gmat`. -/
theorem BalancedMatrixSystem.Gmat_def (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K) :
    sys.Gmat φ = Matrix.of fun i j ↦ φ (sys.A i *ᵥ Pi.single j 1) := by rfl

@[simp, grind =]
theorem BalancedMatrixSystem.Gmat_apply (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K)
    (i j : Fin sys.k) : sys.Gmat φ i j = φ (sys.A i *ᵥ Pi.single j 1) := by rfl

/-- The bilinear form matrix `Gmat φ` is symmetric. -/
theorem BalancedMatrixSystem.Gmat_symm (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K)
    (i j : Fin sys.k) : sys.Gmat φ i j = sys.Gmat φ j i := by
  simp only [Gmat_apply, sys.symm i j]

/-- The matrix `Gmat φ` equals its transpose. -/
theorem BalancedMatrixSystem.Gmat_transpose (sys : BalancedMatrixSystem K)
    (φ : (Fin sys.b → K) →ₗ[K] K) : (sys.Gmat φ)ᵀ = sys.Gmat φ := by
  ext i j; exact sys.Gmat_symm φ j i

/-- The linear map `w ↦ M⁻¹ C_w` where `M = C_{w₀}`. -/
noncomputable def BalancedMatrixSystem.Tmap (sys : BalancedMatrixSystem K) (w₀ : Fin sys.b → K) :
    (Fin sys.b → K) →ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K where
  toFun w := (sys.Cmat w₀)⁻¹ * sys.Cmat w
  map_add' u v := by
    change (sys.Cmat w₀)⁻¹ * sys.CmatLin (u + v) = _
    rw [map_add, Matrix.mul_add]; rfl
  map_smul' c u := by
    change (sys.Cmat w₀)⁻¹ * sys.CmatLin (c • u) = _
    rw [map_smul, Matrix.mul_smul]; rfl

@[simp, grind =]
theorem BalancedMatrixSystem.Tmap_apply (sys : BalancedMatrixSystem K) (w₀ w : Fin sys.b → K) :
    sys.Tmap w₀ w = (sys.Cmat w₀)⁻¹ * sys.Cmat w := by rfl

/-- The subspace `\mathcal E = {M⁻¹ C_w : w ∈ W} ⊂ End(V)`. -/
noncomputable def BalancedMatrixSystem.Esub (sys : BalancedMatrixSystem K) (w₀ : Fin sys.b → K) :
    Submodule K (Matrix (Fin sys.k) (Fin sys.k) K) :=
  LinearMap.range (sys.Tmap w₀)

/-- Definitional formula for `BalancedMatrixSystem.Esub`. -/
theorem BalancedMatrixSystem.Esub_def (sys : BalancedMatrixSystem K) (w₀ : Fin sys.b → K) :
    sys.Esub w₀ = LinearMap.range (sys.Tmap w₀) := by rfl

@[simp, grind =]
theorem BalancedMatrixSystem.mem_Esub_iff (sys : BalancedMatrixSystem K) (w₀ : Fin sys.b → K)
    (T : Matrix (Fin sys.k) (Fin sys.k) K) :
    T ∈ sys.Esub w₀ ↔ ∃ w : Fin sys.b → K, (sys.Cmat w₀)⁻¹ * sys.Cmat w = T := by rfl

/-- The subspace `\mathcal S_G` of endomorphisms `T ∈ End(V)` for which `(x, y) ↦ G(x, T y)`
factors through the surjective multiplication map `μ(x ⊗ y) = A_x y`. -/
def BalancedMatrixSystem.SGsub (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K) :
    Submodule K (Matrix (Fin sys.k) (Fin sys.k) K) where
  carrier := { T | ∃ ψ : (Fin sys.b → K) →ₗ[K] K,
    ∀ i j : Fin sys.k, (sys.Gmat φ * T) i j = ψ (sys.A i *ᵥ Pi.single j 1) }
  add_mem' := fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ ↦ ⟨ψ₁ + ψ₂, fun i j ↦ by
    rw [Matrix.mul_add, Matrix.add_apply, h₁, h₂, LinearMap.add_apply]⟩
  zero_mem' := ⟨0, fun i j ↦ by simp⟩
  smul_mem' := fun c _ ⟨ψ, h⟩ ↦ ⟨c • ψ, fun i j ↦ by
    rw [Matrix.mul_smul, Matrix.smul_apply, h, LinearMap.smul_apply]⟩

@[simp, grind =]
theorem BalancedMatrixSystem.mem_SGsub_iff (sys : BalancedMatrixSystem K)
    (φ : (Fin sys.b → K) →ₗ[K] K) (T : Matrix (Fin sys.k) (Fin sys.k) K) :
    T ∈ sys.SGsub φ ↔ ∃ ψ : (Fin sys.b → K) →ₗ[K] K,
      ∀ i j : Fin sys.k, (sys.Gmat φ * T) i j = ψ (sys.A i *ᵥ Pi.single j 1) := by rfl

/-- The identity matrix always belongs to `\mathcal S_G` (witnessed by `φ`). -/
theorem BalancedMatrixSystem.one_mem_SGsub (sys : BalancedMatrixSystem K)
    (φ : (Fin sys.b → K) →ₗ[K] K) : (1 : Matrix (Fin sys.k) (Fin sys.k) K) ∈ sys.SGsub φ :=
  ⟨φ, fun i j ↦ by rw [Matrix.mul_one, Gmat_apply]⟩

/-- Every `BalancedMatrixSystem` realizes the parameter type `(k, b, k; k)`. -/
theorem BalancedMatrixSystem.isRealizable (sys : BalancedMatrixSystem K) :
    IsRealizableParamType K sys.k sys.b sys.k sys.k := by
  have hlin : LinearIndependent K (fun i : Fin sys.k ↦ (sys.A i, sys.B i)) :=
    Fintype.linearIndependent_iff.mpr fun r hr ↦ by
      have hA : ∑ i, r i • sys.A i = 0 := by
        have := congrArg Prod.fst hr; simpa [Prod.fst_sum] using this
      have h0 : ∑ i : Fin sys.k, (0 : K) • sys.A i = 0 := by simp
      exact congrFun (sys.A_inj (hA.trans h0.symm))
  have hdim : Module.finrank K (reducedCentralizer sys.A sys.B) = sys.k := by
    let f : (Fin sys.k → K) →ₗ[K] reducedCentralizer sys.A sys.B :=
      { toFun := fun r ↦ ⟨(∑ i, r i • sys.A i, ∑ i, r i • sys.B i),
          mem_reducedCentralizer_iff.mpr fun j ↦ by
            simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [sys.comm i j]⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext
          (by simp [add_smul, Finset.sum_add_distrib])
          (by simp [add_smul, Finset.sum_add_distrib]))
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext
          (by simp [Finset.smul_sum, smul_smul])
          (by simp [Finset.smul_sum, smul_smul])) }
    let e : (Fin sys.k → K) ≃ₗ[K] reducedCentralizer sys.A sys.B :=
      LinearEquiv.ofBijective f
        ⟨fun r₁ r₂ h ↦ sys.A_inj (congrArg (fun x ↦ x.1.1) h),
         fun ⟨⟨P, S⟩, hPS⟩ ↦ by
           obtain ⟨r, hP, hS⟩ := sys.oldrig P S hPS
           exact ⟨r, Subtype.ext (Prod.ext hP.symm hS.symm)⟩⟩
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  exact isRealizableParamType_of_threeLayerGen sys.hk sys.hk sys.comm hlin sys.spanW sys.spanZ hdim

end BalancedSystemAPI

/-- A transverse certificate `(w₀, φ)` for a `BalancedMatrixSystem`:
`w ↦ C_w` is injective, `M = C_{w₀}` and `G = (φ(A_i e_j))` are invertible, `φ(w₀) ≠ 0`,
and `\mathcal E ∩ \mathcal S_G = K I_V`. -/
structure TransverseCertificate {K : Type*} [Field K] (sys : BalancedMatrixSystem K) where
  /-- Base vector `w₀ ∈ W`. -/
  w₀ : Fin sys.b → K
  /-- Linear functional `φ ∈ W^*`. -/
  φ : (Fin sys.b → K) →ₗ[K] K
  /-- Injectivity of `w ↦ C_w`. -/
  C_inj : Function.Injective sys.Cmat
  /-- Invertibility of `M = C_{w₀}`. -/
  M_inv : IsUnit (sys.Cmat w₀).det
  /-- Nondegeneracy (invertibility) of `G`. -/
  G_nondeg : IsUnit (sys.Gmat φ).det
  /-- Nonvanishing `φ(w₀) ≠ 0`. -/
  φ_w₀_ne : φ w₀ ≠ 0
  /-- Transversality `\mathcal E ∩ \mathcal S_G = K I_V`. -/
  trans : ∀ T, T ∈ sys.Esub w₀ → T ∈ sys.SGsub φ →
    ∃ c : K, T = c • (1 : Matrix (Fin sys.k) (Fin sys.k) K)

section CertificateAPI
variable {K : Type*} [Field K] {sys : BalancedMatrixSystem K}

/-- Under a `TransverseCertificate`, `\mathcal E ∩ \mathcal S_G = K I_V`. -/
theorem TransverseCertificate.Esub_inf_SGsub_eq (cert : TransverseCertificate sys) :
    sys.Esub cert.w₀ ⊓ sys.SGsub cert.φ =
      Submodule.span K {(1 : Matrix (Fin sys.k) (Fin sys.k) K)} := by
  apply le_antisymm
  · intro T ⟨hE, hS⟩
    obtain ⟨c, rfl⟩ := cert.trans T hE hS
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨cert.w₀, Matrix.nonsing_inv_mul _ cert.M_inv⟩, sys.one_mem_SGsub cert.φ⟩

/-- Dimension of `\mathcal E` equals `b`. -/
theorem TransverseCertificate.finrank_Esub (cert : TransverseCertificate sys) :
    Module.finrank K (sys.Esub cert.w₀) = sys.b := by
  have hinj : Function.Injective (sys.Tmap cert.w₀) := fun u v h ↦ cert.C_inj <| by
    have h' := congrArg (sys.Cmat cert.w₀ * ·) h
    simpa [BalancedMatrixSystem.Tmap_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ cert.M_inv] using h'
  rw [BalancedMatrixSystem.Esub_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Dimension of `\mathcal S_G` equals `b`. -/
theorem TransverseCertificate.finrank_SGsub (cert : TransverseCertificate sys) :
    Module.finrank K (sys.SGsub cert.φ) = sys.b := by
  let toSG : ((Fin sys.b → K) →ₗ[K] K) →ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K :=
    { toFun := fun ψ ↦ (sys.Gmat cert.φ)⁻¹ * Matrix.of fun i j ↦ ψ (sys.A i *ᵥ Pi.single j 1)
      map_add' := fun ψ₁ ψ₂ ↦ by rw [← Matrix.mul_add]; rfl
      map_smul' := fun c ψ ↦ by rw [← Matrix.mul_smul]; rfl }
  have hrange : LinearMap.range toSG = sys.SGsub cert.φ := by
    ext T; constructor
    · rintro ⟨ψ, rfl⟩
      refine ⟨ψ, fun i j ↦ ?_⟩
      change (sys.Gmat cert.φ *
        ((sys.Gmat cert.φ)⁻¹ * Matrix.of fun r c ↦ ψ (sys.A r *ᵥ Pi.single c 1))) i j = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ cert.G_nondeg, Matrix.one_mul,
        Matrix.of_apply]
    · rintro ⟨ψ, hψ⟩
      refine ⟨ψ, ?_⟩
      change (sys.Gmat cert.φ)⁻¹ * Matrix.of (fun r c ↦ ψ (sys.A r *ᵥ Pi.single c 1)) = T
      have hmul : sys.Gmat cert.φ * T = Matrix.of fun i j ↦ ψ (sys.A i *ᵥ Pi.single j 1) := by
        ext i j; exact hψ i j
      rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ cert.G_nondeg, Matrix.one_mul]
  have hinj : Function.Injective toSG := fun ψ₁ ψ₂ h ↦ by
    have hmul := congrArg (sys.Gmat cert.φ * ·) h
    have hval : ∀ i j, ψ₁ (sys.A i *ᵥ Pi.single j 1) = ψ₂ (sys.A i *ᵥ Pi.single j 1) := by
      intro i j
      have hij := congrFun (congrFun hmul i) j
      simpa [toSG, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ cert.G_nondeg] using hij
    have hker : Submodule.span K { sys.A j *ᵥ v | (j : Fin sys.k) (v : Fin sys.k → K) } ≤
        LinearMap.ker (ψ₁ - ψ₂) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      have hv : v = ∑ j : Fin sys.k, v j • Pi.single j (1 : K) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, map_sum, map_smul, hval]
    refine LinearMap.ext fun w ↦ ?_
    have hw : w = ∑ i : Fin sys.b, w i • Pi.single i (1 : K) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul]
    congr 1
    have := hker (sys.spanW i)
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap,
    Module.finrank_fin_fun, Module.finrank_self, mul_one]

/-- Under a `TransverseCertificate`, `\mathcal E + \mathcal S_G = End(V)`. -/
theorem TransverseCertificate.Esub_sup_SGsub_eq_top (cert : TransverseCertificate sys) :
    sys.Esub cert.w₀ ⊔ sys.SGsub cert.φ = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h1ne : (1 : Matrix (Fin sys.k) (Fin sys.k) K) ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h ⟨0, sys.hk⟩) ⟨0, sys.hk⟩
    simp at this
  have hinf : Module.finrank K ↥(sys.Esub cert.w₀ ⊓ sys.SGsub cert.φ) = 1 := by
    rw [cert.Esub_inf_SGsub_eq, finrank_span_singleton h1ne]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (sys.Esub cert.w₀) (sys.SGsub cert.φ)
  rw [cert.finrank_Esub, cert.finrank_SGsub, hinf] at hsum
  have hmat : Module.finrank K (Matrix (Fin sys.k) (Fin sys.k) K) = sys.k ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hb := sys.hb
  omega

end CertificateAPI

/-! ### 2. The Initial Brick `E_{3,3}` -/

section InitialBrickE33

/-- The three `5 × 3` multiplication matrices `A_0, A_1, A_2` for `E_{3,3}`
(`Stack_simplified.tex`, lines 1515--1517). -/
def E33_A (K : Type*) [CommRing K] : Fin 3 → Matrix (Fin 5) (Fin 3) K :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0; 0, 0, 0; 0, 0, 1]]

/-- The three `3 × 5` dual matrices `B_0, B_1, B_2` for `E_{3,3}`
(`Stack_simplified.tex`, lines 1521--1523). -/
def E33_B (K : Type*) [CommRing K] : Fin 3 → Matrix (Fin 3) (Fin 5) K :=
  ![!![0, 0, 1, 1, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 1],
    !![0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 1, 0, 0, 0, 0],
    !![1, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0]]

/-- Base vector `w₀ = x₀ x₂ + x₁²` for `E_{3,3}` (`Stack_simplified.tex`, line 1526). -/
def E33_w₀ (K : Type*) [CommRing K] : Fin 5 → K := ![0, 0, 1, 1, 0]

/-- Linear functional `φ(x₀ x₂) = φ(x₁²) = 1` for `E_{3,3}` (`Stack_simplified.tex`, line 1527). -/
def E33_φ (K : Type*) [CommRing K] : (Fin 5 → K) →ₗ[K] K where
  toFun w := w 2 + w 3
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
theorem E33_φ_apply (K : Type*) [CommRing K] (w : Fin 5 → K) : E33_φ K w = w 2 + w 3 := by rfl

private lemma E33_comm (K : Type*) [Field K] (i j : Fin 3) :
    E33_B K i * E33_A K j = E33_B K j * E33_A K i := by
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five]

private lemma E33_oldrig (K : Type*) [Field K] (P : Matrix (Fin 5) (Fin 3) K)
    (S : Matrix (Fin 3) (Fin 5) K) (hPS : (P, S) ∈ reducedCentralizer (E33_A K) (E33_B K)) :
    ∃ r : Fin 3 → K, P = ∑ i, r i • E33_A K i ∧ S = ∑ i, r i • E33_B K i := by
  have h := mem_reducedCentralizer_iff.mp hPS
  have e := fun (m r c : Fin 3) ↦ congrFun (congrFun (h m) r) c
  have h0_of : ∀ (m r c : Fin 3) (x : K),
      (E33_B K m * P) r c = x → (S * E33_A K m) r c = 0 → x = 0 := fun m r c x hB hS ↦ by
    rw [← hB, ← e m r c, hS]
  have h12 : P 1 2 = 0 := h0_of 1 0 2 _ (by simp [E33_B, Matrix.mul_apply, Fin.sum_univ_five])
    (by simp [E33_A, Matrix.mul_apply, Fin.sum_univ_five])
  have h32 : P 3 2 = 0 := h0_of 1 1 2 _ (by simp [E33_B, Matrix.mul_apply, Fin.sum_univ_five])
    (by simp [E33_A, Matrix.mul_apply, Fin.sum_univ_five])
  have h02 : P 0 2 = 0 := h0_of 1 2 2 _ (by simp [E33_B, Matrix.mul_apply, Fin.sum_univ_five])
    (by simp [E33_A, Matrix.mul_apply, Fin.sum_univ_five])
  have h01 : P 0 1 = 0 := h0_of 2 0 1 _ (by simp [E33_B, Matrix.mul_apply, Fin.sum_univ_five])
    (by simp [E33_A, Matrix.mul_apply, Fin.sum_univ_five])
  have h41 : P 4 1 = 0 := h0_of 2 1 1 _ (by simp [E33_B, Matrix.mul_apply, Fin.sum_univ_five])
    (by simp [E33_A, Matrix.mul_apply, Fin.sum_univ_five])
  have h21 : P 2 1 = 0 := h0_of 2 2 1 _ (by simp [E33_B, Matrix.mul_apply, Fin.sum_univ_five])
    (by simp [E33_A, Matrix.mul_apply, Fin.sum_univ_five])
  have h30 : P 3 0 = 0 := by
    have a := e 0 1 1; have b := e 1 1 0
    simp only [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five] at a b; norm_num at a b
    linear_combination b.symm - a.symm
  have h40 : P 4 0 = 0 := by
    have a := e 0 1 2; have b := e 2 1 0
    simp only [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five] at a b; norm_num at a b
    linear_combination b.symm - a.symm
  have h31 : P 3 1 = P 1 0 := by
    have a := e 0 0 1; have b := e 1 0 0
    simp only [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five] at a b; norm_num at a b
    linear_combination b - a - h21
  have h11 : P 1 1 = P 0 0 := by
    have a := e 0 2 1; have b := e 1 2 0
    simp only [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five] at a b; norm_num at a b
    linear_combination b - a - h41
  have h22 : P 2 2 = P 0 0 := by
    have a := e 0 0 2; have b := e 2 0 0
    simp only [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five] at a b; norm_num at a b
    linear_combination b - a - h32
  have h42 : P 4 2 = P 2 0 := by
    have a := e 0 2 2; have b := e 2 2 0
    simp only [E33_A, E33_B, Matrix.mul_apply, Fin.sum_univ_five] at a b; norm_num at a b
    linear_combination b - a - h12
  let r₀ : Fin 3 → K := ![P 0 0, P 1 0, P 2 0]
  have hP : P = ∑ i : Fin 3, r₀ i • E33_A K i := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [r₀, E33_A, Fin.sum_univ_three, h01, h02, h11, h12, h21, h22, h30, h31, h32, h40, h41,
        h42]
  refine ⟨r₀, hP, ?_⟩
  let D := S - ∑ i : Fin 3, r₀ i • E33_B K i
  have hDA : ∀ j : Fin 3, D * E33_A K j = 0 := fun j ↦ by
    rw [Matrix.sub_mul, h j, hP, Matrix.mul_sum, Matrix.sum_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, E33_comm K j i]
  apply sub_eq_zero.mp; change D = 0
  ext r c; fin_cases c
  · simpa [E33_A, Matrix.mul_apply, Fin.sum_univ_five] using congrFun (congrFun (hDA 0) r) 0
  · simpa [E33_A, Matrix.mul_apply, Fin.sum_univ_five] using congrFun (congrFun (hDA 0) r) 1
  · simpa [E33_A, Matrix.mul_apply, Fin.sum_univ_five] using congrFun (congrFun (hDA 0) r) 2
  · simpa [E33_A, Matrix.mul_apply, Fin.sum_univ_five] using congrFun (congrFun (hDA 1) r) 1
  · simpa [E33_A, Matrix.mul_apply, Fin.sum_univ_five] using congrFun (congrFun (hDA 2) r) 2

/-- The initial balanced matrix system `E_{3,3}` over any field `K`. -/
def E33_sys (K : Type*) [Field K] : BalancedMatrixSystem K where
  k := 3
  b := 5
  hk := by omega
  hb := by norm_num
  A := E33_A K
  B := E33_B K
  A_inj := fun r₁ r₂ h ↦ by
    ext i; fin_cases i
    · simpa [E33_A, Fin.sum_univ_three] using congrFun (congrFun h 0) 0
    · simpa [E33_A, Fin.sum_univ_three] using congrFun (congrFun h 3) 1
    · simpa [E33_A, Fin.sum_univ_three] using congrFun (congrFun h 4) 2
  comm := E33_comm K
  symm := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> ext r <;> fin_cases r <;>
      simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  spanW := fun i ↦ by
    fin_cases i
    · exact Submodule.subset_span ⟨0, Pi.single 0 1, by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact Submodule.subset_span ⟨0, Pi.single 1 1, by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact Submodule.subset_span ⟨0, Pi.single 2 1, by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact Submodule.subset_span ⟨1, Pi.single 1 1, by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact Submodule.subset_span ⟨2, Pi.single 2 1, by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  spanZ := fun i ↦ by
    fin_cases i
    · exact Submodule.subset_span ⟨0, 0, Pi.single 2 1, by
        ext r; fin_cases r <;> simp [E33_A, E33_B, Matrix.mulVec, Matrix.mul_apply, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_five]⟩
    · exact Submodule.subset_span ⟨1, 1, Pi.single 1 1, by
        ext r; fin_cases r <;> simp [E33_A, E33_B, Matrix.mulVec, Matrix.mul_apply, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_five]⟩
    · exact Submodule.subset_span ⟨0, 0, Pi.single 1 1, by
        ext r; fin_cases r <;> simp [E33_A, E33_B, Matrix.mulVec, Matrix.mul_apply, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_five]⟩
  oldrig := E33_oldrig K

@[simp, grind =]
theorem E33_sys_k (K : Type*) [Field K] : (E33_sys K).k = 3 := by rfl

@[simp, grind =]
theorem E33_sys_b (K : Type*) [Field K] : (E33_sys K).b = 5 := by rfl

/-- Realizability of the initial balanced brick `E_{3,3}` of type `(3, 5, 3; 3)` over any field
`K` (arbitrary characteristic). -/
theorem isRealizableParamType_3_5_3_3 (K : Type*) [Field K] :
    IsRealizableParamType K 3 5 3 3 :=
  (E33_sys K).isRealizable

private lemma E33_Cmat_eq (K : Type*) [Field K] (w : Fin 5 → K) :
    (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat w) =
      !![w 2 + w 3, w 1, w 0; 0, w 3, w 4; w 1 + w 4, w 0, w 2] := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [BalancedMatrixSystem.Cmat_apply, E33_sys, E33_B, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]

private lemma E33_M_eq (K : Type*) [Field K] :
    (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat (E33_w₀ K)) =
      !![2, 0, 0; 0, 1, 0; 0, 0, 1] := by
  rw [E33_Cmat_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp [E33_w₀]
  norm_num

private lemma E33_G_eq (K : Type*) [Field K] :
    (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Gmat (E33_φ K)) =
      !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [BalancedMatrixSystem.Gmat_apply, E33_sys, E33_A, E33_φ_apply]

/-- Transverse certificate `(E33_w₀, E33_φ)` for `E_{3,3}` in characteristic zero
(`Stack_simplified.tex`, lines 1525--1559). -/
def E33_cert (K : Type*) [Field K] [CharZero K] : TransverseCertificate (E33_sys K) where
  w₀ := E33_w₀ K
  φ := E33_φ K
  C_inj := fun u v h ↦ by
    change Fin 5 → K at u v
    change (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat u) =
      (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat v) at h
    rw [E33_Cmat_eq, E33_Cmat_eq] at h
    have hij := fun r c : Fin 3 ↦ congrFun (congrFun h r) c
    ext m; fin_cases m
    · simpa using hij 2 1
    · simpa using hij 0 1
    · simpa using hij 2 2
    · simpa using hij 1 1
    · simpa using hij 1 2
  M_inv := by
    change IsUnit (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat (E33_w₀ K)).det
    rw [E33_M_eq, Matrix.det_fin_three]; norm_num
  G_nondeg := by
    change IsUnit (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Gmat (E33_φ K)).det
    rw [E33_G_eq, Matrix.det_fin_three]; norm_num
  φ_w₀_ne := by change E33_φ K (E33_w₀ K) ≠ 0; simp [E33_w₀]
  trans := fun T hE hS ↦ by
    change Matrix (Fin 3) (Fin 3) K at T
    obtain ⟨w, hTw⟩ := hE; obtain ⟨ψ, hψ⟩ := hS
    change Fin 5 → K at w; change ((Fin 5 → K) →ₗ[K] K) at ψ
    change (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat (E33_w₀ K))⁻¹ *
      (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat w) = T at hTw
    change ∀ i j : Fin 3,
      ((show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Gmat (E33_φ K)) * T) i j =
        ψ (E33_A K i *ᵥ Pi.single j 1) at hψ
    have hMinv :
        (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Cmat (E33_w₀ K))⁻¹ =
          !![(2 : K)⁻¹, 0, 0; 0, 1, 0; 0, 0, 1] := by
      apply Matrix.inv_eq_right_inv
      rw [E33_M_eq]; ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [hMinv, E33_Cmat_eq] at hTw
    have hGT : (show Matrix (Fin 3) (Fin 3) K from (E33_sys K).Gmat (E33_φ K)) * T =
        !![w 1 + w 4, w 0, w 2; 0, w 3, w 4; (2 : K)⁻¹ * (w 2 + w 3), (2 : K)⁻¹ * w 1,
          (2 : K)⁻¹ * w 0] := by
      rw [E33_G_eq, ← hTw]; ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    have h12 : w 4 = 0 := by
      have h0 : E33_A K 1 *ᵥ Pi.single (2 : Fin 3) (1 : K) = 0 := by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have := hψ 1 2; rw [h0, map_zero, hGT] at this; simpa using this
    have h21 : w 1 = 0 := by
      have h0 : E33_A K 2 *ᵥ Pi.single (1 : Fin 3) (1 : K) = 0 := by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have := hψ 2 1; rw [h0, map_zero, hGT] at this; simpa using this
    have h01 : w 0 = 0 := by
      have hsymm01 : E33_A K 0 *ᵥ Pi.single (1 : Fin 3) (1 : K) =
          E33_A K 1 *ᵥ Pi.single (0 : Fin 3) (1 : K) := by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have ab := (hsymm01 ▸ hψ 0 1).trans (hψ 1 0).symm
      rw [hGT] at ab; simpa using ab
    have h23 : w 2 = w 3 := by
      have hsymm02 : E33_A K 0 *ᵥ Pi.single (2 : Fin 3) (1 : K) =
          E33_A K 2 *ᵥ Pi.single (0 : Fin 3) (1 : K) := by
        ext r; fin_cases r <;> simp [E33_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have ab := (hsymm02 ▸ hψ 0 2).trans (hψ 2 0).symm
      rw [hGT] at ab
      have hmul := congrArg ((2 : K) * ·) (show w 2 = (2 : K)⁻¹ * (w 2 + w 3) by simpa using ab)
      field_simp at hmul; linear_combination hmul
    refine ⟨w 2, ?_⟩
    change T = w 2 • (1 : Matrix (Fin 3) (Fin 3) K)
    rw [← hTw]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h01, h21, h12, h23]
    field_simp; ring

end InitialBrickE33

end Papers.arxiv_2605_01387
