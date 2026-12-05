module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Xuan Zhang, Jing-Ling Chen, "Systematic Extraction of Exact Yang-Mills Solutions via Algebraic
Tensor Ring Decomposition", arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2605.06379/README.md. -/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Algebraic Tensor Ring Decomposition, Elliptic Ring, and Artinian Truncation

Formal algebraic and analytical structures underlying Section II and the quotient-ring evaluations
in Sections III, IV, V, and VI:

1. **Formal tensor state space** `TensorStateSpace K A U g := A ⊗[K] (U ⊗[K] g)`, Leibniz
   spacetime derivation `tensorLeibnizDeriv`, and the coefficient-matching equivalence
   `tensorState_eq_zero_iff_coeff_eq_zero` over linearly independent bases of `U` and `g`.
2. **Elliptic quotient ring** `EllipticRing lam E0 := ℝ[X, Y] / ⟨Y² + (lam / 2) X⁴ - E0⟩` with
   well-defined algebraic derivation `ellipticDeriv` (`D X = Y`, `D Y = -lam X³`,
   `D² X = -lam X³`), cubic ray reduction `ellipticCubicBifurcation_eq`, evaluation ring
   homomorphism `ellipticEvalHom`, and exact analytical realization `ellipticWaveProfile` via
   `TauCeti.Real.jacobiCn` at the lemniscate modulus `1 / √2` (`f'' = -lam f³`, first integral,
   periodicity, vanishing mean of `f` and `f'`, and strictly positive `L²` period integral).
3. **Artinian truncation ring** `ArtinianTruncRing := ℝ[X] / ⟨X²⟩` with `IsArtinianRing`
   instance, nilpotent generator `artinianEps ^ 2 = 0`, and asymptotic nilpotent truncation of
   quadratic condensate terms `c₁² Ω` and `c₁² W` to Laplace equations.

## Main declarations

* `Papers.«arxiv-2605.06379».TensorStateSpace`,
  `Papers.«arxiv-2605.06379».tensorLeibnizDeriv`,
  `Papers.«arxiv-2605.06379».tensorState_eq_zero_iff_coeff_eq_zero`
* `Papers.«arxiv-2605.06379».EllipticRing`, `Papers.«arxiv-2605.06379».ellipticDeriv`,
  `Papers.«arxiv-2605.06379».ellipticCubicBifurcation_eq`,
  `Papers.«arxiv-2605.06379».ellipticEvalHom`,
  `Papers.«arxiv-2605.06379».ellipticWaveProfile`,
  `Papers.«arxiv-2605.06379».deriv_deriv_ellipticWaveProfile_eq`,
  `Papers.«arxiv-2605.06379».deriv_sq_ellipticWaveProfile_eq`
* `Papers.«arxiv-2605.06379».ArtinianTruncRing`, `Papers.«arxiv-2605.06379».artinianEps`,
  `Papers.«arxiv-2605.06379».artinianEps_sq`,
  `Papers.«arxiv-2605.06379».artinianTrunc_branchC_eq`

## Source correspondence

`Ring-Method-v4.tex` (`arXiv:2605.06379v1`):

* Section II.A (`\label{sec:method}`): `TensorStateSpace`, `tensorLeibnizDeriv`,
  `tensorState_eq_zero_iff_coeff_eq_zero`.
* Section III.B–C (`\label{sec:color_waves}`): `EllipticRing`, `ellipticDeriv`,
  `ellipticCubicBifurcation_eq`, `ellipticEvalHom`, `ellipticWaveProfile`.
* Section IV.C (`\label{sec:static_flux_tubes}`): `ArtinianTruncRing`, `artinianEps`,
  `artinianTrunc_branchC_eq`, `artinianTrunc_repairedBranchC_eq`.
* Section V.B.2 (`\label{sec:su3_dynamics}`) & Section VI.B (`\label{sec:discussion}`):
  `ellipticWaveProfile 1 A`, `intervalIntegral_ellipticWaveProfile_eq_zero`,
  `zero_lt_intervalIntegral_sq_ellipticWaveProfile`.
-/

public section

namespace Papers.arxiv_2605_06379

open MeasureTheory
open scoped TensorProduct

/-! ### Formal tensor product space and algebraic coefficient matching -/

/-- Formal tensor product state space `V_form = A ⊗_K (U ⊗_K g)`. -/
abbrev TensorStateSpace (K A U g : Type*)
    [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup U] [Module K U] [AddCommGroup g] [Module K g] : Type _ :=
  A ⊗[K] (U ⊗[K] g)

/-- Spacetime Leibniz derivation `∂(a ⊗ f ⊗ T) = (∂_A a) ⊗ f ⊗ T + a ⊗ (∂_U f) ⊗ T` on
`A ⊗_K (U ⊗_K g)`. -/
noncomputable def tensorLeibnizDeriv {K A U g : Type*}
    [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup U] [Module K U] [AddCommGroup g] [Module K g]
    (dA : A →ₗ[K] A) (dU : U →ₗ[K] U) :
    TensorStateSpace K A U g →ₗ[K] TensorStateSpace K A U g :=
  TensorProduct.map dA LinearMap.id +
    TensorProduct.map LinearMap.id (TensorProduct.map dU LinearMap.id)

/-- Definitional formula for `tensorLeibnizDeriv`. -/
theorem tensorLeibnizDeriv_def {K A U g : Type*}
    [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup U] [Module K U] [AddCommGroup g] [Module K g]
    (dA : A →ₗ[K] A) (dU : U →ₗ[K] U) :
    tensorLeibnizDeriv dA dU =
      TensorProduct.map dA (LinearMap.id : (U ⊗[K] g) →ₗ[K] (U ⊗[K] g)) +
        TensorProduct.map (LinearMap.id : A →ₗ[K] A)
          (TensorProduct.map dU (LinearMap.id : g →ₗ[K] g)) := by
  unfold tensorLeibnizDeriv; rfl

@[simp]
theorem tensorLeibnizDeriv_tmul {K A U g : Type*}
    [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup U] [Module K U] [AddCommGroup g] [Module K g]
    (dA : A →ₗ[K] A) (dU : U →ₗ[K] U) (a : A) (f : U) (T : g) :
    tensorLeibnizDeriv dA dU (a ⊗ₜ[K] (f ⊗ₜ[K] T)) =
      (dA a) ⊗ₜ[K] (f ⊗ₜ[K] T) + a ⊗ₜ[K] ((dU f) ⊗ₜ[K] T) := by
  simp [tensorLeibnizDeriv_def]

private lemma exists_coord_functional {K V ι : Type*} [Field K] [DecidableEq ι]
    [AddCommGroup V] [Module K V] {v : ι → V} (hv : LinearIndependent K v) (i : ι) :
    ∃ φ : V →ₗ[K] K, ∀ j : ι, φ (v j) = if i = j then 1 else 0 := by
  let S : Submodule K V := Submodule.span K (Set.range v)
  let b : Module.Basis ι K S := Module.Basis.span hv
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord i)
  refine ⟨φ, fun j ↦ ?_⟩
  have h1 : φ (v j) = b.coord i ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩ :=
    DFunLike.congr_fun hφ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  rw [h1]
  have hb : (⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩ : S) = b j :=
    (Module.Basis.span_apply hv j).symm
  rw [hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-- Algebraic coefficient matching: over a field `K`, expanding a tensor state over linearly
independent bases `{f_α}` of `U` and `{T_k}` of `g` vanishes if and only if every coefficient
`P α k ∈ A` vanishes. -/
theorem tensorState_eq_zero_iff_coeff_eq_zero {K A U g ι κ : Type*} [Field K]
    [AddCommGroup A] [Module K A]
    [AddCommGroup U] [Module K U] [AddCommGroup g] [Module K g]
    {f : ι → U} (hf : LinearIndependent K f)
    {T : κ → g} (hT : LinearIndependent K T)
    (s₁ : Finset ι) (s₂ : Finset κ) (P : ι → κ → A) :
    (∑ k ∈ s₂, ∑ α ∈ s₁, P α k ⊗ₜ[K] (f α ⊗ₜ[K] T k)) = 0 ↔
      ∀ α ∈ s₁, ∀ k ∈ s₂, P α k = 0 := by
  classical
  constructor
  · intro hsum α hα k hk
    obtain ⟨ψ, hψ⟩ := exists_coord_functional hf α
    obtain ⟨φ, hφ⟩ := exists_coord_functional hT k
    let evalUG : U ⊗[K] g →ₗ[K] K :=
      (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map ψ φ)
    let evalAll : TensorStateSpace K A U g →ₗ[K] A :=
      (TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id evalUG)
    have h0 : evalAll (∑ k' ∈ s₂, ∑ α' ∈ s₁, P α' k' ⊗ₜ[K] (f α' ⊗ₜ[K] T k')) = 0 := by
      rw [hsum, map_zero]
    simp only [map_sum, evalAll, evalUG, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      TensorProduct.rid_tmul, smul_eq_mul, mul_smul] at h0
    have hinner : ∀ k' ∈ s₂,
        (∑ α' ∈ s₁, ψ (f α') • (φ (T k') • P α' k')) =
          if k = k' then P α k else 0 := fun k' _ ↦ by
      rw [hφ k']
      split_ifs with hkk'
      · subst hkk'
        simp_rw [one_smul]
        refine (Finset.sum_eq_single α (fun α' _ hne ↦ ?_) (fun hnot ↦ (hnot hα).elim)).trans
          (by simp [hψ α])
        simp [hψ α', hne.symm]
      · simp_rw [zero_smul, smul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq] at h0
    simpa [hk] using h0
  · intro hzero
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    rw [hzero α hα k hk, TensorProduct.zero_tmul]

/-! ### Elliptic quotient ring and algebraic derivation -/

/-- Defining polynomial `Y² + (lam / 2) X⁴ - E0` in `ℝ[X, Y]` (`X = X 0`, `Y = X 1`). -/
noncomputable def ellipticRelPoly (lam E0 : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.C (lam / 2) * MvPolynomial.X 0 ^ 4 - MvPolynomial.C E0

/-- Definitional formula for `ellipticRelPoly`. -/
theorem ellipticRelPoly_def (lam E0 : ℝ) :
    ellipticRelPoly lam E0 =
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C (lam / 2) * MvPolynomial.X 0 ^ 4 -
        MvPolynomial.C E0 := by
  rw [ellipticRelPoly]

/-- Elliptic ideal `⟨Y² + (lam / 2) X⁴ - E0⟩` in `ℝ[X, Y]`. -/
noncomputable def ellipticIdeal (lam E0 : ℝ) : Ideal (MvPolynomial (Fin 2) ℝ) :=
  Ideal.span {ellipticRelPoly lam E0}

/-- Definitional formula for `ellipticIdeal`. -/
theorem ellipticIdeal_def (lam E0 : ℝ) :
    ellipticIdeal lam E0 = Ideal.span {ellipticRelPoly lam E0} := by
  rw [ellipticIdeal]

/-- Elliptic quotient parameter ring `R_ellip(lam, E0) = ℝ[X, Y] / ⟨Y² + (lam / 2) X⁴ - E0⟩`. -/
abbrev EllipticRing (lam E0 : ℝ) : Type :=
  MvPolynomial (Fin 2) ℝ ⧸ ellipticIdeal lam E0

/-- Canonical amplitude generator `f` (image of `X`) in `EllipticRing lam E0`. -/
noncomputable def ellipticF (lam E0 : ℝ) : EllipticRing lam E0 :=
  Ideal.Quotient.mk (ellipticIdeal lam E0) (MvPolynomial.X 0)

/-- Canonical derivative generator `f'` (image of `Y`) in `EllipticRing lam E0`. -/
noncomputable def ellipticDF (lam E0 : ℝ) : EllipticRing lam E0 :=
  Ideal.Quotient.mk (ellipticIdeal lam E0) (MvPolynomial.X 1)

/-- Definitional formula for `ellipticF`. -/
theorem ellipticF_def (lam E0 : ℝ) :
    ellipticF lam E0 = Ideal.Quotient.mk (ellipticIdeal lam E0) (MvPolynomial.X 0) := by
  rw [ellipticF]

/-- Definitional formula for `ellipticDF`. -/
theorem ellipticDF_def (lam E0 : ℝ) :
    ellipticDF lam E0 = Ideal.Quotient.mk (ellipticIdeal lam E0) (MvPolynomial.X 1) := by
  rw [ellipticDF]

/-- Fundamental elliptic first-integral identity `(f')² + (lam / 2) f⁴ = E0` in
`EllipticRing lam E0`. -/
@[simp]
theorem ellipticRule_eq (lam E0 : ℝ) :
    ellipticDF lam E0 ^ 2 + (lam / 2) • ellipticF lam E0 ^ 4 =
      algebraMap ℝ (EllipticRing lam E0) E0 := by
  rw [ellipticDF_def, ellipticF_def, Algebra.smul_def]
  have hmk : ∀ r : ℝ, algebraMap ℝ (EllipticRing lam E0) r =
      Ideal.Quotient.mk (ellipticIdeal lam E0) (MvPolynomial.C r) := fun _ ↦ rfl
  rw [hmk (lam / 2), hmk E0, ← map_pow, ← map_pow, ← map_mul, ← map_add,
    ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ellipticIdeal_def]
  exact Ideal.subset_span rfl

private noncomputable def ellipticPolyDeriv (lam : ℝ) :
    Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) :=
  (MvPolynomial.X (R := ℝ) (1 : Fin 2)) • MvPolynomial.pderiv (R := ℝ) (0 : Fin 2) +
    (MvPolynomial.C (-lam) * MvPolynomial.X (R := ℝ) (0 : Fin 2) ^ 3) •
      MvPolynomial.pderiv (R := ℝ) (1 : Fin 2)

private lemma ellipticPolyDeriv_rel (lam E0 : ℝ) :
    ellipticPolyDeriv lam (ellipticRelPoly lam E0) = 0 := by
  have hC : (MvPolynomial.C (-lam) : MvPolynomial (Fin 2) ℝ) =
      -(2 * MvPolynomial.C (lam / 2)) := by
    rw [show -lam = -(2 * (lam / 2)) by ring, map_neg, map_mul, map_ofNat]
  simp only [ellipticPolyDeriv, ellipticRelPoly_def, hC, map_sub, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, MvPolynomial.pderiv_C, add_apply, smul_apply,
    MvPolynomial.pderiv_X, smul_eq_mul]
  norm_num
  ring

private lemma ellipticPolyDeriv_mem_ideal (lam E0 : ℝ) {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ ellipticIdeal lam E0) :
    ellipticPolyDeriv lam p ∈ ellipticIdeal lam E0 := by
  rw [ellipticIdeal_def, Ideal.mem_span_singleton] at hp ⊢
  rcases hp with ⟨q, rfl⟩
  rw [Derivation.leibniz, ellipticPolyDeriv_rel, smul_zero, add_zero]
  exact ⟨ellipticPolyDeriv lam q, by rw [smul_eq_mul]⟩

/-- Well-defined algebraic derivation `D : EllipticRing lam E0 → EllipticRing lam E0` induced
by `D(X) = Y` and `D(Y) = -lam X³`. -/
noncomputable def ellipticDeriv (lam E0 : ℝ) :
    Derivation ℝ (EllipticRing lam E0) (EllipticRing lam E0) :=
  let Isub : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
    (ellipticIdeal lam E0).restrictScalars ℝ
  let mkAlg : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] EllipticRing lam E0 :=
    Ideal.Quotient.mkₐ ℝ (ellipticIdeal lam E0)
  let baseLin : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] EllipticRing lam E0 :=
    mkAlg.toLinearMap.comp (ellipticPolyDeriv lam).toLinearMap
  have hker : Isub ≤ LinearMap.ker baseLin := fun p hp ↦ by
    rw [LinearMap.mem_ker]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (ellipticPolyDeriv_mem_ideal lam E0 hp)
  { toLinearMap := Isub.liftQ baseLin hker
    map_one_eq_zero' := by
      change Isub.liftQ baseLin hker (Submodule.Quotient.mk 1) = 0
      rw [Submodule.liftQ_apply]
      simp [baseLin, mkAlg]
    leibniz' := fun a b ↦ by
      refine Submodule.Quotient.induction_on Isub a fun p ↦
        Submodule.Quotient.induction_on Isub b fun q ↦ ?_
      change Isub.liftQ baseLin hker (Submodule.Quotient.mk (p * q)) =
        Ideal.Quotient.mk (ellipticIdeal lam E0) p •
          Isub.liftQ baseLin hker (Submodule.Quotient.mk q) +
        Ideal.Quotient.mk (ellipticIdeal lam E0) q •
          Isub.liftQ baseLin hker (Submodule.Quotient.mk p)
      rw [Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]
      simp only [baseLin, mkAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Derivation.coeFn_coe, Derivation.leibniz,
        smul_eq_mul, map_add, map_mul] }

@[simp]
theorem ellipticDeriv_F (lam E0 : ℝ) :
    ellipticDeriv lam E0 (ellipticF lam E0) = ellipticDF lam E0 := by
  rw [ellipticF_def, ellipticDF_def, ellipticDeriv]
  change Submodule.liftQ _ _ _ (Submodule.Quotient.mk (MvPolynomial.X 0)) = _
  rw [Submodule.liftQ_apply]
  simp [ellipticPolyDeriv]

@[simp]
theorem ellipticDeriv_DF (lam E0 : ℝ) :
    ellipticDeriv lam E0 (ellipticDF lam E0) = -(lam • ellipticF lam E0 ^ 3) := by
  rw [ellipticDF_def, ellipticF_def, ellipticDeriv]
  change Submodule.liftQ _ _ _ (Submodule.Quotient.mk (MvPolynomial.X 1)) = _
  rw [Submodule.liftQ_apply]
  simp [ellipticPolyDeriv, Algebra.smul_def]
  rfl

/-- Second-order algebraic derivation rule `D²(f) = -lam f³` in `EllipticRing lam E0`. -/
theorem ellipticDeriv_sq_F (lam E0 : ℝ) :
    ellipticDeriv lam E0 (ellipticDeriv lam E0 (ellipticF lam E0)) =
      -(lam • ellipticF lam E0 ^ 3) := by
  rw [ellipticDeriv_F, ellipticDeriv_DF]

/-- Cubic ray reduction in `EllipticRing lam E0`: `a D²(f) + b f³ = (b - a * lam) f³`. -/
theorem ellipticCubicBifurcation_eq (lam E0 a b : ℝ) :
    a • ellipticDeriv lam E0 (ellipticDeriv lam E0 (ellipticF lam E0)) +
      b • ellipticF lam E0 ^ 3 = (b - a * lam) • ellipticF lam E0 ^ 3 := by
  rw [ellipticDeriv_sq_F, smul_neg, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  ring

/-- Evaluation ring homomorphism `EllipticRing lam E0 →+* ℝ` along any pair `(x, y)` on the
elliptic curve `y² + (lam / 2) x⁴ = E0`. -/
noncomputable def ellipticEvalHom (lam E0 x y : ℝ)
    (hxy : y ^ 2 + (lam / 2) * x ^ 4 = E0) :
    EllipticRing lam E0 →+* ℝ :=
  Ideal.Quotient.lift (ellipticIdeal lam E0)
    (MvPolynomial.eval ![x, y])
    (fun p hp ↦ by
      rw [ellipticIdeal_def, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [map_mul, ellipticRelPoly_def, map_sub, map_add, map_pow,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_C]
      rw [hxy, sub_self, zero_mul])

@[simp]
theorem ellipticEvalHom_F (lam E0 x y : ℝ) (hxy : y ^ 2 + (lam / 2) * x ^ 4 = E0) :
    ellipticEvalHom lam E0 x y hxy (ellipticF lam E0) = x := by
  rw [ellipticF_def, ellipticEvalHom, Ideal.Quotient.lift_mk]
  simp

@[simp]
theorem ellipticEvalHom_DF (lam E0 x y : ℝ) (hxy : y ^ 2 + (lam / 2) * x ^ 4 = E0) :
    ellipticEvalHom lam E0 x y hxy (ellipticDF lam E0) = y := by
  rw [ellipticDF_def, ellipticEvalHom, Ideal.Quotient.lift_mk]
  simp

/-! ### Exact analytical Jacobi elliptic realization `f(v) = A cn(λ^{1/2} A v, 1 / √2)` -/

/-- Lemniscate Jacobi elliptic modulus `k = 1 / √2`. -/
noncomputable def lemniscateModulus : ℝ := 1 / Real.sqrt 2

/-- Definitional formula for `lemniscateModulus`. -/
theorem lemniscateModulus_def : lemniscateModulus = 1 / Real.sqrt 2 := by
  rw [lemniscateModulus]

/-- Square of the lemniscate modulus: `(1 / √2)² = 1 / 2`. -/
@[simp]
theorem lemniscateModulus_sq : lemniscateModulus ^ 2 = 1 / 2 := by
  rw [lemniscateModulus_def, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma lemniscateModulus_sq_lt_one : lemniscateModulus ^ 2 < 1 := by
  rw [lemniscateModulus_sq]; norm_num

/-- Exact Jacobi elliptic wave envelope `f(v) = A cn(√lam * A * v, 1 / √2)`. -/
noncomputable def ellipticWaveProfile (lam A v : ℝ) : ℝ :=
  A * TauCeti.Real.jacobiCn lemniscateModulus (Real.sqrt lam * A * v)

/-- Definitional formula for `ellipticWaveProfile`. -/
theorem ellipticWaveProfile_def (lam A v : ℝ) :
    ellipticWaveProfile lam A v =
      A * TauCeti.Real.jacobiCn lemniscateModulus (Real.sqrt lam * A * v) := by
  rw [ellipticWaveProfile]

@[simp]
theorem ellipticWaveProfile_zero (lam A : ℝ) : ellipticWaveProfile lam A 0 = A := by
  simp [ellipticWaveProfile_def, TauCeti.Real.jacobiCn_zero]

/-- Pointwise derivative formula for `ellipticWaveProfile`. -/
theorem hasDerivAt_ellipticWaveProfile (lam A v : ℝ) :
    HasDerivAt (ellipticWaveProfile lam A)
      (-(Real.sqrt lam * A ^ 2) *
        TauCeti.Real.jacobiSn lemniscateModulus (Real.sqrt lam * A * v) *
        TauCeti.Real.jacobiDn lemniscateModulus (Real.sqrt lam * A * v)) v := by
  rw [show ellipticWaveProfile lam A =
    fun t ↦ A * TauCeti.Real.jacobiCn lemniscateModulus (Real.sqrt lam * A * t) from
    funext (ellipticWaveProfile_def lam A)]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * A * t) (Real.sqrt lam * A) v := by
    simpa using (hasDerivAt_id v).const_mul (Real.sqrt lam * A)
  have hcn := (TauCeti.Real.hasDerivAt_jacobiCn lemniscateModulus_sq_lt_one
    (Real.sqrt lam * A * v)).comp v hlin
  refine (hcn.const_mul A).congr_deriv ?_
  ring

/-- Explicit first derivative of `ellipticWaveProfile`. -/
theorem deriv_ellipticWaveProfile_eq (lam A v : ℝ) :
    deriv (ellipticWaveProfile lam A) v =
      -(Real.sqrt lam * A ^ 2) *
        TauCeti.Real.jacobiSn lemniscateModulus (Real.sqrt lam * A * v) *
        TauCeti.Real.jacobiDn lemniscateModulus (Real.sqrt lam * A * v) :=
  (hasDerivAt_ellipticWaveProfile lam A v).deriv

/-- Differentiability of `ellipticWaveProfile lam A` on `ℝ`. -/
theorem differentiable_ellipticWaveProfile (lam A : ℝ) :
    Differentiable ℝ (ellipticWaveProfile lam A) :=
  fun v ↦ (hasDerivAt_ellipticWaveProfile lam A v).differentiableAt

/-- Continuity of `ellipticWaveProfile lam A` on `ℝ`. -/
theorem continuous_ellipticWaveProfile (lam A : ℝ) :
    Continuous (ellipticWaveProfile lam A) :=
  (differentiable_ellipticWaveProfile lam A).continuous

/-- Pointwise derivative of `deriv (ellipticWaveProfile lam A)` on `ℝ`. -/
theorem hasDerivAt_deriv_ellipticWaveProfile {lam : ℝ} (hlam : 0 ≤ lam) (A v : ℝ) :
    HasDerivAt (deriv (ellipticWaveProfile lam A))
      (-lam * ellipticWaveProfile lam A v ^ 3) v := by
  rw [funext (deriv_ellipticWaveProfile_eq lam A)]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * A * t) (Real.sqrt lam * A) v := by
    simpa using (hasDerivAt_id v).const_mul (Real.sqrt lam * A)
  have hsn := (TauCeti.Real.hasDerivAt_jacobiSn lemniscateModulus_sq_lt_one
    (Real.sqrt lam * A * v)).comp v hlin
  have hdn := (TauCeti.Real.hasDerivAt_jacobiDn lemniscateModulus_sq_lt_one
    (Real.sqrt lam * A * v)).comp v hlin
  refine ((hsn.const_mul (-(Real.sqrt lam * A ^ 2))).mul hdn).congr_deriv ?_
  rw [ellipticWaveProfile_def]
  set u := Real.sqrt lam * A * v
  have hsn_cn := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq lemniscateModulus u
  have hdn_sq := TauCeti.Real.jacobiDn_sq lemniscateModulus_sq_lt_one.le u
  rw [lemniscateModulus_sq] at hdn_sq ⊢
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  have hdn_sub : TauCeti.Real.jacobiDn lemniscateModulus u ^ 2 -
      (1 / 2 : ℝ) * TauCeti.Real.jacobiSn lemniscateModulus u ^ 2 =
      TauCeti.Real.jacobiCn lemniscateModulus u ^ 2 := by linarith
  calc -(Real.sqrt lam * A ^ 2) *
        (TauCeti.Real.jacobiCn lemniscateModulus u *
          TauCeti.Real.jacobiDn lemniscateModulus u * (Real.sqrt lam * A)) *
        TauCeti.Real.jacobiDn lemniscateModulus u +
      -(Real.sqrt lam * A ^ 2) * TauCeti.Real.jacobiSn lemniscateModulus u *
        (-(1 / 2) * TauCeti.Real.jacobiSn lemniscateModulus u *
          TauCeti.Real.jacobiCn lemniscateModulus u * (Real.sqrt lam * A))
      = -(Real.sqrt lam ^ 2) * A ^ 3 * TauCeti.Real.jacobiCn lemniscateModulus u *
          (TauCeti.Real.jacobiDn lemniscateModulus u ^ 2 -
            (1 / 2 : ℝ) * TauCeti.Real.jacobiSn lemniscateModulus u ^ 2) := by ring
    _ = -lam * (A * TauCeti.Real.jacobiCn lemniscateModulus u) ^ 3 := by
      rw [hsq, hdn_sub]; ring

/-- Differentiability of `deriv (ellipticWaveProfile lam A)` when `0 ≤ lam`. -/
theorem differentiable_deriv_ellipticWaveProfile {lam : ℝ} (hlam : 0 ≤ lam) (A : ℝ) :
    Differentiable ℝ (deriv (ellipticWaveProfile lam A)) :=
  fun v ↦ (hasDerivAt_deriv_ellipticWaveProfile hlam A v).differentiableAt

/-- Exact second-order cubic ODE `f''(v) = -lam * f(v)³` satisfied by `ellipticWaveProfile`. -/
theorem deriv_deriv_ellipticWaveProfile_eq {lam : ℝ} (hlam : 0 ≤ lam) (A v : ℝ) :
    deriv (deriv (ellipticWaveProfile lam A)) v = -lam * ellipticWaveProfile lam A v ^ 3 :=
  (hasDerivAt_deriv_ellipticWaveProfile hlam A v).deriv

/-- First-integral identity `(f'(v))² + (lam / 2) f(v)⁴ = (lam / 2) A⁴` for
`ellipticWaveProfile`. -/
theorem deriv_sq_ellipticWaveProfile_eq {lam : ℝ} (hlam : 0 ≤ lam) (A v : ℝ) :
    deriv (ellipticWaveProfile lam A) v ^ 2 +
      (lam / 2) * ellipticWaveProfile lam A v ^ 4 = (lam / 2) * A ^ 4 := by
  set u := Real.sqrt lam * A * v
  have hsn_cn := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq lemniscateModulus u
  have hdn := TauCeti.Real.jacobiDn_sq lemniscateModulus_sq_lt_one.le u
  rw [lemniscateModulus_sq] at hdn
  rw [deriv_ellipticWaveProfile_eq, ellipticWaveProfile_def]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  calc (-(Real.sqrt lam * A ^ 2) * TauCeti.Real.jacobiSn lemniscateModulus u *
          TauCeti.Real.jacobiDn lemniscateModulus u) ^ 2 +
        (lam / 2) * (A * TauCeti.Real.jacobiCn lemniscateModulus u) ^ 4
      = Real.sqrt lam ^ 2 * A ^ 4 * TauCeti.Real.jacobiSn lemniscateModulus u ^ 2 *
          TauCeti.Real.jacobiDn lemniscateModulus u ^ 2 +
        (lam / 2) * A ^ 4 * TauCeti.Real.jacobiCn lemniscateModulus u ^ 4 := by ring
    _ = lam * A ^ 4 * (1 - TauCeti.Real.jacobiCn lemniscateModulus u ^ 2) *
          (1 - (1 / 2 : ℝ) * (1 - TauCeti.Real.jacobiCn lemniscateModulus u ^ 2)) +
        (lam / 2) * A ^ 4 * TauCeti.Real.jacobiCn lemniscateModulus u ^ 4 := by
      rw [hsq, hdn, show TauCeti.Real.jacobiSn lemniscateModulus u ^ 2 =
        1 - TauCeti.Real.jacobiCn lemniscateModulus u ^ 2 by linarith]
    _ = (lam / 2) * A ^ 4 := by ring

/-- Fundamental period `T = 4 K(1/√2) / (√lam * A)` of `ellipticWaveProfile lam A`. -/
noncomputable def ellipticWavePeriod (lam A : ℝ) : ℝ :=
  4 * TauCeti.Real.legendreK lemniscateModulus / (Real.sqrt lam * A)

/-- Definitional formula for `ellipticWavePeriod`. -/
theorem ellipticWavePeriod_def (lam A : ℝ) :
    ellipticWavePeriod lam A =
      4 * TauCeti.Real.legendreK lemniscateModulus / (Real.sqrt lam * A) := by
  rw [ellipticWavePeriod]

/-- Positivity of `ellipticWavePeriod lam A` when `lam > 0` and `A > 0`. -/
theorem ellipticWavePeriod_pos {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) :
    0 < ellipticWavePeriod lam A := by
  rw [ellipticWavePeriod_def]
  have hK : 0 < TauCeti.Real.legendreK lemniscateModulus :=
    TauCeti.Real.legendreK_pos lemniscateModulus_sq_lt_one
  positivity

/-- Antiperiodicity `f(v + T / 2) = -f(v)` of `ellipticWaveProfile`. -/
theorem antiperiodic_ellipticWaveProfile {lam A : ℝ} (hlam : 0 < lam) (hA : A ≠ 0) :
    Function.Antiperiodic (ellipticWaveProfile lam A) (ellipticWavePeriod lam A / 2) := by
  intro v
  rw [ellipticWaveProfile_def, ellipticWaveProfile_def, ellipticWavePeriod_def]
  have hne : Real.sqrt lam * A ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.mpr hlam) hA
  have harg : Real.sqrt lam * A * (v + 4 * TauCeti.Real.legendreK lemniscateModulus /
      (Real.sqrt lam * A) / 2) =
      Real.sqrt lam * A * v + 2 * TauCeti.Real.legendreK lemniscateModulus := by
    field_simp [hne]; ring
  rw [harg, TauCeti.Real.jacobiCn_antiperiodic lemniscateModulus_sq_lt_one, mul_neg]

/-- Periodicity `f(v + T) = f(v)` of `ellipticWaveProfile`. -/
theorem periodic_ellipticWaveProfile {lam A : ℝ} (hlam : 0 < lam) (hA : A ≠ 0) :
    Function.Periodic (ellipticWaveProfile lam A) (ellipticWavePeriod lam A) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
    (antiperiodic_ellipticWaveProfile hlam hA).periodic

/-- Quarter-period zero `f(T / 4) = 0` of `ellipticWaveProfile`. -/
theorem ellipticWaveProfile_quarterPeriod {lam A : ℝ} (hlam : 0 < lam) (hA : A ≠ 0) :
    ellipticWaveProfile lam A (ellipticWavePeriod lam A / 4) = 0 := by
  rw [ellipticWaveProfile_def, ellipticWavePeriod_def]
  have hne : Real.sqrt lam * A ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.mpr hlam) hA
  have harg : Real.sqrt lam * A *
      (4 * TauCeti.Real.legendreK lemniscateModulus / (Real.sqrt lam * A) / 4) =
      TauCeti.Real.legendreK lemniscateModulus := by
    field_simp [hne]
  rw [harg, TauCeti.Real.jacobiCn_legendreK lemniscateModulus_sq_lt_one, mul_zero]

/-- Zero period integral `∫_0^T f(v) dv = 0` of the exact Jacobi elliptic wave profile. -/
theorem intervalIntegral_ellipticWaveProfile_eq_zero {lam A : ℝ} (hlam : 0 < lam) (hA : A ≠ 0) :
    ∫ v in (0 : ℝ)..ellipticWavePeriod lam A, ellipticWaveProfile lam A v = 0 := by
  set h := ellipticWavePeriod lam A / 2
  have hcont : Continuous (ellipticWaveProfile lam A) := continuous_ellipticWaveProfile lam A
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 h)
    (hcont.intervalIntegrable (μ := volume) h (ellipticWavePeriod lam A))
  have h2 : ellipticWavePeriod lam A = h + h := by ring
  have hshift : (∫ v in h..(h + h), ellipticWaveProfile lam A v) =
      -(∫ v in (0 : ℝ)..h, ellipticWaveProfile lam A v) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun v ↦ ellipticWaveProfile lam A v) h (a := 0) (b := h)
    rw [zero_add] at hcomp
    rw [← hcomp]
    have hanti : (fun v ↦ ellipticWaveProfile lam A (v + h)) =
        fun v ↦ -ellipticWaveProfile lam A v :=
      funext (antiperiodic_ellipticWaveProfile hlam hA)
    rw [hanti, intervalIntegral.integral_neg]
  rw [← hsplit, h2, hshift, add_neg_cancel]

/-- Zero period integral `∫_0^T f'(v) dv = 0` of the derivative of `ellipticWaveProfile`. -/
theorem intervalIntegral_deriv_ellipticWaveProfile_eq_zero {lam A : ℝ}
    (hlam : 0 < lam) (hA : A ≠ 0) :
    ∫ v in (0 : ℝ)..ellipticWavePeriod lam A, deriv (ellipticWaveProfile lam A) v = 0 := by
  have hdiff : ∀ x ∈ Set.uIcc 0 (ellipticWavePeriod lam A),
      HasDerivAt (ellipticWaveProfile lam A) (deriv (ellipticWaveProfile lam A) x) x :=
    fun x _ ↦ (hasDerivAt_ellipticWaveProfile lam A x).congr_deriv
      (deriv_ellipticWaveProfile_eq lam A x).symm
  have hint : IntervalIntegrable (deriv (ellipticWaveProfile lam A)) volume
      0 (ellipticWavePeriod lam A) :=
    (differentiable_deriv_ellipticWaveProfile hlam.le A).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint]
  have hper := periodic_ellipticWaveProfile hlam hA 0
  rw [zero_add] at hper
  rw [hper, sub_self]

/-- Strictly positive `L²` period integral `0 < ∫_0^T f(v)² dv` for non-zero amplitude. -/
theorem zero_lt_intervalIntegral_sq_ellipticWaveProfile {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) :
    0 < ∫ v in (0 : ℝ)..ellipticWavePeriod lam A, ellipticWaveProfile lam A v ^ 2 := by
  have hT : 0 < ellipticWavePeriod lam A := ellipticWavePeriod_pos hlam hA
  have hcont : Continuous (fun v ↦ ellipticWaveProfile lam A v ^ 2) :=
    (continuous_ellipticWaveProfile lam A).pow 2
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun v ↦ sq_nonneg _)
    (hcont.intervalIntegrable (μ := volume) _ _)]
  refine ⟨hT, ?_⟩
  have h0 : 0 < ellipticWaveProfile lam A 0 ^ 2 := by
    rw [ellipticWaveProfile_zero]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (ellipticWaveProfile lam A 0 ^ 2 / 2) (by linarith)
  set r := min (δ / 2) (ellipticWavePeriod lam A)
  have hr_pos : 0 < r := lt_min (by linarith) hT
  have hsub : Set.Ioo 0 r ⊆ Function.support (fun v ↦ ellipticWaveProfile lam A v ^ 2) ∩
      Set.Ioc 0 (ellipticWavePeriod lam A) := by
    intro x hx
    refine ⟨?_, hx.1, le_trans hx.2.le (min_le_right _ _)⟩
    rw [Function.mem_support]
    have hdist : dist x 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hx.1]
      exact lt_of_lt_of_le hx.2 (le_trans (min_le_left _ _) (by linarith))
    have hnear := hδ hdist
    rw [Real.dist_eq] at hnear
    have hlow := (abs_lt.mp hnear).1
    linarith
  have hvol : 0 < volume (Set.Ioo 0 r) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr_pos)
  exact lt_of_lt_of_le hvol (measure_mono hsub)

/-! ### Artinian quotient ring for asymptotic truncation -/

/-- Nilpotent ideal `⟨X²⟩` in `ℝ[X]`. -/
noncomputable def artinianIdeal : Ideal (Polynomial ℝ) :=
  Ideal.span {Polynomial.X ^ 2}

/-- Definitional formula for `artinianIdeal`. -/
theorem artinianIdeal_def :
    artinianIdeal = Ideal.span {Polynomial.X ^ 2} := by
  rw [artinianIdeal]

/-- Artinian quotient ring `R_Art = ℝ[X] / ⟨X²⟩` used for asymptotic truncation of `c₁² = 0`. -/
abbrev ArtinianTruncRing : Type :=
  Polynomial ℝ ⧸ artinianIdeal

/-- `ArtinianTruncRing` is a genuine Artinian ring. -/
instance instIsArtinianRingArtinianTruncRing : IsArtinianRing ArtinianTruncRing := by
  have hne : (Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  let pb : PowerBasis ℝ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℝ)) :=
    AdjoinRoot.powerBasis hne
  have hfin : Module.Finite ℝ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℝ)) := pb.finite
  exact IsArtinianRing.of_finite ℝ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℝ))

/-- Nilpotent generator `ε = X mod ⟨X²⟩` in `ArtinianTruncRing`. -/
noncomputable def artinianEps : ArtinianTruncRing :=
  Ideal.Quotient.mk artinianIdeal Polynomial.X

/-- Definitional formula for `artinianEps`. -/
theorem artinianEps_def :
    artinianEps = Ideal.Quotient.mk artinianIdeal Polynomial.X := by
  rw [artinianEps]

/-- Nilpotency relation `ε² = 0` in `ArtinianTruncRing`. -/
@[simp]
theorem artinianEps_sq : artinianEps ^ 2 = 0 := by
  rw [artinianEps_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, artinianIdeal_def]
  exact Ideal.subset_span rfl

/-- Asymptotic truncation in `ArtinianTruncRing` (printed sign convention `+ c₁² Ω`): replacing
`c₁` by `c₁ * ε` annihilates `c₁² Ω` and `c₁² W` identically, reducing both longitudinal operators
to Laplace equations. -/
theorem artinianTrunc_branchC_eq (lapOmega lapW Omega W c1 : ArtinianTruncRing) :
    (lapOmega + (c1 * artinianEps) ^ 2 * Omega = 0 ∧
      lapW - (c1 * artinianEps) ^ 2 * W = 0) ↔
      (lapOmega = 0 ∧ lapW = 0) := by
  rw [mul_pow, artinianEps_sq, mul_zero, zero_mul, zero_mul, add_zero, sub_zero]

/-- Asymptotic truncation in `ArtinianTruncRing` (repaired Yang-Mills sign convention `- c₁² Ω`):
replacing `c₁` by `c₁ * ε` likewise truncates both longitudinal operators to Laplace equations. -/
theorem artinianTrunc_repairedBranchC_eq (lapOmega lapW Omega W c1 : ArtinianTruncRing) :
    (lapOmega - (c1 * artinianEps) ^ 2 * Omega = 0 ∧
      lapW - (c1 * artinianEps) ^ 2 * W = 0) ↔
      (lapOmega = 0 ∧ lapW = 0) := by
  rw [mul_pow, artinianEps_sq, mul_zero, zero_mul, zero_mul, sub_zero, sub_zero]

end Papers.arxiv_2605_06379
