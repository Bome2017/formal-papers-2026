module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Pseudospin Isometry and Product-State QAOA Reduction

This module provides the pseudospin-to-$k$-qubit isometric embedding used in Appendix A of
Kunal Marwaha, *"The QAOA on the ring of disagrees"* (`arXiv:2606.29562`, `main.tex` L853–870):

- Given $k$ pairwise-commuting Hermitian pseudospin pairs `(pX m, pZ m)` on `Qubits n` satisfying
  $X_m Z_m = -Z_m X_m$, $Z_m^2 = X_m^2$, and $X_m \ket{+}^{\otimes n} = \ket{+}^{\otimes n}$,
  the vectors `v s = (∏_{s m = true} Z_m) |+⟩^{⊗ n}` are orthonormal and span an invariant
  $2^k$-dimensional subspace isometric to `Qubits k`.
- If $H_M$ and $H_C$ act on this subspace as $c_M I + 2 \sum_{m=1}^k X_m$ and
  $k I - \sum_{m=1}^k (\cos \theta_m \, X_m + \sin \theta_m \, Z_m)$, then for every depth $p$ and
  angles $(\vec{\gamma}, \vec{\beta})$,
  $$\bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}} =
    k - \sum_{m=1}^k \bra{\chi(\theta_m)} h_c(\theta_m) \ket{\chi(\theta_m)}$$
  with $\tilde{\gamma}_j = -\gamma_j$ and $\tilde{\beta}_j = 2 \beta_j$.
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Function Matrix NormedSpace
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Product states and single-site operator exponentials on `Qubits k` -/

/-- Tensor product state $\bigotimes_{m=1}^k \ket{u_m}$ in `Cslib.Quantum.Qubits k`. -/
noncomputable def prodQubitState {k : ℕ} (u : Fin k → EuclideanSpace ℂ Bool) :
    Cslib.Quantum.Qubits k :=
  WithLp.toLp 2 fun x : Fin k → Bool ↦ ∏ m : Fin k, (u m).ofLp (x m)

theorem prodQubitState_ofLp {k : ℕ} (u : Fin k → EuclideanSpace ℂ Bool) (x : Fin k → Bool) :
    (prodQubitState u).ofLp x = ∏ m : Fin k, (u m).ofLp (x m) := by
  rfl

theorem plusState_eq_prodQubitState (k : ℕ) :
    plusState k = prodQubitState (fun _ : Fin k ↦ oneQubitPlus) := by
  ext x
  rw [plusState_ofLp, prodQubitState_ofLp]
  simp only [oneQubitPlus_ofLp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- Action of a single-site matrix `siteOp m M` on a product state updates factor `m`. -/
theorem siteOp_prodQubitState {k : ℕ} (m : Fin k) (M : Matrix Bool Bool ℂ)
    (u : Fin k → EuclideanSpace ℂ Bool) :
    (siteOp m M).toEuclideanLin (prodQubitState u) =
      prodQubitState (Function.update u m (M.toEuclideanLin (u m))) := by
  ext y
  change (siteOp m M *ᵥ (prodQubitState u).ofLp) y = _
  rw [Matrix.mulVec, dotProduct, prodQubitState_ofLp]
  have hsub :
      ∑ x : Fin k → Bool, siteOp m M y x * (prodQubitState u).ofLp x =
        ∑ x ∈ ({Function.update y m false, Function.update y m true} : Finset (Fin k → Bool)),
          siteOp m M y x * (prodQubitState u).ofLp x := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro x _ hx
    rw [siteOp_apply]
    by_cases hcond : ∀ j : Fin k, j ≠ m → y j = x j
    · exfalso
      apply hx
      have hxeq : x = Function.update y m (x m) := by
        funext j
        by_cases hj : j = m
        · rw [hj, Function.update_self]
        · rw [Function.update_of_ne hj]; exact (hcond j hj).symm
      rw [Finset.mem_insert, Finset.mem_singleton]
      cases hb : x m
      · left; rw [← hb]; exact hxeq
      · right; rw [← hb]; exact hxeq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]
  rw [hsub]
  have hne : Function.update y m false ≠ Function.update y m true := by
    intro h; have := congr_fun h m; simp at this
  rw [Finset.sum_pair hne, prodQubitState_ofLp, prodQubitState_ofLp]
  have hf : ∀ j : Fin k, j ≠ m → y j = Function.update y m false j := fun j hj ↦ by
    rw [Function.update_of_ne hj]
  have ht : ∀ j : Fin k, j ≠ m → y j = Function.update y m true j := fun j hj ↦ by
    rw [Function.update_of_ne hj]
  rw [siteOp_apply, ite_eq_left_of_eq_true _ _ (eq_true hf), Function.update_self,
    siteOp_apply, ite_eq_left_of_eq_true _ _ (eq_true ht), Function.update_self]
  have hsplit : ∀ (v : Fin k → EuclideanSpace ℂ Bool) (z : Fin k → Bool),
      ∏ j : Fin k, (v j).ofLp (z j) =
        (v m).ofLp (z m) * ∏ j ∈ Finset.univ.erase m, (v j).ofLp (z j) := fun v z ↦
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (v j).ofLp (z j)) (Finset.mem_univ m)).symm
  rw [hsplit u (Function.update y m false), hsplit u (Function.update y m true),
    hsplit (Function.update u m (M.toEuclideanLin (u m))) y]
  simp only [Function.update_self]
  have hrest_f :
      ∏ j ∈ Finset.univ.erase m, (u j).ofLp (Function.update y m false j) =
        ∏ j ∈ Finset.univ.erase m, (u j).ofLp (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hrest_t :
      ∏ j ∈ Finset.univ.erase m, (u j).ofLp (Function.update y m true j) =
        ∏ j ∈ Finset.univ.erase m, (u j).ofLp (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hrest_u :
      ∏ j ∈ Finset.univ.erase m, (Function.update u m (M.toEuclideanLin (u m)) j).ofLp (y j) =
        ∏ j ∈ Finset.univ.erase m, (u j).ofLp (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest_f, hrest_t, hrest_u]
  change M (y m) false * ((u m).ofLp false * _) + M (y m) true * ((u m).ofLp true * _) =
    (M *ᵥ (u m).ofLp) (y m) * _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_bool]
  ring

/-- Inner product of two product states factors as the product of single-qubit inner products. -/
theorem inner_prodQubitState {k : ℕ} (u v : Fin k → EuclideanSpace ℂ Bool) :
    ⟪prodQubitState u, prodQubitState v⟫_ℂ = ∏ m : Fin k, ⟪u m, v m⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  have hterm : ∀ x : Fin k → Bool,
      (prodQubitState v).ofLp x * star ((prodQubitState u).ofLp x) =
        ∏ m : Fin k, ((v m).ofLp (x m) * star ((u m).ofLp (x m))) := by
    intro x
    rw [prodQubitState_ofLp, prodQubitState_ofLp, star_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun m b ↦ (v m).ofLp b * star ((u m).ofLp b))]
  apply Finset.prod_congr rfl
  intro m _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]

/-- Expectation of `siteOp m M` on a normalized product state equals the single-qubit expectation
on factor `m`. -/
theorem inner_prodQubitState_siteOp {k : ℕ} (m : Fin k) (M : Matrix Bool Bool ℂ)
    (u : Fin k → EuclideanSpace ℂ Bool) (hu : ∀ j : Fin k, ‖u j‖ = 1) :
    ⟪prodQubitState u, (siteOp m M).toEuclideanLin (prodQubitState u)⟫_ℂ =
      ⟪u m, M.toEuclideanLin (u m)⟫_ℂ := by
  rw [siteOp_prodQubitState, inner_prodQubitState]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
  have hones : ∏ j ∈ Finset.univ.erase m,
      ⟪u j, Function.update u m (M.toEuclideanLin (u m)) j⟫_ℂ = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), inner_self_eq_norm_sq_to_K, hu j]
    simp
  rw [hones, mul_one]

/-- Matrix exponential commutes with `siteOp m`: `exp (siteOp m A) = siteOp m (exp A)`. -/
theorem exp_siteOp {k : ℕ} (m : Fin k) (A : Matrix Bool Bool ℂ) :
    NormedSpace.exp (siteOp m A) = siteOp m (NormedSpace.exp A) := by
  have hpow : ∀ r : ℕ, (siteOp m A) ^ r = siteOp m (A ^ r) := by
    intro r
    induction r with
    | zero => simp [siteOp_one]
    | succ r ih => rw [pow_succ, pow_succ, ih, siteOp_mul_same]
  open scoped Matrix.Norms.Operator in
  exact
    (by
      have hL : HasSum (fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • (siteOp m A) ^ r)
          (NormedSpace.exp (siteOp m A)) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (siteOp m A)
      have hA : HasSum (fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • A ^ r)
          (NormedSpace.exp A) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
      let L : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
        { toFun := siteOp m
          map_add' := siteOp_add m
          map_smul' := fun c X ↦ by simp [siteOp_smul] }
      have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
      have hR : HasSum (fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • (siteOp m A) ^ r)
          (siteOp m (NormedSpace.exp A)) := by
        have h1 := hA.map L.toAddMonoidHom hcont
        have hfun : (⇑L.toAddMonoidHom ∘ fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • A ^ r) =
            (fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • (siteOp m A) ^ r) := by
          funext r
          change siteOp m ((Nat.factorial r : ℂ)⁻¹ • A ^ r) =
            (Nat.factorial r : ℂ)⁻¹ • (siteOp m A) ^ r
          rw [siteOp_smul, hpow r]
        rw [hfun] at h1
        exact h1
      exact hL.unique hR)

/-- Action of `exp (∑ m, siteOp m (A m))` on a product state evolves each factor independently. -/
theorem exp_sum_siteOp_prodQubitState {k : ℕ} (A : Fin k → Matrix Bool Bool ℂ)
    (u : Fin k → EuclideanSpace ℂ Bool) :
    (NormedSpace.exp (∑ m : Fin k, siteOp m (A m))).toEuclideanLin (prodQubitState u) =
      prodQubitState fun m ↦ (NormedSpace.exp (A m)).toEuclideanLin (u m) := by
  have hcomm : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (Commute on fun m ↦ siteOp m (A m)) := by
    intro i _ j _ hij
    exact commute_siteOp_of_ne hij (A i) (A j)
  rw [Matrix.exp_sum_of_commute Finset.univ (fun m ↦ siteOp m (A m)) hcomm]
  have hstep : ∀ (S : Finset (Fin k))
      (hS : (S : Set (Fin k)).Pairwise (Commute on fun m ↦ NormedSpace.exp (siteOp m (A m)))),
      (S.noncommProd (fun m ↦ NormedSpace.exp (siteOp m (A m))) hS).toEuclideanLin
          (prodQubitState u) =
        prodQubitState fun m ↦ if m ∈ S then (NormedSpace.exp (A m)).toEuclideanLin (u m)
          else u m := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.noncommProd_empty, toEuclideanLin_one_apply]
      simp
    | @insert m T hm ih =>
      intro hS
      have hT : (T : Set (Fin k)).Pairwise (Commute on fun j ↦ NormedSpace.exp (siteOp j (A j))) :=
        fun i hi j hj hij ↦ hS (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hm, toEuclideanLin_mul_apply, ih hT,
        exp_siteOp, siteOp_prodQubitState]
      congr 1
      funext j
      by_cases hjm : j = m
      · subst hjm
        simp [Function.update_self, hm]
      · rw [Function.update_of_ne hjm]
        simp [hjm]
  exact (hstep Finset.univ _).trans (by simp)

/-! ### 2. $X$-basis completeness on `Qubits k` and pseudospin isometry -/

private lemma pairwise_commute_of_pairwise {ι : Type*} [Fintype ι] {k : ℕ}
    (pZ : Fin k → Matrix ι ι ℂ)
    (hcomm : Pairwise fun i j ↦ Commute (pZ i) (pZ j)) (S : Finset (Fin k)) :
    (S : Set (Fin k)).Pairwise (Commute on pZ) :=
  fun _ _ _ _ hij ↦ hcomm hij

/-- Ordered product `∏_{m : s m = true} pZ m` of pairwise-commuting matrices `pZ`. -/
noncomputable def subsetProd {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (pZ : Fin k → Matrix ι ι ℂ)
    (hcomm : Pairwise fun i j ↦ Commute (pZ i) (pZ j))
    (s : Fin k → Bool) : Matrix ι ι ℂ :=
  (Finset.univ.filter fun m : Fin k ↦ s m = true).noncommProd pZ
    (pairwise_commute_of_pairwise pZ hcomm _)

private lemma subsetProd_false {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (pZ : Fin k → Matrix ι ι ℂ)
    (hcomm : Pairwise fun i j ↦ Commute (pZ i) (pZ j)) :
    subsetProd pZ hcomm (fun _ ↦ false) = 1 := by
  have hemp : (Finset.univ.filter fun m : Fin k ↦ (false : Bool) = true) = ∅ := by
    ext m; simp
  rw [subsetProd]
  have h1 : (Finset.univ.filter fun m : Fin k ↦ (false : Bool) = true).noncommProd pZ
      (pairwise_commute_of_pairwise pZ hcomm _) =
      (∅ : Finset (Fin k)).noncommProd pZ (pairwise_commute_of_pairwise pZ hcomm ∅) := by
    congr 1
  rw [h1]
  exact Finset.noncommProd_empty _ _

/-- If `A` commutes with every `pZ m`, then `A` commutes with `subsetProd pZ hcomm s`. -/
theorem commute_subsetProd_right {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (pZ : Fin k → Matrix ι ι ℂ)
    (hcomm : Pairwise fun i j ↦ Commute (pZ i) (pZ j))
    (A : Matrix ι ι ℂ) (hA : ∀ m : Fin k, Commute A (pZ m)) (s : Fin k → Bool) :
    Commute A (subsetProd pZ hcomm s) := by
  classical
  rw [subsetProd]
  suffices h : ∀ (S : Finset (Fin k)) (hS : (S : Set (Fin k)).Pairwise (Commute on pZ)),
      Commute A (S.noncommProd pZ hS) from h _ _
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.noncommProd_empty]; exact Commute.one_right _
  | @insert j T hj ih =>
    intro hS
    have hT : (T : Set (Fin k)).Pairwise (Commute on pZ) :=
      fun a ha b hb hab ↦ hS (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj]
    exact Commute.mul_right (hA j) (ih hT)

private lemma subsetProd_mul_self_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (pZ : Fin k → Matrix ι ι ℂ)
    (hcomm : Pairwise fun i j ↦ Commute (pZ i) (pZ j))
    (m : Fin k) (S : Finset (Fin k))
    (hS : (S : Set (Fin k)).Pairwise (Commute on pZ)) :
    Commute (pZ m) (S.noncommProd pZ hS) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]; exact Commute.one_right _
  | @insert j T hj ih =>
    have hT : (T : Set (Fin k)).Pairwise (Commute on pZ) :=
      fun a ha b hb hab ↦ hS (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj]
    refine Commute.mul_right ?_ (ih hT)
    by_cases hmj : m = j
    · rw [hmj]; exact Commute.refl _
    · exact hcomm hmj

private lemma subsetProd_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (pZ : Fin k → Matrix ι ι ℂ)
    (hH : ∀ m : Fin k, (pZ m).IsHermitian)
    (hcomm : Pairwise fun i j ↦ Commute (pZ i) (pZ j))
    (s : Fin k → Bool) :
    (subsetProd pZ hcomm s)ᴴ = subsetProd pZ hcomm s := by
  classical
  suffices h : ∀ (S : Finset (Fin k)) (hS : (S : Set (Fin k)).Pairwise (Commute on pZ)),
      (S.noncommProd pZ hS)ᴴ = S.noncommProd pZ hS from h _ _
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.noncommProd_empty, Matrix.conjTranspose_one]
  | @insert j T hj ih =>
    intro hS
    have hT : (T : Set (Fin k)).Pairwise (Commute on pZ) :=
      fun a ha b hb hab ↦ hS (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, Matrix.conjTranspose_mul, (hH j).eq, ih hT]
    exact (subsetProd_mul_self_comm pZ hcomm j T hT).symm.eq

private lemma sitePauliZ_pairwise_comm (k : ℕ) :
    Pairwise fun i j : Fin k ↦ Commute (sitePauliZ i) (sitePauliZ j) := by
  intro i j hij
  rw [sitePauliZ_eq, sitePauliZ_eq]
  exact commute_siteOp_of_ne hij _ _

/-- The $k$-qubit $X$-eigenbasis vector $\ket{s}_X = (\prod_{s_m = 1} Z_m) \ket{+}^{\otimes k}$. -/
noncomputable def xBasisKet {k : ℕ} (s : Fin k → Bool) : Cslib.Quantum.Qubits k :=
  (subsetProd sitePauliZ (sitePauliZ_pairwise_comm k) s).toEuclideanLin (plusState k)

private lemma xBasisKet_ofLp {k : ℕ} (s x : Fin k → Bool) :
    (xBasisKet s).ofLp x =
      ((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ∏ m : Fin k, (if s m && x m then (-1 : ℂ) else 1) := by
  have hprod_S : ∀ (S : Finset (Fin k))
      (hS : (S : Set (Fin k)).Pairwise (Commute on sitePauliZ)),
      ((S.noncommProd sitePauliZ hS).toEuclideanLin (plusState k)).ofLp x =
        ((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ∏ m ∈ S, (if x m then (-1 : ℂ) else 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.noncommProd_empty, toEuclideanLin_one_apply, plusState_ofLp, Finset.prod_empty,
        mul_one]
    | @insert m T hm ih =>
      intro hS
      have hT : (T : Set (Fin k)).Pairwise (Commute on sitePauliZ) :=
        fun a ha b hb hab ↦ hS (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hm, toEuclideanLin_mul_apply]
      change (sitePauliZ m *ᵥ ((T.noncommProd sitePauliZ hT).toEuclideanLin (plusState k)).ofLp) x =
        _
      rw [sitePauliZ_mulVec, ih hT, Finset.prod_insert hm]
      ring
  rw [xBasisKet, subsetProd, hprod_S]
  congr 1
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro m _
  cases s m <;> cases x m <;> simp

/-- Walsh–Hadamard completeness of `xBasisKet` on `Cslib.Quantum.Qubits k`:
every vector `ψ` equals `∑ s, ⟪xBasisKet s, ψ⟫_ℂ • xBasisKet s`. -/
theorem sum_inner_xBasisKet {k : ℕ} (ψ : Cslib.Quantum.Qubits k) :
    ∑ s : Fin k → Bool, ⟪xBasisKet s, ψ⟫_ℂ • xBasisKet s = ψ := by
  ext y
  have hof : ∀ (S : Finset (Fin k → Bool)) (f : (Fin k → Bool) → Cslib.Quantum.Qubits k),
      (∑ s ∈ S, f s).ofLp y = ∑ s ∈ S, (f s).ofLp y := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, WithLp.ofLp_add, Pi.add_apply, ih]
  rw [hof]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hinner : ∀ s : Fin k → Bool,
      ⟪xBasisKet s, ψ⟫_ℂ = ∑ x : Fin k → Bool, ψ.ofLp x * star ((xBasisKet s).ofLp x) := by
    intro s; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [Pi.star_apply]
  simp_rw [hinner, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ x : Fin k → Bool,
      ∑ s : Fin k → Bool, ψ.ofLp x * star ((xBasisKet s).ofLp x) * (xBasisKet s).ofLp y =
        if x = y then ψ.ofLp y else 0 := by
    intro x
    have hcoeff : ∀ s : Fin k → Bool,
        ψ.ofLp x * star ((xBasisKet s).ofLp x) * (xBasisKet s).ofLp y =
          (ψ.ofLp x * ((2 : ℂ) ^ k)⁻¹) *
            ∏ m : Fin k, (if s m then (if x m = y m then (1 : ℂ) else -1) else 1) := by
      intro s
      rw [xBasisKet_ofLp s x, xBasisKet_ofLp s y, star_mul, star_inv₀, star_pow, star_prod,
        Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ((Real.sqrt 2 : ℂ) ^ k)⁻¹ = ((2 : ℂ) ^ k)⁻¹ := by
        rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        push_cast; rfl
      have hprod :
          (∏ m : Fin k, (starRingEnd ℂ) (if s m && x m then (-1 : ℂ) else 1)) *
            (∏ m : Fin k, (if s m && y m then (-1 : ℂ) else 1)) =
          ∏ m : Fin k, (if s m then (if x m = y m then (1 : ℂ) else -1) else 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro m _
        cases s m <;> cases x m <;> cases y m <;> simp
      calc
        ψ.ofLp x * ((∏ m : Fin k, (starRingEnd ℂ) (if s m && x m then (-1 : ℂ) else 1)) *
            ((Real.sqrt 2 : ℂ) ^ k)⁻¹) *
            (((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ∏ m : Fin k, (if s m && y m then (-1 : ℂ) else 1))
          = ψ.ofLp x * (((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ((Real.sqrt 2 : ℂ) ^ k)⁻¹) *
              ((∏ m : Fin k, (starRingEnd ℂ) (if s m && x m then (-1 : ℂ) else 1)) *
                (∏ m : Fin k, (if s m && y m then (-1 : ℂ) else 1))) := by ring
        _ = (ψ.ofLp x * ((2 : ℂ) ^ k)⁻¹) *
              ∏ m : Fin k, (if s m then (if x m = y m then (1 : ℂ) else -1) else 1) := by
            rw [hsq, hprod]
    simp_rw [hcoeff, ← Finset.mul_sum]
    rw [← Fintype.prod_sum
      (fun (m : Fin k) (b : Bool) ↦ if b = true then (if x m = y m then (1 : ℂ) else -1) else 1)]
    have hprod_eval :
        ∏ m : Fin k, ∑ b : Bool, (if b = true then (if x m = y m then (1 : ℂ) else -1) else 1) =
          if x = y then (2 : ℂ) ^ k else 0 := by
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        trans (∏ _m : Fin k, (2 : ℂ))
        · apply Finset.prod_congr rfl; intro m _; rw [Fintype.sum_bool]; norm_num
        · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        have hex : ∃ m : Fin k, x m ≠ y m := by
          by_contra hall
          push Not at hall
          exact hxy (funext hall)
        obtain ⟨m0, hm0⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ m0)
        rw [Fintype.sum_bool, ite_eq_right_of_eq_false _ _ (eq_false hm0)]
        norm_num
    rw [hprod_eval]
    split_ifs with hxy
    · subst hxy
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0)), mul_one]
    · rw [mul_zero]
  simp_rw [hterm]
  simp

/-- Abstract pseudospin reduction theorem: if `pX, pZ` form $k$ commuting pseudospin pairs on
`Qubits n` satisfying the Pauli relations on `plusState n` and realizing `mixerHamiltonian n` and
`costHamiltonian n` on the $2^k$-dimensional span of `v s = (∏_{s m} pZ m) |+⟩^{⊗ n}`, then
`qaoaCostExpectation n p γ β = k - ∑ m, oneQubitExpectation p (θ m) (-γ) (2 * β)`. -/
theorem qaoaCostExpectation_eq_oneQubit_sum_of_pseudospins {n k : ℕ}
    (pX pZ : Fin k → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (θ : Fin k → ℝ) (cM : ℂ)
    (hXH : ∀ m, (pX m).IsHermitian)
    (hZH : ∀ m, (pZ m).IsHermitian)
    (hXZ : Pairwise fun i j ↦ Commute (pX i) (pZ j))
    (hZZ : Pairwise fun i j ↦ Commute (pZ i) (pZ j))
    (hanti : ∀ m, pX m * pZ m = -(pZ m * pX m))
    (hsq : ∀ m, pZ m * pZ m = pX m * pX m)
    (hplus : ∀ m, (pX m).toEuclideanLin (plusState n) = plusState n)
    (hHM : ∀ s : Fin k → Bool,
      (mixerHamiltonian n).toEuclideanLin ((subsetProd pZ hZZ s).toEuclideanLin (plusState n)) =
        (cM • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (2 : ℂ) • ∑ m : Fin k, pX m).toEuclideanLin
          ((subsetProd pZ hZZ s).toEuclideanLin (plusState n)))
    (hHC : ∀ s : Fin k → Bool,
      (costHamiltonian n).toEuclideanLin ((subsetProd pZ hZZ s).toEuclideanLin (plusState n)) =
        ((k : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          ∑ m : Fin k, ((Real.cos (θ m) : ℂ) • pX m +
            (Real.sin (θ m) : ℂ) • pZ m)).toEuclideanLin
          ((subsetProd pZ hZZ s).toEuclideanLin (plusState n)))
    (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaCostExpectation n p γ β =
      (k : ℝ) - ∑ m : Fin k, oneQubitExpectation p (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j) := by
  let v : (Fin k → Bool) → Cslib.Quantum.Qubits n := fun s ↦
    (subsetProd pZ hZZ s).toEuclideanLin (plusState n)
  -- Step 1: Action of pX m and pZ m on v s.
  have hX_comm_S : ∀ (m : Fin k) (S : Finset (Fin k))
      (hS : (S : Set (Fin k)).Pairwise (Commute on pZ)),
      pX m * S.noncommProd pZ hS =
        (if m ∈ S then (-1 : ℂ) else 1) • (S.noncommProd pZ hS * pX m) := by
    intro m S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp [Finset.noncommProd_empty]
    | @insert j T hj ih =>
      intro hS
      have hT : (T : Set (Fin k)).Pairwise (Commute on pZ) :=
        fun a ha b hb hab ↦ hS (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj]
      by_cases hmj : m = j
      · subst hmj
        have hnot : m ∉ T := hj
        have hstep := ih hT
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), one_smul] at hstep
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_insert_self m T)), neg_smul, one_smul,
          ← Matrix.mul_assoc, hanti m, neg_mul, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc]
      · have hcomm_mj := (hXZ hmj).eq
        have hstep := ih hT
        have hiff : (m ∈ insert j T) ↔ (m ∈ T) := by simp [hmj]
        simp only [hiff]
        rw [← Matrix.mul_assoc, hcomm_mj, Matrix.mul_assoc, hstep, Matrix.mul_smul,
          Matrix.mul_assoc]
  have hpX_v : ∀ (m : Fin k) (s : Fin k → Bool),
      (pX m).toEuclideanLin (v s) = (if s m then (-1 : ℂ) else 1) • v s := by
    intro m s
    dsimp only [v]
    rw [← toEuclideanLin_mul_apply, subsetProd, hX_comm_S m, map_smul, LinearMap.smul_apply,
      toEuclideanLin_mul_apply, hplus m]
    have hmem : (m ∈ Finset.univ.filter fun j : Fin k ↦ s j = true) ↔ s m = true := by simp
    simp [hmem]
  have hpZ_sq_v : ∀ (m : Fin k) (s : Fin k → Bool),
      (pZ m * pZ m).toEuclideanLin (v s) = v s := by
    intro m s
    rw [hsq m, toEuclideanLin_mul_apply, hpX_v m s, map_smul, hpX_v m s, smul_smul]
    cases s m <;> simp
  have hpZ_v : ∀ (m : Fin k) (s : Fin k → Bool),
      (pZ m).toEuclideanLin (v s) = v (Function.update s m (!s m)) := by
    intro m s
    let S := Finset.univ.filter fun j : Fin k ↦ s j = true
    let S' := Finset.univ.filter fun j : Fin k ↦ Function.update s m (!s m) j = true
    by_cases hsm : s m = true
    · have hmS : m ∈ S := by simp [S, hsm]
      have hS_eq : S = insert m S' := by
        ext j
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hjm : j = m
        · subst hjm; simp [hsm]
        · simp [hjm]
      have hmS' : m ∉ S' := by simp [S', hsm]
      have hT : (S' : Set (Fin k)).Pairwise (Commute on pZ) := fun _ _ _ _ hab ↦ hZZ hab
      dsimp only [v]
      rw [subsetProd, subsetProd]
      change (pZ m).toEuclideanLin ((S.noncommProd pZ _).toEuclideanLin (plusState n)) =
        (S'.noncommProd pZ hT).toEuclideanLin (plusState n)
      have hins : S.noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ S) =
          pZ m * S'.noncommProd pZ hT := by
        have h1 : S.noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ S) =
            (insert m S').noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ (insert m S')) := by
          congr 1
        rw [h1]
        exact Finset.noncommProd_insert_of_notMem S' m pZ _ hmS'
      rw [hins, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc]
      have hcomm := (subsetProd_mul_self_comm pZ hZZ m S' hT).eq
      have hcomm2 : (pZ m * pZ m) * S'.noncommProd pZ hT =
          S'.noncommProd pZ hT * (pZ m * pZ m) := by
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
      rw [hcomm2, toEuclideanLin_mul_apply]
      have hsq_plus : (pZ m * pZ m).toEuclideanLin (plusState n) = plusState n := by
        rw [hsq m, toEuclideanLin_mul_apply, hplus m, hplus m]
      rw [hsq_plus]
    · have hsmf : s m = false := Bool.eq_false_iff.mpr hsm
      have hmS : m ∉ S := by simp [S, hsmf]
      have hS'_eq : S' = insert m S := by
        ext j
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hjm : j = m
        · subst hjm; simp [hsmf]
        · simp [hjm]
      have hT : (S : Set (Fin k)).Pairwise (Commute on pZ) := fun _ _ _ _ hab ↦ hZZ hab
      dsimp only [v]
      rw [subsetProd, subsetProd]
      change (pZ m).toEuclideanLin ((S.noncommProd pZ hT).toEuclideanLin (plusState n)) =
        (S'.noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ S')).toEuclideanLin (plusState n)
      have hins : S'.noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ S') =
          pZ m * S.noncommProd pZ hT := by
        have h1 : S'.noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ S') =
            (insert m S).noncommProd pZ (pairwise_commute_of_pairwise pZ hZZ (insert m S)) := by
          congr 1
        rw [h1]
        exact Finset.noncommProd_insert_of_notMem S m pZ _ hmS
      rw [hins, toEuclideanLin_mul_apply]
  -- Step 2: Orthonormality of `v s`.
  have hv_ortho : ∀ s t : Fin k → Bool, ⟪v s, v t⟫_ℂ = if s = t then 1 else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hnorm : ∀ (S : Finset (Fin k))
          (hS : (S : Set (Fin k)).Pairwise (Commute on pZ)),
          ⟪(S.noncommProd pZ hS).toEuclideanLin (plusState n),
            (S.noncommProd pZ hS).toEuclideanLin (plusState n)⟫_ℂ = 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.noncommProd_empty, toEuclideanLin_one_apply,
            inner_self_eq_norm_sq_to_K, norm_plusState]
          simp
        | @insert m T hm ih =>
          intro hS
          have hT : (T : Set (Fin k)).Pairwise (Commute on pZ) :=
            fun a ha b hb hab ↦ hS (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hm, toEuclideanLin_mul_apply,
            ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            (hZH m).eq, ← toEuclideanLin_mul_apply]
          have hcomm := (subsetProd_mul_self_comm pZ hZZ m T hT).eq
          have hcomm2 : (pZ m * pZ m) * T.noncommProd pZ hT =
              T.noncommProd pZ hT * (pZ m * pZ m) := by
            rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
          rw [← toEuclideanLin_mul_apply, hcomm2, toEuclideanLin_mul_apply]
          have hsq_plus : (pZ m * pZ m).toEuclideanLin (plusState n) = plusState n := by
            rw [hsq m, toEuclideanLin_mul_apply, hplus m, hplus m]
          rw [hsq_plus]
          exact ih hT
      exact hnorm _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
      have hex : ∃ m : Fin k, s m ≠ t m := by
        by_contra hall; push Not at hall; exact hst (funext hall)
      obtain ⟨m, hm⟩ := hex
      have hsymm : ⟪(pX m).toEuclideanLin (v s), v t⟫_ℂ = ⟪v s, (pX m).toEuclideanLin (v t)⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          (hXH m).eq]
      rw [hpX_v m s, hpX_v m t, inner_smul_left, inner_smul_right] at hsymm
      have hneg : ⟪v s, v t⟫_ℂ = -⟪v s, v t⟫_ℂ := by
        cases hsm : s m <;> cases htm : t m
        · exact (hm (hsm.trans htm.symm)).elim
        · simpa [hsm, htm] using hsymm
        · simpa [hsm, htm] using hsymm.symm
        · exact (hm (hsm.trans htm.symm)).elim
      have h2 : (2 : ℂ) * ⟪v s, v t⟫_ℂ = 0 := by linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 3: Orthonormality of `xBasisKet` (same argument on Qubits k).
  have hx_ortho : ∀ s t : Fin k → Bool, ⟪xBasisKet s, xBasisKet t⟫_ℂ = if s = t then 1 else 0 := by
    intro s t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hterm : ∀ x : Fin k → Bool,
        (xBasisKet t).ofLp x * star ((xBasisKet s).ofLp x) =
          ((2 : ℂ) ^ k)⁻¹ *
            ∏ m : Fin k, (if x m then (if s m = t m then (1 : ℂ) else -1) else 1) := by
      intro x
      rw [xBasisKet_ofLp t x, xBasisKet_ofLp s x, star_mul, star_inv₀, star_pow, star_prod,
        Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ((Real.sqrt 2 : ℂ) ^ k)⁻¹ = ((2 : ℂ) ^ k)⁻¹ := by
        rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        push_cast; rfl
      have hprod :
          (∏ m : Fin k, (if t m && x m then (-1 : ℂ) else 1)) *
            (∏ m : Fin k, (starRingEnd ℂ) (if s m && x m then (-1 : ℂ) else 1)) =
          ∏ m : Fin k, (if x m then (if s m = t m then (1 : ℂ) else -1) else 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro m _
        cases s m <;> cases t m <;> cases x m <;> simp
      calc
        ((Real.sqrt 2 : ℂ) ^ k)⁻¹ * (∏ m : Fin k, (if t m && x m then (-1 : ℂ) else 1)) *
            ((∏ m : Fin k, (starRingEnd ℂ) (if s m && x m then (-1 : ℂ) else 1)) *
              ((Real.sqrt 2 : ℂ) ^ k)⁻¹)
          = (((Real.sqrt 2 : ℂ) ^ k)⁻¹ * ((Real.sqrt 2 : ℂ) ^ k)⁻¹) *
              ((∏ m : Fin k, (if t m && x m then (-1 : ℂ) else 1)) *
                (∏ m : Fin k, (starRingEnd ℂ) (if s m && x m then (-1 : ℂ) else 1))) := by ring
        _ = ((2 : ℂ) ^ k)⁻¹ *
              ∏ m : Fin k, (if x m then (if s m = t m then (1 : ℂ) else -1) else 1) := by
            rw [hsq, hprod]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum
      (fun (m : Fin k) (b : Bool) ↦ if b = true then (if s m = t m then (1 : ℂ) else -1) else 1)]
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hprod2 :
          (∏ m : Fin k, ∑ b : Bool,
            if b = true then (if s m = s m then (1 : ℂ) else -1) else 1) = (2 : ℂ) ^ k := by
        trans (∏ _m : Fin k, (2 : ℂ))
        · apply Finset.prod_congr rfl; intro m _; rw [Fintype.sum_bool]; norm_num
        · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod2]
      exact inv_mul_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
      have hex : ∃ m : Fin k, s m ≠ t m := by
        by_contra hall; push Not at hall; exact hst (funext hall)
      obtain ⟨m0, hm0⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ m0), mul_zero]
      rw [Fintype.sum_bool, ite_eq_right_of_eq_false _ _ (eq_false hm0)]
      norm_num
  -- Step 4: Construct the linear isometry Φ : Qubits k →ₗ[ℂ] Qubits n.
  let Φ : Cslib.Quantum.Qubits k →ₗ[ℂ] Cslib.Quantum.Qubits n :=
    { toFun := fun ψ ↦ ∑ s : Fin k → Bool, ⟪xBasisKet s, ψ⟫_ℂ • v s
      map_add' := fun ψ φ ↦ by
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        simp only [inner_smul_right, smul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hΦ_basis : ∀ s : Fin k → Bool, Φ (xBasisKet s) = v s := by
    intro s
    change ∑ t : Fin k → Bool, ⟪xBasisKet t, xBasisKet s⟫_ℂ • v t = v s
    simp_rw [hx_ortho]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hΦ_iso : ∀ ψ φ : Cslib.Quantum.Qubits k, ⟪Φ ψ, Φ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
    intro ψ φ
    conv_rhs => rw [← sum_inner_xBasisKet ψ, ← sum_inner_xBasisKet φ]
    change ⟪∑ s, ⟪xBasisKet s, ψ⟫_ℂ • v s, ∑ t, ⟪xBasisKet t, φ⟫_ℂ • v t⟫_ℂ =
      ⟪∑ s, ⟪xBasisKet s, ψ⟫_ℂ • xBasisKet s, ∑ t, ⟪xBasisKet t, φ⟫_ℂ • xBasisKet t⟫_ℂ
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hv_ortho, hx_ortho]
  have hΦ_plus : Φ (plusState k) = plusState n := by
    have h0 : xBasisKet (fun _ : Fin k ↦ false) = plusState k := by
      rw [xBasisKet, subsetProd_false, toEuclideanLin_one_apply]
    have hv0 : v (fun _ : Fin k ↦ false) = plusState n := by
      dsimp only [v]; rw [subsetProd_false, toEuclideanLin_one_apply]
    rw [← h0, hΦ_basis, hv0]
  -- Action of sitePauliX and sitePauliZ on xBasisKet.
  have hx_X : ∀ (m : Fin k) (s : Fin k → Bool),
      (sitePauliX m).toEuclideanLin (xBasisKet s) =
        (if s m then (-1 : ℂ) else 1) • xBasisKet s := by
    intro m s
    ext y
    change (sitePauliX m *ᵥ (xBasisKet s).ofLp) y = _
    rw [sitePauliX_mulVec, xBasisKet_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      xBasisKet_ofLp]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hrest :
        ∏ j ∈ Finset.univ.erase m,
            (if s j && Function.update y m (!y m) j then (-1 : ℂ) else 1) =
          ∏ j ∈ Finset.univ.erase m, (if s j && y j then (-1 : ℂ) else 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    cases s m <;> cases y m <;> simp
  have hx_Z : ∀ (m : Fin k) (s : Fin k → Bool),
      (sitePauliZ m).toEuclideanLin (xBasisKet s) = xBasisKet (Function.update s m (!s m)) := by
    intro m s
    ext y
    change (sitePauliZ m *ᵥ (xBasisKet s).ofLp) y = (xBasisKet (Function.update s m (!s m))).ofLp y
    rw [sitePauliZ_mulVec, xBasisKet_ofLp, xBasisKet_ofLp]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hrest :
        ∏ j ∈ Finset.univ.erase m,
            (if Function.update s m (!s m) j && y j then (-1 : ℂ) else 1) =
          ∏ j ∈ Finset.univ.erase m, (if s j && y j then (-1 : ℂ) else 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    cases s m <;> cases y m <;> simp
  have hΦ_intertwine_X : ∀ (m : Fin k) (ψ : Cslib.Quantum.Qubits k),
      (pX m).toEuclideanLin (Φ ψ) = Φ ((sitePauliX m).toEuclideanLin ψ) := by
    intro m ψ
    rw [← sum_inner_xBasisKet ψ]
    simp only [map_sum, map_smul, hΦ_basis, hpX_v, hx_X]
  have hΦ_intertwine_Z : ∀ (m : Fin k) (ψ : Cslib.Quantum.Qubits k),
      (pZ m).toEuclideanLin (Φ ψ) = Φ ((sitePauliZ m).toEuclideanLin ψ) := by
    intro m ψ
    rw [← sum_inner_xBasisKet ψ]
    simp only [map_sum, map_smul, hΦ_basis, hpZ_v, hx_Z]
  -- Intertwining of mixerHamiltonian and costHamiltonian.
  let BM : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    cM • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) + (2 : ℂ) • ∑ m : Fin k, sitePauliX m
  let BC : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    (k : ℂ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) -
      ∑ m : Fin k, siteOp m (oneQubitCost (θ m))
  have hΦ_HM : ∀ ψ : Cslib.Quantum.Qubits k,
      (mixerHamiltonian n).toEuclideanLin (Φ ψ) = Φ (BM.toEuclideanLin ψ) := by
    intro ψ
    conv_lhs => rw [← sum_inner_xBasisKet ψ]
    conv_rhs => rw [← sum_inner_xBasisKet ψ]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    rw [hΦ_basis, hHM s]
    dsimp only [BM]
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, toEuclideanLin_one_apply, hΦ_basis]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro m _
    change (pX m).toEuclideanLin (v s) = _
    rw [← hΦ_basis s, hΦ_intertwine_X]
  have hΦ_HC : ∀ ψ : Cslib.Quantum.Qubits k,
      (costHamiltonian n).toEuclideanLin (Φ ψ) = Φ (BC.toEuclideanLin ψ) := by
    intro ψ
    conv_lhs => rw [← sum_inner_xBasisKet ψ]
    conv_rhs => rw [← sum_inner_xBasisKet ψ]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    rw [hΦ_basis, hHC s]
    dsimp only [BC]
    simp only [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, toEuclideanLin_one_apply, hΦ_basis]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply]
    change (Real.cos (θ m) : ℂ) • (pX m).toEuclideanLin (v s) +
        (Real.sin (θ m) : ℂ) • (pZ m).toEuclideanLin (v s) = _
    rw [oneQubitCost_eq, siteOp_add, siteOp_smul, siteOp_smul, ← sitePauliX_eq, ← sitePauliZ_eq,
      map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_add, map_smul, map_smul, ← hΦ_basis s, hΦ_intertwine_X, hΦ_intertwine_Z]
  -- General exponential intertwining lemma for Φ.
  have hΦ_exp : ∀ (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (B : Matrix (Fin k → Bool) (Fin k → Bool) ℂ),
      (∀ ψ, A.toEuclideanLin (Φ ψ) = Φ (B.toEuclideanLin ψ)) →
      ∀ ψ, (NormedSpace.exp A).toEuclideanLin (Φ ψ) = Φ ((NormedSpace.exp B).toEuclideanLin ψ) := by
    intro A B hAB ψ
    have hpow : ∀ r : ℕ, (A ^ r).toEuclideanLin (Φ ψ) = Φ ((B ^ r).toEuclideanLin ψ) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', pow_succ', toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ih, hAB]
    open scoped Matrix.Norms.Operator in
    exact
      (by
        have hA : HasSum (fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • A ^ r) (NormedSpace.exp A) :=
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
        have hB : HasSum (fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • B ^ r) (NormedSpace.exp B) :=
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B
        let evalA : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Cslib.Quantum.Qubits n :=
          { toFun := fun M ↦ M.toEuclideanLin (Φ ψ)
            map_add' := fun X Y ↦ by simp
            map_smul' := fun c X ↦ by simp }
        let evalB : Matrix (Fin k → Bool) (Fin k → Bool) ℂ →ₗ[ℂ] Cslib.Quantum.Qubits n :=
          { toFun := fun M ↦ Φ (M.toEuclideanLin ψ)
            map_add' := fun X Y ↦ by simp
            map_smul' := fun c X ↦ by simp }
        have hsum1 := hA.map evalA.toAddMonoidHom (LinearMap.continuous_of_finiteDimensional evalA)
        have hsum2 := hB.map evalB.toAddMonoidHom (LinearMap.continuous_of_finiteDimensional evalB)
        have hEq :
            (⇑evalA.toAddMonoidHom ∘ fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • A ^ r) =
              (⇑evalB.toAddMonoidHom ∘ fun r : ℕ ↦ ((Nat.factorial r : ℂ)⁻¹) • B ^ r) := by
          funext r
          change (((Nat.factorial r : ℂ)⁻¹) • A ^ r).toEuclideanLin (Φ ψ) =
            Φ ((((Nat.factorial r : ℂ)⁻¹) • B ^ r).toEuclideanLin ψ)
          rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow r]
        rw [hEq] at hsum1
        exact hsum1.unique hsum2)
  -- Step 5: Track QAOA state evolution on product states up to a unit global phase.
  have hstate :
      ∃ phase : ℂ, ‖phase‖ = 1 ∧
        qaoaState n p γ β =
          phase • Φ (prodQubitState fun m ↦
            oneQubitQaoaState p (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)) := by
    induction p with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      rw [one_smul, qaoaState_eq, qaoaUnitary_zero, toEuclideanLin_one_apply, ← hΦ_plus,
        plusState_eq_prodQubitState]
      congr 2
      funext m
      rw [oneQubitQaoaState_eq, oneQubitQaoaUnitary_zero, toEuclideanLin_one_apply]
    | succ p ih =>
      obtain ⟨phase, hph, hst⟩ := ih (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)
      let γL := γ (Fin.last p)
      let βL := β (Fin.last p)
      let uPrev : Fin k → EuclideanSpace ℂ Bool := fun m ↦
        oneQubitQaoaState p (θ m) (fun j ↦ -γ j.castSucc) (fun j ↦ 2 * β j.castSucc)
      -- Split exp(-i βL BM) and exp(-i γL BC) into scalar phase * product of siteOps.
      have hcommBM : Commute ((-Complex.I * (βL : ℂ)) • (cM • (1 : Matrix _ _ ℂ)))
          ((-Complex.I * (βL : ℂ)) • ((2 : ℂ) • ∑ m : Fin k, sitePauliX m)) := by
        rw [smul_smul]; exact Commute.smul_left (Commute.one_left _) _
      have hexpBM :
          NormedSpace.exp ((-Complex.I * (βL : ℂ)) • BM) =
            (Complex.exp (-Complex.I * (βL : ℂ) * cM)) •
              NormedSpace.exp (∑ m : Fin k,
                siteOp m ((-Complex.I * ((2 * βL : ℝ) : ℂ)) • Cslib.Quantum.pauliX)) := by
        dsimp only [BM]
        rw [smul_add, Matrix.exp_add_of_commute _ _ hcommBM]
        have hscal : NormedSpace.exp ((-Complex.I * (βL : ℂ)) •
            (cM • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))) =
            Complex.exp (-Complex.I * (βL : ℂ) * cM) • (1 : Matrix _ _ ℂ) := by
          have hdiag :
              (-Complex.I * (βL : ℂ)) • (cM • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) =
              Matrix.diagonal fun _ ↦ -Complex.I * (βL : ℂ) * cM := by
            ext y x
            simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> ring
          rw [hdiag, Matrix.exp_diagonal]
          ext y x
          simp only [Matrix.diagonal_apply, Pi.exp_def, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Complex.exp_eq_exp_ℂ]
          split_ifs <;> simp
        rw [hscal, Matrix.smul_mul, Matrix.one_mul]
        congr 2
        rw [smul_smul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [sitePauliX_eq, ← siteOp_smul]
        congr 1; congr 1; push_cast; ring
      have hcommBC : Commute ((-Complex.I * (γL : ℂ)) • ((k : ℂ) • (1 : Matrix _ _ ℂ)))
          (-((-Complex.I * (γL : ℂ)) • ∑ m : Fin k, siteOp m (oneQubitCost (θ m)))) := by
        rw [smul_smul]; exact Commute.smul_left (Commute.one_left _) _
      have hexpBC :
          NormedSpace.exp ((-Complex.I * (γL : ℂ)) • BC) =
            (Complex.exp (-Complex.I * (γL : ℂ) * (k : ℂ))) •
              NormedSpace.exp (∑ m : Fin k,
                siteOp m ((-Complex.I * ((-γL : ℝ) : ℂ)) • oneQubitCost (θ m))) := by
        dsimp only [BC]
        rw [smul_sub, sub_eq_add_neg, Matrix.exp_add_of_commute _ _ hcommBC]
        have hscal : NormedSpace.exp ((-Complex.I * (γL : ℂ)) •
            ((k : ℂ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))) =
            Complex.exp (-Complex.I * (γL : ℂ) * (k : ℂ)) • (1 : Matrix _ _ ℂ) := by
          have hdiag : (-Complex.I * (γL : ℂ)) •
              ((k : ℂ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) =
              Matrix.diagonal fun _ ↦ -Complex.I * (γL : ℂ) * (k : ℂ) := by
            ext y x
            simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> ring
          rw [hdiag, Matrix.exp_diagonal]
          ext y x
          simp only [Matrix.diagonal_apply, Pi.exp_def, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Complex.exp_eq_exp_ℂ]
          split_ifs <;> simp
        rw [hscal, Matrix.smul_mul, Matrix.one_mul]
        congr 2
        rw [← neg_smul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [← siteOp_smul]
        congr 1; congr 1; push_cast; ring
      -- Wait: cM must be real so that ‖exp(-i βL cM)‖ = 1! Actually we can deduce ‖phase'‖ = 1
      -- directly from ‖qaoaState‖ = 1 and ‖Φ (prodQubitState ...)‖ = 1!!
      let phase' : ℂ := phase * Complex.exp (-Complex.I * (βL : ℂ) * cM) *
        Complex.exp (-Complex.I * (γL : ℂ) * (k : ℂ))
      have hst' :
          qaoaState n (p + 1) γ β =
            phase' • Φ (prodQubitState fun m ↦
              oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)) := by
        rw [qaoaState_eq, qaoaUnitary_succ, toEuclideanLin_mul_apply, ← qaoaState_eq, hst,
          map_smul, qaoaLayer_eq, toEuclideanLin_mul_apply]
        have hC_int := hΦ_exp ((-Complex.I * (γL : ℂ)) • costHamiltonian n)
          ((-Complex.I * (γL : ℂ)) • BC) (fun ψ ↦ by
            simp only [map_smul, LinearMap.smul_apply, hΦ_HC])
        have hM_int := hΦ_exp ((-Complex.I * (βL : ℂ)) • mixerHamiltonian n)
          ((-Complex.I * (βL : ℂ)) • BM) (fun ψ ↦ by
            simp only [map_smul, LinearMap.smul_apply, hΦ_HM])
        rw [hC_int, hM_int, hexpBC, hexpBM]
        simp only [map_smul, LinearMap.smul_apply]
        rw [exp_sum_siteOp_prodQubitState, exp_sum_siteOp_prodQubitState, smul_smul, smul_smul]
        congr 1
        · dsimp only [phase']; ring
        · congr 2
          funext m
          symm
          dsimp only [γL, βL]
          rw [oneQubitQaoaState_eq, oneQubitQaoaUnitary_succ, oneQubitQaoaLayer_eq, pauliRot_eq,
            pauliRot_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← oneQubitQaoaState_eq]
      have hnorm_rhs :
          ‖Φ (prodQubitState fun m ↦
            oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j))‖ = 1 := by
        have hsq1 : ‖Φ (prodQubitState fun m ↦
            oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j))‖ ^ 2 = 1 := by
          have h1 :
              (‖Φ (prodQubitState fun m ↦
                oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j))‖ ^ 2 : ℂ) =
              ⟪Φ (prodQubitState fun m ↦
                oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)),
               Φ (prodQubitState fun m ↦
                oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j))⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]; rfl
          rw [hΦ_iso, inner_prodQubitState] at h1
          have hones :
              ∏ m : Fin k,
                ⟪oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j),
                 oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)⟫_ℂ = 1 := by
            apply Finset.prod_eq_one
            intro m _
            rw [oneQubitQaoaState_eq,
              inner_unitary_mulVec (oneQubitQaoaUnitary_mem_unitary _ _ _ _),
              inner_self_eq_norm_sq_to_K, norm_oneQubitPlus]
            simp
          rw [hones] at h1
          exact_mod_cast h1
        have hnn := norm_nonneg (Φ (prodQubitState fun m ↦
          oneQubitQaoaState (p + 1) (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)))
        nlinarith
      have hph' : ‖phase'‖ = 1 := by
        have h1 := norm_qaoaState n (p + 1) γ β
        rw [hst', norm_smul, hnorm_rhs, mul_one] at h1
        exact h1
      exact ⟨phase', hph', hst'⟩
  -- Step 6: Evaluate expectation value using isometry and product state factorization.
  obtain ⟨phase, hph, hst⟩ := hstate
  let uFin : Fin k → EuclideanSpace ℂ Bool := fun m ↦
    oneQubitQaoaState p (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)
  have hu_norm : ∀ m : Fin k, ‖uFin m‖ = 1 := by
    intro m
    have hsq1 : ‖uFin m‖ ^ 2 = 1 := by
      have h1 : (‖uFin m‖ ^ 2 : ℂ) = ⟪uFin m, uFin m⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      have h2 : ⟪uFin m, uFin m⟫_ℂ = 1 := by
        dsimp only [uFin]
        rw [oneQubitQaoaState_eq, inner_unitary_mulVec (oneQubitQaoaUnitary_mem_unitary _ _ _ _),
          inner_self_eq_norm_sq_to_K, norm_oneQubitPlus]
        simp
      rw [h2] at h1
      exact_mod_cast h1
    have hnn := norm_nonneg (uFin m)
    nlinarith
  have hC_eq :
      ⟪qaoaState n p γ β, (costHamiltonian n).toEuclideanLin (qaoaState n p γ β)⟫_ℂ =
        (k : ℂ) - ∑ m : Fin k,
          ⟪uFin m, (oneQubitCost (θ m)).toEuclideanLin (uFin m)⟫_ℂ := by
    rw [hst, map_smul, inner_smul_left, inner_smul_right, hΦ_HC, hΦ_iso]
    have hph_sq : (starRingEnd ℂ) phase * phase = 1 := by
      rw [Complex.conj_mul', hph]; simp
    have hmul :
        (starRingEnd ℂ) phase *
            (phase * ⟪prodQubitState uFin, BC.toEuclideanLin (prodQubitState uFin)⟫_ℂ) =
        ⟪prodQubitState uFin, BC.toEuclideanLin (prodQubitState uFin)⟫_ℂ := by
      rw [← mul_assoc, hph_sq, one_mul]
    rw [hmul]
    dsimp only [BC]
    rw [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      toEuclideanLin_one_apply, inner_sub_right, inner_smul_right, inner_sum]
    have hprod_norm : ⟪prodQubitState uFin, prodQubitState uFin⟫_ℂ = 1 := by
      rw [inner_prodQubitState]
      apply Finset.prod_eq_one
      intro m _
      rw [inner_self_eq_norm_sq_to_K, hu_norm m]; simp
    rw [hprod_norm, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    exact inner_prodQubitState_siteOp m (oneQubitCost (θ m)) uFin hu_norm
  rw [qaoaCostExpectation_eq, hC_eq, Complex.sub_re, Complex.natCast_re, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact (oneQubitExpectation_eq p (θ m) (fun j ↦ -γ j) (fun j ↦ 2 * β j)).symm

end Papers.arxiv_2606_29562
