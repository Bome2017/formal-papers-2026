module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "The Action of the Lie
   Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs",
   arXiv:2607.13208, https://arxiv.org/abs/2607.13208. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.TensorPower

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Diagonal Lie Algebra Action, Symmetric Group Compatibility, and Colored Graphs

Formalizes Sections 2 and 3 of Leonid
Bedratyuk, *"The Action of the Lie Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored
Johnson Graphs"*, `arXiv:2607.13208`:

1. **General and special linear Lie algebras**: matrix units `E_{ab}`, commutator relation
   `\label{matrix_commutator}`, and Cartan basis elements `H_r = E_{r-1,r-1} - E_{r,r}` of
   `\mathfrak{sl}_n`.
2. **Diagonal Lie action on `(ℂ^n)^{⊗m}`**: `diagLieRep n m` (`\rho_m`), equivalence with the
   differential of `TauCeti.tensorPowerRep ℂ n m`, state-changing operators `\mathcal{E}_{ab}`
   with commutator `\label{tensor_commutator}`, explicit action on word basis vectors, and
   compatibility Lemma with `S_m` (`\pi_m(\sigma) \rho_m(X) = \rho_m(X) \pi_m(\sigma)`).
3. **Colored graphs and weight spaces**: the space of `(n - 1)`-colored graphs on `K_N`,
   tensor-power identification `\label{graph_tensor_identification}`, two-state `\mathfrak{sl}_2`
   triple (`D_+`, `D_-`, `H`), color profiles, weight spaces `\mathcal{C}_\alpha`, and
   raising/lowering transitions
   `\mathcal{E}_{ab} : \mathcal{C}_\alpha \to \mathcal{C}_{\alpha + \varepsilon_a - \varepsilon_b}`.

## Main declarations

- `Papers.arxiv_2607_13208.matrixUnit`, `matrixUnit_commutator`, `slCartan`
- `Papers.arxiv_2607_13208.factorOp`, `diagLieRep`, `diagSlRep`,
  `diagLieRep_eq_differential_tensorPowerRep`, `tensorUnitOp`, `tensorUnitOp_commutator`,
  `tensorUnitOp_tensorPowerBasis`
- `Papers.arxiv_2607_13208.factorOp_conj_perm`, `commute_perm_diagLieRep`,
  `commute_perm_diagSlRep`, `commute_permAlgHom_diagLieRep`
- `Papers.arxiv_2607_13208.CompleteEdgePos`, `card_completeEdgePos`, `ColoredGraph`,
  `ColoredGraphSpace`, `coloredGraphBasis`, `coloredGraphEquivTensorPower`,
  `twoStateRaise`, `twoStateLower`, `twoStateCartan`, `isSl2Triple_twoState`
- `Papers.arxiv_2607_13208.wordProfile`, `weightSubspace`, `weightSubspace_eq_weightSpace`,
  `isInternal_weightSubspace`, `tensorUnitOp_mapsTo_weightSubspace`

## Source correspondence

- `stattya_sl_n_colored_graphs_eng.tex`: Section 2 (`\label{preliminaries}`, lines 242–446)
  and Section 3 (`\label{colored_graphs}`, lines 449–605).

## Formalization Notes

None.
-/

public section

open scoped TensorProduct DirectSum Finset
open Matrix PiTensorProduct Function

namespace Papers.arxiv_2607_13208

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Matrix Units and Cartan Basis of `gl_n` and `sl_n` -/

section MatrixLie

/-- Standard matrix unit `E_{ab}` in `gl_n(ℂ)`. -/
noncomputable def matrixUnit (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single a b 1

theorem matrixUnit_def (n : ℕ) (a b : Fin n) :
    matrixUnit n a b = Matrix.single a b 1 :=
  (rfl)

@[simp]
theorem matrixUnit_apply {n : ℕ} (a b i j : Fin n) :
    matrixUnit n a b i j = if a = i ∧ b = j then 1 else 0 := by
  rw [matrixUnit_def, Matrix.single]
  simp

theorem matrixUnit_mulVec_single {n : ℕ} (a b c : Fin n) :
    (matrixUnit n a b).mulVecLin (Pi.single c (1 : ℂ)) =
      if b = c then Pi.single a (1 : ℂ) else 0 := by
  rw [matrixUnit_def, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  by_cases hbc : b = c
  · subst hbc
    ext i
    simp [Matrix.col_apply, Matrix.single, Pi.single_apply, eq_comm]
  · ext i
    simp [Matrix.col_apply, Matrix.single, hbc]

@[simp]
theorem matrixUnit_trace {n : ℕ} (a b : Fin n) :
    Matrix.trace (matrixUnit n a b) = if a = b then (1 : ℂ) else 0 := by
  rw [matrixUnit_def, Matrix.trace]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.single]
  · simp only [hab, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro i _
    simp only [Matrix.diag_apply, Matrix.single_apply]
    split_ifs with h
    · exact False.elim (hab (h.1.trans h.2.symm))
    · rfl

/-- Matrix unit commutator formula `\label{matrix_commutator}`:
`[E_{ab}, E_{cd}] = δ_{bc} E_{ad} - δ_{ad} E_{cb}`. -/
theorem matrixUnit_commutator (n : ℕ) (a b c d : Fin n) :
    ⁅matrixUnit n a b, matrixUnit n c d⁆ =
      (if b = c then matrixUnit n a d else 0) -
        (if a = d then matrixUnit n c b else 0) := by
  simp only [matrixUnit_def]
  rw [Matrix.lie_single_single]
  by_cases hbc : b = c
  · by_cases had : a = d
    · subst hbc; subst had; simp
    · simp [hbc, had, eq_comm]
  · by_cases had : a = d
    · subst had; simp [hbc]
    · simp [hbc, had, eq_comm]

/-- Standard Cartan element `H_{r+1} = E_{r,r} - E_{r+1,r+1}` of `sl_n(ℂ)` for
`r : Fin (n - 1)`. -/
noncomputable def slCartan (n : ℕ) (r : Fin (n - 1)) :
    LieAlgebra.SpecialLinear.sl (Fin n) ℂ :=
  ⟨matrixUnit n ⟨r.1, by omega⟩ ⟨r.1, by omega⟩ -
      matrixUnit n ⟨r.1 + 1, by omega⟩ ⟨r.1 + 1, by omega⟩, by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_sub,
      matrixUnit_trace, matrixUnit_trace]
    simp⟩

@[simp]
theorem slCartan_coe (n : ℕ) (r : Fin (n - 1)) :
    (slCartan n r : Matrix (Fin n) (Fin n) ℂ) =
      matrixUnit n ⟨r.1, by omega⟩ ⟨r.1, by omega⟩ -
        matrixUnit n ⟨r.1 + 1, by omega⟩ ⟨r.1 + 1, by omega⟩ :=
  (rfl)

end MatrixLie

/-! ### 2. Diagonal Lie Action on `(ℂ^n)^{⊗m}` and `S_m`-Compatibility -/

section DiagonalAction

/-- Operator `f^{(s)}` acting by `f` on tensor factor `s` and the identity elsewhere. -/
noncomputable def factorOp (n m : ℕ) (s : Fin m)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    Module.End ℂ (⨂[ℂ]^m (Fin n → ℂ)) :=
  PiTensorProduct.map (Function.update (fun _ : Fin m => LinearMap.id) s f)

theorem factorOp_def (n m : ℕ) (s : Fin m)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    factorOp n m s f =
      PiTensorProduct.map (Function.update (fun _ : Fin m => LinearMap.id) s f) :=
  (rfl)

@[simp]
theorem factorOp_tprod (n m : ℕ) (s : Fin m)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : Fin m → (Fin n → ℂ)) :
    factorOp n m s f (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v s (f (v s))) := by
  rw [factorOp_def, PiTensorProduct.map_tprod]
  congr 1
  ext t
  by_cases h : t = s
  · subst h; simp
  · simp [h]

@[simp]
theorem factorOp_zero (n m : ℕ) (s : Fin m) :
    factorOp n m s 0 = 0 := by
  ext v
  simp

@[simp]
theorem factorOp_add (n m : ℕ) (s : Fin m)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    factorOp n m s (f + g) = factorOp n m s f + factorOp n m s g := by
  ext v
  simp [MultilinearMap.map_update_add]

@[simp]
theorem factorOp_smul (n m : ℕ) (s : Fin m) (c : ℂ)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    factorOp n m s (c • f) = c • factorOp n m s f := by
  ext v
  simp [MultilinearMap.map_update_smul]

@[simp]
theorem factorOp_sub (n m : ℕ) (s : Fin m)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    factorOp n m s (f - g) = factorOp n m s f - factorOp n m s g := by
  rw [sub_eq_add_neg, factorOp_add, ← neg_one_smul ℂ g, factorOp_smul, neg_one_smul,
    ← sub_eq_add_neg]

@[simp]
theorem factorOp_comp_self (n m : ℕ) (s : Fin m)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    factorOp n m s f ∘ₗ factorOp n m s g = factorOp n m s (f ∘ₗ g) := by
  ext v
  simp

theorem factorOp_comp_of_ne {n m : ℕ} {s t : Fin m} (hst : s ≠ t)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    factorOp n m s f ∘ₗ factorOp n m t g =
      factorOp n m t g ∘ₗ factorOp n m s f := by
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    factorOp_tprod, Function.update_of_ne hst, Function.update_of_ne hst.symm]
  rw [Function.update_comm hst]

private lemma factorOp_lie_sum {n m : ℕ}
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    ⁅∑ s : Fin m, factorOp n m s f, ∑ t : Fin m, factorOp n m t g⁆ =
      ∑ s : Fin m, factorOp n m s ⁅f, g⁆ := by
  rw [Ring.lie_def, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t s => factorOp n m t g * factorOp n m s f),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s]
  · simp only [Module.End.mul_eq_comp, factorOp_comp_self, Ring.lie_def, factorOp_sub]
  · intro t _ hts
    simp only [Module.End.mul_eq_comp]
    rw [factorOp_comp_of_ne hts.symm, sub_self]
  · simp

private lemma mulVecLin_lie {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.mulVecLin ⁅X, Y⁆ = ⁅Matrix.mulVecLin X, Matrix.mulVecLin Y⁆ := by
  ext v
  simp [Ring.lie_def]

/-- Diagonal Lie algebra representation `ρ_m : gl_n(ℂ) → End((ℂ^n)^{⊗m})`, given by
`ρ_m(X) = ∑_{s=1}^m X^{(s)}`. -/
noncomputable def diagLieRep (n m : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ]^m (Fin n → ℂ)) where
  toFun X := ∑ s : Fin m, factorOp n m s (Matrix.mulVecLin X)
  map_add' X Y := by
    simp only [map_add, factorOp_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [map_smul, factorOp_smul, Finset.smul_sum, RingHom.id_apply]
  map_lie' {X Y} := by
    simp only [mulVecLin_lie, factorOp_lie_sum]

theorem diagLieRep_def (n m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    diagLieRep n m X = ∑ s : Fin m, factorOp n m s (Matrix.mulVecLin X) :=
  (rfl)

@[simp]
theorem diagLieRep_apply_tprod (n m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin m → (Fin n → ℂ)) :
    diagLieRep n m X (PiTensorProduct.tprod ℂ v) =
      ∑ s : Fin m, PiTensorProduct.tprod ℂ (Function.update v s (X *ᵥ v s)) := by
  rw [diagLieRep_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [factorOp_tprod, Matrix.mulVecLin_apply]

private lemma differential_tensorPowerRep_zero (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (TauCeti.isPolynomialRep_tensorPowerRep n 0).isRationalRep.differential X = 0 := by
  apply LinearMap.ext
  intro v
  have hinv : v ∈ (TauCeti.tensorPowerRep ℂ n 0).invariants := by
    rw [Representation.mem_invariants]
    intro g
    exact LinearMap.congr_fun
      (Representation.tensorPower_zero_apply (TauCeti.stdRep ℂ n) g) v
  exact ((TauCeti.isPolynomialRep_tensorPowerRep n 0).isRationalRep
    |>.mem_invariants_iff_forall_differential_apply_eq_zero v).mp hinv X

private noncomputable def equivTensorPowerOneStdRep (n : ℕ) :
    (TauCeti.tensorPowerRep ℂ n 1).Equiv (TauCeti.stdRep ℂ n) :=
  .mk (TauCeti.TensorPower.oneEquiv ℂ (Fin n → ℂ)) fun g => by
    ext f
    simp

private lemma differential_tensorPowerRep_one (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin 1 → (Fin n → ℂ)) :
    (TauCeti.isPolynomialRep_tensorPowerRep n 1).isRationalRep.differential X
        (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v 0 (X *ᵥ v 0)) := by
  have h1 := (TauCeti.isPolynomialRep_tensorPowerRep n 1).isRationalRep
  have hs := (TauCeti.isPolynomialRep_stdRep n).isRationalRep
  have hint : Representation.IsIntertwiningMap (TauCeti.tensorPowerRep ℂ n 1)
      (TauCeti.stdRep ℂ n) (TauCeti.TensorPower.oneEquiv ℂ (Fin n → ℂ)).toLinearMap :=
    (Representation.isIntertwiningMap_iff _ _ _).mpr
      (equivTensorPowerOneStdRep n).toIntertwiningMap.isIntertwining
  have hd := (h1.isIntertwiningMap_iff_forall_map_differential hs _).mp hint X
    (PiTensorProduct.tprod ℂ v)
  rw [hs.differential_stdRep] at hd
  apply (TauCeti.TensorPower.oneEquiv ℂ (Fin n → ℂ)).injective
  rw [LinearEquiv.coe_coe] at hd
  rw [hd]
  simp

private noncomputable def tensorPowerAddEquivSucc (n m : ℕ) :
    ((TauCeti.tensorPowerRep ℂ n m).tprod (TauCeti.tensorPowerRep ℂ n 1)).Equiv
      (TauCeti.tensorPowerRep ℂ n (m + 1)) :=
  .mk (TensorPower.mulEquiv (R := ℂ) (M := Fin n → ℂ) (n := m) (m := 1)) fun g => by
    rw [Representation.tprod_apply]
    have hcomp := TauCeti.TensorPower.mulEquiv_comp_map_const m 1 (TauCeti.stdRep ℂ n g)
    have hm := Representation.tensorPower_apply (TauCeti.stdRep ℂ n) m g
    have h1 := Representation.tensorPower_apply (TauCeti.stdRep ℂ n) 1 g
    have hm1 := Representation.tensorPower_apply (TauCeti.stdRep ℂ n) (m + 1) g
    change (TensorPower.mulEquiv (R := ℂ) (M := Fin n → ℂ) (n := m) (m := 1)).toLinearMap ∘ₗ
        TensorProduct.map ((TauCeti.stdRep ℂ n).tensorPower m g)
          ((TauCeti.stdRep ℂ n).tensorPower 1 g) =
      ((TauCeti.stdRep ℂ n).tensorPower (m + 1) g) ∘ₗ
        (TensorPower.mulEquiv (R := ℂ) (M := Fin n → ℂ) (n := m) (m := 1)).toLinearMap
    rw [hm, h1, hm1]
    exact hcomp

private lemma mulEquiv_tprod_split {n m : ℕ} (f : Fin (m + 1) → (Fin n → ℂ)) :
    (TensorPower.mulEquiv (R := ℂ) (M := Fin n → ℂ) (n := m) (m := 1))
        (PiTensorProduct.tprod ℂ (fun i : Fin m => f i.castSucc) ⊗ₜ[ℂ]
          PiTensorProduct.tprod ℂ (fun _ : Fin 1 => f (Fin.last m))) =
      PiTensorProduct.tprod ℂ f := by
  rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  congr 1
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append]
    rfl
  · fin_cases j
    simp only [Fin.append, Fin.zero_eta, Fin.isValue, Fin.addCases_right]
    rw [show Fin.last m = Fin.natAdd m 0 from Fin.ext (by simp)]

/-- The explicit diagonal `gl_n` action `diagLieRep n m` coincides with the differential of
`TauCeti.tensorPowerRep ℂ n m`. -/
theorem diagLieRep_eq_differential_tensorPowerRep (n m : ℕ) :
    diagLieRep n m = (TauCeti.isPolynomialRep_tensorPowerRep n m).isRationalRep.differential := by
  induction m with
  | zero =>
    ext1 X
    apply LinearMap.ext
    intro v
    rw [differential_tensorPowerRep_zero, LinearMap.zero_apply, diagLieRep_def,
      Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply]
  | succ m ih =>
    ext1 X
    apply PiTensorProduct.ext
    ext f
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      diagLieRep_apply_tprod]
    let e := tensorPowerAddEquivSucc n m
    let hm := (TauCeti.isPolynomialRep_tensorPowerRep n m).isRationalRep
    let h1 := (TauCeti.isPolynomialRep_tensorPowerRep n 1).isRationalRep
    let hsucc := (TauCeti.isPolynomialRep_tensorPowerRep n (m + 1)).isRationalRep
    have hint : Representation.IsIntertwiningMap
        ((TauCeti.tensorPowerRep ℂ n m).tprod (TauCeti.tensorPowerRep ℂ n 1))
        (TauCeti.tensorPowerRep ℂ n (m + 1)) e.toLinearEquiv.toLinearMap :=
      (Representation.isIntertwiningMap_iff _ _ _).mpr e.toIntertwiningMap.isIntertwining
    let fL : Fin m → (Fin n → ℂ) := fun i => f i.castSucc
    let fR : Fin 1 → (Fin n → ℂ) := fun _ => f (Fin.last m)
    have hdiff := ((hm.tprod h1).isIntertwiningMap_iff_forall_map_differential
      hsucc e.toLinearEquiv.toLinearMap).mp hint X
      (PiTensorProduct.tprod ℂ fL ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fR)
    have he_eq : e.toLinearEquiv.toLinearMap
        (PiTensorProduct.tprod ℂ fL ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fR) =
        PiTensorProduct.tprod ℂ f :=
      mulEquiv_tprod_split f
    rw [he_eq] at hdiff
    rw [← hdiff, hm.differential_tprod_tmul h1, ← ih, diagLieRep_apply_tprod,
      differential_tensorPowerRep_one, TensorProduct.sum_tmul, map_add, map_sum,
      Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      change PiTensorProduct.tprod ℂ (Function.update f s.castSucc (X *ᵥ f s.castSucc)) =
        TensorPower.mulEquiv
          (PiTensorProduct.tprod ℂ (Function.update fL s (X *ᵥ fL s)) ⊗ₜ[ℂ]
            PiTensorProduct.tprod ℂ fR)
      rw [← mulEquiv_tprod_split (Function.update f s.castSucc (X *ᵥ f s.castSucc))]
      congr 1
      congr 1
      · congr 1
        ext i
        by_cases his : i = s
        · subst his; simp [fL]
        · simp [fL, his, Fin.castSucc_inj]
      · congr 1
        ext _
        simp [fR, (Fin.castSucc_ne_last s).symm]
    · change PiTensorProduct.tprod ℂ
          (Function.update f (Fin.last m) (X *ᵥ f (Fin.last m))) =
        TensorPower.mulEquiv
          (PiTensorProduct.tprod ℂ fL ⊗ₜ[ℂ]
            PiTensorProduct.tprod ℂ (Function.update fR 0 (X *ᵥ fR 0)))
      rw [← mulEquiv_tprod_split (Function.update f (Fin.last m) (X *ᵥ f (Fin.last m)))]
      congr 1
      congr 1
      · congr 1
        ext i
        simp [fL, Fin.castSucc_ne_last]
      · congr 1
        ext j
        fin_cases j
        simp [fR]

/-- Restriction of the diagonal `gl_n` action to `sl_n(ℂ)`. -/
noncomputable def diagSlRep (n m : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ]^m (Fin n → ℂ)) :=
  (diagLieRep n m).comp (LieAlgebra.SpecialLinear.sl (Fin n) ℂ).incl

theorem diagSlRep_def (n m : ℕ) (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) :
    diagSlRep n m X = diagLieRep n m (X : Matrix (Fin n) (Fin n) ℂ) :=
  (rfl)

/-- State-changing operator `ℰ_{ab} = ρ_m(E_{ab})` on `(ℂ^n)^{⊗m}`. -/
noncomputable def tensorUnitOp (n m : ℕ) (a b : Fin n) :
    Module.End ℂ (⨂[ℂ]^m (Fin n → ℂ)) :=
  diagLieRep n m (matrixUnit n a b)

theorem tensorUnitOp_def (n m : ℕ) (a b : Fin n) :
    tensorUnitOp n m a b = diagLieRep n m (matrixUnit n a b) :=
  (rfl)

/-- State-changing commutator formula `\label{tensor_commutator}`:
`[ℰ_{ab}, ℰ_{cd}] = δ_{bc} ℰ_{ad} - δ_{ad} ℰ_{cb}`. -/
theorem tensorUnitOp_commutator (n m : ℕ) (a b c d : Fin n) :
    ⁅tensorUnitOp n m a b, tensorUnitOp n m c d⁆ =
      (if b = c then tensorUnitOp n m a d else 0) -
        (if a = d then tensorUnitOp n m c b else 0) := by
  rw [tensorUnitOp_def, tensorUnitOp_def, ← LieHom.map_lie, matrixUnit_commutator]
  by_cases hbc : b = c
  · by_cases had : a = d
    · subst hbc; subst had; simp [tensorUnitOp_def]
    · simp [hbc, had, tensorUnitOp_def]
  · by_cases had : a = d
    · subst had; simp [hbc, tensorUnitOp_def]
    · simp [hbc, had]

/-- Action of `ℰ_{ab}` on the monomial tensor basis word `w = c_1 ⋯ c_m`: sums all single
position replacements of `b` by `a`. -/
theorem tensorUnitOp_tensorPowerBasis (n m : ℕ) (a b : Fin n) (w : Fin m → Fin n) :
    tensorUnitOp n m a b (TauCeti.tensorPowerBasis ℂ n m w) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m => w s = b),
        TauCeti.tensorPowerBasis ℂ n m (Function.update w s a) := by
  rw [tensorUnitOp_def, TauCeti.tensorPowerBasis_apply, diagLieRep_apply_tprod]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin m => w s = b)]
  have hzero :
      (∑ s ∈ Finset.univ.filter (fun s : Fin m => ¬ w s = b),
        PiTensorProduct.tprod ℂ (Function.update (fun i => Pi.single (w i) (1 : ℂ)) s
          (matrixUnit n a b *ᵥ Pi.single (w s) (1 : ℂ)))) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne : b ≠ w s := Ne.symm (Finset.mem_filter.mp hs).2
    have hmv : matrixUnit n a b *ᵥ Pi.single (w s) (1 : ℂ) = 0 := by
      simpa [Matrix.mulVecLin_apply, hne] using matrixUnit_mulVec_single a b (w s)
    rw [hmv]
    exact MultilinearMap.map_update_zero _ _ s
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  have heq : b = w s := (Finset.mem_filter.mp hs).2.symm
  have hmv : matrixUnit n a b *ᵥ Pi.single (w s) (1 : ℂ) = Pi.single a (1 : ℂ) := by
    simpa [Matrix.mulVecLin_apply, heq] using matrixUnit_mulVec_single a b (w s)
  rw [hmv, TauCeti.tensorPowerBasis_apply]
  congr 1
  ext t
  by_cases hts : t = s
  · subst hts; simp
  · simp [hts]

/-- Diagonal operator `ℰ_{aa}` acts on a word basis vector `w` by the multiplicity of `a`. -/
theorem tensorUnitOp_self_tensorPowerBasis (n m : ℕ) (a : Fin n) (w : Fin m → Fin n) :
    tensorUnitOp n m a a (TauCeti.tensorPowerBasis ℂ n m w) =
      (#(Finset.univ.filter fun s : Fin m => w s = a) : ℂ) •
        TauCeti.tensorPowerBasis ℂ n m w := by
  rw [tensorUnitOp_tensorPowerBasis]
  have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Fin m => w s = a),
      TauCeti.tensorPowerBasis ℂ n m (Function.update w s a) =
        TauCeti.tensorPowerBasis ℂ n m w := by
    intro s hs
    congr 1
    exact Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hs).2.symm
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ]

/-- Cartan operator `H_{r+1} = ℰ_{r,r} - ℰ_{r+1,r+1}` acts on a word basis vector `w` by
`μ_r - μ_{r+1}`. -/
theorem diagSlRep_slCartan_tensorPowerBasis (n m : ℕ) (r : Fin (n - 1)) (w : Fin m → Fin n) :
    diagSlRep n m (slCartan n r) (TauCeti.tensorPowerBasis ℂ n m w) =
      ((#(Finset.univ.filter fun s : Fin m => w s = ⟨r.1, by omega⟩) : ℂ) -
        (#(Finset.univ.filter fun s : Fin m => w s = ⟨r.1 + 1, by omega⟩) : ℂ)) •
        TauCeti.tensorPowerBasis ℂ n m w := by
  rw [diagSlRep_def, slCartan_coe, map_sub, LinearMap.sub_apply]
  rw [← tensorUnitOp_def, ← tensorUnitOp_def, tensorUnitOp_self_tensorPowerBasis,
    tensorUnitOp_self_tensorPowerBasis, ← sub_smul]

/-- Weight coordinates `μ_0, ..., μ_{n-1}` are uniquely determined by adjacent Cartan differences
`μ_{r} - μ_{r+1}` together with the total sum `∑ μ_a = m`. -/
theorem eq_of_adjacent_sub_eq_and_sum_eq {n : ℕ} (μ ν : Fin n → ℂ)
    (hdiff : ∀ r : Fin (n - 1),
      μ ⟨r.1, by omega⟩ - μ ⟨r.1 + 1, by omega⟩ =
        ν ⟨r.1, by omega⟩ - ν ⟨r.1 + 1, by omega⟩)
    (hsum : ∑ a : Fin n, μ a = ∑ a : Fin n, ν a) :
    μ = ν := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  have hshift : ∀ i : Fin n, μ i - ν i = μ ⟨0, hn⟩ - ν ⟨0, hn⟩ := by
    intro ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ k ih =>
      have hk := hdiff ⟨k, by omega⟩
      have ihk := ih (by omega)
      linear_combination ihk - hk
  have hsum' : (∑ i : Fin n, (μ i - ν i)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hsum
  have hconst : (n : ℂ) * (μ ⟨0, hn⟩ - ν ⟨0, hn⟩) = 0 := by
    have hs : (∑ i : Fin n, (μ i - ν i)) = ∑ _ : Fin n, (μ ⟨0, hn⟩ - ν ⟨0, hn⟩) :=
      Finset.sum_congr rfl fun i _ => hshift i
    rw [hs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum'
    exact hsum'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : μ ⟨0, hn⟩ - ν ⟨0, hn⟩ = 0 := (mul_eq_zero.mp hconst).resolve_left hn0
  ext i
  exact sub_eq_zero.mp ((hshift i).trans h0)

/-- Compatible permutation representation `π_m : S_m → GL((ℂ^n)^{⊗m})`. -/
noncomputable abbrev permRep (n m : ℕ) :
    Representation ℂ (Equiv.Perm (Fin m)) (⨂[ℂ]^m (Fin n → ℂ)) :=
  TauCeti.permTensorAction ℂ n m

/-- Linear extension `π_m : ℂ[S_m] → End((ℂ^n)^{⊗m})`. -/
noncomputable abbrev permAlgHom (n m : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin m)) →ₐ[ℂ] Module.End ℂ (⨂[ℂ]^m (Fin n → ℂ)) :=
  TauCeti.permTensorActionAlgHom ℂ n m

/-- Conjugating a single-factor operator `f^{(s)}` by `π_m(σ)` moves it to factor `σ s`:
`π_m(σ) f^{(s)} π_m(σ)⁻¹ = f^{(σ s)}`. -/
theorem factorOp_conj_perm (n m : ℕ) (σ : Equiv.Perm (Fin m)) (s : Fin m)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    permRep n m σ ∘ₗ factorOp n m s f ∘ₗ permRep n m σ⁻¹ =
      factorOp n m (σ s) f := by
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    TauCeti.permTensorAction_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod,
    factorOp_tprod]
  congr 1
  ext t
  have hinv : σ⁻¹.symm = σ := rfl
  rw [hinv]
  by_cases h : t = σ s
  · subst h
    simp
  · have h' : σ.symm t ≠ s := by
      intro heq
      apply h
      rw [← heq]
      simp
    simp [h, h']

/-- **Section 2 Lemma**: The actions of `gl_n` and `S_m` on `(ℂ^n)^{⊗m}` commute:
`π_m(σ) ρ_m(X) = ρ_m(X) π_m(σ)` for all `X ∈ gl_n` and `σ ∈ S_m`. -/
theorem commute_perm_diagLieRep (n m : ℕ) (σ : Equiv.Perm (Fin m))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Commute (permRep n m σ) (diagLieRep n m X) := by
  have hinv : permRep n m σ * diagLieRep n m X * permRep n m σ⁻¹ = diagLieRep n m X := by
    rw [diagLieRep_def, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∑ s : Fin m, permRep n m σ * factorOp n m s (Matrix.mulVecLin X) *
        permRep n m σ⁻¹ =
        ∑ s : Fin m, factorOp n m (σ s) (Matrix.mulVecLin X) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using
        factorOp_conj_perm n m σ s (Matrix.mulVecLin X)
    rw [hterm]
    exact Equiv.sum_comp σ fun t => factorOp n m t (Matrix.mulVecLin X)
  calc permRep n m σ * diagLieRep n m X
      = (permRep n m σ * diagLieRep n m X) * (permRep n m σ⁻¹ * permRep n m σ) := by
          rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = (permRep n m σ * diagLieRep n m X * permRep n m σ⁻¹) * permRep n m σ := by
          simp only [mul_assoc]
    _ = diagLieRep n m X * permRep n m σ := by rw [hinv]

/-- Group-algebra form of `S_m` and `gl_n` compatibility. -/
theorem commute_permAlgHom_diagLieRep (n m : ℕ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin m))) (X : Matrix (Fin n) (Fin n) ℂ) :
    Commute (permAlgHom n m a) (diagLieRep n m X) := by
  rw [TauCeti.permTensorActionAlgHom_eq_sum]
  exact Commute.sum_left _ _ _ fun σ _ =>
    (commute_perm_diagLieRep n m σ X).smul_left _

/-- Restriction of `S_m`-compatibility to `sl_n(ℂ)`. -/
theorem commute_perm_diagSlRep (n m : ℕ) (σ : Equiv.Perm (Fin m))
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) :
    Commute (permRep n m σ) (diagSlRep n m X) :=
  commute_perm_diagLieRep n m σ (X : Matrix (Fin n) (Fin n) ℂ)

end DiagonalAction

/-! ### 3. Colored Graphs, Tensor Identification, Two-State `sl_2`, and Weight Spaces -/

section ColoredGraphs

/-- Edge positions `E = E(K_N)` of the complete graph on `N` vertices. -/
abbrev CompleteEdgePos (N : ℕ) : Type :=
  ↥(⊤ : SimpleGraph (Fin N)).edgeSet

/-- The number of edge positions of `K_N` is `N.choose 2`. -/
theorem card_completeEdgePos (N : ℕ) :
    Fintype.card (CompleteEdgePos N) = N.choose 2 := by
  classical
  have he : CompleteEdgePos N ≃ ↥(⊤ : SimpleGraph (Fin N)).edgeFinset :=
    Equiv.subtypeEquivRight fun _ => by simp
  rw [Fintype.card_congr he, Fintype.card_coe,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- An `(n - 1)`-colored graph on `K_N`, assigning one of `n` states (`0` = absent, `1..n-1` =
colors) to each edge position. -/
abbrev ColoredGraph (N n : ℕ) : Type :=
  CompleteEdgePos N → Fin n

/-- Edge-position color class `S_a = {e ∈ E | c e = a}` for a colored graph `c`. -/
def colorClass {N n : ℕ} (c : ColoredGraph N n) (a : Fin n) :
    Finset (CompleteEdgePos N) :=
  Finset.univ.filter fun e => c e = a

theorem colorClass_def {N n : ℕ} (c : ColoredGraph N n) (a : Fin n) :
    colorClass c a = Finset.univ.filter fun e => c e = a :=
  (rfl)

@[simp]
theorem mem_colorClass {N n : ℕ} (c : ColoredGraph N n) (a : Fin n) (e : CompleteEdgePos N) :
    e ∈ colorClass c a ↔ c e = a := by
  simp [colorClass_def]

theorem pairwise_disjoint_colorClass {N n : ℕ} (c : ColoredGraph N n) :
    Pairwise (Disjoint on colorClass c) := by
  intro a b hab
  rw [Function.onFun, Finset.disjoint_left]
  intro e ha hb
  rw [mem_colorClass] at ha hb
  exact hab (ha.symm.trans hb)

theorem biUnion_colorClass {N n : ℕ} (c : ColoredGraph N n) :
    Finset.univ.biUnion (colorClass c) = Finset.univ := by
  ext e
  simp

/-- Recover a colored graph from a covering `E = S_0 ∪ ⋯ ∪ S_{n-1}` (agreeing with `S` on color
classes when the `S a` are pairwise disjoint). -/
noncomputable def coloredGraphOfPartition {N n : ℕ} (S : Fin n → Finset (CompleteEdgePos N))
    (hcov : Finset.univ.biUnion S = Finset.univ) : ColoredGraph N n :=
  fun e => (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ e)).choose

@[simp]
theorem colorClass_coloredGraphOfPartition {N n : ℕ}
    (S : Fin n → Finset (CompleteEdgePos N)) (hdisj : Pairwise (Disjoint on S))
    (hcov : Finset.univ.biUnion S = Finset.univ) (a : Fin n) :
    colorClass (coloredGraphOfPartition S hcov) a = S a := by
  ext e
  rw [mem_colorClass, coloredGraphOfPartition]
  have hmem : e ∈ Finset.univ.biUnion S := hcov ▸ Finset.mem_univ e
  have hspec := (Finset.mem_biUnion.mp hmem).choose_spec
  set b := (Finset.mem_biUnion.mp hmem).choose
  constructor
  · intro hba
    rw [← hba]
    exact hspec.2
  · intro heSa
    by_contra hba
    exact Finset.disjoint_left.mp (hdisj hba) hspec.2 heSa

/-- The complex vector space `𝒞_N^{(n)}` of `(n - 1)`-colored graphs on `K_N`. -/
noncomputable abbrev ColoredGraphSpace (N n : ℕ) : Type :=
  ⨂[ℂ] (_ : CompleteEdgePos N), (Fin n → ℂ)

/-- Standard basis `x_{S_0, …, S_{n-1}}` of `𝒞_N^{(n)}` indexed by colored graphs. -/
noncomputable def coloredGraphBasis (N n : ℕ) :
    Module.Basis (ColoredGraph N n) ℂ (ColoredGraphSpace N n) :=
  Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)

theorem coloredGraphBasis_def (N n : ℕ) :
    coloredGraphBasis N n = Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n) :=
  (rfl)

@[simp]
theorem coloredGraphBasis_apply (N n : ℕ) (c : ColoredGraph N n) :
    coloredGraphBasis N n c = PiTensorProduct.tprod ℂ fun e => Pi.single (c e) (1 : ℂ) := by
  classical
  rw [coloredGraphBasis_def, Basis.piTensorProduct_apply]
  simp

/-- Tensor-power identification `\label{graph_tensor_identification}`: an enumeration
`enum : E(K_N) ≃ Fin m` identifies `𝒞_N^{(n)}` with `(ℂ^n)^{⊗m}`. -/
noncomputable def coloredGraphEquivTensorPower (N n : ℕ)
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) :
    ColoredGraphSpace N n ≃ₗ[ℂ] ⨂[ℂ]^(N.choose 2) (Fin n → ℂ) :=
  PiTensorProduct.reindex ℂ (fun _ => Fin n → ℂ) enum

theorem coloredGraphEquivTensorPower_def (N n : ℕ)
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) :
    coloredGraphEquivTensorPower N n enum =
      PiTensorProduct.reindex ℂ (fun _ => Fin n → ℂ) enum :=
  (rfl)

theorem coloredGraphEquivTensorPower_basis (N n : ℕ)
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) (c : ColoredGraph N n) :
    coloredGraphEquivTensorPower N n enum (coloredGraphBasis N n c) =
      TauCeti.tensorPowerBasis ℂ n (N.choose 2) (c ∘ enum.symm) := by
  rw [coloredGraphEquivTensorPower_def, coloredGraphBasis_apply,
    TauCeti.tensorPowerBasis_apply, PiTensorProduct.reindex_tprod]
  rfl

private noncomputable def edgeFactorOp (N n : ℕ) (e : CompleteEdgePos N)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    Module.End ℂ (ColoredGraphSpace N n) :=
  PiTensorProduct.map (Function.update (fun _ : CompleteEdgePos N => LinearMap.id) e f)

@[simp]
private lemma edgeFactorOp_tprod (N n : ℕ) (e : CompleteEdgePos N)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : CompleteEdgePos N → (Fin n → ℂ)) :
    edgeFactorOp N n e f (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v e (f (v e))) := by
  rw [edgeFactorOp, PiTensorProduct.map_tprod]
  congr 1
  ext t
  by_cases h : t = e
  · subst h; simp
  · simp [h]

private lemma edgeFactorOp_add (N n : ℕ) (e : CompleteEdgePos N)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    edgeFactorOp N n e (f + g) = edgeFactorOp N n e f + edgeFactorOp N n e g := by
  ext v
  simp [MultilinearMap.map_update_add]

private lemma edgeFactorOp_smul (N n : ℕ) (e : CompleteEdgePos N) (c : ℂ)
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    edgeFactorOp N n e (c • f) = c • edgeFactorOp N n e f := by
  ext v
  simp [MultilinearMap.map_update_smul]

private lemma edgeFactorOp_sub (N n : ℕ) (e : CompleteEdgePos N)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    edgeFactorOp N n e (f - g) = edgeFactorOp N n e f - edgeFactorOp N n e g := by
  rw [sub_eq_add_neg, edgeFactorOp_add, ← neg_one_smul ℂ g, edgeFactorOp_smul, neg_one_smul,
    ← sub_eq_add_neg]

private lemma edgeFactorOp_comp_self (N n : ℕ) (e : CompleteEdgePos N)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    edgeFactorOp N n e f ∘ₗ edgeFactorOp N n e g = edgeFactorOp N n e (f ∘ₗ g) := by
  ext v
  simp

private lemma edgeFactorOp_comp_of_ne {N n : ℕ} {e₁ e₂ : CompleteEdgePos N} (h : e₁ ≠ e₂)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    edgeFactorOp N n e₁ f ∘ₗ edgeFactorOp N n e₂ g =
      edgeFactorOp N n e₂ g ∘ₗ edgeFactorOp N n e₁ f := by
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    edgeFactorOp_tprod, Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]

private lemma edgeFactorOp_lie_sum {N n : ℕ}
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    ⁅∑ e : CompleteEdgePos N, edgeFactorOp N n e f,
        ∑ e : CompleteEdgePos N, edgeFactorOp N n e g⁆ =
      ∑ e : CompleteEdgePos N, edgeFactorOp N n e ⁅f, g⁆ := by
  rw [Ring.lie_def, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t s => edgeFactorOp N n t g * edgeFactorOp N n s f),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · simp only [Module.End.mul_eq_comp, edgeFactorOp_comp_self, Ring.lie_def, edgeFactorOp_sub]
  · intro f' _ hf'
    simp only [Module.End.mul_eq_comp]
    rw [edgeFactorOp_comp_of_ne hf'.symm, sub_self]
  · simp

/-- Diagonal `gl_n` Lie representation directly on `ColoredGraphSpace N n`. -/
noncomputable def coloredGraphDiagLieRep (N n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (ColoredGraphSpace N n) where
  toFun X := ∑ e : CompleteEdgePos N, edgeFactorOp N n e (Matrix.mulVecLin X)
  map_add' X Y := by
    simp only [map_add, edgeFactorOp_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [map_smul, edgeFactorOp_smul, Finset.smul_sum, RingHom.id_apply]
  map_lie' {X Y} := by
    simp only [mulVecLin_lie, edgeFactorOp_lie_sum]

private lemma coloredGraphDiagLieRep_def_priv (N n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    coloredGraphDiagLieRep N n X =
      ∑ e : CompleteEdgePos N, edgeFactorOp N n e (Matrix.mulVecLin X) :=
  (rfl)

@[simp]
theorem coloredGraphDiagLieRep_apply_tprod (N n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (v : CompleteEdgePos N → (Fin n → ℂ)) :
    coloredGraphDiagLieRep N n X (PiTensorProduct.tprod ℂ v) =
      ∑ e : CompleteEdgePos N,
        PiTensorProduct.tprod ℂ (Function.update v e (X *ᵥ v e)) := by
  rw [coloredGraphDiagLieRep_def_priv, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeFactorOp_tprod, Matrix.mulVecLin_apply]

/-- `coloredGraphEquivTensorPower` intertwines `coloredGraphDiagLieRep` with `diagLieRep`. -/
theorem coloredGraphEquivTensorPower_map_diagLieRep (N n : ℕ)
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) (X : Matrix (Fin n) (Fin n) ℂ)
    (x : ColoredGraphSpace N n) :
    coloredGraphEquivTensorPower N n enum (coloredGraphDiagLieRep N n X x) =
      diagLieRep n (N.choose 2) X (coloredGraphEquivTensorPower N n enum x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul]
    congr 1
    rw [coloredGraphDiagLieRep_apply_tprod, map_sum,
      coloredGraphEquivTensorPower_def, PiTensorProduct.reindex_tprod, diagLieRep_apply_tprod]
    rw [← Equiv.sum_comp enum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    by_cases hie : i = enum e
    · subst hie
      rw [Equiv.symm_apply_apply]
      simp only [Function.update_self]
    · have hne : enum.symm i ≠ e := fun h => hie (by rw [← h]; simp)
      simp [hne, hie]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Explicit state-changing formula for `ℰ_{ab}` on a basis colored graph `x_c`: moves one edge
from state `b` to state `a` and sums over `e ∈ S_b` (for `a = b`, reduces to `|S_a| • x_c`). -/
theorem coloredGraphDiagLieRep_single (N n : ℕ) (a b : Fin n) (c : ColoredGraph N n) :
    coloredGraphDiagLieRep N n (matrixUnit n a b) (coloredGraphBasis N n c) =
      ∑ e ∈ colorClass c b, coloredGraphBasis N n (Function.update c e a) := by
  let enum : CompleteEdgePos N ≃ Fin (N.choose 2) :=
    (Fintype.equivFinOfCardEq (card_completeEdgePos N))
  apply (coloredGraphEquivTensorPower N n enum).injective
  rw [coloredGraphEquivTensorPower_map_diagLieRep, coloredGraphEquivTensorPower_basis,
    ← tensorUnitOp_def, tensorUnitOp_tensorPowerBasis, map_sum]
  simp_rw [coloredGraphEquivTensorPower_basis]
  refine Finset.sum_bij (fun s _ => enum.symm s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact (mem_colorClass c b (enum.symm s)).mpr hs
  · intro s₁ _ s₂ _ h; exact enum.symm.injective h
  · intro e he
    refine ⟨enum e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, enum.symm_apply_apply e⟩
    simpa using (mem_colorClass c b e).mp he
  · intro s _
    congr 1
    ext i
    by_cases his : i = s
    · subst his; simp
    · have hne : enum.symm i ≠ enum.symm s := fun h => his (enum.symm.injective h)
      simp [his, hne]

/-- Diagonal state-counting formula on a basis colored graph: `ℰ_{aa}(x_c) = |S_a| x_c`. -/
theorem coloredGraphDiagLieRep_single_self (N n : ℕ) (a : Fin n) (c : ColoredGraph N n) :
    coloredGraphDiagLieRep N n (matrixUnit n a a) (coloredGraphBasis N n c) =
      ((colorClass c a).card : ℂ) • coloredGraphBasis N n c := by
  let enum : CompleteEdgePos N ≃ Fin (N.choose 2) :=
    (Fintype.equivFinOfCardEq (card_completeEdgePos N))
  apply (coloredGraphEquivTensorPower N n enum).injective
  rw [coloredGraphEquivTensorPower_map_diagLieRep, map_smul,
    coloredGraphEquivTensorPower_basis, ← tensorUnitOp_def, tensorUnitOp_self_tensorPowerBasis]
  congr 2
  refine Finset.card_bij (fun s _ => enum.symm s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact (mem_colorClass c a (enum.symm s)).mpr hs
  · intro s₁ _ s₂ _ h; exact enum.symm.injective h
  · intro e he
    refine ⟨enum e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, enum.symm_apply_apply e⟩
    simpa using (mem_colorClass c a e).mp he

/-- Two-state raising operator `D_+ = ℰ_{10}` on `(ℂ^2)^{⊗m}`. -/
noncomputable def twoStateRaise (m : ℕ) : Module.End ℂ (⨂[ℂ]^m (Fin 2 → ℂ)) :=
  tensorUnitOp 2 m 1 0

/-- Two-state lowering operator `D_- = ℰ_{01}` on `(ℂ^2)^{⊗m}`. -/
noncomputable def twoStateLower (m : ℕ) : Module.End ℂ (⨂[ℂ]^m (Fin 2 → ℂ)) :=
  tensorUnitOp 2 m 0 1

/-- Two-state Cartan operator `H = ℰ_{11} - ℰ_{00}` on `(ℂ^2)^{⊗m}`. -/
noncomputable def twoStateCartan (m : ℕ) : Module.End ℂ (⨂[ℂ]^m (Fin 2 → ℂ)) :=
  tensorUnitOp 2 m 1 1 - tensorUnitOp 2 m 0 0

@[simp]
theorem lie_twoStateRaise_twoStateLower (m : ℕ) :
    ⁅twoStateRaise m, twoStateLower m⁆ = twoStateCartan m := by
  rw [twoStateRaise, twoStateLower, tensorUnitOp_commutator]
  simp [twoStateCartan]

@[simp]
theorem lie_twoStateCartan_twoStateRaise (m : ℕ) :
    ⁅twoStateCartan m, twoStateRaise m⁆ = (2 : ℂ) • twoStateRaise m := by
  rw [twoStateCartan, twoStateRaise, sub_lie, tensorUnitOp_commutator, tensorUnitOp_commutator]
  simp [two_smul]

@[simp]
theorem lie_twoStateCartan_twoStateLower (m : ℕ) :
    ⁅twoStateCartan m, twoStateLower m⁆ = -((2 : ℂ) • twoStateLower m) := by
  rw [twoStateCartan, twoStateLower, sub_lie, tensorUnitOp_commutator, tensorUnitOp_commutator]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  rw [two_smul, neg_add_rev]
  abel

/-- For `m ≥ 1`, `(twoStateCartan m, twoStateRaise m, twoStateLower m)` forms an `sl_2`-triple
in `End((ℂ^2)^{⊗m})`. -/
theorem isSl2Triple_twoState {m : ℕ} (hm : 1 ≤ m) :
    IsSl2Triple (twoStateCartan m) (twoStateRaise m) (twoStateLower m) where
  h_ne_zero := by
    intro h0
    let w0 : Fin m → Fin 2 := fun _ => 0
    have happ := LinearMap.congr_fun h0 (TauCeti.tensorPowerBasis ℂ 2 m w0)
    rw [twoStateCartan, LinearMap.sub_apply, LinearMap.zero_apply,
      tensorUnitOp_self_tensorPowerBasis, tensorUnitOp_self_tensorPowerBasis] at happ
    have h1 : (Finset.univ.filter fun s : Fin m => w0 s = (1 : Fin 2)) = ∅ := by
      ext s; simp [w0]
    have hc0 : (Finset.univ.filter fun s : Fin m => w0 s = (0 : Fin 2)) = Finset.univ := by
      ext s; simp [w0]
    rw [h1, hc0, Finset.card_empty, Finset.card_fin, Nat.cast_zero, zero_smul, zero_sub,
      neg_eq_zero, smul_eq_zero] at happ
    rcases happ with hm0 | hb0
    · exact Nat.cast_ne_zero.mpr (by omega) hm0
    · exact (TauCeti.tensorPowerBasis ℂ 2 m).ne_zero w0 hb0
  lie_h_e_nsmul := by
    rw [lie_twoStateCartan_twoStateRaise, two_smul, two_nsmul]
  lie_h_f_nsmul := by
    rw [lie_twoStateCartan_twoStateLower, two_smul, two_nsmul]
  lie_e_f := lie_twoStateRaise_twoStateLower m

/-- Indicator colored graph of a simple graph edge subset `S ⊆ E(K_N)` in `n = 2`. -/
def simpleGraphColor {N : ℕ} (S : Finset (CompleteEdgePos N)) : ColoredGraph N 2 :=
  fun e => if e ∈ S then 1 else 0

@[simp]
theorem simpleGraphColor_apply {N : ℕ} (S : Finset (CompleteEdgePos N))
    (e : CompleteEdgePos N) :
    simpleGraphColor S e = if e ∈ S then 1 else 0 :=
  (rfl)

@[simp]
theorem colorClass_simpleGraphColor_one {N : ℕ} (S : Finset (CompleteEdgePos N)) :
    colorClass (simpleGraphColor S) 1 = S := by
  ext e; simp

@[simp]
theorem colorClass_simpleGraphColor_zero {N : ℕ} (S : Finset (CompleteEdgePos N)) :
    colorClass (simpleGraphColor S) 0 = Sᶜ := by
  ext e; simp

/-- Raising operator `D_+` on a simple graph basis vector `x_S` adds one missing edge in every
possible way: `D_+(x_S) = ∑_{e ∉ S} x_{S ∪ {e}}`. -/
theorem twoState_raise_simpleGraphBasis {N : ℕ} (S : Finset (CompleteEdgePos N)) :
    coloredGraphDiagLieRep N 2 (matrixUnit 2 1 0)
        (coloredGraphBasis N 2 (simpleGraphColor S)) =
      ∑ e ∈ Sᶜ, coloredGraphBasis N 2 (simpleGraphColor (insert e S)) := by
  rw [coloredGraphDiagLieRep_single N 2 1 0, colorClass_simpleGraphColor_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  ext f
  by_cases hfe : f = e
  · subst hfe; simp
  · simp [hfe]

/-- Lowering operator `D_-` on a simple graph basis vector `x_S` removes one present edge in every
possible way: `D_-(x_S) = ∑_{e ∈ S} x_{S \ {e}}`. -/
theorem twoState_lower_simpleGraphBasis {N : ℕ} (S : Finset (CompleteEdgePos N)) :
    coloredGraphDiagLieRep N 2 (matrixUnit 2 0 1)
        (coloredGraphBasis N 2 (simpleGraphColor S)) =
      ∑ e ∈ S, coloredGraphBasis N 2 (simpleGraphColor (S.erase e)) := by
  rw [coloredGraphDiagLieRep_single N 2 0 1, colorClass_simpleGraphColor_one]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  ext f
  by_cases hfe : f = e
  · subst hfe; simp
  · simp [hfe]

/-- Two-state Cartan operator `H` acts on `x_S` by `(2 |S| - m) x_S`. -/
theorem twoState_cartan_simpleGraphBasis {N : ℕ} (S : Finset (CompleteEdgePos N)) :
    (coloredGraphDiagLieRep N 2 (matrixUnit 2 1 1) -
        coloredGraphDiagLieRep N 2 (matrixUnit 2 0 0))
        (coloredGraphBasis N 2 (simpleGraphColor S)) =
      ((2 * (S.card : ℂ)) - (N.choose 2 : ℂ)) •
        coloredGraphBasis N 2 (simpleGraphColor S) := by
  rw [LinearMap.sub_apply, coloredGraphDiagLieRep_single_self, coloredGraphDiagLieRep_single_self,
    colorClass_simpleGraphColor_one, colorClass_simpleGraphColor_zero, ← sub_smul,
    Finset.card_compl, card_completeEdgePos]
  have hle : S.card ≤ N.choose 2 := by
    rw [← card_completeEdgePos N]
    exact S.card_le_univ
  rw [Nat.cast_sub hle]
  congr 1
  ring

/-- Color profile of a word `w : Fin m → Fin n`, recording how many positions carry each symbol
`a : Fin n`. -/
def wordProfile {m n : ℕ} (w : Fin m → Fin n) : Fin n → ℕ :=
  fun a => #(Finset.univ.filter fun s : Fin m => w s = a)

theorem wordProfile_def {m n : ℕ} (w : Fin m → Fin n) (a : Fin n) :
    wordProfile w a = #(Finset.univ.filter fun s : Fin m => w s = a) :=
  (rfl)

@[simp]
theorem sum_wordProfile {m n : ℕ} (w : Fin m → Fin n) :
    ∑ a : Fin n, wordProfile w a = m := by
  simp only [wordProfile_def]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ)
    (t := Finset.univ) fun s _ => Finset.mem_univ (w s)
  simpa [Finset.card_fin] using hpart.symm

/-- Weight space `𝒞_α` in `(ℂ^n)^{⊗m}` spanned by words of profile `α`. -/
noncomputable def weightSubspace {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    Submodule ℂ (⨂[ℂ]^m (Fin n → ℂ)) :=
  Submodule.span ℂ
    (TauCeti.tensorPowerBasis ℂ n m '' {w : Fin m → Fin n | wordProfile w = α})

theorem weightSubspace_def {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    weightSubspace m α = Submodule.span ℂ
      (TauCeti.tensorPowerBasis ℂ n m '' {w : Fin m → Fin n | wordProfile w = α}) :=
  (rfl)

theorem tensorPowerBasis_mem_weightSubspace {n m : ℕ} (w : Fin m → Fin n) :
    TauCeti.tensorPowerBasis ℂ n m w ∈ weightSubspace m (wordProfile w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- `weightSubspace m α` agrees with `TauCeti.weightSpace (TauCeti.tensorPowerRep ℂ n m)` at the
integer weight `fun a => (α a : ℤ)`. -/
theorem weightSubspace_eq_weightSpace {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    weightSubspace m α =
      TauCeti.weightSpace (TauCeti.tensorPowerRep ℂ n m) (fun a => (α a : ℤ)) := by
  rw [weightSubspace_def, TauCeti.weightSpace_tensorPowerRep_eq_span_image
    (TauCeti.weightChar_injective_of_algebraRat ℂ)]
  congr 1
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, funext_iff, TauCeti.weightOfMultiset_ofFn_apply, wordProfile_def,
    Int.natCast_inj]

/-- Diagonal operators `ℰ_{aa}` act by the scalar `α_a` on `𝒞_α`. -/
theorem tensorUnitOp_self_on_weightSubspace {n m : ℕ} (α : Fin n → ℕ) (a : Fin n)
    {x : ⨂[ℂ]^m (Fin n → ℂ)} (hx : x ∈ weightSubspace m α) :
    tensorUnitOp n m a a x = (α a : ℂ) • x := by
  rw [weightSubspace_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    rw [tensorUnitOp_self_tensorPowerBasis, ← hw]
    rfl
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, smul_add]
  | smul c _ _ ih => rw [map_smul, ih, smul_comm]

/-- Cartan operators `H_{r+1}` act by `α_r - α_{r+1}` on `𝒞_α`. -/
theorem diagSlRep_slCartan_on_weightSubspace {n m : ℕ} (α : Fin n → ℕ) (r : Fin (n - 1))
    {x : ⨂[ℂ]^m (Fin n → ℂ)} (hx : x ∈ weightSubspace m α) :
    diagSlRep n m (slCartan n r) x =
      ((α ⟨r.1, by omega⟩ : ℂ) - (α ⟨r.1 + 1, by omega⟩ : ℂ)) • x := by
  rw [diagSlRep_def, slCartan_coe, map_sub, LinearMap.sub_apply, ← tensorUnitOp_def,
    ← tensorUnitOp_def, tensorUnitOp_self_on_weightSubspace α _ hx,
    tensorUnitOp_self_on_weightSubspace α _ hx, ← sub_smul]

/-- Direct-sum decomposition `𝒞_N^{(n)} ≅ (ℂ^n)^{⊗m} = ⨁_{∑ α_a = m} 𝒞_α`. -/
theorem isInternal_weightSubspace (n m : ℕ) :
    DirectSum.IsInternal fun α : {α : Fin n → ℕ // ∑ a, α a = m} =>
      weightSubspace m α.1 := by
  classical
  have hind : iSupIndep fun α : {α : Fin n → ℕ // ∑ a, α a = m} => weightSubspace m α.1 := by
    have hinj : Function.Injective fun α : {α : Fin n → ℕ // ∑ a, α a = m} =>
        (fun a => (α.1 a : ℤ)) := by
      intro α₁ α₂ h
      ext1
      ext a
      exact Int.natCast_inj.mp (congrFun h a)
    have h0 := (TauCeti.iSupIndep_weightSpace
      (TauCeti.weightChar_injective_of_algebraRat ℂ)
      (TauCeti.tensorPowerRep ℂ n m)).comp hinj
    have heq : (fun α : {α : Fin n → ℕ // ∑ a, α a = m} => weightSubspace m α.1) =
        ((fun l => TauCeti.weightSpace (TauCeti.tensorPowerRep ℂ n m) l) ∘
          fun α : {α : Fin n → ℕ // ∑ a, α a = m} => fun a => (α.1 a : ℤ)) :=
      funext fun α => weightSubspace_eq_weightSpace m α.1
    rw [heq]
    exact h0
  have htop : ⨆ α : {α : Fin n → ℕ // ∑ a, α a = m}, weightSubspace m α.1 = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← (TauCeti.tensorPowerBasis ℂ n m).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem
      ⟨wordProfile w, sum_wordProfile w⟩ (tensorPowerBasis_mem_weightSubspace w))
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hind, htop⟩

private lemma wordProfile_update_of_eq {m n : ℕ} {w : Fin m → Fin n} {s : Fin m}
    {a b : Fin n} (hab : a ≠ b) (hws : w s = b) :
    wordProfile (Function.update w s a) =
      fun c => if c = a then wordProfile w a + 1 else if c = b then wordProfile w b - 1 else
        wordProfile w c := by
  ext c
  simp only [wordProfile_def]
  by_cases hca : c = a
  · subst hca
    have hs_not : s ∉ Finset.univ.filter (fun t : Fin m => w t = c) := by
      simp [hws, hab.symm]
    have hset : (Finset.univ.filter fun t : Fin m => Function.update w s c t = c) =
        insert s (Finset.univ.filter fun t : Fin m => w t = c) := by
      ext t
      by_cases hts : t = s
      · subst hts; simp [hws, hab.symm]
      · simp [hts]
    rw [hset, Finset.card_insert_of_notMem hs_not]
    simp
  · by_cases hcb : c = b
    · subst hcb
      have hs_in : s ∈ Finset.univ.filter (fun t : Fin m => w t = c) := by simp [hws]
      have hset : (Finset.univ.filter fun t : Fin m => Function.update w s a t = c) =
          (Finset.univ.filter fun t : Fin m => w t = c).erase s := by
        ext t
        by_cases hts : t = s
        · subst hts; simp [hab]
        · simp [hts]
      rw [hset, Finset.card_erase_of_mem hs_in]
      simp [hca]
    · have hset : (Finset.univ.filter fun t : Fin m => Function.update w s a t = c) =
          Finset.univ.filter fun t : Fin m => w t = c := by
        ext t
        by_cases hts : t = s
        · subst hts; simp [hws, Ne.symm hca, Ne.symm hcb]
        · simp [hts]
      rw [hset]
      simp [hca, hcb]

/-- For `a ≠ b`, `ℰ_{ab}` maps `𝒞_α` into `𝒞_{α + ε_a - ε_b}`, and vanishes on `𝒞_α` when
`α b = 0`. -/
theorem tensorUnitOp_mapsTo_weightSubspace {n m : ℕ} (α : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b)
    {x : ⨂[ℂ]^m (Fin n → ℂ)} (hx : x ∈ weightSubspace m α) :
    (α b = 0 → tensorUnitOp n m a b x = 0) ∧
      (1 ≤ α b → tensorUnitOp n m a b x ∈ weightSubspace m
        (fun c => if c = a then α a + 1 else if c = b then α b - 1 else α c)) := by
  rw [weightSubspace_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    constructor
    · intro hb0
      rw [tensorUnitOp_tensorPowerBasis]
      have hfilt : (Finset.univ.filter fun s : Fin m => w s = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hws
        have hpos : 0 < wordProfile w b := by
          rw [wordProfile_def]
          exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hws⟩⟩
        rw [hw] at hpos
        omega
      rw [hfilt, Finset.sum_empty]
    · intro _
      rw [tensorUnitOp_tensorPowerBasis]
      refine Submodule.sum_mem _ fun s hs => ?_
      have hws : w s = b := (Finset.mem_filter.mp hs).2
      have hprof := wordProfile_update_of_eq hab hws
      rw [hw] at hprof
      rw [← hprof]
      exact tensorPowerBasis_mem_weightSubspace _
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    exact ⟨fun h0 => by rw [map_add, ih1.1 h0, ih2.1 h0, add_zero],
      fun h1 => by rw [map_add]; exact Submodule.add_mem _ (ih1.2 h1) (ih2.2 h1)⟩
  | smul c _ _ ih =>
    exact ⟨fun h0 => by rw [map_smul, ih.1 h0, smul_zero],
      fun h1 => by rw [map_smul]; exact Submodule.smul_mem _ c (ih.2 h1)⟩

end ColoredGraphs

end Papers.arxiv_2607_13208
