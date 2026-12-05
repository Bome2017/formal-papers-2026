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

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Papers.arxiv_2607_13208.JohnsonGraph
public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Multiplicity

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character

/-!
# Adjacency Operator and Spectrum of the Multicolored Johnson Graph

Formalizes Section 5 of Leonid Bedratyuk, *"The Action of the Lie
Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs"*, `arXiv:2607.13208`:

1. **Operator formula (`§5.1`)**: restriction `casimirOffDiagOnWeight` of
   `\sum_{a \ne b} \mathcal{E}_{ab}\mathcal{E}_{ba}` to `\mathcal{C}_\alpha`, Theorem
   `\label{adjacency_formula}`, the two-state raising/lowering formula for `n = 2`, and the
   global quadratic Casimir identity `\Omega = nmI + 2\pi_m(T_m)` on `(ℂ^n)^{⊗m}`.
2. **Quadratic Casimir eigenvalue (`§5.2`)**: Lemma `\label{lem:casimir_eigenvalue}` computing the
   action of `TauCeti.glCasimir ℂ (Fin n)` on `TauCeti.glIrreducible n lam` and on differentiated
   Weyl modules `TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)`.
3. **Schur–Weyl decomposition and spectrum (`§5.3`)**: the Schur–Weyl weight block decomposition
   `\mathcal{C}_\alpha = \bigoplus_{\lambda \vdash m} (V_\lambda^{(n)})_\alpha \otimes S^\lambda`,
   dimensions `K_{\lambda,\alpha} \dim S^\lambda`, Theorem `\label{spectrum}` giving the eigenvalue
   `\theta_{\lambda,\alpha}` (`johnsonEigenvalue`), eigenspace decomposition, and centrality of
   `A_\alpha` in `\mathrm{End}_{S_m}(\mathcal{C}_\alpha)`.
4. **Classical Johnson graph spectrum (`§5.4`)**: specialization to `n = 2`, `\alpha = (m - k, k)`,
   `\lambda = (m - j, j)`, recovering `\theta_j = (k - j)(m - k - j) - j`.

## Source correspondence

- `stattya_sl_n_colored_graphs_eng.tex`: Section 5 (`\label{sec:spectrum}`, lines 819–1246).

## Formalization Notes

None.
-/

public section

open scoped Finset TensorProduct DirectSum
open Matrix PiTensorProduct

namespace Papers.arxiv_2607_13208

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Operator Formula and Global Quadratic Casimir (`§5.1`) -/

section OperatorFormula

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma matrixUnit_mul_swap {n : ℕ} (a b : Fin n) :
    matrixUnit n a b * matrixUnit n b a = matrixUnit n a a := by
  simp [matrixUnit_def, Matrix.single_mul_single_same]

/-- Each operator `ℰ_{ab} ℰ_{ba}` preserves every weight subspace `\mathcal{C}_\alpha`. -/
theorem tensorUnitOp_mul_swap_mapsTo_weightSubspace {n m : ℕ} (α : Fin n → ℕ) (a b : Fin n)
    {x : ⨂[ℂ]^m (Fin n → ℂ)} (hx : x ∈ weightSubspace m α) :
    (tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a) x ∈ weightSubspace m α := by
  rw [LinearMap.comp_apply]
  by_cases hab : a = b
  · subst hab
    rw [tensorUnitOp_self_on_weightSubspace α a hx, map_smul,
      tensorUnitOp_self_on_weightSubspace α a hx]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx)
  · have hstep := tensorUnitOp_mapsTo_weightSubspace α (a := b) (b := a) (Ne.symm hab) hx
    by_cases ha0 : α a = 0
    · rw [hstep.1 ha0, map_zero]; exact Submodule.zero_mem _
    · have ha1 : 1 ≤ α a := Nat.one_le_iff_ne_zero.mpr ha0
      let β : Fin n → ℕ := fun c => if c = b then α b + 1 else if c = a then α a - 1 else α c
      have hback := (tensorUnitOp_mapsTo_weightSubspace β hab (hstep.2 ha1)).2 (by simp [β])
      have hαeq : (fun c => if c = a then β a + 1 else if c = b then β b - 1 else β c) = α := by
        ext c
        rcases eq_or_ne c a with rfl | hca
        · simp [β, hab, Nat.sub_add_cancel ha1]
        · rcases eq_or_ne c b with rfl | hcb
          · simp [β, Ne.symm hab]
          · simp [β, hca, hcb]
      rwa [hαeq] at hback

/-- Restriction of `\sum_{a \ne b} ℰ_{ab} ℰ_{ba}` to the weight space `\mathcal{C}_\alpha`. -/
noncomputable def casimirOffDiagOnWeight {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    Module.End ℂ (weightSubspace m α) :=
  (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
      tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a).restrict fun _ hx => by
    rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun a _ => ?_
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun b _ => tensorUnitOp_mul_swap_mapsTo_weightSubspace α a b hx

theorem casimirOffDiagOnWeight_def {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    casimirOffDiagOnWeight m α =
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a).restrict fun _ hx => by
        rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun a _ => ?_
        rw [LinearMap.sum_apply]
        exact Submodule.sum_mem _ fun b _ => tensorUnitOp_mul_swap_mapsTo_weightSubspace α a b hx :=
  (rfl)

@[simp]
theorem casimirOffDiagOnWeight_apply_coe {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (x : weightSubspace m α) :
    (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ)) =
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a) (x : ⨂[ℂ]^m (Fin n → ℂ)) :=
  (rfl)

/-- Global quadratic Casimir operator `\Omega = \sum_{a,b} ℰ_{ab} ℰ_{ba}` on `(ℂ^n)^{⊗m}`. -/
noncomputable def diagGlCasimir (n m : ℕ) : Module.End ℂ (⨂[ℂ]^m (Fin n → ℂ)) :=
  ∑ a : Fin n, ∑ b : Fin n, tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a

theorem diagGlCasimir_def (n m : ℕ) :
    diagGlCasimir n m =
      ∑ a : Fin n, ∑ b : Fin n, tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a :=
  (rfl)

/-- `diagGlCasimir n m` coincides with the action of `TauCeti.glCasimir ℂ (Fin n)` through the
diagonal Lie algebra representation `diagLieRep n m`. -/
theorem diagGlCasimir_eq_representation_glCasimir (n m : ℕ) :
    let _ := LieRingModule.compLieHom (⨂[ℂ]^m (Fin n → ℂ)) (diagLieRep n m)
    let _ := LieModule.compLieHom (⨂[ℂ]^m (Fin n → ℂ)) (diagLieRep n m)
    diagGlCasimir n m =
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ)
        (⨂[ℂ]^m (Fin n → ℂ)) (TauCeti.glCasimir ℂ (Fin n)) := by
  let _ := LieRingModule.compLieHom (⨂[ℂ]^m (Fin n → ℂ)) (diagLieRep n m)
  let _ := LieModule.compLieHom (⨂[ℂ]^m (Fin n → ℂ)) (diagLieRep n m)
  apply LinearMap.ext; intro v
  rw [TauCeti.representation_glCasimir_apply, diagGlCasimir_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tensorUnitOp_def, matrixUnit_def, LinearMap.comp_apply]; rfl

/-- `diagGlCasimir n m` equals the lift of `TauCeti.glCasimir ℂ (Fin n)` along the differential
of `TauCeti.tensorPowerRep ℂ n m`. -/
theorem diagGlCasimir_eq_lift_differential (n m : ℕ) :
    diagGlCasimir n m =
      UniversalEnvelopingAlgebra.lift ℂ
        (TauCeti.isPolynomialRep_tensorPowerRep n m).isRationalRep.differential
        (TauCeti.glCasimir ℂ (Fin n)) := by
  let _ := LieRingModule.compLieHom (⨂[ℂ]^m (Fin n → ℂ)) (diagLieRep n m)
  let _ := LieModule.compLieHom (⨂[ℂ]^m (Fin n → ℂ)) (diagLieRep n m)
  rw [diagGlCasimir_eq_representation_glCasimir,
    TauCeti.UniversalEnvelopingAlgebra.representation_def,
    ← diagLieRep_eq_differential_tensorPowerRep n m]
  congr 1

private lemma diagGlCasimir_on_weightSubspace {n m : ℕ} (α : Fin n → ℕ) (x : weightSubspace m α) :
    diagGlCasimir n m (x : ⨂[ℂ]^m (Fin n → ℂ)) =
      (∑ a : Fin n, (α a : ℂ) ^ 2) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
        (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ)) := by
  rw [diagGlCasimir_def, LinearMap.sum_apply, casimirOffDiagOnWeight_apply_coe, LinearMap.sum_apply]
  have hsplit : ∀ a : Fin n,
      (∑ b : Fin n, tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a) (x : ⨂[ℂ]^m (Fin n → ℂ)) =
        ((α a : ℂ) ^ 2) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
          (∑ b ∈ Finset.univ.erase a,
            tensorUnitOp n m a b ∘ₗ tensorUnitOp n m b a) (x : ⨂[ℂ]^m (Fin n → ℂ)) := fun a => by
    rw [LinearMap.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), LinearMap.sum_apply]
    congr 1
    rw [LinearMap.comp_apply, tensorUnitOp_self_on_weightSubspace α a x.2, map_smul,
      tensorUnitOp_self_on_weightSubspace α a x.2, smul_smul, sq]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_smul]

private lemma sum_factorOp_mul_self (n m : ℕ) (s : Fin m) (w : Fin m → Fin n) :
    (∑ a : Fin n, ∑ b : Fin n,
        factorOp n m s (Matrix.mulVecLin (matrixUnit n a b)) ∘ₗ
          factorOp n m s (Matrix.mulVecLin (matrixUnit n b a)))
        (TauCeti.tensorPowerBasis ℂ n m w) =
      (n : ℂ) • TauCeti.tensorPowerBasis ℂ n m w := by
  rw [LinearMap.sum_apply]
  simp_rw [LinearMap.sum_apply, factorOp_comp_self, ← Matrix.mulVecLin_mul, matrixUnit_mul_swap]
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  rw [TauCeti.tensorPowerBasis_apply, Finset.sum_eq_single (w s)]
  · rw [factorOp_tprod, matrixUnit_mulVec_single, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      Function.update_eq_self]
  · intro a _ has
    rw [factorOp_tprod, matrixUnit_mulVec_single, ite_eq_right_iff.mpr (fun h => absurd h has),
      MultilinearMap.map_update_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_factorOp_mul_ne {n m : ℕ} {s t : Fin m} (hst : s ≠ t) (w : Fin m → Fin n) :
    (∑ a : Fin n, ∑ b : Fin n,
        factorOp n m s (Matrix.mulVecLin (matrixUnit n a b)) ∘ₗ
          factorOp n m t (Matrix.mulVecLin (matrixUnit n b a)))
        (TauCeti.tensorPowerBasis ℂ n m w) =
      permRep n m (Equiv.swap s t) (TauCeti.tensorPowerBasis ℂ n m w) := by
  rw [LinearMap.sum_apply, TauCeti.tensorPowerBasis_apply, Finset.sum_eq_single (w t)]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single (w s)]
    · rw [LinearMap.comp_apply, factorOp_tprod, matrixUnit_mulVec_single,
        ite_eq_left_iff.mpr (fun h => absurd rfl h), factorOp_tprod, Function.update_of_ne hst,
        matrixUnit_mulVec_single, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ← TauCeti.tensorPowerBasis_apply, TauCeti.permTensorAction_tensorPowerBasis,
        TauCeti.tensorPowerBasis_apply]
      congr 1; ext i
      rcases eq_or_ne i s with rfl | his
      · simp [Equiv.swap_apply_left]
      · rcases eq_or_ne i t with rfl | hit
        · simp [Equiv.swap_apply_right, Ne.symm hst]
        · simp [Equiv.swap_apply_of_ne_of_ne his hit, his, hit]
    · intro b _ hbs
      rw [LinearMap.comp_apply, factorOp_tprod, matrixUnit_mulVec_single,
        ite_eq_left_iff.mpr (fun h => absurd rfl h), factorOp_tprod, Function.update_of_ne hst,
        matrixUnit_mulVec_single, ite_eq_right_iff.mpr (fun h => absurd h hbs),
        MultilinearMap.map_update_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro a _ hat
    rw [LinearMap.sum_apply]; refine Finset.sum_eq_zero fun b _ => ?_
    rw [LinearMap.comp_apply, factorOp_tprod, matrixUnit_mulVec_single,
      ite_eq_right_iff.mpr (fun h => absurd h hat), MultilinearMap.map_update_zero, map_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Global quadratic Casimir identity on `(ℂ^n)^{⊗m}`: `\Omega = nm I + 2 \pi_m(T_m)`. -/
theorem diagGlCasimir_eq_add_permAlgHom (n m : ℕ) :
    diagGlCasimir n m =
      ((n : ℂ) * (m : ℂ)) • LinearMap.id +
        (2 : ℂ) • permAlgHom n m (transpositionClassSum m) := by
  apply (TauCeti.tensorPowerBasis ℂ n m).ext; intro w
  have hexpand : diagGlCasimir n m =
      ∑ s : Fin m, ∑ t : Fin m, ∑ a : Fin n, ∑ b : Fin n,
        factorOp n m s (Matrix.mulVecLin (matrixUnit n a b)) ∘ₗ
          factorOp n m t (Matrix.mulVecLin (matrixUnit n b a)) := by
    rw [diagGlCasimir_def]
    simp_rw [tensorUnitOp_def, diagLieRep_def, ← Module.End.mul_eq_comp,
      Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ s : Fin m, ∑ t : Fin m, _
        = ∑ a : Fin n, ∑ s : Fin m, ∑ b : Fin n, ∑ t : Fin m, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin m, ∑ a : Fin n, ∑ t : Fin m, ∑ b : Fin n, _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin m, ∑ t : Fin m, ∑ a : Fin n, ∑ b : Fin n, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hexpand, LinearMap.sum_apply]
  have hsplit : ∀ s : Fin m,
      (∑ t : Fin m, ∑ a : Fin n, ∑ b : Fin n,
          factorOp n m s (Matrix.mulVecLin (matrixUnit n a b)) ∘ₗ
            factorOp n m t (Matrix.mulVecLin (matrixUnit n b a)))
          (TauCeti.tensorPowerBasis ℂ n m w) =
        (n : ℂ) • TauCeti.tensorPowerBasis ℂ n m w +
          ∑ t ∈ Finset.univ.erase s,
            permRep n m (Equiv.swap s t) (TauCeti.tensorPowerBasis ℂ n m w) := fun s => by
    rw [LinearMap.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      sum_factorOp_mul_self n m s w]
    exact congrArg (_ + ·)
      (Finset.sum_congr rfl fun t ht => sum_factorOp_mul_ne (Finset.ne_of_mem_erase ht).symm w)
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
    transpositionClassSum_eq_sum_lt, map_sum, LinearMap.sum_apply, mul_comm (m : ℂ) (n : ℂ)]
  congr 1
  have hlt : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        permAlgHom n m (MonoidAlgebra.single (Equiv.swap p.1 p.2) (1 : ℂ))
          (TauCeti.tensorPowerBasis ℂ n m w)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        permRep n m (Equiv.swap p.1 p.2) (TauCeti.tensorPowerBasis ℂ n m w) :=
    Finset.sum_congr rfl fun p _ => by
      rw [← MonoidAlgebra.of_apply, TauCeti.permTensorActionAlgHom_of]
  rw [hlt, two_smul, Finset.sum_sigma']
  have hbij1 : (∑ x ∈ Finset.univ.sigma (fun s : Fin m => Finset.univ.erase s),
        permRep n m (Equiv.swap x.1 x.2) (TauCeti.tensorPowerBasis ℂ n m w)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2),
        permRep n m (Equiv.swap p.1 p.2) (TauCeti.tensorPowerBasis ℂ n m w) :=
    Finset.sum_bij (fun x _ => (x.1, x.2))
      (fun ⟨_, _⟩ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp (Finset.mem_sigma.mp hx).2).1.symm⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
      (fun ⟨s, t⟩ hp => ⟨⟨s, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.symm, Finset.mem_univ _⟩⟩, rfl⟩)
      fun _ _ => rfl
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpart : Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2) =
      Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  rw [hbij1, hpart, Finset.sum_union hdisj]
  congr 1
  exact Finset.sum_bij (fun p _ => (p.2, p.1))
    (fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp => ⟨(p.2, p.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    fun _ _ => by rw [Equiv.swap_comm]

/-- **Theorem `\label{adjacency_formula}`**: on the weight space `\mathcal{C}_\alpha`,
`A_\alpha = \frac{1}{2}\left(\sum_{a \ne b} \mathcal{E}_{ab}\mathcal{E}_{ba} - (n - 1)m I\right)`.
-/
theorem adjacency_formula {n : ℕ} (m : ℕ) (α : Fin n → ℕ) (hα : ∑ a : Fin n, α a = m) :
    adjOp m α =
      (1 / 2 : ℂ) •
        (casimirOffDiagOnWeight m α - (((n : ℂ) - 1) * (m : ℂ)) • LinearMap.id) := by
  apply LinearMap.ext; intro x
  have hcas1 := diagGlCasimir_on_weightSubspace α x
  have hcas2 : diagGlCasimir n m (x : ⨂[ℂ]^m (Fin n → ℂ)) =
      ((n : ℂ) * (m : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
        (2 : ℂ) • ((adjOp m α x : ⨂[ℂ]^m (Fin n → ℂ)) +
          (∑ a : Fin n, ((α a).choose 2 : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ))) := by
    rw [diagGlCasimir_eq_add_permAlgHom, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.smul_apply, ← permAlphaAlgHom_apply_coe,
      permAlphaAlgHom_transpositionClassSum]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_add, SetLike.val_smul]
  have hnat : ∑ a : Fin n, α a * α a = 2 * (∑ a : Fin n, (α a).choose 2) + m := by
    rw [← hα, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (two_mul_choose_two_add (α a)).symm
  have hcast := congrArg (Nat.cast : ℕ → ℂ) hnat
  push_cast at hcast; simp_rw [← sq] at hcast
  have h2 : (2 : ℂ) • (adjOp m α x : ⨂[ℂ]^m (Fin n → ℂ)) =
      (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ)) -
        (((n : ℂ) - 1) * (m : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) := by
    have heq := hcas1.symm.trans hcas2
    rw [hcast, add_smul, smul_add, smul_smul] at heq
    have hsub : (2 * ∑ a : Fin n, ((α a).choose 2 : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
          ((m : ℂ) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
            (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ))) =
        (2 * ∑ a : Fin n, ((α a).choose 2 : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
          (((n : ℂ) * (m : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
            (2 : ℂ) • (adjOp m α x : ⨂[ℂ]^m (Fin n → ℂ))) := by
      calc _ = (2 * ∑ a : Fin n, ((α a).choose 2 : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
              (m : ℂ) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
              (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ)) := by abel
        _ = _ := heq
        _ = _ := by abel
    have hcanc := add_left_cancel hsub
    rw [sub_mul, one_mul, sub_smul]
    apply eq_sub_of_add_eq
    calc (2 : ℂ) • (adjOp m α x : ⨂[ℂ]^m (Fin n → ℂ)) +
            (((n : ℂ) * (m : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) -
              (m : ℂ) • (x : ⨂[ℂ]^m (Fin n → ℂ)))
        = (((n : ℂ) * (m : ℂ)) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
            (2 : ℂ) • (adjOp m α x : ⨂[ℂ]^m (Fin n → ℂ))) -
            (m : ℂ) • (x : ⨂[ℂ]^m (Fin n → ℂ)) := by abel
      _ = ((m : ℂ) • (x : ⨂[ℂ]^m (Fin n → ℂ)) +
            (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ))) -
            (m : ℂ) • (x : ⨂[ℂ]^m (Fin n → ℂ)) := by rw [← hcanc]
      _ = (casimirOffDiagOnWeight m α x : ⨂[ℂ]^m (Fin n → ℂ)) := by abel
  apply Subtype.ext
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    SetLike.val_smul, Submodule.coe_sub, SetLike.val_smul, ← h2, smul_smul]
  norm_num

/-- Two-state raising/lowering formula (`n = 2`, `α = ![m - k, k]`):
`A_{(m-k,k)} = \frac{1}{2}(\mathcal{E}_{10}\mathcal{E}_{01} + \mathcal{E}_{01}\mathcal{E}_{10}
- mI)|_{\mathcal{C}_{(m-k,k)}}`. -/
theorem adjOp_twoState (m k : ℕ) (hk : k ≤ m) :
    adjOp m (![m - k, k] : Fin 2 → ℕ) =
      (1 / 2 : ℂ) •
        ((tensorUnitOp 2 m 1 0 ∘ₗ tensorUnitOp 2 m 0 1 +
            tensorUnitOp 2 m 0 1 ∘ₗ tensorUnitOp 2 m 1 0).restrict
            (fun _ hx => Submodule.add_mem _
              (tensorUnitOp_mul_swap_mapsTo_weightSubspace (![m - k, k] : Fin 2 → ℕ) 1 0 hx)
              (tensorUnitOp_mul_swap_mapsTo_weightSubspace (![m - k, k] : Fin 2 → ℕ) 0 1 hx)) -
          (m : ℂ) • LinearMap.id) := by
  have hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega
  rw [adjacency_formula m ![m - k, k] hα]
  congr 2
  · ext x
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [casimirOffDiagOnWeight_apply_coe, LinearMap.restrict_apply, Subtype.coe_mk,
      Fin.sum_univ_two, h0, h1, Finset.sum_singleton, LinearMap.add_apply]
    rw [add_comm]
  · norm_num

end OperatorFormula

/-! ### 2. Quadratic Casimir Eigenvalue on Highest-Weight and Weyl Modules (`§5.2`) -/

section CasimirEigenvalue

/-- Explicit Casimir eigenvalue polynomial `c_\lambda = \sum_{a=0}^{n-1}
\lambda_a(\lambda_a + n - 1 - 2a)`. -/
def casimirEigenvalue (n : ℕ) (lam : Fin n → ℂ) : ℂ :=
  ∑ a : Fin n, lam a * (lam a + (n : ℂ) - 1 - 2 * (a : ℂ))

theorem casimirEigenvalue_def (n : ℕ) (lam : Fin n → ℂ) :
    casimirEigenvalue n lam = ∑ a : Fin n, lam a * (lam a + (n : ℂ) - 1 - 2 * (a : ℂ)) :=
  (rfl)

/-- Casimir eigenvalue `c_\lambda` associated with a partition `\lambda \vdash m`. -/
def casimirEigenvaluePartition (n : ℕ) {m : ℕ} (lam : m.Partition) : ℂ :=
  casimirEigenvalue n fun a : Fin n => ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ)

theorem casimirEigenvaluePartition_def (n : ℕ) {m : ℕ} (lam : m.Partition) :
    casimirEigenvaluePartition n lam =
      casimirEigenvalue n fun a : Fin n => ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) :=
  (rfl)

/-- **Lemma `\label{lem:casimir_eigenvalue}` (irreducible `gl_n`-module)**: `TauCeti.glCasimir ℂ
(Fin n)` acts on `TauCeti.glIrreducible n lam` by `casimirEigenvalue n lam`. -/
theorem casimir_eigenvalue_glIrreducible {n : ℕ} {lam : Fin n → ℂ}
    (hlam : TauCeti.IsGlDominantIntegral lam) (x : TauCeti.glIrreducible n lam) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ)
        (TauCeti.glIrreducible n lam) (TauCeti.glCasimir ℂ (Fin n)) x =
      casimirEigenvalue n lam • x := by
  rw [casimirEigenvalue_def]
  exact TauCeti.glCasimir_smul_of_isGlHighestWeightVector_of_lieSpan_eq_top ℂ
    (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator hlam)
    (TauCeti.lieSpan_glIrreducibleGenerator_eq_top hlam) x

/-- **Lemma `\label{lem:casimir_eigenvalue}` (Weyl module)**: for `lam : m.Partition` with
`\ell(\lambda) \le n`, `TauCeti.glCasimir ℂ (Fin n)` acts on the differentiated Weyl module
`TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)` by
`casimirEigenvaluePartition n lam`. -/
theorem casimir_eigenvalue_weylRepOfShape {n m : ℕ} (lam : m.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ n)
    (x : (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule) :
    let _ : AddCommGroup (TauCeti.weylModuleOfShape ℂ n
        (YoungDiagram.ofPartition lam)).toSubmodule := inferInstance
    let _ := LieRingModule.compLieHom
      (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
      (TauCeti.isPolynomialRep_weylRepOfShape n
        (YoungDiagram.ofPartition lam)).isRationalRep.differential
    let _ := LieModule.compLieHom
      (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
      (TauCeti.isPolynomialRep_weylRepOfShape n
        (YoungDiagram.ofPartition lam)).isRationalRep.differential
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ)
        (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
        (TauCeti.glCasimir ℂ (Fin n)) x =
      casimirEigenvaluePartition n lam • x := by
  let _ : AddCommGroup (TauCeti.weylModuleOfShape ℂ n
      (YoungDiagram.ofPartition lam)).toSubmodule := inferInstance
  let _ := LieRingModule.compLieHom
    (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
    (TauCeti.isPolynomialRep_weylRepOfShape n
      (YoungDiagram.ofPartition lam)).isRationalRep.differential
  let _ := LieModule.compLieHom
    (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
    (TauCeti.isPolynomialRep_weylRepOfShape n
      (YoungDiagram.ofPartition lam)).isRationalRep.differential
  obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible (n := n) hlam
  have hdom : TauCeti.IsGlDominantIntegral
      (fun i : Fin n => ((YoungDiagram.ofPartition lam).rowLen i.1 : ℂ)) :=
    TauCeti.isGlDominantIntegral_rowLen (YoungDiagram.ofPartition lam)
  have hmap := TauCeti.UniversalEnvelopingAlgebra.map_representation
    ℂ (Matrix (Fin n) (Fin n) ℂ) _ _ e.toLieModuleHom (TauCeti.glCasimir ℂ (Fin n)) x
  change e (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ) _
    (TauCeti.glCasimir ℂ (Fin n)) x) =
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ)
      (TauCeti.glIrreducible n _) (TauCeti.glCasimir ℂ (Fin n)) (e x) at hmap
  exact e.injective (hmap.trans ((casimir_eigenvalue_glIrreducible hdom (e x)).trans
    (map_smul e (casimirEigenvaluePartition n lam) x).symm))

end CasimirEigenvalue

/-! ### 3. Schur–Weyl Decomposition, Spectrum, and Centrality (`§5.3`) -/

section SchurWeylSpectrum

/-- Eigenvalue `\theta_{\lambda,\alpha} = \frac{1}{2}(c_\lambda - \sum_a \alpha_a^2 - (n - 1)m)`
of the adjacency operator `A_\alpha` on the block `(V_\lambda^{(n)})_\alpha \otimes S^\lambda`. -/
noncomputable def johnsonEigenvalue {n m : ℕ} (lam : m.Partition) (α : Fin n → ℕ) : ℂ :=
  (1 / 2 : ℂ) * (casimirEigenvaluePartition n lam -
    (∑ a : Fin n, (α a : ℂ) ^ 2) - ((n : ℂ) - 1) * (m : ℂ))

theorem johnsonEigenvalue_def {n m : ℕ} (lam : m.Partition) (α : Fin n → ℕ) :
    johnsonEigenvalue lam α =
      (1 / 2 : ℂ) * (casimirEigenvaluePartition n lam -
        (∑ a : Fin n, (α a : ℂ) ^ 2) - ((n : ℂ) - 1) * (m : ℂ)) :=
  (rfl)

/-- **Equation `\eqref{eq:spectrum_simplified}`**: when `\ell(\lambda) \le n`,
`\theta_{\lambda,\alpha} = \frac{1}{2}\left(\sum_a \lambda_a(\lambda_a - 2a) -
\sum_a \alpha_a^2\right)`. -/
theorem johnsonEigenvalue_eq_simplified {n m : ℕ} (lam : m.Partition) (α : Fin n → ℕ)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ n) :
    johnsonEigenvalue lam α =
      (1 / 2 : ℂ) *
        ((∑ a : Fin n, ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) *
            (((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) - 2 * (a : ℂ))) -
          ∑ a : Fin n, (α a : ℂ) ^ 2) := by
  have hsum : ∑ a : Fin n, ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) = (m : ℂ) := by
    have hshape := TauCeti.shape_weightOfShape hlam
    have hcard := TauCeti.DominantWeight.natCast_card_shape
      (TauCeti.isPolynomial_weightOfShape n (YoungDiagram.ofPartition lam))
    rw [hshape, YoungDiagram.card_ofPartition] at hcard
    have hcast := congrArg (Int.cast : ℤ → ℂ) hcard
    push_cast at hcast
    simpa [TauCeti.weightOfShape_apply] using hcast.symm
  rw [johnsonEigenvalue_def, casimirEigenvaluePartition_def, casimirEigenvalue_def]
  have hcas : (∑ a : Fin n, ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) *
        (((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) + (n : ℂ) - 1 - 2 * (a : ℂ))) =
      (∑ a : Fin n, ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) *
        (((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) - 2 * (a : ℂ))) +
        ((n : ℂ) - 1) * (m : ℂ) := by
    have hterm : ∀ a : Fin n,
        ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) *
          (((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) + (n : ℂ) - 1 - 2 * (a : ℂ)) =
        ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) *
          (((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) - 2 * (a : ℂ)) +
          ((n : ℂ) - 1) * ((YoungDiagram.ofPartition lam).rowLen a.1 : ℂ) := fun a => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  rw [hcas]; ring

private noncomputable abbrev swSummand (n m : ℕ) (μ : m.Partition) : Type :=
  (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))) ⊗[ℂ]
    ↥(TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule

private noncomputable abbrev weylWeightSub (n m : ℕ) (α : Fin n → ℕ) (lam : m.Partition) :
    Submodule ℂ (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule :=
  TauCeti.weightSpace
    (W := (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule)
    (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam)) (fun a => (α a : ℤ))

private noncomputable def weylRepIntertwiningOfIdeal {n m : ℕ} (lam : m.Partition)
    (a : (Ideal.span {lam.youngSymmetrizer ℂ} :
      Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m))))) :
    Representation.IntertwiningMap
      (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))
      (TauCeti.tensorPowerRep ℂ n m) where
  toFun w :=
    TauCeti.schurWeylEquiv ℂ n m (DirectSum.lof ℂ m.Partition (swSummand n m) lam (a ⊗ₜ[ℂ] w))
  map_add' x y := by rw [TensorProduct.tmul_add, map_add, map_add]
  map_smul' c x := by rw [TensorProduct.tmul_smul, map_smul, map_smul, RingHom.id_apply]
  isIntertwining' g := by
    ext w
    have h := LinearMap.congr_fun ((TauCeti.schurWeylEquiv ℂ n m).isIntertwining' (1, g))
      (DirectSum.lof ℂ m.Partition (swSummand n m) lam (a ⊗ₜ[ℂ] w))
    simp only [LinearMap.coe_comp, Function.comp_apply, Representation.directSum_apply,
      DirectSum.lmap_lof, Representation.tprod_apply, TensorProduct.map_tmul,
      MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd, map_one, one_apply_eq_self,
      TauCeti.permTensorPowerRep_apply, mul_apply_eq_comp,
      Representation.IntertwiningMap.coe_toLinearMap] at h
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change (TauCeti.schurWeylEquiv ℂ n m)
        ((DirectSum.lof ℂ m.Partition (swSummand n m) lam)
          (a ⊗ₜ[ℂ] ((TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam)) g) w)) =
      ((TauCeti.tensorPowerRep ℂ n m) g)
        ((TauCeti.schurWeylEquiv ℂ n m)
          ((DirectSum.lof ℂ m.Partition (swSummand n m) lam) (a ⊗ₜ[ℂ] w))) at h
    exact h

private noncomputable def schurWeylWeightBlockMap {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (lam : m.Partition) :
    (Ideal.span {lam.youngSymmetrizer ℂ} :
        Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))) ⊗[ℂ] ↥(weylWeightSub n m α lam) →ₗ[ℂ]
      ⨂[ℂ]^m (Fin n → ℂ) :=
  ((TauCeti.schurWeylEquiv ℂ n m).toLinearEquiv.toLinearMap ∘ₗ
    DirectSum.lof ℂ m.Partition (swSummand n m) lam).comp
      (LinearMap.lTensor _ (weylWeightSub n m α lam).subtype)

private lemma schurWeylWeightBlockMap_tmul {n m : ℕ} (α : Fin n → ℕ) (lam : m.Partition)
    (a : (Ideal.span {lam.youngSymmetrizer ℂ} :
      Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))))
    (w : ↥(weylWeightSub n m α lam)) :
    schurWeylWeightBlockMap m α lam (a ⊗ₜ[ℂ] w) = weylRepIntertwiningOfIdeal lam a (w : _) :=
  rfl

private lemma schurWeylWeightBlockMap_mem {n : ℕ} (m : ℕ) (α : Fin n → ℕ) (lam : m.Partition)
    (z : (Ideal.span {lam.youngSymmetrizer ℂ} :
        Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))) ⊗[ℂ] ↥(weylWeightSub n m α lam)) :
    schurWeylWeightBlockMap m α lam z ∈ weightSubspace m α := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    rw [schurWeylWeightBlockMap_tmul, weightSubspace_eq_weightSpace]
    exact (weylRepIntertwiningOfIdeal lam a).map_weightSpace_le (fun c => (α c : ℤ))
      (Submodule.mem_map_of_mem (f := (weylRepIntertwiningOfIdeal lam a).toLinearMap) w.2)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

private lemma tensor_coord_repr {R S M : Type*} [Field R] [AddCommGroup S] [Module R S]
    [Module.Finite R S] [AddCommGroup M] [Module R M] (z : S ⊗[R] M) :
    let b := Module.finBasis R S
    z = ∑ i, b i ⊗ₜ[R] ((TensorProduct.lid R M).toLinearMap ∘ₗ (b.coord i).rTensor M) z := by
  intro b
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
      Module.Basis.coord_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    simp_rw [← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, TensorProduct.tmul_add]

private lemma lTensor_subtype_injective {R S M : Type*} [Field R] [AddCommGroup S] [Module R S]
    [Module.Finite R S] [AddCommGroup M] [Module R M] (W : Submodule R M) :
    Function.Injective (LinearMap.lTensor S W.subtype) := by
  let b := Module.finBasis R S
  let coord : _ → (S ⊗[R] M →ₗ[R] M) := fun i =>
    (TensorProduct.lid R M).toLinearMap ∘ₗ (b.coord i).rTensor M
  let coordW : _ → (S ⊗[R] W →ₗ[R] W) := fun i =>
    (TensorProduct.lid R W).toLinearMap ∘ₗ (b.coord i).rTensor W
  have hcomm : ∀ i (u : S ⊗[R] W),
      coord i (LinearMap.lTensor S W.subtype u) = (coordW i u : M) := fun i u => by
    induction u using TensorProduct.inductionOn with
    | tmul s w => simp [coord, coordW]
    | add x y hx hy => simp [hx, hy]
  intro u₁ u₂ hu
  rw [← sub_eq_zero] at hu ⊢; rw [← map_sub] at hu; rw [tensor_coord_repr (u₁ - u₂)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : coordW i (u₁ - u₂) = 0 := Subtype.ext (by rw [← hcomm i (u₁ - u₂), hu, map_zero]; rfl)
  rw [h0, TensorProduct.tmul_zero]

private lemma schurWeylWeightBlockMap_injective {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (lam : m.Partition) :
    Function.Injective (schurWeylWeightBlockMap (n := n) m α lam) := by
  refine (TauCeti.schurWeylEquiv ℂ n m).toLinearEquiv.injective.comp ?_
  refine Function.Injective.comp ?_ (lTensor_subtype_injective (weylWeightSub n m α lam))
  intro x y hxy
  simpa [DirectSum.lof_eq_of] using congrArg (fun d => d lam) hxy

private lemma directSum_eq_sum_lof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)] (x : ⨁ i, V i) :
    x = ∑ i : ι, DirectSum.lof ℂ ι V i (x i) := by
  apply DirectSum.ext; intro j
  rw [DirectSum.sum_apply, Finset.sum_eq_single j]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · intro i _ hij; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

/-- The Schur–Weyl weight block `(V_\lambda^{(n)})_\alpha \otimes S^\lambda` inside
`\mathcal{C}_\alpha`. -/
noncomputable def schurWeylWeightBlock {n : ℕ} (m : ℕ) (α : Fin n → ℕ) (lam : m.Partition) :
    Submodule ℂ (weightSubspace m α) :=
  (LinearMap.range (schurWeylWeightBlockMap m α lam)).comap (weightSubspace m α).subtype

theorem schurWeylWeightBlock_def {n : ℕ} (m : ℕ) (α : Fin n → ℕ) (lam : m.Partition) :
    schurWeylWeightBlock m α lam =
      (LinearMap.range
        (((TauCeti.schurWeylEquiv ℂ n m).toLinearEquiv.toLinearMap ∘ₗ
          DirectSum.lof ℂ m.Partition
            (fun μ => (Ideal.span {μ.youngSymmetrizer ℂ} :
                Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))) ⊗[ℂ]
              ↥(TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule)
            lam).comp
          (LinearMap.lTensor _
            (TauCeti.weightSpace
              (W := (TauCeti.weylModuleOfShape ℂ n
                (YoungDiagram.ofPartition lam)).toSubmodule)
              (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))
              (fun a => (α a : ℤ))).subtype))).comap
        (weightSubspace m α).subtype :=
  (rfl)

theorem mem_schurWeylWeightBlock_iff {n : ℕ} (m : ℕ) (α : Fin n → ℕ) (lam : m.Partition)
    (x : weightSubspace m α) :
    x ∈ schurWeylWeightBlock m α lam ↔
      ∃ z : (Ideal.span {lam.youngSymmetrizer ℂ} :
          Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))) ⊗[ℂ]
          ↥(TauCeti.weightSpace
            (W := (TauCeti.weylModuleOfShape ℂ n
              (YoungDiagram.ofPartition lam)).toSubmodule)
            (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))
            (fun a => (α a : ℤ))),
        TauCeti.schurWeylEquiv ℂ n m
          (DirectSum.lof ℂ m.Partition _ lam
            (LinearMap.lTensor _
              (TauCeti.weightSpace
                (W := (TauCeti.weylModuleOfShape ℂ n
                  (YoungDiagram.ofPartition lam)).toSubmodule)
                (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))
                (fun a => (α a : ℤ))).subtype z)) =
          (x : ⨂[ℂ]^m (Fin n → ℂ)) := by
  rw [schurWeylWeightBlock_def, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  rfl

private lemma mem_schurWeylWeightBlock_map_iff {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (lam : m.Partition) (x : weightSubspace m α) :
    x ∈ schurWeylWeightBlock m α lam ↔
      ∃ z, schurWeylWeightBlockMap m α lam z = (x : ⨂[ℂ]^m (Fin n → ℂ)) :=
  mem_schurWeylWeightBlock_iff m α lam x

private lemma mem_range_lTensor_weightSpace_of_weight {n m : ℕ} (α : Fin n → ℕ)
    (lam : m.Partition) (y : swSummand n m lam)
    (hy : ∀ t : Fin n → ℂˣ,
      LinearMap.lTensor _ (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam)
        (TauCeti.diagGL t)) y =
        ((TauCeti.weightChar ℂ (fun a => (α a : ℤ)) t : ℂˣ) : ℂ) • y) :
    y ∈ LinearMap.range (LinearMap.lTensor _ (weylWeightSub n m α lam).subtype) := by
  let S := (Ideal.span {lam.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m))))
  let V := (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
  let b := Module.finBasis ℂ S
  let coord : _ → (S ⊗[ℂ] V →ₗ[ℂ] V) := fun i =>
    (TensorProduct.lid ℂ V).toLinearMap ∘ₗ (b.coord i).rTensor V
  have hcomm : ∀ (T : V →ₗ[ℂ] V) i (z : S ⊗[ℂ] V),
      coord i (LinearMap.lTensor S T z) = T (coord i z) := fun T i z => by
    induction z using TensorProduct.inductionOn with
    | tmul s v => simp [coord]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hmem : ∀ i, coord i y ∈ weylWeightSub n m α lam := fun i => by
    rw [TauCeti.mem_weightSpace_iff]; intro t
    have hyt := congrArg (coord i) (hy t)
    rwa [hcomm, map_smul] at hyt
  rw [tensor_coord_repr y]
  exact Submodule.sum_mem _ fun i _ => ⟨b i ⊗ₜ[ℂ] ⟨coord i y, hmem i⟩, rfl⟩

/-- **Equation `\eqref{weight_schur_weyl}`**: `\mathcal{C}_\alpha` decomposes as the internal direct
sum `\bigoplus_{\lambda \vdash m} (V_\lambda^{(n)})_\alpha \otimes S^\lambda`. -/
theorem isInternal_schurWeylWeightBlock {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    DirectSum.IsInternal fun lam : m.Partition => schurWeylWeightBlock (n := n) m α lam := by
  classical
  change Function.Bijective (DirectSum.coeLinearMap fun lam : m.Partition =>
    schurWeylWeightBlock (n := n) m α lam)
  constructor
  · intro f₁ f₂ hfeq
    set f := f₁ - f₂
    have hf0 : DirectSum.coeLinearMap
        (fun lam : m.Partition => schurWeylWeightBlock (n := n) m α lam) f = 0 := by
      rw [map_sub, hfeq, sub_self]
    have hcoe : ∀ lam : m.Partition, ∃ u,
        schurWeylWeightBlockMap m α lam u =
          ((f lam : weightSubspace m α) : ⨂[ℂ]^m (Fin n → ℂ)) :=
      fun lam => (mem_schurWeylWeightBlock_map_iff m α lam (f lam)).mp (f lam).2
    choose u hu using hcoe
    have hsum0 : (∑ lam : m.Partition, DirectSum.lof ℂ m.Partition (swSummand n m) lam
          (LinearMap.lTensor _ (weylWeightSub n m α lam).subtype (u lam))) = 0 := by
      apply (TauCeti.schurWeylEquiv ℂ n m).toLinearEquiv.injective
      rw [map_zero, map_sum]
      have hterm : ∀ lam : m.Partition,
          (TauCeti.schurWeylEquiv ℂ n m).toLinearEquiv
              (DirectSum.lof ℂ m.Partition (swSummand n m) lam
                (LinearMap.lTensor _ (weylWeightSub n m α lam).subtype (u lam))) =
            ((f lam : weightSubspace m α) : ⨂[ℂ]^m (Fin n → ℂ)) := fun lam => hu lam
      have hsum_f : (∑ lam : m.Partition, (f lam : weightSubspace m α)) =
          DirectSum.coeLinearMap (fun lam : m.Partition =>
            schurWeylWeightBlock (n := n) m α lam) f := by
        conv_rhs => rw [directSum_eq_sum_lof _ f]
        simp [map_sum, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      simp_rw [hterm, ← Submodule.coe_sum, hsum_f, hf0, ZeroMemClass.coe_zero]
    apply sub_eq_zero.mp; apply DirectSum.ext; intro lam
    apply Subtype.ext; apply Subtype.ext
    rw [DirectSum.zero_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, ← hu lam]
    have hlam0 := congrArg (fun d => d lam) hsum0
    rw [DirectSum.sum_apply, Finset.sum_eq_single lam] at hlam0
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply] at hlam0
      have hu0 : u lam = 0 :=
        lTensor_subtype_injective (weylWeightSub n m α lam) (hlam0.trans (map_zero _).symm)
      rw [hu0, map_zero]
    · intro μ _ hne; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro x
    let E := TauCeti.schurWeylEquiv ℂ n m
    let y := E.toLinearEquiv.symm (x : ⨂[ℂ]^m (Fin n → ℂ))
    have hy_wt : ∀ (t : Fin n → ℂˣ) (lam : m.Partition),
        LinearMap.lTensor _ (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam)
          (TauCeti.diagGL t)) (y lam) =
          ((TauCeti.weightChar ℂ (fun a => (α a : ℤ)) t : ℂˣ) : ℂ) • y lam := by
      intro t lam
      have hcomm := LinearMap.congr_fun (E.isIntertwining' (1, TauCeti.diagGL t)) y
      have hmem : (x : ⨂[ℂ]^m (Fin n → ℂ)) ∈
          TauCeti.weightSpace (TauCeti.tensorPowerRep ℂ n m) (fun a => (α a : ℤ)) := by
        rw [← weightSubspace_eq_weightSpace]; exact x.2
      have hleft : E y = (x : ⨂[ℂ]^m (Fin n → ℂ)) := E.toLinearEquiv.apply_symm_apply _
      have hrhs : TauCeti.permTensorPowerRep ℂ n m (1, TauCeti.diagGL t) (E y) =
          E (((TauCeti.weightChar ℂ (fun a => (α a : ℤ)) t : ℂˣ) : ℂ) • y) := by
        rw [hleft, TauCeti.permTensorPowerRep_apply, map_one, one_mul,
          TauCeti.apply_of_mem_weightSpace hmem t, map_smul, hleft]
      have hy_all := E.toLinearEquiv.injective (hcomm.trans hrhs)
      have h0 := congrArg (fun d => d lam) hy_all
      simp only [Representation.directSum_apply, DirectSum.lmap_apply, Representation.tprod_apply,
        MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, map_one,
        DirectSum.smul_apply] at h0
      exact h0
    have hcomp_wt : ∀ lam : m.Partition, ∃ u,
        LinearMap.lTensor _ (weylWeightSub n m α lam).subtype u = y lam :=
      fun lam => mem_range_lTensor_weightSpace_of_weight α lam (y lam) fun t => hy_wt t lam
    choose u hu using hcomp_wt
    let g : ∀ lam : m.Partition, ↥(schurWeylWeightBlock (n := n) m α lam) := fun lam =>
      ⟨⟨schurWeylWeightBlockMap m α lam (u lam), schurWeylWeightBlockMap_mem m α lam (u lam)⟩,
        (mem_schurWeylWeightBlock_map_iff m α lam _).mpr ⟨u lam, rfl⟩⟩
    refine ⟨∑ lam : m.Partition, DirectSum.lof ℂ m.Partition _ lam (g lam), Subtype.ext ?_⟩
    rw [map_sum, Submodule.coe_sum]
    have hterm : ∀ lam : m.Partition,
        ((DirectSum.coeLinearMap (fun μ : m.Partition => schurWeylWeightBlock (n := n) m α μ)
            (DirectSum.lof ℂ m.Partition _ lam (g lam)) : weightSubspace m α) :
            ⨂[ℂ]^m (Fin n → ℂ)) =
          E.toLinearEquiv (DirectSum.lof ℂ m.Partition (swSummand n m) lam (y lam)) := fun lam => by
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      change schurWeylWeightBlockMap m α lam (u lam) = _
      rw [schurWeylWeightBlockMap, LinearMap.comp_apply, hu lam]; rfl
    rw [Finset.sum_congr rfl fun lam _ => hterm lam, ← map_sum, ← directSum_eq_sum_lof _ y]
    exact E.toLinearEquiv.apply_symm_apply _

/-- Dimension of each Schur–Weyl weight block `(V_\lambda^{(n)})_\alpha \otimes S^\lambda`:
`K_{\lambda,\alpha} \dim S^\lambda`. -/
theorem finrank_schurWeylWeightBlock {n : ℕ} (m : ℕ) (α : Fin n → ℕ) (lam : m.Partition) :
    Module.finrank ℂ (schurWeylWeightBlock (n := n) m α lam) =
      TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
          (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) *
        Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
  let f := (schurWeylWeightBlockMap (n := n) m α lam).codRestrict (weightSubspace m α)
    (schurWeylWeightBlockMap_mem m α lam)
  have hfinj : Function.Injective f := fun x y hxy =>
    schurWeylWeightBlockMap_injective m α lam (congrArg Subtype.val hxy)
  have hrange : LinearMap.range f = schurWeylWeightBlock (n := n) m α lam := by
    ext x; rw [LinearMap.mem_range, mem_schurWeylWeightBlock_map_iff]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have heq := (LinearEquiv.ofInjective f hfinj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← heq.finrank_eq, Module.finrank_tensorProduct, Nat.Partition.finrank_span_youngSymmetrizer,
    mul_comm]
  congr 1
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hmap : Finsupp.mapDomain Fin.val d = fun i => if hi : i < n then α ⟨i, hi⟩ else 0 := by
    ext i; split_ifs with hi
    · simpa [d] using Finsupp.mapDomain_apply_of_injective Fin.val_injective d ⟨i, hi⟩
    · rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, rfl⟩; exact hi j.2
  have hfin := TauCeti.finrank_weightSpace_weylRepOfShape ℂ n (YoungDiagram.ofPartition lam) d
  have hd : (fun a : Fin n => (d a : ℤ)) = fun a => (α a : ℤ) := by ext a; simp [d]
  rw [hd] at hfin; rwa [← hmap]

private lemma lift_differential_weylRepOfShape_glCasimir {n m : ℕ} (lam : m.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ n)
    (w : (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ
        (TauCeti.isPolynomialRep_weylRepOfShape n
          (YoungDiagram.ofPartition lam)).isRationalRep.differential
        (TauCeti.glCasimir ℂ (Fin n)) w =
      casimirEigenvaluePartition n lam • w := by
  let V := (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule
  let _ : AddCommGroup V := inferInstance
  let dρ := (TauCeti.isPolynomialRep_weylRepOfShape n
    (YoungDiagram.ofPartition lam)).isRationalRep.differential
  let _ := LieRingModule.compLieHom V dρ; let _ := LieModule.compLieHom V dρ
  have hrep : TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ) V =
      UniversalEnvelopingAlgebra.lift ℂ dρ := by
    rw [TauCeti.UniversalEnvelopingAlgebra.representation_def]; congr 1
  rw [← hrep]; exact casimir_eigenvalue_weylRepOfShape lam hlam w

/-- **Theorem `\label{spectrum}`**: on the Schur–Weyl weight block `schurWeylWeightBlock m α lam`,
the adjacency operator `A_\alpha` acts by the scalar `\theta_{\lambda,\alpha}`
(`johnsonEigenvalue`). -/
theorem spectrum_schurWeylWeightBlock {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (hα : ∑ a : Fin n, α a = m) (lam : m.Partition) {v : weightSubspace m α}
    (hv : v ∈ schurWeylWeightBlock (n := n) m α lam) :
    adjOp m α v = johnsonEigenvalue lam α • v := by
  by_cases hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ n
  · rw [mem_schurWeylWeightBlock_map_iff] at hv
    obtain ⟨z, hz⟩ := hv
    have hdiag : ∀ u, diagGlCasimir n m (schurWeylWeightBlockMap (n := n) m α lam u) =
        casimirEigenvaluePartition n lam • schurWeylWeightBlockMap (n := n) m α lam u := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a w =>
        rw [schurWeylWeightBlockMap_tmul]
        let f := weylRepIntertwiningOfIdeal (n := n) lam a
        have hint : Representation.IsIntertwiningMap
            (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))
            (TauCeti.tensorPowerRep ℂ n m) f.toLinearMap :=
          ⟨fun g x => LinearMap.congr_fun (f.isIntertwining' g) x⟩
        have hlift := (TauCeti.isPolynomialRep_weylRepOfShape n
          (YoungDiagram.ofPartition lam)).isRationalRep.map_lift_differential_apply
          (TauCeti.isPolynomialRep_tensorPowerRep n m).isRationalRep hint
          (TauCeti.glCasimir ℂ (Fin n)) (w : _)
        rw [← diagGlCasimir_eq_lift_differential n m,
          Representation.IntertwiningMap.coe_toLinearMap] at hlift
        rw [← hlift, lift_differential_weylRepOfShape_glCasimir lam hlam (w : _), map_smul]
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, smul_add]
    have hsplit := diagGlCasimir_on_weightSubspace α v
    rw [← hz, hdiag z, hz] at hsplit
    have hoff : (casimirOffDiagOnWeight m α v : ⨂[ℂ]^m (Fin n → ℂ)) =
        (casimirEigenvaluePartition n lam - ∑ a : Fin n, (α a : ℂ) ^ 2) •
          (v : ⨂[ℂ]^m (Fin n → ℂ)) := by
      rw [sub_smul]; exact eq_sub_of_add_eq' hsplit.symm
    apply Subtype.ext
    rw [adjacency_formula m α hα, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, SetLike.val_smul, Submodule.coe_sub,
      SetLike.val_smul, hoff, ← sub_smul, smul_smul, johnsonEigenvalue_def, SetLike.val_smul]
  · have hbot : (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule ((TauCeti.weylModuleOfShape_eq_bot_iff (k := ℂ)
        (n := n) (YoungDiagram.ofPartition lam)).mpr (Nat.lt_of_not_le hlam))
    have hz0 : ∀ u : (Ideal.span {lam.youngSymmetrizer ℂ} :
          Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin m)))) ⊗[ℂ] ↥(weylWeightSub n m α lam),
        u = 0 := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul a w =>
        have hwmem : w.1.1 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ w.1.2)
        have hw0 : w = 0 := Subtype.ext (Subtype.ext hwmem)
        rw [hw0, TensorProduct.tmul_zero]
      | add _ _ hx hy => rw [hx, hy, add_zero]
    rw [mem_schurWeylWeightBlock_map_iff] at hv
    obtain ⟨z, hz⟩ := hv
    rw [hz0 z, map_zero] at hz
    have hv0 : v = 0 := Subtype.ext hz.symm
    rw [hv0, map_zero, smul_zero]

/-- Full eigenspace decomposition of `A_\alpha`: the `\theta`-eigenspace of `adjOp m α` is the
direct sum of all Schur–Weyl weight blocks whose eigenvalue `\theta_{\lambda,\alpha}` equals
`\theta`. -/
theorem eigenspace_eq_iSup_schurWeylWeightBlock {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (hα : ∑ a : Fin n, α a = m) (θ : ℂ) :
    Module.End.eigenspace (R := ℂ) (M := ↥(weightSubspace m α)) (adjOp m α) θ =
      (⨆ lam ∈ Finset.univ.filter (fun lam : m.Partition => johnsonEigenvalue lam α = θ),
        schurWeylWeightBlock (n := n) m α lam : Submodule ℂ ↥(weightSubspace m α)) := by
  classical
  have hInt := isInternal_schurWeylWeightBlock (n := n) m α
  let e := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun lam : m.Partition => schurWeylWeightBlock (n := n) m α lam) hInt
  apply le_antisymm
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    obtain ⟨f, rfl⟩ := e.surjective v
    have he_coe : ∀ u, e u = DirectSum.coeLinearMap
        (fun lam : m.Partition => schurWeylWeightBlock (n := n) m α lam) u := fun _ => rfl
    have hsum : e f = ∑ lam : m.Partition, (f lam : weightSubspace m α) := by
      rw [he_coe]
      conv_lhs => rw [directSum_eq_sum_lof _ f]
      simp [map_sum, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    have hadj : adjOp m α (∑ lam : m.Partition, (f lam : weightSubspace m α)) =
        ∑ lam : m.Partition, johnsonEigenvalue lam α • (f lam : weightSubspace m α) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun lam _ => spectrum_schurWeylWeightBlock m α hα lam (f lam).2
    rw [hsum] at hv ⊢
    rw [hadj, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hv
    let g : ⨁ lam : m.Partition, schurWeylWeightBlock (n := n) m α lam :=
      ∑ lam : m.Partition, DirectSum.lof ℂ m.Partition _ lam
        ((johnsonEigenvalue lam α - θ) • f lam)
    have hg : e g = 0 := by
      rw [he_coe]
      simpa [g, map_sum, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of, sub_smul] using hv
    have hg0 : g = 0 := e.injective (hg.trans (map_zero _).symm)
    have hzero : ∀ lam : m.Partition, johnsonEigenvalue lam α ≠ θ → f lam = 0 := fun lam hne => by
      have hlam := congrArg (fun d => d lam) hg0
      rw [DirectSum.sum_apply, Finset.sum_eq_single lam] at hlam
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply] at hlam
        exact (smul_eq_zero.mp hlam).resolve_left (sub_ne_zero.mpr hne)
      · intro μ _ hμ; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hμ.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    refine Submodule.sum_mem _ fun lam _ => ?_
    by_cases hθ : johnsonEigenvalue lam α = θ
    · exact Submodule.mem_iSup_of_mem lam
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩) (f lam).2)
    · rw [hzero lam hθ, ZeroMemClass.coe_zero]; exact Submodule.zero_mem _
  · refine iSup₂_le fun lam hlam v hv => ?_
    rw [Module.End.mem_eigenspace_iff, spectrum_schurWeylWeightBlock m α hα lam hv,
      (Finset.mem_filter.mp hlam).2]

/-- Multiplicity formula for an eigenvalue `\theta` of `A_\alpha`:
`\sum_{\theta_{\lambda,\alpha} = \theta} K_{\lambda,\alpha} \dim S^\lambda`. -/
theorem finrank_eigenspace_adjOp {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (hα : ∑ a : Fin n, α a = m) (θ : ℂ) :
    Module.finrank ℂ
        (Module.End.eigenspace (R := ℂ) (M := ↥(weightSubspace m α)) (adjOp m α) θ) =
      ∑ lam ∈ Finset.univ.filter (fun lam : m.Partition => johnsonEigenvalue lam α = θ),
        TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
            (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) *
          Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
  let S := Finset.univ.filter (fun lam : m.Partition => johnsonEigenvalue lam α = θ)
  let B := fun lam : m.Partition => schurWeylWeightBlock (n := n) m α lam
  have heq : Module.End.eigenspace (R := ℂ) (M := ↥(weightSubspace m α)) (adjOp m α) θ =
      ⨆ lam : S, B lam.1 := by
    rw [eigenspace_eq_iSup_schurWeylWeightBlock m α hα θ, iSup_subtype']
  have hsub : iSupIndep (fun lam : S => B lam.1) :=
    (isInternal_schurWeylWeightBlock (n := n) m α).submodule_iSupIndep.comp Subtype.val_injective
  rw [heq, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hsub]
  simp_rw [B, finrank_schurWeylWeightBlock]
  exact Finset.sum_coe_sort S fun lam =>
    TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
        (fun i => if hi : i < n then α ⟨i, hi⟩ else 0) *
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam)

/-- Commutant algebra `\mathrm{End}_{S_m}(\mathcal{C}_\alpha)`. -/
def commutantEnd {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    Subalgebra ℂ (Module.End ℂ (weightSubspace m α)) where
  carrier := {B | ∀ σ : Equiv.Perm (Fin m), Commute B (permAlphaRep m α σ)}
  mul_mem' hA hB σ := (hA σ).mul_left (hB σ)
  one_mem' _ := Commute.one_left _
  add_mem' hA hB σ := (hA σ).add_left (hB σ)
  zero_mem' _ := Commute.zero_left _
  algebraMap_mem' r _ := Algebra.commutes r _

@[simp]
theorem mem_commutantEnd {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (B : Module.End ℂ (weightSubspace m α)) :
    B ∈ commutantEnd m α ↔ ∀ σ : Equiv.Perm (Fin m), Commute B (permAlphaRep m α σ) :=
  Iff.rfl

private lemma commute_permAlphaAlgHom_of_mem_commutantEnd {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    {B : Module.End ℂ (weightSubspace m α)} (hB : B ∈ commutantEnd m α)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin m))) :
    Commute B (permAlphaAlgHom m α a) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ => rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]; exact hB σ
  | add f g hf hg => rw [map_add]; exact hf.add_right hg
  | smul r f hf => rw [map_smul]; exact hf.smul_right r

/-- The adjacency operator `A_\alpha` commutes with every `S_m`-equivariant endomorphism of
`\mathcal{C}_\alpha`. -/
theorem commute_adjOp_of_mem_commutantEnd {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    {B : Module.End ℂ (weightSubspace m α)} (hB : B ∈ commutantEnd m α) :
    Commute (adjOp m α) B := by
  have hT : Commute B (permAlphaAlgHom m α (transpositionClassSum m)) :=
    commute_permAlphaAlgHom_of_mem_commutantEnd m α hB (transpositionClassSum m)
  rw [permAlphaAlgHom_transpositionClassSum, ← Module.End.one_eq_id] at hT
  have hsub := hT.symm.sub_left
    (Commute.smul_left (Commute.one_left B) (∑ a : Fin n, ((α a).choose 2 : ℂ)))
  simpa only [add_sub_cancel_right] using hsub

/-- `A_\alpha` lies in `\mathrm{End}_{S_m}(\mathcal{C}_\alpha)`. -/
theorem adjOp_mem_commutantEnd {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    adjOp m α ∈ commutantEnd m α := by
  intro σ
  have hcomm := (Subalgebra.mem_center_iff.mp (transpositionClassSum_mem_center m))
    (MonoidAlgebra.single σ (1 : ℂ))
  have hT : Commute (adjOp m α + (∑ a : Fin n, ((α a).choose 2 : ℂ)) • (1 : Module.End ℂ _))
      (permAlphaRep m α σ) := by
    have hmap := congrArg (permAlphaAlgHom m α) hcomm
    rw [map_mul, map_mul, Representation.asAlgebraHom_single_one,
      permAlphaAlgHom_transpositionClassSum, ← Module.End.one_eq_id] at hmap
    exact hmap.symm
  have hsub := hT.sub_left
    (Commute.smul_left (Commute.one_left _) (∑ a : Fin n, ((α a).choose 2 : ℂ)))
  simpa only [add_sub_cancel_right] using hsub

/-- **Centrality Theorem (`§5.3`)**: `A_\alpha` belongs to the center of the commutant algebra
`\mathrm{End}_{S_m}(\mathcal{C}_\alpha)`. -/
theorem adjOp_mem_center_commutantEnd {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    (⟨adjOp m α, adjOp_mem_commutantEnd m α⟩ : commutantEnd m α) ∈
      Subalgebra.center ℂ (commutantEnd m α) := by
  rw [Subalgebra.mem_center_iff]; intro B
  exact Subtype.ext (commute_adjOp_of_mem_commutantEnd m α B.2).symm.eq

end SchurWeylSpectrum

/-! ### 4. Classical Johnson Graph Spectrum (`§5.4`) -/

section ClassicalJohnsonSpectrum

/-- Casimir eigenvalue `c_\lambda = (m - j)(m - j + 1) + j(j - 1)` for a two-row partition
`\lambda = (m - j, j)` (`n = 2`). -/
theorem casimirEigenvaluePartition_twoRow (m j : ℕ) (hj : 2 * j ≤ m) :
    casimirEigenvaluePartition 2 (Nat.Partition.twoRow m j hj) =
      ((m : ℂ) - j) * ((m : ℂ) - j + 1) + (j : ℂ) * ((j : ℂ) - 1) := by
  rw [casimirEigenvaluePartition_def, casimirEigenvalue_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [YoungDiagram.rowLen_ofPartition_twoRow_zero, YoungDiagram.rowLen_ofPartition_twoRow_one,
    Nat.cast_sub (by omega : j ≤ m)]
  norm_num; ring

/-- **Classical Johnson graph spectrum (`§5.4`)**: for `n = 2`, `\alpha = (m - k, k)`, and
`\lambda = (m - j, j)` with `j \le \min(k, m - k)`,
`\theta_{(m-j,j),(m-k,k)} = (k - j)(m - k - j) - j`. -/
theorem johnsonEigenvalue_twoRow (m k j : ℕ) (hk : k ≤ m) (hj : j ≤ min k (m - k)) :
    johnsonEigenvalue (Nat.Partition.twoRow m j (by omega)) (![m - k, k] : Fin 2 → ℕ) =
      ((k : ℂ) - j) * ((m : ℂ) - k - j) - j := by
  rw [johnsonEigenvalue_def, casimirEigenvaluePartition_twoRow m j (by omega), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Nat.cast_sub hk]
  norm_num; ring

end ClassicalJohnsonSpectrum

end Papers.arxiv_2607_13208
