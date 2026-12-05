module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.Fayers
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Papers.arxiv_2604_20390.Amalgam
public import Papers.arxiv_2604_20390.FayersPairing
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.Symmetric.Factorization
import TauCeti.RepresentationTheory.Symmetric.Relabel
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
import TauCeti.RepresentationTheory.Symmetric.Specht.Module

/-!
# Brown's Amalgam Determinant Identities and Exterior-Power Picture

Formalization of Sections 3.5--3.8 of Francis Brown, *Multivariable Vandermonde determinants,
amalgams of matrices and Specht modules* (`arXiv:2604.20390v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3.5 (Theorem 3.6): `det_amalgam_eq_sum_fayersPhi`.
* Section 3.5 (Remark 3.7): `det_amalgam_eq_dotProduct_fayersPhi`.
* Section 3.5 (Theorem 3.8): `symDetKappa`, `symDetKappa_eq_zero_iff`,
  `symDetKappa_colSuperstandard`, `symDetKappa_mul_det_amalgam`, `brownHookProd_mul_det_amalgam`,
  `sum_kronecker_eq_brownHookProd_mul_det`.
* Section 3.6 (Subsections 3.6.1 and 3.6.2, $m = n = 2$ and $m = 3, n = 2$):
  `det_amalgam_two_two`, `det_amalgam_three_two`.
* Sections 3.7--3.8 (tabloid-functional and exterior-power realizations in the proofs of
  Theorems 3.6 and 3.8): `rectTabloidLeftEval`, `rectTabloidRightEval`, `amalgamTensorEval`,
  `amalgamTensorEval_detTensor`, `amalgamExtElement`, `exteriorPowerTopEquiv_amalgamExtElement`.
-/

@[expose] public section

open scoped BigOperators Matrix TensorProduct

namespace Papers.arxiv_2604_20390

open TauCeti YoungDiagram

/-! ### 1. Tabloid Functionals and Amalgam Tensor Evaluation -/

/-- Tabloid functional on `M^{n^m}` sending `{u}` to `∏ k, A k (rowIndex u k)`. -/
noncomputable def rectTabloidLeftEval {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) :
    (permutationModule (R := R) (shapePartition (YoungDiagram.rectangle m n))).V →ₗ[R] R :=
  (permutationModuleBasis (R := R) (shapePartition (YoungDiagram.rectangle m n))).constr R fun q ↦
    let u := Classical.choose (YoungTableau.tabloid_surjective q)
    ∏ k : Fin (YoungDiagram.rectangle m n).card, A (Fin.cast (YoungDiagram.card_rectangle m n) k)
      ⟨YoungTableau.rowIndex u k,
        (YoungDiagram.mem_rectangle_iff.mp (YoungTableau.rowIndex_colIndex_mem u k)).1⟩

/-- Evaluation of `rectTabloidLeftEval` on `MonoidAlgebra.single (tabloid u) 1`. -/
@[simp] theorem rectTabloidLeftEval_single {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (u : YoungTableau (YoungDiagram.rectangle m n)) :
    rectTabloidLeftEval A (MonoidAlgebra.single (YoungTableau.tabloid u) (1 : R)) =
      ∏ k : Fin (YoungDiagram.rectangle m n).card,
        A (Fin.cast (YoungDiagram.card_rectangle m n) k) ⟨YoungTableau.rowIndex u k,
          (YoungDiagram.mem_rectangle_iff.mp (YoungTableau.rowIndex_colIndex_mem u k)).1⟩ := by
  rw [rectTabloidLeftEval, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  exact Finset.prod_congr rfl fun k _ ↦ congrArg (A _) (Fin.ext (congrFun
    (YoungTableau.tabloid_eq_iff_rowIndex_eq.mp (Classical.choose_spec
      (YoungTableau.tabloid_surjective (YoungTableau.tabloid u)))) k))

/-- Tabloid functional on `M^{m^n}` sending `{v}` to `∏ k, B k (rowIndex v k)`. -/
noncomputable def rectTabloidRightEval {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R) :
    (permutationModule (R := R)
      (shapePartition (YoungDiagram.rectangle m n).transpose)).V →ₗ[R] R :=
  (permutationModuleBasis (R := R)
    (shapePartition (YoungDiagram.rectangle m n).transpose)).constr R fun q ↦
      let v := Classical.choose (YoungTableau.tabloid_surjective q)
      ∏ k : Fin (YoungDiagram.rectangle m n).transpose.card,
        B (Fin.cast ((YoungDiagram.card_transpose _).trans (YoungDiagram.card_rectangle m n)) k)
          ⟨YoungTableau.rowIndex v k, (YoungDiagram.mem_rectangle_iff.mp
            (YoungDiagram.mem_transpose.mp (YoungTableau.rowIndex_colIndex_mem v k))).2⟩

/-- Evaluation of `rectTabloidRightEval` on `MonoidAlgebra.single (tabloid v) 1`. -/
@[simp] theorem rectTabloidRightEval_single {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (v : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    rectTabloidRightEval B (MonoidAlgebra.single (YoungTableau.tabloid v) (1 : R)) =
      ∏ k : Fin (YoungDiagram.rectangle m n).transpose.card,
        B (Fin.cast ((YoungDiagram.card_transpose _).trans (YoungDiagram.card_rectangle m n)) k)
          ⟨YoungTableau.rowIndex v k, (YoungDiagram.mem_rectangle_iff.mp
            (YoungDiagram.mem_transpose.mp (YoungTableau.rowIndex_colIndex_mem v k))).2⟩ := by
  rw [rectTabloidRightEval, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  exact Finset.prod_congr rfl fun k _ ↦ congrArg (B _) (Fin.ext (congrFun
    (YoungTableau.tabloid_eq_iff_rowIndex_eq.mp (Classical.choose_spec
      (YoungTableau.tabloid_surjective (YoungTableau.tabloid v)))) k))

private def rectCell' {m n : ℕ} (i : Fin m) (j : Fin n) : ↥(YoungDiagram.rectangle m n).cells :=
  ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩

private def rectCellEquiv' {m n : ℕ} (t : YoungTableau (YoungDiagram.rectangle m n)) :
    Fin n × Fin m ≃ Fin (YoungDiagram.rectangle m n).card :=
  ⟨fun p ↦ t (rectCell' p.2 p.1), fun k ↦
    let hc := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp (t.symm k).2)
    (⟨(t.symm k).1.2, hc.2⟩, ⟨(t.symm k).1.1, hc.1⟩),
   fun ⟨_, _⟩ ↦ by ext <;> simp [rectCell'],
   fun k ↦ by dsimp only; rw [show rectCell' _ _ = t.symm k from Subtype.ext rfl]; simp⟩

private lemma colPerm_mem_row' {m n : ℕ} (t : YoungTableau (YoungDiagram.rectangle m n))
    {q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card)}
    (hq : q ∈ YoungTableau.colSubgroup t) (j : Fin n) (i : Fin m) :
    ((rectCellEquiv' t).symm (q (rectCellEquiv' t (j, i)))).1 = j := by
  have hcol := (YoungTableau.mem_colSubgroup.mp hq) (rectCellEquiv' t (j, i))
  apply Fin.ext; change (t.symm (q (rectCellEquiv' t (j, i))) : ℕ × ℕ).2 = j.1
  rw [← YoungTableau.colIndex_def, hcol]; exact YoungTableau.colIndex_apply t _

private noncomputable def colSubgroupEquivFun {m n : ℕ}
    (t : YoungTableau (YoungDiagram.rectangle m n)) :
    YoungTableau.colSubgroup t ≃ (Fin n → Equiv.Perm (Fin m)) where
  toFun q j :=
    let e := (rectCellEquiv' t).symm.permCongr q.1
    Equiv.ofBijective (fun i ↦ (e (j, i)).2) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ congrArg Prod.snd <| e.injective <| Prod.ext
        ((colPerm_mem_row' t q.2 j i₁).trans (colPerm_mem_row' t q.2 j i₂).symm) h, rfl⟩)
  invFun f := ⟨(rectCellEquiv' t).permCongr (Equiv.prodCongrRight f), by
    rw [YoungTableau.mem_colSubgroup]; intro k; set p := (rectCellEquiv' t).symm k
    have hk : ((rectCellEquiv' t).permCongr (Equiv.prodCongrRight f)) k =
        t (rectCell' (f p.1 p.2) p.1) := by
      simp [rectCellEquiv', p]
    rw [hk, YoungTableau.colIndex_apply]
    conv_rhs => rw [← (rectCellEquiv' t).apply_symm_apply k]
    exact (YoungTableau.colIndex_apply t (rectCell' p.2 p.1)).symm⟩
  left_inv q := Subtype.ext <| Equiv.ext fun k ↦ by
    set p := (rectCellEquiv' t).symm k
    rw [Equiv.permCongr_apply]
    have hp : Equiv.prodCongrRight (fun j ↦
          let e := (rectCellEquiv' t).symm.permCongr q.1
          Equiv.ofBijective (fun i ↦ (e (j, i)).2) ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i₁ i₂ h ↦ congrArg Prod.snd <| e.injective <| Prod.ext
              ((colPerm_mem_row' t q.2 j i₁).trans (colPerm_mem_row' t q.2 j i₂).symm) h, rfl⟩))
          p = (rectCellEquiv' t).symm (q.1 (rectCellEquiv' t p)) :=
      Prod.ext (colPerm_mem_row' t q.2 p.1 p.2).symm rfl
    rw [hp, (rectCellEquiv' t).apply_symm_apply, (rectCellEquiv' t).apply_symm_apply]
  right_inv f := funext fun j ↦ Equiv.ext fun i ↦ by simp [rectCellEquiv', rectCell']

/-- Evaluating `rectTabloidLeftEval A` on a polytabloid yields `rectColMinor A t`. -/
theorem rectTabloidLeftEval_polytabloid {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (t : YoungTableau (YoungDiagram.rectangle m n)) :
    rectTabloidLeftEval A (YoungTableau.polytabloid (R := R) t) = rectColMinor A t := by
  classical
  rw [YoungTableau.polytabloid_eq_sum, map_sum, rectColMinor_def]
  simp_rw [Matrix.det_apply']; rw [Fintype.prod_sum]
  refine (Fintype.sum_equiv (colSubgroupEquivFun t).symm _ _ fun f ↦ ?_).symm
  set q := (colSubgroupEquivFun t).symm f
  rw [map_smul, ← YoungTableau.tabloid_relabel, rectTabloidLeftEval_single, smul_eq_mul]
  have hsign : ∏ j : Fin n, ((Equiv.Perm.sign (f j) : ℤ) : R) =
      ((Equiv.Perm.sign q.1 : ℤ) : R) := by
    change _ = ((Equiv.Perm.sign ((rectCellEquiv' t).permCongr (Equiv.prodCongrRight f)) : ℤ) : R)
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
    exact (map_prod ((Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)) _ _).symm
  rw [Finset.prod_mul_distrib, hsign]; refine congrArg (_ * ·) ?_
  rw [← Fintype.prod_prod_type (fun p : Fin n × Fin m ↦ rectColSubmatrix A t p.1 (f p.1 p.2) p.2)]
  refine Fintype.prod_equiv (rectCellEquiv' (YoungTableau.relabel q.1 t)) _ _ fun ⟨j, i⟩ ↦ ?_
  have hact : q.1 (t (rectCell' i j)) = t (rectCell' (f j i) j) := by
    change (rectCellEquiv' t) (Equiv.prodCongrRight f
      ((rectCellEquiv' t).symm (rectCellEquiv' t (j, i)))) = _
    rw [(rectCellEquiv' t).symm_apply_apply]; rfl
  rw [rectColSubmatrix_apply]; refine congrArg₂ A (Fin.ext ?_) (Fin.ext ?_)
  · change _ = (YoungTableau.relabel q.1 t (rectCell' i j)).val
    rw [YoungTableau.relabel_apply, hact]; rfl
  · change i.1 = YoungTableau.rowIndex (YoungTableau.relabel q.1 t)
      (YoungTableau.relabel q.1 t (rectCell' i j))
    rw [YoungTableau.rowIndex_apply]; rfl

/-- Evaluating `rectTabloidRightEval B` on a polytabloid gives `rectConjColMinor B s`. -/
theorem rectTabloidRightEval_polytabloid {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    rectTabloidRightEval B (YoungTableau.polytabloid (R := R) s) = rectConjColMinor B s := by
  classical
  let eFin : Fin (YoungDiagram.rectangle m n).transpose.card ≃
      Fin (YoungDiagram.rectangle n m).card :=
    finCongr (by simp [YoungDiagram.card_transpose, Nat.mul_comm])
  let B' : Matrix (Fin (n * m)) (Fin n) R := B.submatrix (finCongr (Nat.mul_comm n m)) id
  rw [rectConjColMinor_eq_rectColMinor, ← rectTabloidLeftEval_polytabloid B' (conjRectTableau s),
    YoungTableau.polytabloid_eq_sum, YoungTableau.polytabloid_eq_sum, map_sum, map_sum]
  have hsymm (x) : ((conjRectTableau s).symm x).1 = (s.symm (eFin.symm x)).1 := by
    set c := s.symm (eFin.symm x)
    have hc := YoungDiagram.mem_rectangle_iff.mp (YoungDiagram.mem_transpose.mp
      ((YoungDiagram.mem_cells _).mp c.2))
    let c' : ↥(YoungDiagram.rectangle n m).cells :=
      ⟨c.1, (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨hc.2, hc.1⟩)⟩
    have hval : conjRectTableau s c' = x := Fin.ext (by
      have hv := conjRectTableau_apply_val s ⟨c.1.1, hc.2⟩ ⟨c.1.2, hc.1⟩
      simpa [eFin, c'] using hv.trans (congrArg Fin.val (s.apply_symm_apply (eFin.symm x))))
    exact congrArg Subtype.val ((Equiv.symm_apply_eq (conjRectTableau s)).mpr hval.symm)
  have hs (x) : ((conjRectTableau s).symm x : ℕ × ℕ).2 = (s.symm (eFin.symm x) : ℕ × ℕ).2 :=
    congrArg Prod.snd (hsymm x)
  have heq (q) : q ∈ YoungTableau.colSubgroup s ↔
      eFin.permCongr q ∈ YoungTableau.colSubgroup (conjRectTableau s) := by
    simp only [YoungTableau.mem_colSubgroup, YoungTableau.colIndex_def]
    exact ⟨fun h k ↦ by simpa [hs] using h (eFin.symm k),
      fun h k ↦ by simpa [hs] using h (eFin k)⟩
  let eCol : YoungTableau.colSubgroup s ≃ YoungTableau.colSubgroup (conjRectTableau s) :=
    ⟨fun q ↦ ⟨eFin.permCongr q.1, (heq q.1).mp q.2⟩,
     fun q' ↦ ⟨eFin.symm.permCongr q'.1, (heq _).mpr (by
       rw [show eFin.permCongr (eFin.symm.permCongr q'.1) = q'.1 from by ext x; simp]
       exact q'.2)⟩,
     fun _ ↦ Subtype.ext (by ext x; simp), fun _ ↦ Subtype.ext (by ext x; simp)⟩
  refine Fintype.sum_equiv eCol _ _ fun q ↦ ?_
  rw [map_smul, map_smul, ← YoungTableau.tabloid_relabel, ← YoungTableau.tabloid_relabel,
    rectTabloidRightEval_single, rectTabloidLeftEval_single, smul_eq_mul, smul_eq_mul]
  refine congrArg₂ (· * ·) (congrArg _ (by simp [eCol, Equiv.Perm.sign_permCongr]))
    (Fintype.prod_equiv eFin _ _ fun k ↦ congrArg₂ B (Fin.ext (by simp [eFin])) (Fin.ext ?_))
  have hqinv : (eFin.permCongr q.1)⁻¹ (eFin k) = eFin (q.1⁻¹ k) :=
    (Equiv.symm_apply_eq (eFin.permCongr q.1)).mpr (by simp)
  change YoungTableau.rowIndex (YoungTableau.relabel q.1 s) k = YoungTableau.rowIndex
    (YoungTableau.relabel (eFin.permCongr q.1) (conjRectTableau s)) (eFin k)
  rw [YoungTableau.rowIndex_relabel, YoungTableau.rowIndex_relabel, hqinv,
    YoungTableau.rowIndex_def, YoungTableau.rowIndex_def]
  exact ((hsymm _).trans (congrArg (fun y ↦ (s.symm y).1) (eFin.symm_apply_apply _))
    |> congrArg Prod.fst).symm

/-- Linear evaluation functional `M^μ ⊗[ℚ] M^{μ^t} →ₗ[ℚ] ℚ` associated to `A` and `B`. -/
noncomputable def amalgamTensorEval {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin m) ℚ) (B : Matrix (Fin (m * n)) (Fin n) ℚ) :
    Mμ (YoungDiagram.rectangle m n) ⊗[ℚ] Mμt (YoungDiagram.rectangle m n) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (rectTabloidLeftEval A) (rectTabloidRightEval B))

/-- Evaluation of `amalgamTensorEval A B` on a pure tensor. -/
@[simp] theorem amalgamTensorEval_tmul {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin m) ℚ) (B : Matrix (Fin (m * n)) (Fin n) ℚ)
    (x : Mμ (YoungDiagram.rectangle m n)) (y : Mμt (YoungDiagram.rectangle m n)) :
    amalgamTensorEval A B (x ⊗ₜ[ℚ] y) = rectTabloidLeftEval A x * rectTabloidRightEval B y := rfl

/-- Evaluating `amalgamTensorEval A B` on `detTensor` gives `(A ⋆ B).det`. -/
theorem amalgamTensorEval_detTensor {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin m) ℚ) (B : Matrix (Fin (m * n)) (Fin n) ℚ) :
    amalgamTensorEval A B (detTensor (YoungDiagram.rectangle m n)) = (A ⋆ B).det := by
  let μ := YoungDiagram.rectangle m n
  let e : Fin μ.card ≃ Fin (m * n) := finCongr (YoungDiagram.card_rectangle m n)
  rw [detTensor_def, map_sum, Matrix.det_apply']
  refine Fintype.sum_equiv e.permCongr _ _ fun σ ↦ ?_
  rw [map_smul, amalgamTensorEval_tmul (m := m) (n := n), rectTabloidLeftEval_single,
    rectTabloidRightEval_single, smul_eq_mul]
  let τ : Equiv.Perm (Fin (m * n)) := e.permCongr σ
  rw [show (Equiv.Perm.sign σ : ℚ) = (Equiv.Perm.sign τ : ℚ) by
    simp [τ, Equiv.Perm.sign_permCongr]]
  refine congrArg (_ * ·) (Eq.trans (congrArg (_ * ·) (Fintype.prod_equiv (eCard μ) _
    (fun k ↦ B (e k) ⟨YoungTableau.rowIndex (YoungTableau.relabel ((eCard μ).symm.permCongr σ)
      (StandardYoungTableau.colSuperstandard μ).transpose.toTableau) ((eCard μ).symm k),
      (YoungDiagram.mem_rectangle_iff.mp (YoungDiagram.mem_transpose.mp
        (YoungTableau.rowIndex_colIndex_mem _ ((eCard μ).symm k)))).2⟩) fun k ↦ by
      simp only [StandardYoungTableau.transpose_toTableau, Equiv.symm_apply_apply]
      exact congrArg (B · _) (Fin.ext (by simp [e])))) ?_)
  rw [← Finset.prod_mul_distrib]
  refine (Fintype.prod_equiv e _ (fun r : Fin (m * n) ↦ (A ⋆ B) r (τ⁻¹ r)) fun k ↦ ?_).trans
    (Fintype.prod_equiv τ⁻¹ _ (fun r ↦ (A ⋆ B) (τ r) r) fun _ ↦ by simp)
  have hτk : τ⁻¹ (e k) = e (σ⁻¹ k) := (Equiv.symm_apply_eq τ).mpr (by simp [τ])
  have hinv : ((eCard μ).symm.permCongr σ)⁻¹ ((eCard μ).symm k) = (eCard μ).symm (σ⁻¹ k) :=
    (Equiv.symm_apply_eq _).mpr (by simp)
  refine congrArg₂ (· * ·) (congrArg (A (e k)) (Fin.ext ?_)) (congrArg (B (e k)) (Fin.ext ?_))
  · dsimp only; rw [YoungTableau.rowIndex_relabel, rowIndex_colSuperstandard_rectangle]
    exact congrArg (fun x ↦ ((amalgamEquiv m n).symm x).1.val) hτk.symm
  · dsimp only; rw [YoungTableau.rowIndex_relabel, hinv,
      rowIndex_transpose_colSuperstandard_rectangle]
    exact congrArg (fun x ↦ ((amalgamEquiv m n).symm x).2.val) hτk.symm

/-- Evaluating `amalgamTensorEval A B` on `phiTensor` yields the `fayersPhi` minor sum. -/
theorem amalgamTensorEval_phiTensor {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin m) ℚ) (B : Matrix (Fin (m * n)) (Fin n) ℚ) :
    amalgamTensorEval A B (phiTensor (YoungDiagram.rectangle m n)) =
      ∑ α : StandardYoungTableau (YoungDiagram.rectangle m n),
        ∑ β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose,
          (fayersPhi (YoungDiagram.rectangle m n) α β : ℚ) *
            rectColMinor A α.toTableau * rectConjColMinor B β.toTableau := by
  rw [phiTensor_def, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, amalgamTensorEval_tmul (m := m) (n := n), rectTabloidLeftEval_polytabloid,
    rectTabloidRightEval_polytabloid, smul_eq_mul, mul_assoc]

/-- Evaluating `amalgamTensorEval A B` on `rhoTensor` yields the antisymmetrized minor sum. -/
theorem amalgamTensorEval_rhoTensor {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin m) ℚ) (B : Matrix (Fin (m * n)) (Fin n) ℚ)
    (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) :
    amalgamTensorEval A B (rhoTensor (YoungDiagram.rectangle m n) α β) =
      ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
        (Equiv.Perm.sign σ : ℚ) * rectColMinor A (YoungTableau.relabel σ α.toTableau) *
          rectConjColMinor B (YoungTableau.relabel
            ((eCard (YoungDiagram.rectangle m n)).symm.permCongr σ) β.toTableau) := by
  rw [rhoTensor_def, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, amalgamTensorEval_tmul (m := m) (n := n), rectTabloidLeftEval_polytabloid,
    rectTabloidRightEval_polytabloid, smul_eq_mul, mul_assoc]

/-! ### 2. Exterior-Power Realization -/

/-- The `k`-th row vector of `A : Matrix (Fin (m * n)) (Fin m) R` in `Fin m → R`. -/
def rowVec {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin m) R) (k : Fin (m * n)) :
    Fin m → R := A k

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin m) R) (k : Fin (m * n)) :
    rowVec A k = A k := rfl

/-- Coordinatewise evaluation of `rowVec`. -/
@[simp, grind =] theorem rowVec_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin m) R)
    (k : Fin (m * n)) (i : Fin m) : rowVec A k i = A k i := rfl

/-- The `k`-th row vector of `B : Matrix (Fin (m * n)) (Fin n) R` in `Fin n → R`. -/
def colVec {m n : ℕ} {R : Type*} (B : Matrix (Fin (m * n)) (Fin n) R) (k : Fin (m * n)) :
    Fin n → R := B k

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {m n : ℕ} {R : Type*} (B : Matrix (Fin (m * n)) (Fin n) R) (k : Fin (m * n)) :
    colVec B k = B k := rfl

/-- Coordinatewise evaluation of `colVec`. -/
@[simp, grind =] theorem colVec_apply {m n : ℕ} {R : Type*} (B : Matrix (Fin (m * n)) (Fin n) R)
    (k : Fin (m * n)) (j : Fin n) : colVec B k j = B k j := rfl

/-- The `k`-th row tensor `rowVec A k ⊗ₜ colVec B k ∈ (Fin m → R) ⊗[R] (Fin n → R)`. -/
noncomputable def amalgamRowTensor {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) (k : Fin (m * n)) :
    (Fin m → R) ⊗[R] (Fin n → R) := rowVec A k ⊗ₜ[R] colVec B k

/-- Definitional unfolding of `amalgamRowTensor`. -/
theorem amalgamRowTensor_def {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) (k : Fin (m * n)) :
    amalgamRowTensor A B k = rowVec A k ⊗ₜ[R] colVec B k := rfl

/-- The top-degree exterior element `⋀_{k=0}^{mn-1} (rowVec A k ⊗ₜ colVec B k)`. -/
noncomputable def amalgamExtElement {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    ⋀[R]^(m * n) ((Fin m → R) ⊗[R] (Fin n → R)) :=
  exteriorPower.ιMulti R (m * n) (amalgamRowTensor A B)

/-- Definitional unfolding of `amalgamExtElement`. -/
theorem amalgamExtElement_def {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    amalgamExtElement A B = exteriorPower.ιMulti R (m * n) (amalgamRowTensor A B) := rfl

/-- Transporting `amalgamExtElement A B` via the column-major tensor basis gives `(A ⋆ B).det`. -/
theorem exteriorPowerTopEquiv_amalgamExtElement {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    (((Pi.basisFun R (Fin m)).tensorProduct (Pi.basisFun R (Fin n))).reindex
      (amalgamEquiv m n)).exteriorPowerTopEquiv (amalgamExtElement A B) = (A ⋆ B).det := by
  rw [amalgamExtElement_def, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
    Module.Basis.det_apply, ← Matrix.det_transpose (A ⋆ B)]
  exact congrArg Matrix.det (Matrix.ext fun c r ↦ by
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, amalgamRowTensor_def,
      ← Prod.mk.eta (p := (amalgamEquiv m n).symm c), Module.Basis.tensorProduct_repr_tmul_apply,
      Pi.basisFun_repr, Pi.basisFun_repr, smul_eq_mul, mul_comm]; rfl)

/-- Exterior product of the rows of `A` in column `j` of `α` evaluates to column minor `j`. -/
theorem exteriorPowerTopEquiv_rowVec_col {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R)
    (α : StandardYoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) :
    (Pi.basisFun R (Fin m)).exteriorPowerTopEquiv
        (exteriorPower.ιMulti R m fun i : Fin m ↦
          rowVec A (Fin.cast (YoungDiagram.card_rectangle m n) (α ⟨(i.1, j.1),
            (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩))) =
      (rectColSubmatrix A α.toTableau j).det := by
  rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply]; rfl

/-- Exterior product of the rows of `B` in column `i` of `β` evaluates to column minor `i`. -/
theorem exteriorPowerTopEquiv_colVec_col {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) (i : Fin m) :
    (Pi.basisFun R (Fin n)).exteriorPowerTopEquiv
        (exteriorPower.ιMulti R n fun j : Fin n ↦
          colVec B (Fin.cast ((YoungDiagram.card_transpose _).trans
            (YoungDiagram.card_rectangle m n)) (β ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_transpose.mpr
                (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩))) =
      (rectConjColSubmatrix B β.toTableau i).det := by
  rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply]; rfl

/-! ### 3. Main Amalgam Determinant Identities over Commutative Rings -/

private abbrev GenVar (m n : ℕ) := Fin (m * n) × Fin m ⊕ Fin (m * n) × Fin n

private noncomputable def genericLeft (m n : ℕ) :
    Matrix (Fin (m * n)) (Fin m) (MvPolynomial (GenVar m n) ℤ) :=
  Matrix.of fun r i ↦ MvPolynomial.X (Sum.inl (r, i))

private noncomputable def genericRight (m n : ℕ) :
    Matrix (Fin (m * n)) (Fin n) (MvPolynomial (GenVar m n) ℤ) :=
  Matrix.of fun r j ↦ MvPolynomial.X (Sum.inr (r, j))

private noncomputable def evalMatHom {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    MvPolynomial (GenVar m n) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2))

private lemma map_evalMatHom_genericLeft {m n : ℕ} {S : Type*} [CommRing S]
    (M : Matrix (Fin (m * n)) (Fin m) S) (N : Matrix (Fin (m * n)) (Fin n) S) :
    (genericLeft m n).map (evalMatHom M N) = M := by ext r i; simp [genericLeft, evalMatHom]

private lemma map_evalMatHom_genericRight {m n : ℕ} {S : Type*} [CommRing S]
    (M : Matrix (Fin (m * n)) (Fin m) S) (N : Matrix (Fin (m * n)) (Fin n) S) :
    (genericRight m n).map (evalMatHom M N) = N := by ext r j; simp [genericRight, evalMatHom]

private lemma mvPoly_eq_of_eval_rat {m n : ℕ} {P Q : MvPolynomial (GenVar m n) ℤ}
    (h : ∀ (A₀ : Matrix (Fin (m * n)) (Fin m) ℚ) (B₀ : Matrix (Fin (m * n)) (Fin n) ℚ),
      evalMatHom A₀ B₀ P = evalMatHom A₀ B₀ Q) : P = Q := by
  refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (MvPolynomial.funext fun x ↦ ?_)
  let A₀ : Matrix (Fin (m * n)) (Fin m) ℚ := Matrix.of fun r i ↦ x (Sum.inl (r, i))
  let B₀ : Matrix (Fin (m * n)) (Fin n) ℚ := Matrix.of fun r j ↦ x (Sum.inr (r, j))
  have hx : Sum.elim (fun p : Fin (m * n) × Fin m ↦ A₀ p.1 p.2)
      (fun p : Fin (m * n) × Fin n ↦ B₀ p.1 p.2) = x := funext fun s ↦ by rcases s <;> rfl
  simpa [evalMatHom, hx, MvPolynomial.eval_map] using h A₀ B₀

/-- **Brown's First Amalgam Determinant Identity**: `(A ⋆ B).det = ∑ α, ∑ β, Φ_{α, β} A_α B_β`. -/
theorem det_amalgam_eq_sum_fayersPhi {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    (A ⋆ B).det = ∑ α : StandardYoungTableau (YoungDiagram.rectangle m n),
      ∑ β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose,
        (fayersPhi (YoungDiagram.rectangle m n) α β : R) *
          rectColMinor A α.toTableau * rectConjColMinor B β.toTableau := by
  suffices h : (genericLeft m n ⋆ genericRight m n).det =
      ∑ α : StandardYoungTableau (YoungDiagram.rectangle m n),
        ∑ β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose,
          (fayersPhi (YoungDiagram.rectangle m n) α β : MvPolynomial (GenVar m n) ℤ) *
            rectColMinor (genericLeft m n) α.toTableau *
            rectConjColMinor (genericRight m n) β.toTableau by
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply, amalgam_map, map_sum, map_mul,
      map_intCast, rectColMinor_map, rectConjColMinor_map, map_evalMatHom_genericLeft,
      map_evalMatHom_genericRight] using congrArg (evalMatHom A B) h
  refine mvPoly_eq_of_eval_rat fun A₀ B₀ ↦ ?_
  simp only [RingHom.map_det, RingHom.mapMatrix_apply, amalgam_map, map_sum, map_mul, map_intCast,
    rectColMinor_map, rectConjColMinor_map, map_evalMatHom_genericLeft,
    map_evalMatHom_genericRight]
  rw [← amalgamTensorEval_detTensor A₀ B₀, ← amalgamTensorEval_phiTensor A₀ B₀,
    detTensor_eq_phiTensor]

/-- Bilinear vector-matrix form of `det_amalgam_eq_sum_fayersPhi`. -/
theorem det_amalgam_eq_dotProduct_fayersPhi {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    (A ⋆ B).det = dotProduct (fun α ↦ rectColMinor A α.toTableau)
      ((fayersPhi (YoungDiagram.rectangle m n)).map (Int.castRingHom R) *ᵥ
        (fun β ↦ rectConjColMinor B β.toTableau)) := by
  rw [det_amalgam_eq_sum_fayersPhi]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- The integer scalar `κ_{α, β} = H_{m,n} · (ℰ F ℰ)_{α, β}` in the symmetric amalgam identity. -/
noncomputable def symDetKappa {m n : ℕ} (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) : ℤ :=
  (brownHookProd m n : ℤ) * fayersSignedMatrix (YoungDiagram.rectangle m n) α β

/-- Definitional unfolding of `symDetKappa`. -/
theorem symDetKappa_def {m n : ℕ} (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) : symDetKappa α β =
      (brownHookProd m n : ℤ) * fayersSignedMatrix (YoungDiagram.rectangle m n) α β := rfl

/-- Vanishing criterion: `symDetKappa α β = 0 ↔ fayersNumber α β = 0`. -/
theorem symDetKappa_eq_zero_iff {m n : ℕ} (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) :
    symDetKappa α β = 0 ↔ fayersNumber (YoungDiagram.rectangle m n) α β = 0 := by
  simp [symDetKappa_def, fayersSignedMatrix_apply, (brownHookProd_pos m n).ne']

/-- On the superstandard pair `(1_{n^m}, 1'_{m^n})`, `symDetKappa` equals `H_{m,n}`. -/
theorem symDetKappa_colSuperstandard (m n : ℕ) :
    symDetKappa (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n))
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).transpose =
        (brownHookProd m n : ℤ) := by
  rw [symDetKappa_def, fayersSignedMatrix_transpose_self, fayersSign_colSuperstandard]; simp

/-- **Brown's Symmetric Amalgam Determinant Identity**:
`κ_{α, β} · (A ⋆ B).det = ∑ σ, sign(σ) A_{σ α} B_{σ β}`. -/
theorem symDetKappa_mul_det_amalgam {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R)
    (α : StandardYoungTableau (YoungDiagram.rectangle m n))
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) :
    (symDetKappa α β : R) * (A ⋆ B).det =
      ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
        (Equiv.Perm.sign σ : R) * rectColMinor A (YoungTableau.relabel σ α.toTableau) *
          rectConjColMinor B (YoungTableau.relabel
            ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ) β.toTableau) := by
  suffices h : (symDetKappa α β : MvPolynomial (GenVar m n) ℤ) *
        (genericLeft m n ⋆ genericRight m n).det =
      ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
        (Equiv.Perm.sign σ : MvPolynomial (GenVar m n) ℤ) *
          rectColMinor (genericLeft m n) (YoungTableau.relabel σ α.toTableau) *
          rectConjColMinor (genericRight m n) (YoungTableau.relabel
            ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ) β.toTableau) by
    simpa only [map_sum, map_mul, map_intCast, RingHom.map_det, RingHom.mapMatrix_apply,
      amalgam_map, rectColMinor_map, rectConjColMinor_map, map_evalMatHom_genericLeft,
      map_evalMatHom_genericRight] using congrArg (evalMatHom A B) h
  refine mvPoly_eq_of_eval_rat fun A₀ B₀ ↦ ?_
  have hK : (symDetKappa α β : ℚ) =
      (((YoungDiagram.rectangle m n).card.factorial : ℚ) /
        (standardCount (YoungDiagram.rectangle m n) : ℚ)) *
        (fayersSignedMatrix (YoungDiagram.rectangle m n) α β : ℚ) := by
    rw [symDetKappa_def, Int.cast_mul, Int.cast_natCast, brownHookProd_eq_hookProd,
      hookProd_def, Nat.cast_prod, cast_factorial_div_standardCount_eq_prod_hookLength]
  have hev := congrArg (amalgamTensorEval A₀ B₀)
    (rhoTensor_eq_smul_detTensor (YoungDiagram.rectangle m n) α β)
  rw [map_smul, smul_eq_mul, amalgamTensorEval_rhoTensor, amalgamTensorEval_detTensor,
    ← hK] at hev
  have heq : finCongr (YoungDiagram.card_transpose (YoungDiagram.rectangle m n)).symm =
      (eCard (YoungDiagram.rectangle m n)).symm := rfl
  simpa only [heq, map_sum, map_mul, map_intCast, RingHom.map_det, RingHom.mapMatrix_apply,
    amalgam_map, rectColMinor_map, rectConjColMinor_map, map_evalMatHom_genericLeft,
    map_evalMatHom_genericRight] using hev.symm

/-- Specialization of `symDetKappa_mul_det_amalgam` to `(1_{n^m}, 1'_{m^n})`. -/
theorem brownHookProd_mul_det_amalgam {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    (brownHookProd m n : R) * (A ⋆ B).det =
      ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
        (Equiv.Perm.sign σ : R) * rectColMinor A (YoungTableau.relabel σ
          (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau) *
          rectConjColMinor B (YoungTableau.relabel
            ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ)
            (StandardYoungTableau.colSuperstandard
              (YoungDiagram.rectangle m n)).transpose.toTableau) := by
  rw [← Int.cast_natCast (brownHookProd m n), ← symDetKappa_colSuperstandard m n]
  exact symDetKappa_mul_det_amalgam A B
    (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n))
    (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).transpose

/-- Kronecker check: for `kroneckerLeftMatrix n C` and `kroneckerRightMatrix m D`, the symmetric
minor sum equals `H_{m,n} (det C)^n (det D)^m`. -/
theorem sum_kronecker_eq_brownHookProd_mul_det {m n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
      (Equiv.Perm.sign σ : R) * rectColMinor (kroneckerLeftMatrix n C) (YoungTableau.relabel σ
          (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau) *
        rectConjColMinor (kroneckerRightMatrix m D) (YoungTableau.relabel
          ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ)
          (StandardYoungTableau.colSuperstandard
            (YoungDiagram.rectangle m n)).transpose.toTableau)) =
      (brownHookProd m n : R) * C.det ^ n * D.det ^ m := by
  rw [← brownHookProd_mul_det_amalgam, det_amalgam_kronecker, mul_assoc]

/-! ### 4. Concrete Amalgam Identities for `(2, 2)` and `(3, 2)` -/

/-- **Explicit `(2, 2)` amalgam determinant identity**:
`det(A ⋆ B) = det A_{12} det A_{34} det B_{13} det B_{24} - ...`. -/
theorem det_amalgam_two_two {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * 2)) (Fin 2) R) (B : Matrix (Fin (2 * 2)) (Fin 2) R) :
    (A ⋆ B).det =
      (A.submatrix ![0, 1] id).det * (A.submatrix ![2, 3] id).det *
        ((B.submatrix ![0, 2] id).det * (B.submatrix ![1, 3] id).det) -
      (A.submatrix ![0, 2] id).det * (A.submatrix ![1, 3] id).det *
        ((B.submatrix ![0, 1] id).det * (B.submatrix ![2, 3] id).det) := by
  let c₀ := StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle 2 2)
  let r₀ := StandardYoungTableau.rowSuperstandard (YoungDiagram.rectangle 2 2)
  rw [det_amalgam_eq_sum_fayersPhi A B,
    ← Fintype.sum_equiv rectangleTwoTwoTableauEquiv _ _ fun _ ↦
      Fintype.sum_equiv (rectangleTwoTwoTableauEquiv.trans
        (StandardYoungTableau.transposeEquiv _)) _ _ fun _ ↦ rfl]
  simp only [Fin.sum_univ_two, Equiv.trans_apply, StandardYoungTableau.transposeEquiv_apply,
    rectangleTwoTwoTableauEquiv_apply, fayersPhi_two_two, ↓reduceIte, one_ne_zero, zero_ne_one,
    Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, zero_mul, add_zero, zero_add,
    rectangleTwoTwoTableau_zero, rectangleTwoTwoTableau_one]
  have hr₀' (i j : Fin 2) (hmem : (i.1, j.1) ∈ (YoungDiagram.rectangle 2 2).cells) :
      (r₀.toTableau ⟨(i.1, j.1), hmem⟩).val = 2 * i.1 + j.1 := by
    rw [StandardYoungTableau.toTableau_apply, StandardYoungTableau.rowSuperstandard_apply_val]
    simp only [YoungDiagram.readingIndex_def, YoungDiagram.rowLen_rectangle]
    fin_cases i <;> fin_cases j <;> decide
  have hAc : rectColMinor A c₀.toTableau =
      (A.submatrix ![0, 1] id).det * (A.submatrix ![2, 3] id).det := by
    rw [rectColMinor_def, Fin.prod_univ_two]; congr 1 <;> refine congrArg Matrix.det (Matrix.ext
      fun i i' ↦ by
        rw [rectColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
        refine congrArg (A · i') (Fin.ext ?_)
        rw [colSuperstandard_rectangle_apply, val_amalgamEquiv]; fin_cases i <;> decide)
  have hBc : rectConjColMinor B c₀.transpose.toTableau =
      (B.submatrix ![0, 2] id).det * (B.submatrix ![1, 3] id).det := by
    rw [rectConjColMinor_def, Fin.prod_univ_two]; congr 1 <;> refine congrArg Matrix.det
      (Matrix.ext fun j j' ↦ by
        rw [rectConjColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
        refine congrArg (B · j') (Fin.ext ?_)
        rw [transpose_colSuperstandard_rectangle_apply, val_amalgamEquiv]; fin_cases j <;> decide)
  have hAr : rectColMinor A r₀.toTableau =
      (A.submatrix ![0, 2] id).det * (A.submatrix ![1, 3] id).det := by
    rw [rectColMinor_def, Fin.prod_univ_two]; congr 1 <;> refine congrArg Matrix.det (Matrix.ext
      fun i i' ↦ by
        rw [rectColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
        refine congrArg (A · i') (Fin.ext ?_)
        rw [Fin.val_cast, hr₀']; fin_cases i <;> decide)
  have hBr : rectConjColMinor B r₀.transpose.toTableau =
      (B.submatrix ![0, 1] id).det * (B.submatrix ![2, 3] id).det := by
    rw [rectConjColMinor_def, Fin.prod_univ_two]; congr 1 <;> refine congrArg Matrix.det
      (Matrix.ext fun j j' ↦ by
        rw [rectConjColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
        refine congrArg (B · j') (Fin.ext ?_)
        rw [Fin.val_cast, StandardYoungTableau.toTableau_apply,
          StandardYoungTableau.transpose_apply_val]
        simp only [Prod.swap_prod_mk, ← StandardYoungTableau.toTableau_apply r₀]
        rw [hr₀']; fin_cases j <;> decide)
  change rectColMinor A c₀.toTableau * rectConjColMinor B c₀.transpose.toTableau +
      -(rectColMinor A r₀.toTableau * rectConjColMinor B r₀.transpose.toTableau) = _
  rw [hAc, hAr, hBc, hBr]; ring

/-- **Explicit `(3, 2)` amalgam determinant identity**: the 6-term minor expansion of
`det(A ⋆ B)` for `6 × 3` and `6 × 2` matrices. -/
theorem det_amalgam_three_two {R : Type*} [CommRing R]
    (A : Matrix (Fin (3 * 2)) (Fin 3) R) (B : Matrix (Fin (3 * 2)) (Fin 2) R) :
    (A ⋆ B).det =
      (A.submatrix ![0, 1, 2] id).det * (A.submatrix ![3, 4, 5] id).det * ((B.submatrix ![0, 3]
        id).det * (B.submatrix ![1, 4] id).det * (B.submatrix ![2, 5] id).det) +
      (A.submatrix ![0, 1, 2] id).det * (A.submatrix ![3, 4, 5] id).det * ((B.submatrix ![0, 1]
        id).det * (B.submatrix ![2, 3] id).det * (B.submatrix ![4, 5] id).det) -
      (A.submatrix ![0, 1, 3] id).det * (A.submatrix ![2, 4, 5] id).det * ((B.submatrix ![0, 2]
        id).det * (B.submatrix ![1, 4] id).det * (B.submatrix ![3, 5] id).det) +
      (A.submatrix ![0, 1, 4] id).det * (A.submatrix ![2, 3, 5] id).det * ((B.submatrix ![0, 2]
        id).det * (B.submatrix ![1, 3] id).det * (B.submatrix ![4, 5] id).det) +
      (A.submatrix ![0, 2, 3] id).det * (A.submatrix ![1, 4, 5] id).det * ((B.submatrix ![0, 1]
        id).det * (B.submatrix ![2, 4] id).det * (B.submatrix ![3, 5] id).det) -
      (A.submatrix ![0, 2, 4] id).det * (A.submatrix ![1, 3, 5] id).det * ((B.submatrix ![0, 1]
        id).det * (B.submatrix ![2, 3] id).det * (B.submatrix ![4, 5] id).det) := by
  have hA (k : Fin 5) : rectColMinor A (rectangleThreeTwoTableau k).toTableau =
      (A.submatrix ![rectangleThreeTwoEntry k 0 0, rectangleThreeTwoEntry k 1 0,
        rectangleThreeTwoEntry k 2 0] id).det *
      (A.submatrix ![rectangleThreeTwoEntry k 0 1, rectangleThreeTwoEntry k 1 1,
        rectangleThreeTwoEntry k 2 1] id).det := by
    rw [rectColMinor_def, Fin.prod_univ_two]
    congr 1 <;> refine congrArg Matrix.det (Matrix.ext fun i i' ↦ by
      rw [rectColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
      refine congrArg (A · i') (Fin.ext ?_)
      rw [Fin.val_cast, StandardYoungTableau.toTableau_apply, rectangleThreeTwoTableau_apply_val]
      fin_cases i <;> rfl)
  have hB (k : Fin 5) : rectConjColMinor B (rectangleThreeTwoTableau k).transpose.toTableau =
      (B.submatrix ![rectangleThreeTwoEntry k 0 0, rectangleThreeTwoEntry k 0 1] id).det *
      (B.submatrix ![rectangleThreeTwoEntry k 1 0, rectangleThreeTwoEntry k 1 1] id).det *
      (B.submatrix ![rectangleThreeTwoEntry k 2 0, rectangleThreeTwoEntry k 2 1] id).det := by
    rw [rectConjColMinor_def, Fin.prod_univ_three]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
      refine congrArg Matrix.det (Matrix.ext fun j j' ↦ by
        rw [rectConjColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
        refine congrArg (B · j') (Fin.ext ?_)
        rw [Fin.val_cast, StandardYoungTableau.toTableau_apply,
          StandardYoungTableau.transpose_apply_val]
        simp only [Prod.swap_prod_mk]
        rw [rectangleThreeTwoTableau_apply_val]
        fin_cases j <;> rfl)
  rw [det_amalgam_eq_sum_fayersPhi A B,
    ← Fintype.sum_equiv rectangleThreeTwoTableauEquiv _ _ fun _ ↦
      Fintype.sum_equiv (rectangleThreeTwoTableauEquiv.trans
        (StandardYoungTableau.transposeEquiv _)) _ _ fun _ ↦ rfl]
  simp only [Fin.sum_univ_five, Equiv.trans_apply, StandardYoungTableau.transposeEquiv_apply,
    rectangleThreeTwoTableauEquiv_apply, fayersPhi_three_two, Int.cast_one, Int.cast_neg,
    Int.cast_zero, one_mul, neg_mul, zero_mul, add_zero, zero_add, hA, hB,
    rectangleThreeTwoEntry_def]
  ring

end Papers.arxiv_2604_20390
