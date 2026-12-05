module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Basic
public import Papers.arxiv_2609_17742.OneSiteCoboundary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Multiplicative Integral Representation for the Trigonometric qKZ Connection

This module formalizes Theorem `\ref{thm 7.4}` (eq. `\eqref{mIR}` and its rational denominator
factorization, Section 5.4) together with the `q = 1` regularity required in Appendix A.5
(eq. L2397) of Tarasov--Varchenko (`arXiv:2609.17742v2`):

1. **Full `n`-site multiplicative integral representation**:
   - `qkzCoboundaryG`: explicit `WeightSpace q μ r`-valued coboundary functions `G_{l,m}(t; z)`.
   - `qkz_integralRep`: proof of `\Psi_m(t; z) W(t; p z_m) = K_m(z) W(t; z) +
     \sum_{l=1}^r (\Phi_l(t; z) G_{l,m}(p t_l; z) - G_{l,m}(t; z))` on `masterDomain × qkzDomain`.
   - `qkzCoboundaryGCoord` and `weightSpaceBasis_repr_qkzCoboundaryG`: basis-free coordinate
     formula agreeing with `(weightSpaceBasis hq hμ r).repr (qkzCoboundaryG ...) idx`.
2. **Integer-coefficient Laurent polynomial and 5-family denominator factorization**:
   - `QKZLaurentExp`, `qkzLaurentEval`, `CoboundaryDenomSpec` (the five factor families of
     Theorem `\ref{thm 7.4}`), and `CoboundaryRatRep`.
   - `qkzCoboundaryGCoord_eq_laurent_div` and `weightSpaceBasis_repr_qkzCoboundaryG_eq_laurent_div`:
     every `weightSpaceBasis` coordinate of `G_{l,m}(t; z)` is a global ratio `P / Q` of an
     integer-coefficient Laurent polynomial in `(t, z, p, q, μ, κ)` over a product of the five
     denominator factor families.
3. **Regularity at `q = 1` (Appendix A.5)**:
   - `qkzCoboundaryG0Coord` and `tendsto_qkzCoboundaryG_coord_one_sub`: as `ε → 0` with
     `q = 1 - ε`, `μ_j = (1 - ε)^{Λ_j}`, `κ = ϑ (1 - μ_tw ε)`, every coordinate of `G_{l,m}(t; z)`
     converges to a finite limit `G^0_{l,m}(t; z)` whenever the `q = 1` denominators are nonzero.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open Filter
open scoped BigOperators Topology

/-! ### Part 1: Full `n`-Site Multiplicative Integral Representation (Theorem `\ref{thm 7.4}`) -/

section IntegralRepMain

/-- Explicit coboundary vector `G_{l,m}(t; z)` in `WeightSpace q μ r` for Theorem `\ref{thm 7.4}`.
-/
noncomputable def qkzCoboundaryG {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (l : Fin r) (m : Fin n)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : WeightSpace q μ r :=
  let hn : 0 < n := Nat.zero_lt_of_lt m.2
  let σR := rightCycleFull m
  qkzLeftProd hq hμ p r m z
    (permWeightSpace hq hμ r σR
      (oneSiteCoboundaryVec hn hq (fun j ↦ hμ (σR j)) κ p l t (z ∘ σR)))

theorem qkzCoboundaryG_def {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (l : Fin r) (m : Fin n)
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    qkzCoboundaryG hq hμ κ p r l m t z =
      qkzLeftProd hq hμ p r m z
        (permWeightSpace hq hμ r (rightCycleFull m)
          (oneSiteCoboundaryVec (Nat.zero_lt_of_lt m.2) hq
            (fun j ↦ hμ (rightCycleFull m j)) κ p l t (z ∘ rightCycleFull m))) := by rfl

/-- Multiplicative integral representation for the trigonometric qKZ connection
(Theorem `\ref{thm 7.4}`, eq. `\eqref{mIR}`). -/
theorem qkz_integralRep {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ} {κ p : ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (m : Fin n)
    {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : (t, z) ∈ masterDomain q μ p) (hz : z ∈ qkzDomain q μ p r) :
    masterPsi μ p m t z • weightVec q μ t (mulShift z m p) =
      qkzOp hq hμ κ p r m z (weightVec q μ t z) +
        ∑ l : Fin r,
          (masterPhi q μ κ p l t z •
              qkzCoboundaryG hq hμ κ p r l m (mulShift t l p) z -
            qkzCoboundaryG hq hμ κ p r l m t z) := by
  have hn : 0 < n := Nat.zero_lt_of_lt m.2
  set σR := rightCycleFull m
  set τ := cycleLastToZero hn
  have hμσ : ∀ j, (μ ∘ σR) j ≠ 0 := fun j ↦ hμ (σR j)
  have hmemσ : (t, z ∘ σR) ∈ masterDomain q (μ ∘ σR) p := mem_masterDomain_perm_sites htz σR
  have hid := oneSite_coboundary_identity hn hq hμσ κ hp hmemσ
  let L : WeightSpace q (μ ∘ σR) r →ₗ[ℂ] WeightSpace q μ r :=
    (qkzLeftProd hq hμ p r m z).comp (permWeightSpace hq hμ r σR).toLinearMap
  have hL := congrArg L hid
  simp only [map_smul, map_add, map_sum, map_sub] at hL
  have hpsi : masterPsi (μ ∘ σR) p (lastSite hn) t (z ∘ σR) = masterPsi μ p m t z := by
    rw [masterPsi_perm_sites, rightCycleFull_lastSite m]
  have hphi : ∀ l : Fin r, masterPhi q (μ ∘ σR) κ p l t (z ∘ σR) = masterPhi q μ κ p l t z :=
    fun l ↦ masterPhi_perm_sites q μ κ p l t z σR
  have hLHS : L (permWeightSpace hq hμσ r τ
        (weightVec q ((μ ∘ σR) ∘ τ) t (mulShift ((z ∘ σR) ∘ τ) ⟨0, hn⟩ p))) =
      weightVec q μ t (mulShift z m p) := by
    dsimp only [L]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change qkzLeftProd hq hμ p r m z
      ((permWeightSpace hq hμ r σR)
        ((permWeightSpace hq (fun j ↦ hμ (σR j)) r τ)
          (weightVec q (μ ∘ ⇑(σR * τ)) t (mulShift (z ∘ ⇑(σR * τ)) ⟨0, hn⟩ p)))) = _
    rw [permWeightSpace_trans hq hμ r σR τ, ← leftCyclePerm_zero m]
    exact qkzLeftProd_perm_weightVec hq hμ htz.1 (injective_of_mem_masterDomain htz) m hp hz
  have hRHS1 : L (twistOp hq hμσ κ r (lastSite hn)
        (weightVec q (μ ∘ σR) t (z ∘ σR))) =
      qkzOp hq hμ κ p r m z (weightVec q μ t z) := by
    dsimp only [L]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, permWeightSpace_conj_twistOp,
      rightCycleFull_lastSite m,
      ← qkzRightProd_weightVec hq hμ htz.1 (injective_of_mem_masterDomain htz) m hz,
      qkzOp_def, mul_apply_eq_comp, mul_apply_eq_comp]
  rw [hpsi, hLHS, hRHS1] at hL
  rw [hL]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hphi l]; rfl

/-- Coordinate action of `R^{(a, b)}(x)` on coordinate functions `WeightIdx n r → ℂ`. -/
noncomputable def rMatrixCoordAction (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (a b : Fin n) (x : ℂ)
    (v : WeightIdx n r → ℂ) (idx' : WeightIdx n r) : ℂ :=
  ∑ idx : WeightIdx n r,
    if ∀ i : Fin n, i ≠ a → i ≠ b → idx'.1 i = idx.1 i then
      v idx * rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b)
    else 0

theorem rMatrixCoordAction_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (a b : Fin n) (x : ℂ)
    (v : WeightIdx n r → ℂ) (idx' : WeightIdx n r) :
    rMatrixCoordAction q μ a b x v idx' =
      ∑ idx : WeightIdx n r,
        if ∀ i : Fin n, i ≠ a → i ≠ b → idx'.1 i = idx.1 i then
          v idx * rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b)
        else 0 := by rfl

theorem weightSpaceBasis_repr_rMatrixOnWeight_apply {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {a b : Fin n} (hab : a ≠ b) (x : ℂ)
    (w : WeightSpace q μ r) (idx' : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr (rMatrixOnWeight hq hμ r a b hab x w) idx' =
      rMatrixCoordAction q μ a b x (fun idx ↦ (weightSpaceBasis hq hμ r).repr w idx) idx' := by
  conv_lhs => rw [← (weightSpaceBasis hq hμ r).sum_repr w, map_sum, map_sum, Finset.sum_apply']
  rw [rMatrixCoordAction_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    weightSpaceBasis_repr_rMatrixOnWeight hq hμ r hab x idx idx']
  split_ifs <;> simp

/-- Coordinate action of `qkzLeftProdUpto ... s` on coordinate functions `WeightIdx n r → ℂ`. -/
noncomputable def qkzLeftCoordActionUpto (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (p : ℂ) (m : Fin n)
    (z : Fin n → ℂ) : ℕ → (WeightIdx n r → ℂ) → (WeightIdx n r → ℂ)
  | 0, v => v
  | s + 1, v => if hs : s < m.1 then
      let j : Fin n := ⟨s, lt_trans hs m.2⟩
      rMatrixCoordAction q μ m j (p * z m / z j) (qkzLeftCoordActionUpto q μ p m z s v)
    else qkzLeftCoordActionUpto q μ p m z s v

theorem weightSpaceBasis_repr_qkzLeftProdUpto {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (m : Fin n) (z : Fin n → ℂ) {s : ℕ}
    (hs : s ≤ m.1) (w : WeightSpace q μ r) (idx' : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr (qkzLeftProdUpto hq hμ p r m z s w) idx' =
      qkzLeftCoordActionUpto q μ p m z s
        (fun idx ↦ (weightSpaceBasis hq hμ r).repr w idx) idx' := by
  induction s generalizing idx' with
  | zero => simp [qkzLeftProdUpto_zero, qkzLeftCoordActionUpto]
  | succ s ih =>
    have hlt : s < m.1 := Nat.lt_of_succ_le hs
    rw [qkzLeftProdUpto_succ_of_lt hq hμ p r m z hlt, mul_apply_eq_comp,
      weightSpaceBasis_repr_rMatrixOnWeight_apply]
    simp only [qkzLeftCoordActionUpto, hlt, ↓reduceDIte]
    congr 1; ext idx; exact ih (Nat.le_of_lt hlt) idx

/-- Basis-free coordinate function of `G_{l,m}(t; z)` at `idx : WeightIdx n r`. -/
noncomputable def qkzCoboundaryGCoord (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (l : Fin r) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) : ℂ :=
  let hn : 0 < n := Nat.zero_lt_of_lt m.2
  let σR := rightCycleFull m
  qkzLeftCoordActionUpto q μ p m z m.1
    (fun idx' ↦ oneSiteCoboundaryCoord hn q (μ ∘ σR) κ p l t (z ∘ σR) (permWeightIdx σR.symm idx'))
    idx

theorem qkzCoboundaryGCoord_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (l : Fin r) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) :
    qkzCoboundaryGCoord q μ κ p l m t z idx =
      qkzLeftCoordActionUpto q μ p m z m.1
        (fun idx' ↦ oneSiteCoboundaryCoord (Nat.zero_lt_of_lt m.2) q (μ ∘ rightCycleFull m)
          κ p l t (z ∘ rightCycleFull m) (permWeightIdx (rightCycleFull m).symm idx')) idx := by rfl

/-- The `weightSpaceBasis` coordinate of `qkzCoboundaryG` equals `qkzCoboundaryGCoord`. -/
theorem weightSpaceBasis_repr_qkzCoboundaryG {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (l : Fin r) (m : Fin n)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr (qkzCoboundaryG hq hμ κ p r l m t z) idx =
      qkzCoboundaryGCoord q μ κ p l m t z idx := by
  rw [qkzCoboundaryG_def, qkzLeftProd_def, weightSpaceBasis_repr_qkzLeftProdUpto hq hμ p m z le_rfl,
    qkzCoboundaryGCoord_def]
  congr 1; ext idx'
  rw [weightSpaceBasis_repr_permWeightSpace, weightSpaceBasis_repr_oneSiteCoboundaryVec]; rfl

end IntegralRepMain

/-! ### Part 2: Laurent Polynomial Numerator and 5-Family Denominator Factorization -/

section RationalityAndDenominators

/-- Exponent lattice `ℤ^r × ℤ^n × ℤ^n × ℤ^3` for integer-coefficient Laurent polynomials in
`(t_1, ..., t_r, z_1, ..., z_n, μ_1, ..., μ_n, p, q, κ)`. -/
abbrev QKZLaurentExp (n r : ℕ) : Type :=
  (Fin r → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin 3 → ℤ)

/-- Additive evaluation of integer-coefficient Laurent polynomials in `(t, z, μ, p, q, κ)`. -/
noncomputable def qkzLaurentEval {n r : ℕ} (t : Fin r → ℂ) (z : Fin n → ℂ)
    (μ : Fin n → ℂ) (p q κ : ℂ) : AddMonoidAlgebra ℤ (QKZLaurentExp n r) →+ ℂ :=
  AddMonoidAlgebra.liftNC (Int.castAddHom ℂ) fun (e : Multiplicative (QKZLaurentExp n r)) ↦
    let v := Multiplicative.toAdd e
    (∏ i : Fin r, t i ^ v.1 i) * (∏ j : Fin n, z j ^ v.2.1 j) *
      (∏ j : Fin n, μ j ^ v.2.2.1 j) * (p ^ v.2.2.2 0 * q ^ v.2.2.2 1 * κ ^ v.2.2.2 2)

theorem qkzLaurentEval_def {n r : ℕ} (t : Fin r → ℂ) (z : Fin n → ℂ)
    (μ : Fin n → ℂ) (p q κ : ℂ) :
    qkzLaurentEval t z μ p q κ =
      AddMonoidAlgebra.liftNC (Int.castAddHom ℂ) fun (e : Multiplicative (QKZLaurentExp n r)) ↦
        let v := Multiplicative.toAdd e
        (∏ i : Fin r, t i ^ v.1 i) * (∏ j : Fin n, z j ^ v.2.1 j) *
          (∏ j : Fin n, μ j ^ v.2.2.1 j) * (p ^ v.2.2.2 0 * q ^ v.2.2.2 1 * κ ^ v.2.2.2 2) := by
  rfl

@[simp]
theorem qkzLaurentEval_single {n r : ℕ} (t : Fin r → ℂ) (z : Fin n → ℂ)
    (μ : Fin n → ℂ) (p q κ : ℂ) (v : QKZLaurentExp n r) (c : ℤ) :
    qkzLaurentEval t z μ p q κ (AddMonoidAlgebra.single v c) =
      (c : ℂ) * ((∏ i : Fin r, t i ^ v.1 i) * (∏ j : Fin n, z j ^ v.2.1 j) *
        (∏ j : Fin n, μ j ^ v.2.2.1 j) * (p ^ v.2.2.2 0 * q ^ v.2.2.2 1 * κ ^ v.2.2.2 2)) := by
  simp [qkzLaurentEval]

private noncomputable def qkzLaurentEvalRingHom {n r : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    {μ : Fin n → ℂ} {p q κ : ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0) :
    AddMonoidAlgebra ℤ (QKZLaurentExp n r) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ)
    { toFun := fun e ↦
        let v := Multiplicative.toAdd e
        (∏ i : Fin r, t i ^ v.1 i) * (∏ j : Fin n, z j ^ v.2.1 j) *
          (∏ j : Fin n, μ j ^ v.2.2.1 j) * (p ^ v.2.2.2 0 * q ^ v.2.2.2 1 * κ ^ v.2.2.2 2)
      map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have h1 : (∏ i : Fin r, t i ^ ((Multiplicative.toAdd e₁).1 i +
              (Multiplicative.toAdd e₂).1 i)) =
            (∏ i : Fin r, t i ^ (Multiplicative.toAdd e₁).1 i) *
              (∏ i : Fin r, t i ^ (Multiplicative.toAdd e₂).1 i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (ht i) _ _
        have h2 : (∏ j : Fin n, z j ^ ((Multiplicative.toAdd e₁).2.1 j +
              (Multiplicative.toAdd e₂).2.1 j)) =
            (∏ j : Fin n, z j ^ (Multiplicative.toAdd e₁).2.1 j) *
              (∏ j : Fin n, z j ^ (Multiplicative.toAdd e₂).2.1 j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ zpow_add₀ (hz j) _ _
        have h3 : (∏ j : Fin n, μ j ^ ((Multiplicative.toAdd e₁).2.2.1 j +
              (Multiplicative.toAdd e₂).2.2.1 j)) =
            (∏ j : Fin n, μ j ^ (Multiplicative.toAdd e₁).2.2.1 j) *
              (∏ j : Fin n, μ j ^ (Multiplicative.toAdd e₂).2.2.1 j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ zpow_add₀ (hμ j) _ _
        rw [h1, h2, h3, zpow_add₀ hp, zpow_add₀ hq, zpow_add₀ hκ]; ring }
    (fun _ _ ↦ Commute.all _ _)

private theorem qkzLaurentEval_mul {n r : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    {μ : Fin n → ℂ} {p q κ : ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0) (P Q : AddMonoidAlgebra ℤ (QKZLaurentExp n r)) :
    qkzLaurentEval t z μ p q κ (P * Q) =
      qkzLaurentEval t z μ p q κ P * qkzLaurentEval t z μ p q κ Q :=
  (qkzLaurentEvalRingHom ht hz hμ hp hq hκ).map_mul P Q

private theorem qkzLaurentEval_one {n r : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    {μ : Fin n → ℂ} {p q κ : ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0) :
    qkzLaurentEval t z μ p q κ 1 = 1 :=
  (qkzLaurentEvalRingHom ht hz hμ hp hq hκ).map_one

private noncomputable def tMon {n r : ℕ} (i : Fin r) (k : ℤ) :
    AddMonoidAlgebra ℤ (QKZLaurentExp n r) :=
  AddMonoidAlgebra.single (Pi.single i k, 0, 0, 0) 1

private noncomputable def zMon {n r : ℕ} (j : Fin n) (k : ℤ) :
    AddMonoidAlgebra ℤ (QKZLaurentExp n r) :=
  AddMonoidAlgebra.single (0, Pi.single j k, 0, 0) 1

private noncomputable def muMon {n r : ℕ} (j : Fin n) (k : ℤ) :
    AddMonoidAlgebra ℤ (QKZLaurentExp n r) :=
  AddMonoidAlgebra.single (0, 0, Pi.single j k, 0) 1

private noncomputable def sMon {n r : ℕ} (idx : Fin 3) (k : ℤ) :
    AddMonoidAlgebra ℤ (QKZLaurentExp n r) :=
  AddMonoidAlgebra.single (0, 0, 0, Pi.single idx k) 1

private lemma eval_tMon {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (p q κ : ℂ)
    (i : Fin r) (k : ℤ) : qkzLaurentEval t z μ p q κ (tMon i k) = t i ^ k := by
  rw [tMon, qkzLaurentEval_single, Int.cast_one, one_mul]
  have hp1 : (∏ a : Fin r, t a ^ ((Pi.single i k : Fin r → ℤ) a)) = t i ^ k := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp [hp1]

private lemma eval_zMon {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (p q κ : ℂ)
    (j : Fin n) (k : ℤ) : qkzLaurentEval t z μ p q κ (zMon j k) = z j ^ k := by
  rw [zMon, qkzLaurentEval_single, Int.cast_one, one_mul]
  have hp1 : (∏ a : Fin n, z a ^ ((Pi.single j k : Fin n → ℤ) a)) = z j ^ k := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp [hp1]

private lemma eval_muMon {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (p q κ : ℂ)
    (j : Fin n) (k : ℤ) : qkzLaurentEval t z μ p q κ (muMon j k) = μ j ^ k := by
  rw [muMon, qkzLaurentEval_single, Int.cast_one, one_mul]
  have hp1 : (∏ a : Fin n, μ a ^ ((Pi.single j k : Fin n → ℤ) a)) = μ j ^ k := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp [hp1]

private lemma eval_sMon0 {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (p q κ : ℂ) (k : ℤ) :
    qkzLaurentEval t z μ p q κ (sMon 0 k) = p ^ k := by
  rw [sMon, qkzLaurentEval_single]; simp

private lemma eval_sMon1 {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (p q κ : ℂ) (k : ℤ) :
    qkzLaurentEval t z μ p q κ (sMon 1 k) = q ^ k := by
  rw [sMon, qkzLaurentEval_single]; simp

private lemma eval_sMon2 {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (p q κ : ℂ) (k : ℤ) :
    qkzLaurentEval t z μ p q κ (sMon 2 k) = κ ^ k := by
  rw [sMon, qkzLaurentEval_single]; simp

/-- The five denominator factor families of Theorem `\ref{thm 7.4}` (L1821--1832). -/
inductive CoboundaryDenomSpec (n r : ℕ) : Type
  /-- `q^{Λ_j} - p^c t_i / z_j` (`i : Fin r`, `j : Fin n`, `c : ℤ`). -/
  | muSubTZ (i : Fin r) (j : Fin n) (c : ℤ)
  /-- `1 - p^c q^{Λ_j} t_i / z_j` (`i : Fin r`, `j : Fin n`, `c : ℤ`). -/
  | oneSubMuTZ (i : Fin r) (j : Fin n) (c : ℤ)
  /-- `1 - p^c t_i / t_j` (`i, j : Fin r`, `i ≠ j`, `c : ℤ`). -/
  | oneSubTT (i j : Fin r) (hij : i ≠ j) (c : ℤ)
  /-- `1 - p^c q^2 t_i / t_j` (`i, j : Fin r`, `i ≠ j`, `c : ℤ`). -/
  | oneSubQ2TT (i j : Fin r) (hij : i ≠ j) (c : ℤ)
  /-- `q^{Λ_i + Λ_j - 2 s} - p^c z_i / z_j` (`s = b.1`; `i, j : Fin n`, `i ≠ j`, `b : Fin r`,
  `c : ℤ`). -/
  | muMuSubZZ (i j : Fin n) (hij : i ≠ j) (b : Fin r) (c : ℤ)

/-- Complex evaluation of a denominator factor descriptor from Theorem `\ref{thm 7.4}`. -/
noncomputable def CoboundaryDenomSpec.eval {n r : ℕ} (q : ℂ) (μ : Fin n → ℂ) (p : ℂ)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : CoboundaryDenomSpec n r → ℂ
  | .muSubTZ i j c => μ j - p ^ c * (t i / z j)
  | .oneSubMuTZ i j c => 1 - p ^ c * μ j * (t i / z j)
  | .oneSubTT i j _ c => 1 - p ^ c * (t i / t j)
  | .oneSubQ2TT i j _ c => 1 - p ^ c * q ^ 2 * (t i / t j)
  | .muMuSubZZ i j _ b c => μ i * μ j * (q ^ 2)⁻¹ ^ b.1 - p ^ c * (z i / z j)

/-- Every denominator factor of Theorem `\ref{thm 7.4}` is nonzero on `masterDomain × qkzDomain`.
-/
theorem CoboundaryDenomSpec.eval_ne_zero {n r : ℕ} {q : ℂ} {μ : Fin n → ℂ} {p : ℂ}
    {t : Fin r → ℂ} {z : Fin n → ℂ} (hq : q ≠ 0)
    (htz : (t, z) ∈ masterDomain q μ p) (hz : z ∈ qkzDomain q μ p r)
    (d : CoboundaryDenomSpec n r) : d.eval q μ p t z ≠ 0 := by
  cases d with
  | muSubTZ i j c => exact (htz.2.2.1 i j c).2
  | oneSubMuTZ i j c =>
    have h := (htz.2.2.1 i j c).1; simp only [CoboundaryDenomSpec.eval]; convert h using 1; ring
  | oneSubTT i j hij c => exact (htz.2.2.2 i j hij c).1
  | oneSubQ2TT i j hij c =>
    have h := (htz.2.2.2 i j hij c).2.2
    simp only [CoboundaryDenomSpec.eval]; convert h using 1; ring
  | muMuSubZZ i j hij b c =>
    have h := (rMatrixDenom_ne_zero_iff q (μ i) (μ j) (p ^ c * z i / z j) r).mp
      (hz.2 i j hij c) b.1 b.2
    intro h0
    dsimp only [CoboundaryDenomSpec.eval] at h0
    apply h
    have hmul : (q ^ 2) ^ b.1 * (μ i * μ j * (q ^ 2)⁻¹ ^ b.1 - p ^ c * (z i / z j)) = 0 := by
      rw [h0, mul_zero]
    rw [mul_sub, show (q ^ 2) ^ b.1 * (μ i * μ j * (q ^ 2)⁻¹ ^ b.1) =
        μ i * μ j * ((q ^ 2) ^ b.1 * (q ^ 2)⁻¹ ^ b.1) by ring,
      ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_pow, mul_one] at hmul
    convert hmul using 1; ring

/-- Embedding of each denominator factor descriptor into the integer Laurent polynomial ring. -/
noncomputable def CoboundaryDenomSpec.toLaurent {n r : ℕ} :
    CoboundaryDenomSpec n r → AddMonoidAlgebra ℤ (QKZLaurentExp n r)
  | .muSubTZ i j c => muMon j 1 - sMon 0 c * tMon i 1 * zMon j (-1)
  | .oneSubMuTZ i j c => 1 - sMon 0 c * muMon j 1 * tMon i 1 * zMon j (-1)
  | .oneSubTT i j _ c => 1 - sMon 0 c * tMon i 1 * tMon j (-1)
  | .oneSubQ2TT i j _ c => 1 - sMon 0 c * sMon 1 2 * tMon i 1 * tMon j (-1)
  | .muMuSubZZ i j _ b c =>
      muMon i 1 * muMon j 1 * sMon 1 (-(2 * (b.1 : ℤ))) - sMon 0 c * zMon i 1 * zMon j (-1)

private theorem eval_denomSpec_toLaurent {n r : ℕ} {t : Fin r → ℂ} {z μ : Fin n → ℂ} {p q κ : ℂ}
    (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hκ : κ ≠ 0) (d : CoboundaryDenomSpec n r) :
    qkzLaurentEval t z μ p q κ d.toLaurent = d.eval q μ p t z := by
  let φ := qkzLaurentEvalRingHom ht hz hμ hp hq hκ
  have hev : ∀ P, qkzLaurentEval t z μ p q κ P = φ P := fun _ ↦ rfl
  cases d with
  | muSubTZ i j c =>
    simp only [CoboundaryDenomSpec.toLaurent, CoboundaryDenomSpec.eval, hev, map_sub, map_mul]
    simp only [← hev, eval_muMon, eval_sMon0, eval_tMon, eval_zMon, zpow_one, zpow_neg_one,
      div_eq_mul_inv, mul_assoc]
  | oneSubMuTZ i j c =>
    simp only [CoboundaryDenomSpec.toLaurent, CoboundaryDenomSpec.eval, hev, map_sub, map_one,
      map_mul]
    simp only [← hev, eval_muMon, eval_sMon0, eval_tMon, eval_zMon, zpow_one, zpow_neg_one,
      div_eq_mul_inv, mul_assoc]
  | oneSubTT i j hij c =>
    simp only [CoboundaryDenomSpec.toLaurent, CoboundaryDenomSpec.eval, hev, map_sub, map_one,
      map_mul]
    simp only [← hev, eval_sMon0, eval_tMon, zpow_one, zpow_neg_one, div_eq_mul_inv, mul_assoc]
  | oneSubQ2TT i j hij c =>
    simp only [CoboundaryDenomSpec.toLaurent, CoboundaryDenomSpec.eval, hev, map_sub, map_one,
      map_mul]
    simp only [← hev, eval_sMon0, eval_sMon1, eval_tMon, zpow_one, zpow_neg_one, div_eq_mul_inv]
    norm_cast; ring
  | muMuSubZZ i j hij b c =>
    simp only [CoboundaryDenomSpec.toLaurent, CoboundaryDenomSpec.eval, hev, map_sub, map_mul]
    simp only [← hev, eval_muMon, eval_sMon0, eval_sMon1, eval_zMon, zpow_one, zpow_neg_one,
      div_eq_mul_inv]
    have hqpow : q ^ (-(2 * (b.1 : ℤ))) = (q ^ 2)⁻¹ ^ b.1 := by
      rw [zpow_neg, show (2 : ℤ) * (b.1 : ℤ) = ((2 * b.1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, pow_mul, inv_pow]
    rw [hqpow]; ring

/-- Explicit algebraic rational representation `(P, D)` with integer Laurent polynomial numerator
`P` and list `D` of Theorem `\ref{thm 7.4}` denominator factor descriptors. -/
structure CoboundaryRatRep (n r : ℕ) : Type where
  /-- Integer-coefficient Laurent polynomial numerator in `(t, z, μ, p, q, κ)`. -/
  num : AddMonoidAlgebra ℤ (QKZLaurentExp n r)
  /-- List of Theorem `\ref{thm 7.4}` denominator factor descriptors whose product is the
  denominator. -/
  den : List (CoboundaryDenomSpec n r)

/-- Complex evaluation `P / ∏_{d ∈ D} d` of a `CoboundaryRatRep`. -/
noncomputable def CoboundaryRatRep.eval {n r : ℕ} (R : CoboundaryRatRep n r)
    (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  qkzLaurentEval t z μ p q κ R.num / (R.den.map (CoboundaryDenomSpec.eval q μ p t z)).prod

private noncomputable def denListToLaurent {n r : ℕ} :
    List (CoboundaryDenomSpec n r) → AddMonoidAlgebra ℤ (QKZLaurentExp n r)
  | [] => 1
  | d :: ds => d.toLaurent * denListToLaurent ds

private theorem eval_denListToLaurent {n r : ℕ} {t : Fin r → ℂ} {z μ : Fin n → ℂ} {p q κ : ℂ}
    (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hκ : κ ≠ 0) (D : List (CoboundaryDenomSpec n r)) :
    qkzLaurentEval t z μ p q κ (denListToLaurent D) =
      (D.map (CoboundaryDenomSpec.eval q μ p t z)).prod := by
  induction D with
  | nil => simpa [denListToLaurent] using qkzLaurentEval_one ht hz hμ hp hq hκ
  | cons d ds ih =>
    simp only [denListToLaurent, List.map_cons, List.prod_cons,
      qkzLaurentEval_mul ht hz hμ hp hq hκ, eval_denomSpec_toLaurent ht hz hμ hp hq hκ, ih]

private noncomputable def ratOfLaurent {n r : ℕ} (P : AddMonoidAlgebra ℤ (QKZLaurentExp n r)) :
    CoboundaryRatRep n r := ⟨P, []⟩

private noncomputable def ratNeg {n r : ℕ} (R : CoboundaryRatRep n r) : CoboundaryRatRep n r :=
  ⟨-R.num, R.den⟩

private noncomputable def ratMul {n r : ℕ} (R₁ R₂ : CoboundaryRatRep n r) :
    CoboundaryRatRep n r :=
  ⟨R₁.num * R₂.num, R₁.den ++ R₂.den⟩

private noncomputable def ratDivSpec {n r : ℕ} (R : CoboundaryRatRep n r)
    (d : CoboundaryDenomSpec n r) : CoboundaryRatRep n r :=
  ⟨R.num, d :: R.den⟩

private noncomputable def ratAdd {n r : ℕ} (R₁ R₂ : CoboundaryRatRep n r) :
    CoboundaryRatRep n r :=
  ⟨R₁.num * denListToLaurent R₂.den + R₂.num * denListToLaurent R₁.den, R₁.den ++ R₂.den⟩

private noncomputable def ratSumList {n r : ℕ} :
    List (CoboundaryRatRep n r) → CoboundaryRatRep n r
  | [] => ratOfLaurent 0
  | R :: Rs => ratAdd R (ratSumList Rs)

private noncomputable def ratProdList {n r : ℕ} :
    List (CoboundaryRatRep n r) → CoboundaryRatRep n r
  | [] => ratOfLaurent 1
  | R :: Rs => ratMul R (ratProdList Rs)

private lemma eval_ratOfLaurent {n r : ℕ} (P : AddMonoidAlgebra ℤ (QKZLaurentExp n r))
    (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    (ratOfLaurent P).eval q μ κ p t z = qkzLaurentEval t z μ p q κ P := by
  simp [CoboundaryRatRep.eval, ratOfLaurent]

private lemma eval_ratNeg {n r : ℕ} (R : CoboundaryRatRep n r)
    (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    (ratNeg R).eval q μ κ p t z = -R.eval q μ κ p t z := by
  simp [CoboundaryRatRep.eval, ratNeg, neg_div]

private lemma eval_ratMul {n r : ℕ} {t : Fin r → ℂ} {z μ : Fin n → ℂ} {p q κ : ℂ}
    (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hκ : κ ≠ 0) (R₁ R₂ : CoboundaryRatRep n r) :
    (ratMul R₁ R₂).eval q μ κ p t z = R₁.eval q μ κ p t z * R₂.eval q μ κ p t z := by
  simp only [CoboundaryRatRep.eval, ratMul, qkzLaurentEval_mul ht hz hμ hp hq hκ, List.map_append,
    List.prod_append, div_mul_div_comm]

private lemma eval_ratDivSpec {n r : ℕ} (R : CoboundaryRatRep n r) (d : CoboundaryDenomSpec n r)
    (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    (ratDivSpec R d).eval q μ κ p t z = R.eval q μ κ p t z / d.eval q μ p t z := by
  simp only [CoboundaryRatRep.eval, ratDivSpec, List.map_cons, List.prod_cons, div_div, mul_comm]

private lemma eval_ratAdd {n r : ℕ} {t : Fin r → ℂ} {z μ : Fin n → ℂ} {p q κ : ℂ}
    (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hκ : κ ≠ 0) (R₁ R₂ : CoboundaryRatRep n r)
    (hd1 : ∀ d ∈ R₁.den, d.eval q μ p t z ≠ 0) (hd2 : ∀ d ∈ R₂.den, d.eval q μ p t z ≠ 0) :
    (ratAdd R₁ R₂).eval q μ κ p t z = R₁.eval q μ κ p t z + R₂.eval q μ κ p t z := by
  have hD1 : (R₁.den.map (CoboundaryDenomSpec.eval q μ p t z)).prod ≠ 0 :=
    List.prod_ne_zero (by simpa using fun d hd h0 ↦ hd1 d hd h0)
  have hD2 : (R₂.den.map (CoboundaryDenomSpec.eval q μ p t z)).prod ≠ 0 :=
    List.prod_ne_zero (by simpa using fun d hd h0 ↦ hd2 d hd h0)
  simp only [CoboundaryRatRep.eval, ratAdd, map_add, qkzLaurentEval_mul ht hz hμ hp hq hκ,
    eval_denListToLaurent ht hz hμ hp hq hκ, List.map_append, List.prod_append]
  rw [div_add_div _ _ hD1 hD2]; ring

private lemma eval_ratSumList {n r : ℕ} {t : Fin r → ℂ} {z μ : Fin n → ℂ} {p q κ : ℂ}
    (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hκ : κ ≠ 0) (L : List (CoboundaryRatRep n r))
    (hd : ∀ R ∈ L, ∀ d ∈ R.den, d.eval q μ p t z ≠ 0) :
    (ratSumList L).eval q μ κ p t z = (L.map (fun R ↦ R.eval q μ κ p t z)).sum := by
  have hden : ∀ (M : List (CoboundaryRatRep n r)),
      (∀ R ∈ M, ∀ d ∈ R.den, d.eval q μ p t z ≠ 0) →
      ∀ d ∈ (ratSumList M).den, d.eval q μ p t z ≠ 0 := by
    intro M; induction M with
    | nil => intro _ d hd0; simp [ratSumList, ratOfLaurent] at hd0
    | cons R Rs ih =>
      intro hM d hd0
      simp only [ratSumList, ratAdd, List.mem_append] at hd0
      rcases hd0 with h1 | h2
      · exact hM R (by simp) d h1
      · exact ih (fun R' hR' ↦ hM R' (by simp [hR'])) d h2
  induction L with
  | nil => simp [ratSumList, eval_ratOfLaurent]
  | cons R Rs ih =>
    simp only [ratSumList, List.map_cons, List.sum_cons]
    rw [eval_ratAdd ht hz hμ hp hq hκ R (ratSumList Rs) (hd R (by simp))
      (hden Rs (fun R' hR' ↦ hd R' (by simp [hR']))), ih (fun R' hR' ↦ hd R' (by simp [hR']))]

private lemma eval_ratProdList {n r : ℕ} {t : Fin r → ℂ} {z μ : Fin n → ℂ} {p q κ : ℂ}
    (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hκ : κ ≠ 0) (L : List (CoboundaryRatRep n r)) :
    (ratProdList L).eval q μ κ p t z = (L.map (fun R ↦ R.eval q μ κ p t z)).prod := by
  induction L with
  | nil =>
    rw [ratProdList, eval_ratOfLaurent, qkzLaurentEval_one ht hz hμ hp hq hκ]; simp
  | cons R Rs ih =>
    simp only [ratProdList, List.map_cons, List.prod_cons,
      eval_ratMul ht hz hμ hp hq hκ, ih]

private lemma list_prod_map_toList {α : Type*} (s : Finset α) (f : α → ℂ) :
    (s.toList.map f).prod = ∏ a ∈ s, f a := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℂ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma zpow_finset_sum {α : Type*} {a : ℂ} (ha : a ≠ 0)
    (s : Finset α) (f : α → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

private def permLaurentExp {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    QKZLaurentExp n r →+ QKZLaurentExp n r where
  toFun v := (v.1, fun j ↦ v.2.1 (σ.symm j), fun j ↦ v.2.2.1 (σ.symm j), v.2.2.2)
  map_zero' := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl

private def CoboundaryDenomSpec.permSite {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    CoboundaryDenomSpec n r → CoboundaryDenomSpec n r
  | .muSubTZ i j c => .muSubTZ i (σ j) c
  | .oneSubMuTZ i j c => .oneSubMuTZ i (σ j) c
  | .oneSubTT i j hij c => .oneSubTT i j hij c
  | .oneSubQ2TT i j hij c => .oneSubQ2TT i j hij c
  | .muMuSubZZ i j hij b c => .muMuSubZZ (σ i) (σ j) (σ.injective.ne hij) b c

private lemma CoboundaryDenomSpec.eval_permSite {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (q : ℂ) (μ : Fin n → ℂ) (p : ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ)
    (d : CoboundaryDenomSpec n r) :
    (d.permSite σ).eval q μ p t z = d.eval q (μ ∘ σ) p t (z ∘ σ) := by
  cases d <;> rfl

private noncomputable def CoboundaryRatRep.permSite {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (R : CoboundaryRatRep n r) : CoboundaryRatRep n r :=
  ⟨AddMonoidAlgebra.mapDomain (permLaurentExp σ) R.num,
    R.den.map (CoboundaryDenomSpec.permSite σ)⟩

private theorem CoboundaryRatRep.eval_permSite {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (R : CoboundaryRatRep n r) (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ)
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    (R.permSite σ).eval q μ κ p t z = R.eval q (μ ∘ σ) κ p t (z ∘ σ) := by
  have hnum : ∀ P : AddMonoidAlgebra ℤ (QKZLaurentExp n r),
      qkzLaurentEval t z μ p q κ (AddMonoidAlgebra.mapDomain (permLaurentExp σ) P) =
        qkzLaurentEval t (z ∘ σ) (μ ∘ σ) p q κ P := by
    intro P
    refine AddMonoidAlgebra.induction_linear P (by simp)
      (fun _ _ h1 h2 ↦ by simp [AddMonoidAlgebra.mapDomain_add, map_add, h1, h2]) ?_
    intro v c
    rw [AddMonoidAlgebra.mapDomain_single, qkzLaurentEval_single, qkzLaurentEval_single]
    congr 1; congr 1; congr 1
    · congr 1
      have hz := (Equiv.prod_comp σ (fun j ↦ z j ^ v.2.1 (σ.symm j))).symm
      simpa [permLaurentExp] using hz
    · have hμ := (Equiv.prod_comp σ (fun j ↦ μ j ^ v.2.2.1 (σ.symm j))).symm
      simpa [permLaurentExp] using hμ
  rw [CoboundaryRatRep.eval, CoboundaryRatRep.eval, CoboundaryRatRep.permSite, hnum, List.map_map]
  congr 2; exact List.map_congr_left fun d _ ↦ CoboundaryDenomSpec.eval_permSite σ q μ p t z d

private noncomputable def masterPhiShiftRat {n r : ℕ} (b : Fin r) (U : Finset (Fin r))
    (_hb : b ∉ U) : CoboundaryRatRep n r :=
  ratMul
    (ratMul (ratOfLaurent (sMon 2 1))
      (ratProdList ((Finset.univ : Finset (Fin n)).toList.map fun i ↦
        ratDivSpec (ratOfLaurent (1 - muMon i 1 * tMon b 1 * zMon i (-1)))
          (.muSubTZ b i 1))))
    (ratProdList ((Finset.univ.erase b).toList.map fun j ↦
      let c : ℤ := if j ∈ U then 1 else 0
      if hbj : b ≠ j then
        ratDivSpec
          (ratDivSpec
            (ratOfLaurent ((1 - sMon 0 (1 - c) * tMon b 1 * tMon j (-1)) *
              (sMon 1 2 - sMon 0 (-c) * tMon b 1 * tMon j (-1))))
            (.oneSubTT b j hbj (-c)))
          (.oneSubQ2TT b j hbj (1 - c))
      else ratOfLaurent 1))

private theorem eval_masterPhiShiftRat {n r : ℕ} {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ}
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0)
    (b : Fin r) (U : Finset (Fin r)) (hb : b ∉ U) :
    (masterPhiShiftRat b U hb).eval q μ κ p t z = masterPhi q μ κ p b (shiftSet U p t) z := by
  let φ := qkzLaurentEvalRingHom ht hz hμ hp hq hκ
  have hev : ∀ P, qkzLaurentEval t z μ p q κ P = φ P := fun _ ↦ rfl
  rw [masterPhiShiftRat, eval_ratMul ht hz hμ hp hq hκ, eval_ratMul ht hz hμ hp hq hκ,
    eval_ratOfLaurent, eval_sMon2, zpow_one,
    eval_ratProdList ht hz hμ hp hq hκ, eval_ratProdList ht hz hμ hp hq hκ,
    List.map_map, List.map_map, list_prod_map_toList, list_prod_map_toList, masterPhi_def]
  have hself : shiftSet U p t b = t b := by simp [hb]
  simp only [hself]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, eval_ratDivSpec, eval_ratOfLaurent, CoboundaryDenomSpec.eval,
      hev, map_sub, map_one, map_mul]
    simp only [← hev, eval_muMon, eval_tMon, eval_zMon, zpow_one, zpow_neg_one, div_eq_mul_inv]
    ring
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hbj : b ≠ j := (Finset.mem_erase.mp hj).1.symm
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hbj]
    simp only [eval_ratDivSpec, eval_ratOfLaurent, CoboundaryDenomSpec.eval, hev, map_mul,
      map_sub, map_one]
    simp only [← hev, eval_sMon0, eval_sMon1, eval_tMon, zpow_one, zpow_neg_one, div_eq_mul_inv]
    by_cases hjU : j ∈ U
    · simp only [hjU, ↓reduceIte, shiftSet_apply, zpow_neg_one, sub_self, zpow_zero, one_mul]
      have hq2 : q ^ (2 : ℤ) = q ^ 2 := by norm_cast
      rw [hq2]; field_simp [hp, ht j]
    · simp only [hjU, ↓reduceIte, shiftSet_apply, neg_zero, zpow_zero, sub_zero, zpow_one, one_mul]
      have hq2 : q ^ (2 : ℤ) = q ^ 2 := by norm_cast
      rw [hq2]; field_simp [ht j]

private noncomputable def phiChainRat {n r : ℕ} (T : Finset (Fin r)) : CoboundaryRatRep n r :=
  ratProdList (T.toList.map fun b ↦
    masterPhiShiftRat b (T.filter (fun j ↦ j < b)) (by simp))

private theorem eval_phiChainRat {n r : ℕ} {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ}
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0) (T : Finset (Fin r)) :
    (phiChainRat T).eval q μ κ p t z = phiChain q μ κ p T t z := by
  rw [phiChainRat, eval_ratProdList ht hz hμ hp hq hκ, List.map_map, list_prod_map_toList,
    phiChain_def]
  exact Finset.prod_congr rfl fun b _ ↦ eval_masterPhiShiftRat ht hz hμ hp hq hκ b _ _

private noncomputable def siteFactorShiftLaurent {n r : ℕ} (hn : 0 < n) (k : Fin n) (j : Fin r)
    (d : ℤ) : AddMonoidAlgebra ℤ (QKZLaurentExp n r) :=
  let τ := cycleLastToZero hn
  let pExp : Fin n → ℤ := fun u ↦ if u = ⟨0, hn⟩ then d - 1 else d
  (sMon 0 (pExp k) * tMon j 1 * zMon (τ k) (-1)) *
    (∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < k),
      (1 - muMon (τ i') 1 * sMon 0 (pExp i') * tMon j 1 * zMon (τ i') (-1))) *
    (∏ i'' ∈ Finset.univ.filter (fun i'' : Fin n ↦ k < i''),
      (muMon (τ i'') 1 - sMon 0 (pExp i'') * tMon j 1 * zMon (τ i'') (-1)))

private theorem eval_siteFactorShiftLaurent {n r : ℕ} (hn : 0 < n) {t : Fin r → ℂ}
    {z μ : Fin n → ℂ} {p q κ : ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0) (hμ : ∀ j, μ j ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0) (k : Fin n) (j : Fin r) (d : ℤ) :
    qkzLaurentEval t z μ p q κ (siteFactorShiftLaurent hn k j d) =
      weightSiteFactor (μ ∘ cycleLastToZero hn) k (p ^ d * t j)
        (mulShift (z ∘ cycleLastToZero hn) ⟨0, hn⟩ p) := by
  let φ := qkzLaurentEvalRingHom ht hz hμ hp hq hκ
  have hev : ∀ P, qkzLaurentEval t z μ p q κ P = φ P := fun _ ↦ rfl
  let τ := cycleLastToZero hn
  have hratio : ∀ u : Fin n,
      p ^ (if u = ⟨0, hn⟩ then d - 1 else d) * t j * (z (τ u))⁻¹ =
        p ^ d * t j / mulShift (z ∘ τ) ⟨0, hn⟩ p u := fun u ↦ by
    by_cases hu : u = ⟨0, hn⟩
    · subst hu; simp only [↓reduceIte, mulShift_same, Function.comp_apply, zpow_sub₀ hp, zpow_one]
      field_simp [hp, hz (τ ⟨0, hn⟩)]
    · simp only [hu, ↓reduceIte, mulShift_ne _ hu, Function.comp_apply, div_eq_mul_inv]
  rw [siteFactorShiftLaurent, weightSiteFactor_def, hev, map_mul, map_mul, map_prod, map_prod]
  congr 1
  · congr 1
    · simp only [map_mul]
      simp only [← hev, eval_sMon0, eval_tMon, eval_zMon, zpow_one, zpow_neg_one]
      exact hratio k
    · refine Finset.prod_congr rfl fun i' _ ↦ ?_
      simp only [map_sub, map_one, map_mul]
      simp only [← hev, eval_muMon, eval_sMon0, eval_tMon, eval_zMon, zpow_one, zpow_neg_one]
      rw [← hratio i']; dsimp only [Function.comp_apply, τ]; ring
  · refine Finset.prod_congr rfl fun i'' _ ↦ ?_
    simp only [map_sub, map_mul]
    simp only [← hev, eval_muMon, eval_sMon0, eval_tMon, eval_zMon, zpow_one, zpow_neg_one]
    rw [← hratio i'']; rfl

private noncomputable def oneSiteBShiftRat {n r : ℕ} (hn : 0 < n) (idx : WeightIdx n r)
    (f : WeightAssign idx) (T : Finset (Fin r)) : CoboundaryRatRep n r :=
  let τ := cycleLastToZero hn
  let last := lastSite hn
  let dOf : Fin r → ℤ := fun j ↦ if j ∈ T then 1 else 0
  ratMul
    (ratMul
      (ratMul
        (ratOfLaurent (sMon 1 (∑ i : Fin n, ((idx.1 i * (idx.1 i - 1) : ℕ) : ℤ))))
        (ratProdList ((Finset.univ : Finset (Fin r)).toList.map fun j ↦
          ratDivSpec
            (ratOfLaurent (muMon last 1 - sMon 0 (dOf j) * tMon j 1 * zMon last (-1)))
            (.oneSubMuTZ j last (dOf j - 1)))))
      (ratOfLaurent (∏ j : Fin r, siteFactorShiftLaurent hn (τ.symm (f.1 j)) j (dOf j))))
    (ratProdList ((Finset.univ : Finset (Fin r)).toList.map fun a ↦
      ratProdList ((Finset.univ.filter (fun b : Fin r ↦ τ.symm (f.1 a) < τ.symm (f.1 b))).toList.map
        fun b ↦
          if hab : a ≠ b then
            ratDivSpec
              (ratOfLaurent (1 - sMon 1 2 * sMon 0 (dOf a - dOf b) * tMon a 1 * tMon b (-1)))
              (.oneSubTT a b hab (dOf a - dOf b))
          else ratOfLaurent 1)))

private theorem eval_oneSiteBShiftRat {n r : ℕ} (hn : 0 < n) {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ}
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0)
    (idx : WeightIdx n r) (f : WeightAssign idx) (T : Finset (Fin r)) :
    (oneSiteBShiftRat hn idx f T).eval q μ κ p t z =
      oneSiteB hn q μ p idx f (shiftSet T p t) z := by
  let φ := qkzLaurentEvalRingHom ht hz hμ hp hq hκ
  have hev : ∀ P, qkzLaurentEval t z μ p q κ P = φ P := fun _ ↦ rfl
  let dOf : Fin r → ℤ := fun j ↦ if j ∈ T then 1 else 0
  have htS : ∀ j : Fin r, shiftSet T p t j = p ^ dOf j * t j := fun j ↦ by
    by_cases hj : j ∈ T <;> simp [dOf, hj]
  rw [oneSiteBShiftRat, eval_ratMul ht hz hμ hp hq hκ, eval_ratMul ht hz hμ hp hq hκ,
    eval_ratMul ht hz hμ hp hq hκ, eval_ratOfLaurent, eval_sMon1,
    eval_ratProdList ht hz hμ hp hq hκ, eval_ratOfLaurent, eval_ratProdList ht hz hμ hp hq hκ,
    List.map_map, List.map_map, list_prod_map_toList, list_prod_map_toList, oneSiteB_def]
  congr 1
  · congr 1
    · congr 1
      · rw [zpow_finset_sum hq]; exact Finset.prod_congr rfl fun i _ ↦ by rw [zpow_natCast]
      · rw [masterPsi_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Function.comp_apply, eval_ratDivSpec, eval_ratOfLaurent,
          CoboundaryDenomSpec.eval, hev, map_sub, map_mul]
        simp only [← hev, eval_muMon, eval_sMon0, eval_tMon, eval_zMon, zpow_one, zpow_neg_one,
          htS j, zpow_sub₀ hp]
        have hzl : z (lastSite hn) ≠ 0 := hz (lastSite hn)
        dsimp only [dOf]
        field_simp [hp, hzl]
    · rw [hev, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← hev, eval_siteFactorShiftLaurent hn ht hz hμ hp hq hκ, htS j]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [eval_ratProdList ht hz hμ hp hq hκ, List.map_map, list_prod_map_toList]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hab : a ≠ b := fun h ↦ by
      have hlt := (Finset.mem_filter.mp hb).2; subst h; exact lt_irrefl _ hlt
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hab]
    simp only [eval_ratDivSpec, eval_ratOfLaurent, CoboundaryDenomSpec.eval, hev, map_sub,
      map_one, map_mul]
    simp only [← hev, eval_sMon0, eval_sMon1, eval_tMon, zpow_one, zpow_neg_one, htS a, htS b,
      zpow_sub₀ hp]
    have hq2 : q ^ (2 : ℤ) = q ^ 2 := by norm_cast
    dsimp only [dOf]
    rw [hq2]; field_simp [hp, ht b, zpow_ne_zero (if b ∈ T then (1 : ℤ) else 0) hp]

private noncomputable def oneSiteCoboundaryRat {n r : ℕ} (hn : 0 < n) (l : Fin r)
    (idx : WeightIdx n r) : CoboundaryRatRep n r :=
  ratSumList ((Finset.univ.filter (fun f : WeightAssign idx ↦ f.1 l = lastSite hn)).toList.map
    fun f ↦
      let T := Finset.univ.filter (fun j : Fin r ↦ f.1 j = lastSite hn ∧ l < j)
      ratNeg (ratMul (phiChainRat T) (oneSiteBShiftRat hn idx f T)))

private theorem eval_oneSiteCoboundaryRat {n r : ℕ} (hn : 0 < n) {q : ℂ} {μ : Fin n → ℂ}
    {κ p : ℂ} {t : Fin r → ℂ} {z : Fin n → ℂ} (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hκ : κ ≠ 0)
    (hp : p ≠ 0) (htz : (t, z) ∈ masterDomain q μ p) (hz : z ∈ qkzDomain q μ p r)
    (l : Fin r) (idx : WeightIdx n r) :
    (oneSiteCoboundaryRat hn l idx).eval q μ κ p t z =
      oneSiteCoboundaryCoord hn q μ κ p l t z idx := by
  rw [oneSiteCoboundaryRat, eval_ratSumList htz.1 hz.1 hμ hp hq hκ _
    (fun _ _ d _ ↦ d.eval_ne_zero hq htz hz), List.map_map, list_sum_map_toList,
    oneSiteCoboundaryCoord_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Function.comp_apply, eval_ratNeg, eval_ratMul htz.1 hz.1 hμ hp hq hκ,
    eval_phiChainRat htz.1 hz.1 hμ hp hq hκ, eval_oneSiteBShiftRat hn htz.1 hz.1 hμ hp hq hκ]

private noncomputable def rMatrixEntryRat {n r : ℕ} (m j : Fin n) (hmj : m ≠ j)
    (a b c d : ℕ) (hab : a + b ≤ r) : CoboundaryRatRep n r :=
  let num : AddMonoidAlgebra ℤ (QKZLaurentExp n r) :=
    sMon 1 (-(∑ s ∈ Finset.range (a + b), (2 * (s : ℤ)))) *
      rMatrixNumCoeff (sMon 1 2) (sMon 1 (-2)) (muMon m 1) (muMon j 1)
        (sMon 0 1 * zMon m 1 * zMon j (-1)) a b c d
  let den : List (CoboundaryDenomSpec n r) :=
    (List.finRange (a + b)).map fun s ↦ .muMuSubZZ m j hmj ⟨s.1, lt_of_lt_of_le s.2 hab⟩ 1
  ⟨num, den⟩

private theorem eval_rMatrixEntryRat {n r : ℕ} {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ}
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hκ : κ ≠ 0)
    (m j : Fin n) (hmj : m ≠ j) (a b c d : ℕ) (hab : a + b ≤ r) :
    (rMatrixEntryRat m j hmj a b c d hab).eval q μ κ p t z =
      rMatrixEntry q (μ m) (μ j) (p * z m / z j) a b c d := by
  let φ := qkzLaurentEvalRingHom ht hz hμ hp hq hκ
  have hev : ∀ P, qkzLaurentEval t z μ p q κ P = φ P := fun _ ↦ rfl
  rw [CoboundaryRatRep.eval, rMatrixEntryRat, rMatrixEntry_def, rMatrixNumEntry_def,
    rMatrixDenom_def, hev, map_mul, map_rMatrixNumCoeff]
  have hnum : φ (rMatrixNumCoeff (sMon 1 2) (sMon 1 (-2)) (muMon m 1) (muMon j 1)
        (sMon 0 1 * zMon m 1 * zMon j (-1)) a b c d) =
      rMatrixNumCoeff (q ^ 2) (q⁻¹ ^ 2) (μ m) (μ j) (p * z m / z j) a b c d := by
    rw [map_rMatrixNumCoeff]
    simp only [map_mul]
    simp only [← hev, eval_sMon0, eval_sMon1, eval_muMon, eval_zMon, zpow_one, zpow_neg_one]
    have hq2 : q ^ (2 : ℤ) = q ^ 2 := by norm_cast
    have hqm2 : q ^ (-2 : ℤ) = q⁻¹ ^ 2 := by rw [zpow_neg, inv_pow]; norm_cast
    rw [hq2, hqm2, div_eq_mul_inv]
  rw [← map_rMatrixNumCoeff, hnum, ← hev, eval_sMon1]
  have hden : ((List.finRange (a + b)).map
      (CoboundaryDenomSpec.eval q μ p t z ∘
        fun s : Fin (a + b) ↦
          CoboundaryDenomSpec.muMuSubZZ m j hmj ⟨s.1, lt_of_lt_of_le s.2 hab⟩ 1)).prod =
      q ^ (-(∑ s ∈ Finset.range (a + b), (2 * (s : ℤ)))) *
        ∏ s ∈ Finset.range (a + b), (μ m * μ j - (q ^ 2) ^ s * (p * z m / z j)) := by
    rw [← Fin.prod_univ_def, zpow_neg, zpow_finset_sum hq, ← Finset.prod_inv_distrib,
      ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, CoboundaryDenomSpec.eval, zpow_one]
    have hqs : (q ^ (2 * (s.1 : ℤ)))⁻¹ = (q ^ 2)⁻¹ ^ s.1 := by
      rw [show (2 : ℤ) * (s.1 : ℤ) = ((2 * s.1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, pow_mul, inv_pow]
    rw [hqs, mul_sub, show (q ^ 2)⁻¹ ^ s.1 * ((q ^ 2) ^ s.1 * (p * z m / z j)) =
        ((q ^ 2)⁻¹ * q ^ 2) ^ s.1 * (p * z m / z j) by rw [mul_pow]; ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hq), one_pow, one_mul]
    ring
  rw [List.map_map, hden, mul_div_mul_left _ _ (zpow_ne_zero _ hq)]

private lemma pair_le_of_weightIdx {n r : ℕ} (idx : WeightIdx n r) {a b : Fin n} (hab : a ≠ b) :
    idx.1 a + idx.1 b ≤ r := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.add_sum_erase Finset.univ idx.1 (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) idx.1 hb
  have h3 := idx.2; omega

private noncomputable def rMatrixCoordActionRat {n r : ℕ} (m j : Fin n) (hmj : m ≠ j)
    (V : WeightIdx n r → CoboundaryRatRep n r) (idx' : WeightIdx n r) : CoboundaryRatRep n r :=
  ratSumList ((Finset.univ : Finset (WeightIdx n r)).toList.map fun idx ↦
    if ∀ i : Fin n, i ≠ m → i ≠ j → idx'.1 i = idx.1 i then
      ratMul (V idx) (rMatrixEntryRat m j hmj (idx.1 m) (idx.1 j) (idx'.1 m) (idx'.1 j)
        (pair_le_of_weightIdx idx hmj))
    else ratOfLaurent 0)

private noncomputable def qkzLeftCoordActionRatUpto {n r : ℕ} (m : Fin n) :
    ℕ → (WeightIdx n r → CoboundaryRatRep n r) → (WeightIdx n r → CoboundaryRatRep n r)
  | 0, V => V
  | s + 1, V => if hs : s < m.1 then
      let j : Fin n := ⟨s, lt_trans hs m.2⟩
      have hmj : m ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
      rMatrixCoordActionRat m j hmj (qkzLeftCoordActionRatUpto m s V)
    else qkzLeftCoordActionRatUpto m s V

/-- Explicit global rational representation `(P, D)` of the `idx`-coordinate of `G_{l,m}(t; z)`
(independent of all complex parameters `q, μ, κ, p, t, z`). -/
noncomputable def qkzCoboundaryGRat {n r : ℕ} (l : Fin r) (m : Fin n) (idx : WeightIdx n r) :
    CoboundaryRatRep n r :=
  let hn : 0 < n := Nat.zero_lt_of_lt m.2
  let σR := rightCycleFull m
  qkzLeftCoordActionRatUpto m m.1
    (fun idx' ↦ (oneSiteCoboundaryRat hn l (permWeightIdx σR.symm idx')).permSite σR) idx

/-- Rationality and denominator factorization of `qkzCoboundaryGCoord` (Theorem `\ref{thm 7.4}`,
L1815--1832): every coordinate is a global ratio `P / Q` of an integer-coefficient Laurent
polynomial over a product of the five denominator factor families. -/
theorem qkzCoboundaryGCoord_eq_laurent_div {n r : ℕ} (l : Fin r) (m : Fin n)
    (idx : WeightIdx n r) :
    ∃ (P : AddMonoidAlgebra ℤ (QKZLaurentExp n r)) (D : List (CoboundaryDenomSpec n r)),
      ∀ {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ} {t : Fin r → ℂ} {z : Fin n → ℂ},
        q ≠ 0 → (∀ j, μ j ≠ 0) → κ ≠ 0 → p ≠ 0 →
        (t, z) ∈ masterDomain q μ p → z ∈ qkzDomain q μ p r →
        qkzCoboundaryGCoord q μ κ p l m t z idx =
          qkzLaurentEval t z μ p q κ P / (D.map (CoboundaryDenomSpec.eval q μ p t z)).prod := by
  refine ⟨(qkzCoboundaryGRat l m idx).num, (qkzCoboundaryGRat l m idx).den, ?_⟩
  intro q μ κ p t z hq hμ hκ hp htz hz
  change qkzCoboundaryGCoord q μ κ p l m t z idx =
    (qkzCoboundaryGRat l m idx).eval q μ κ p t z
  have hstep : ∀ (s : ℕ) (V : WeightIdx n r → CoboundaryRatRep n r) (idx' : WeightIdx n r),
      (qkzLeftCoordActionRatUpto m s V idx').eval q μ κ p t z =
        qkzLeftCoordActionUpto q μ p m z s (fun i ↦ (V i).eval q μ κ p t z) idx' := by
    intro s; induction s with
    | zero => intro V idx'; rfl
    | succ s ih =>
      intro V idx'
      by_cases hs : s < m.1
      · simp only [qkzLeftCoordActionRatUpto, qkzLeftCoordActionUpto, hs, ↓reduceDIte]
        rw [rMatrixCoordActionRat, eval_ratSumList htz.1 hz.1 hμ hp hq hκ _
          (fun _ _ d _ ↦ d.eval_ne_zero hq htz hz), List.map_map, list_sum_map_toList,
          rMatrixCoordAction_def]
        refine Finset.sum_congr rfl fun idx0 _ ↦ ?_
        dsimp only [Function.comp_apply]
        split_ifs
        · rw [eval_ratMul htz.1 hz.1 hμ hp hq hκ, ih,
            eval_rMatrixEntryRat htz.1 hz.1 hμ hp hq hκ]
        · rw [eval_ratOfLaurent, map_zero]
      · simp only [qkzLeftCoordActionRatUpto, qkzLeftCoordActionUpto, hs, ↓reduceDIte]
        exact ih V idx'
  rw [qkzCoboundaryGCoord_def, qkzCoboundaryGRat, hstep]
  congr 1; ext idx'
  have hμσ : ∀ j, (μ ∘ rightCycleFull m) j ≠ 0 := fun j ↦ hμ (rightCycleFull m j)
  have hmemσ : (t, z ∘ rightCycleFull m) ∈ masterDomain q (μ ∘ rightCycleFull m) p :=
    mem_masterDomain_perm_sites htz (rightCycleFull m)
  have hzσ : z ∘ rightCycleFull m ∈ qkzDomain q (μ ∘ rightCycleFull m) p r :=
    ⟨fun j ↦ hz.1 (rightCycleFull m j), fun i j hij c ↦
      hz.2 (rightCycleFull m i) (rightCycleFull m j) ((rightCycleFull m).injective.ne hij) c⟩
  rw [CoboundaryRatRep.eval_permSite,
    eval_oneSiteCoboundaryRat (Nat.zero_lt_of_lt m.2) hq hμσ hκ hp hmemσ hzσ]

/-- Basis-coordinate rationality statement for `qkzCoboundaryG` (Theorem `\ref{thm 7.4}`,
L1815--1832). -/
theorem weightSpaceBasis_repr_qkzCoboundaryG_eq_laurent_div {n r : ℕ} (l : Fin r) (m : Fin n)
    (idx : WeightIdx n r) :
    ∃ (P : AddMonoidAlgebra ℤ (QKZLaurentExp n r)) (D : List (CoboundaryDenomSpec n r)),
      ∀ {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ} {t : Fin r → ℂ} {z : Fin n → ℂ}
        (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0), κ ≠ 0 → p ≠ 0 →
        (t, z) ∈ masterDomain q μ p → z ∈ qkzDomain q μ p r →
        (weightSpaceBasis hq hμ r).repr (qkzCoboundaryG hq hμ κ p r l m t z) idx =
          qkzLaurentEval t z μ p q κ P / (D.map (CoboundaryDenomSpec.eval q μ p t z)).prod := by
  obtain ⟨P, D, hPD⟩ := qkzCoboundaryGCoord_eq_laurent_div l m idx
  exact ⟨P, D, fun hq hμ hκ hp htz hz ↦ by
    rw [weightSpaceBasis_repr_qkzCoboundaryG]; exact hPD hq hμ hκ hp htz hz⟩

end RationalityAndDenominators

/-! ### Part 3: Regularity at `q = 1` (Appendix A.5, Eq. L2397) -/

section LimitAtQOne

/-- Limiting `q = 1` coordinate `G^0_{l,m}(t; z)` at `q = 1`, `μ = 1`, `κ = ϑ`. -/
noncomputable def qkzCoboundaryG0Coord {n r : ℕ} (ϑ p : ℂ) (l : Fin r) (m : Fin n)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) : ℂ :=
  qkzCoboundaryGCoord 1 (fun _ ↦ 1) ϑ p l m t z idx

theorem qkzCoboundaryG0Coord_def {n r : ℕ} (ϑ p : ℂ) (l : Fin r) (m : Fin n)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) :
    qkzCoboundaryG0Coord ϑ p l m t z idx =
      qkzCoboundaryGCoord 1 (fun _ ↦ 1) ϑ p l m t z idx := by rfl

private lemma continuousAt_finset_prod' {α : Type*} (s : Finset α)
    {f : α → ℂ → ℂ} {x : ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousAt_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_sum' {α : Type*} (s : Finset α)
    {f : α → ℂ → ℂ} {x : ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_one_sub_cpow (c : ℂ) :
    ContinuousAt (fun ε : ℂ ↦ (1 - ε) ^ c) 0 := by
  have h1 : ContinuousAt (fun ε : ℂ ↦ (1 : ℂ) - ε) 0 := continuousAt_const.sub continuousAt_id
  have hmem : (1 - (0 : ℂ)) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  exact (continuousAt_cpow_const hmem).comp h1

private lemma continuousAt_masterPhi_one_sub {n r : ℕ} (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ)
    (hp : p ≠ 0) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t i / z j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ (c : ℤ), 1 - p ^ c * (t i / t j) ≠ 0)
    (b : Fin r) (U : Finset (Fin r)) (hb : b ∉ U) :
    ContinuousAt
      (fun ε : ℂ ↦ masterPhi (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) (ϑ * (1 - μ_tw * ε)) p b
        (shiftSet U p t) z) 0 := by
  have hself : shiftSet U p t b = t b := by simp [hb]
  simp_rw [masterPhi_def, hself]
  refine ((continuousAt_const.mul (continuousAt_const.sub
    (continuousAt_const.mul continuousAt_id))).mul ?_).mul ?_
  · refine continuousAt_finset_prod' _ fun i _ ↦ ?_
    refine (continuousAt_const.sub ((continuousAt_one_sub_cpow (Λ i)).mul continuousAt_const)).div
      ((continuousAt_one_sub_cpow (Λ i)).sub continuousAt_const) ?_
    simpa using htz b i 1
  · refine continuousAt_finset_prod' _ fun j hj ↦ ?_
    have hbj : b ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h1 : ContinuousAt (fun ε : ℂ ↦ (1 - ε) ^ 2) 0 :=
      (continuousAt_const.sub continuousAt_id).pow 2
    refine (continuousAt_const.mul (h1.sub continuousAt_const)).div
      (continuousAt_const.mul
        (continuousAt_const.sub ((continuousAt_const.mul h1).mul continuousAt_const))) ?_
    simp only [sub_zero, one_pow, mul_one]
    by_cases hjU : j ∈ U
    · simp only [shiftSet_apply, hjU, ↓reduceIte]
      have hd1 : 1 - t b / (p * t j) ≠ 0 := by
        have h := htt b j hbj (-1); rw [zpow_neg_one] at h
        convert h using 1; field_simp [hp]
      have hd2 : 1 - p * (t b / (p * t j)) ≠ 0 := by
        have h := htt b j hbj 0; rw [zpow_zero, one_mul] at h
        convert h using 1; field_simp [hp]
      exact mul_ne_zero hd1 hd2
    · simp only [shiftSet_apply, hjU, ↓reduceIte]
      exact mul_ne_zero (by simpa using htt b j hbj 0) (by simpa using htt b j hbj 1)

private lemma continuousAt_oneSiteB_one_sub {n r : ℕ} (hn : 0 < n) (Λ : Fin n → ℂ)
    {p : ℂ} (hp : p ≠ 0) {t : Fin r → ℂ} {z : Fin n → ℂ} (hz0 : ∀ j, z j ≠ 0)
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t i / z j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ (c : ℤ), 1 - p ^ c * (t i / t j) ≠ 0)
    (idx : WeightIdx n r) (f : WeightAssign idx) (T : Finset (Fin r)) :
    ContinuousAt
      (fun ε : ℂ ↦ oneSiteB hn (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p idx f (shiftSet T p t) z) 0 := by
  simp_rw [oneSiteB_def]
  refine (((continuousAt_finset_prod' _ fun i _ ↦
      (continuousAt_const.sub continuousAt_id).pow _).mul ?_).mul ?_).mul ?_
  · simp_rw [masterPsi_def]
    refine continuousAt_finset_prod' _ fun j _ ↦ ?_
    refine ((continuousAt_one_sub_cpow _).sub continuousAt_const).div
      (continuousAt_const.sub (((continuousAt_one_sub_cpow _).mul continuousAt_const).div
        continuousAt_const (mul_ne_zero hp (hz0 (lastSite hn))))) ?_
    simp only [sub_zero, Complex.one_cpow, one_mul]
    by_cases hjT : j ∈ T
    · simp only [shiftSet_apply, hjT, ↓reduceIte]
      have h := htz j (lastSite hn) 0; rw [zpow_zero, one_mul] at h
      convert h using 1; field_simp [hp, hz0 (lastSite hn)]
    · simp only [shiftSet_apply, hjT, ↓reduceIte]
      have h := htz j (lastSite hn) (-1); rw [zpow_neg_one] at h
      convert h using 1; field_simp [hp, hz0 (lastSite hn)]
  · refine continuousAt_finset_prod' _ fun j _ ↦ ?_
    simp_rw [weightSiteFactor_def, Function.comp_apply]
    exact (continuousAt_const.mul (continuousAt_finset_prod' _ fun i' _ ↦
      continuousAt_const.sub ((continuousAt_one_sub_cpow _).mul continuousAt_const))).mul
      (continuousAt_finset_prod' _ fun i'' _ ↦
        (continuousAt_one_sub_cpow _).sub continuousAt_const)
  · refine continuousAt_finset_prod' _ fun a _ ↦
      continuousAt_finset_prod' _ fun b hb ↦ ?_
    have hab : a ≠ b := fun h ↦ by
      have hlt := (Finset.mem_filter.mp hb).2; subst h; exact lt_irrefl _ hlt
    refine (continuousAt_const.sub
      (((continuousAt_const.sub continuousAt_id).pow 2).mul continuousAt_const)).div
      continuousAt_const ?_
    by_cases ha : a ∈ T <;> by_cases hbT : b ∈ T
    · simp only [shiftSet_apply, ha, hbT, ↓reduceIte]
      have h := htt a b hab 0; rw [zpow_zero, one_mul] at h
      convert h using 1; field_simp [hp]
    · simp only [shiftSet_apply, ha, hbT, ↓reduceIte]
      have h := htt a b hab 1; rw [zpow_one] at h; convert h using 1; ring
    · simp only [shiftSet_apply, ha, hbT, ↓reduceIte]
      have h := htt a b hab (-1); rw [zpow_neg_one] at h
      convert h using 1; field_simp [hp]
    · simp only [shiftSet_apply, ha, hbT, ↓reduceIte]
      simpa using htt a b hab 0

private lemma continuousAt_rMatrixEntry_one_sub (Λ₁ Λ₂ : ℂ) {x : ℂ}
    (hx : 1 - x ≠ 0) (a b c d : ℕ) :
    ContinuousAt
      (fun ε : ℂ ↦ rMatrixEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) x a b c d) 0 := by
  have hnum : ContinuousAt
      (fun ε : ℂ ↦ rMatrixNumEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) x a b c d) 0 := by
    have hev : (fun ε : ℂ ↦ rMatrixNumEntry (1 - ε) ((1 - ε) ^ Λ₁) ((1 - ε) ^ Λ₂) x a b c d) =ᶠ[𝓝 0]
        fun ε ↦ laurentEval4 ![x, 1 - ε, (1 - ε) ^ Λ₁, (1 - ε) ^ Λ₂]
          (rMatrixNumLaurent a b c d) := by
      have h1 : ∀ᶠ ε : ℂ in 𝓝 0, 1 - ε ≠ 0 :=
        (continuousAt_const.sub continuousAt_id).eventually_ne (by norm_num : (1 - (0 : ℂ)) ≠ 0)
      filter_upwards [h1] with ε h1ε
      exact (laurentEval4_rMatrixNumLaurent h1ε a b c d).symm
    have hcont : ∀ Q : AddMonoidAlgebra ℤ (Fin 4 → ℤ), ContinuousAt
        (fun ε : ℂ ↦ laurentEval4 ![x, 1 - ε, (1 - ε) ^ Λ₁, (1 - ε) ^ Λ₂] Q) 0 := fun Q ↦ by
      refine AddMonoidAlgebra.induction_linear Q
        (by simp only [map_zero]; exact continuousAt_const)
        (fun _ _ h1 h2 ↦ by simp only [map_add]; exact h1.add h2) ?_
      intro e m
      simp_rw [laurentEval4_single]
      refine continuousAt_const.mul (continuousAt_finset_prod' _ fun i _ ↦ ?_)
      fin_cases i
      · exact continuousAt_const
      · exact (continuousAt_const.sub continuousAt_id).zpow₀ _ (Or.inl (by norm_num))
      · exact (continuousAt_one_sub_cpow Λ₁).zpow₀ _ (Or.inl (by simp))
      · exact (continuousAt_one_sub_cpow Λ₂).zpow₀ _ (Or.inl (by simp))
    exact (hcont (rMatrixNumLaurent a b c d)).congr hev.symm
  simp_rw [rMatrixEntry_def]
  refine hnum.div ?_ ?_
  · simp_rw [rMatrixDenom_def]
    exact continuousAt_finset_prod' _ fun s _ ↦
      ((continuousAt_one_sub_cpow Λ₁).mul (continuousAt_one_sub_cpow Λ₂)).sub
        ((((continuousAt_const.sub continuousAt_id).pow 2).pow s).mul continuousAt_const)
  · simp only [rMatrixDenom_def, sub_zero, Complex.one_cpow, one_pow, one_mul, Finset.prod_const,
      Finset.card_range]
    exact pow_ne_zero _ hx

/-- Regularity of `qkzCoboundaryGCoord` as `q = 1 - ε → 1` (Appendix A.5, eq. L2397): whenever all
`q = 1` denominators `1 - p^c t_i/z_j`, `1 - p^c t_i/t_j`, and `1 - p^c z_i/z_j` are nonzero,
each coordinate of `G_{l,m}(t; z)` converges to the finite rational limit `G^0_{l,m}(t; z)`. -/
theorem tendsto_qkzCoboundaryG_coord_one_sub {n r : ℕ} (Λ : Fin n → ℂ) (ϑ μ_tw : ℂ) {p : ℂ}
    (hp : p ≠ 0) (l : Fin r) (m : Fin n) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hz0 : ∀ j, z j ≠ 0)
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t i / z j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ (c : ℤ), 1 - p ^ c * (t i / t j) ≠ 0)
    (hzz : ∀ (i j : Fin n), i ≠ j → ∀ (c : ℤ), 1 - p ^ c * (z i / z j) ≠ 0)
    (idx : WeightIdx n r) :
    Tendsto
      (fun ε : ℂ ↦ qkzCoboundaryGCoord (1 - ε) (fun j ↦ (1 - ε) ^ Λ j)
        (ϑ * (1 - μ_tw * ε)) p l m t z idx)
      (𝓝 0) (𝓝 (qkzCoboundaryG0Coord ϑ p l m t z idx)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt m.2
  set σR := rightCycleFull m
  have hone : ∀ idx' : WeightIdx n r, ContinuousAt
      (fun ε : ℂ ↦ oneSiteCoboundaryCoord hn (1 - ε) ((fun j ↦ (1 - ε) ^ Λ j) ∘ σR)
        (ϑ * (1 - μ_tw * ε)) p l t (z ∘ σR) (permWeightIdx σR.symm idx')) 0 := fun idx' ↦ by
    simp_rw [oneSiteCoboundaryCoord_def]
    refine continuousAt_finset_sum' _ fun f _ ↦ ContinuousAt.neg ?_
    refine ContinuousAt.mul ?_ ?_
    · simp_rw [phiChain_def]
      refine continuousAt_finset_prod' _ fun b _ ↦
        continuousAt_masterPhi_one_sub (Λ ∘ σR) ϑ μ_tw p hp
          (fun i j c ↦ htz i (σR j) c) htt b _ (by simp)
    · exact continuousAt_oneSiteB_one_sub hn (Λ ∘ σR) hp (fun j ↦ hz0 (σR j))
        (fun i j c ↦ htz i (σR j) c) htt _ f _
  have hstep : ∀ s : ℕ, ∀ idx' : WeightIdx n r, ContinuousAt
      (fun ε : ℂ ↦ qkzLeftCoordActionUpto (1 - ε) (fun j ↦ (1 - ε) ^ Λ j) p m z s
        (fun i ↦ oneSiteCoboundaryCoord hn (1 - ε) ((fun j ↦ (1 - ε) ^ Λ j) ∘ σR)
          (ϑ * (1 - μ_tw * ε)) p l t (z ∘ σR) (permWeightIdx σR.symm i)) idx') 0 := by
    intro s; induction s with
    | zero => intro idx'; simpa [qkzLeftCoordActionUpto] using hone idx'
    | succ s ih =>
      intro idx'
      by_cases hs : s < m.1
      · simp only [qkzLeftCoordActionUpto, hs, ↓reduceDIte, rMatrixCoordAction_def]
        refine continuousAt_finset_sum' _ fun idx0 _ ↦ ?_
        split_ifs
        · let j : Fin n := ⟨s, lt_trans hs m.2⟩
          have hmj : m ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
          have hx : 1 - p * z m / z j ≠ 0 := by
            have h := hzz m j hmj 1; rw [zpow_one] at h; convert h using 1; ring
          exact (ih idx0).mul (continuousAt_rMatrixEntry_one_sub (Λ m) (Λ j) hx _ _ _ _)
        · exact continuousAt_const
      · simp only [qkzLeftCoordActionUpto, hs, ↓reduceDIte]; exact ih idx'
  have hcont := hstep m.1 idx
  have hval : qkzCoboundaryGCoord (1 - (0 : ℂ)) (fun j ↦ (1 - (0 : ℂ)) ^ Λ j)
        (ϑ * (1 - μ_tw * 0)) p l m t z idx = qkzCoboundaryG0Coord ϑ p l m t z idx := by
    simp [qkzCoboundaryG0Coord_def]
  rw [← hval]
  exact hcont.tendsto

end LimitAtQOne

end

end Papers.arxiv_2609_17742
