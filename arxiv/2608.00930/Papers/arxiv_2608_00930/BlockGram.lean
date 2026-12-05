module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Coe Naig, Stephen A. Fenner, "Parallel
   Repetition in the Two-Player Quantum Cloning Game", arXiv:2608.00930,
   https://arxiv.org/abs/2608.00930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00930.Defs
public import Papers.arxiv_2608_00930.MatrixNorm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Block Gram Matrix Characterization of the Quantum Cloning Game

Section 2 of Eli Coe Naig and Stephen A. Fenner, *Parallel Repetition in the Two-Player Quantum
Cloning Game* (`arXiv:2608.00930`): coisometry factorization `C_x^\dagger C_x = Π_x`,
`C_x C_x^\dagger = I`, stacked operator identities `𝒜^\dagger 𝒜 = ∑_x P_x` and
`𝒜 𝒜^\dagger = [M_{x,y}]_{x,y}`, the block-Gram norm formula (Eq. `eq:gram`), and register
reindexing invariance across arbitrary finite-dimensional private registers `E_A, E_B`.

## Main results

* `bellContract_conjTranspose_mul_self`, `bellContract_mul_conjTranspose_self`:
  `C_x^\dagger C_x = Π_x` and `C_x C_x^\dagger = I`.
* `stackedSuccessOp_conjTranspose_mul_self`, `stackedSuccessOp_mul_conjTranspose_self`,
  `l2_opNorm_sumConjugatedProj_eq_blockGram`: `‖∑_x A_x^\dagger A_x‖ = ‖[M_{x,y}]_{x,y}‖`.
* `l2_opNorm_blockGramEntry_eq`: `‖M_{x,y}‖ = ‖P_x P_y‖` (Section 3).
* `winProb_le_gameValue`: every strategy over arbitrary finite nonempty private registers `E_A, E_B`
  has winning probability at most `gameValue n`.
* `gameValue_eq_blockGram_sup`: **Eq. `eq:gram`**,
  `ω^*(QCG_2^{× n}) = 2^{-n} sup_{\{U^x, V^x\}} ‖[M_{x,y}]_{x,y}‖`.
-/

public section

namespace Papers.arxiv_2608_00930

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

private theorem reindex_mul {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β']
    [NonUnitalNonAssocSemiring R]
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β R) (B : Matrix β γ R) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₂.symm (fun j => A (e₁.symm i) j * B j (e₃.symm k))

private theorem posSemidef_finset_sum {ι κ : Type*}
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-! ### Coisometry identities for `C_x` and projector properties of `Π_x` -/

/-- `C_x^\dagger C_x = Π_x` (Section 2). -/
theorem bellContract_conjTranspose_mul_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (x : Challenge n) :
    (bellContract (EA := EA) (EB := EB) x)ᴴ * bellContract x = acceptProj x := by
  ext ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩ ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellContract_apply, acceptProj_apply,
    Fintype.sum_prod_type]
  by_cases he : ea = ea' ∧ eb = eb'
  · rcases he with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    let f : Fin n → Bool → ℂ := fun j qj =>
      if x j = false then
        (Cslib.Quantum.bell.ofLp (r j, a j) * (if qj = b j then 1 else 0)) *
          (star (Cslib.Quantum.bell.ofLp (r' j, a' j)) * (if qj = b' j then 1 else 0))
      else
        (Cslib.Quantum.bell.ofLp (r j, b j) * (if qj = a j then 1 else 0)) *
          (star (Cslib.Quantum.bell.ofLp (r' j, b' j)) * (if qj = a' j then 1 else 0))
    have hcollapse :
        ∑ q : Reg n, ∑ ea'' : EA, ∑ eb'' : EB,
          star (if ea'' = ea ∧ eb'' = eb then
            ∏ j : Fin n,
              if x j = false then
                star (Cslib.Quantum.bell.ofLp (r j, a j)) * (if q j = b j then 1 else 0)
              else
                star (Cslib.Quantum.bell.ofLp (r j, b j)) * (if q j = a j then 1 else 0)
          else 0) *
          (if ea'' = ea ∧ eb'' = eb then
            ∏ j : Fin n,
              if x j = false then
                star (Cslib.Quantum.bell.ofLp (r' j, a' j)) * (if q j = b' j then 1 else 0)
              else
                star (Cslib.Quantum.bell.ofLp (r' j, b' j)) * (if q j = a' j then 1 else 0)
          else 0) =
        ∑ q : Reg n, ∏ j : Fin n, f j (q j) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single ea]
      · rw [Finset.sum_eq_single eb]
        · simp only [and_self, ↓reduceIte, star_prod, ← Finset.prod_mul_distrib, f]
          refine Finset.prod_congr rfl fun j _ => ?_
          cases hx : x j <;> simp [mul_comm, apply_ite star]
        · intro eb'' _ hne
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro ea'' _ hne
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hcollapse, ← Fintype.prod_sum f]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [f]
    cases hx : x j
    · simp only [↓reduceIte, bellProj_eq_pureState, Cslib.Quantum.pureState_apply,
        Fintype.sum_bool]
      cases hb : b j <;> cases hb' : b' j <;> simp
    · simp only [Bool.true_eq_false, ↓reduceIte, bellProj_eq_pureState,
        Cslib.Quantum.pureState_apply, Fintype.sum_bool]
      cases ha : a j <;> cases ha' : a' j <;> simp
  · rw [ite_eq_right_iff.mpr (fun h => (he h).elim)]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun ea'' _ =>
      Finset.sum_eq_zero fun eb'' _ => ?_
    by_cases h1 : ea'' = ea ∧ eb'' = eb
    · have h2 : ¬ (ea'' = ea' ∧ eb'' = eb') := by
        rintro ⟨h2a, h2b⟩
        exact he ⟨h1.1.symm.trans h2a, h1.2.symm.trans h2b⟩
      simp [h2]
    · simp [h1]

/-- `C_x C_x^\dagger = I_{K_x}` (Section 2). -/
theorem bellContract_mul_conjTranspose_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (x : Challenge n) :
    bellContract (EA := EA) (EB := EB) x * (bellContract x)ᴴ =
      (1 : Matrix (ResidualIdx n EA EB) (ResidualIdx n EA EB) ℂ) := by
  ext ⟨q, ea, eb⟩ ⟨q', ea', eb'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellContract_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases he : ea = ea' ∧ eb = eb'
  · rcases he with ⟨rfl, rfl⟩
    let g : Fin n → SingleIdx → ℂ := fun j t =>
      if x j = false then
        bellProj (t.1, t.2.1) (t.1, t.2.1) *
          (if q j = t.2.2 then 1 else 0) * (if q' j = t.2.2 then 1 else 0)
      else
        bellProj (t.1, t.2.2) (t.1, t.2.2) *
          (if q j = t.2.1 then 1 else 0) * (if q' j = t.2.1 then 1 else 0)
    have hcollapse :
        ∑ r : Reg n, ∑ a : Reg n, ∑ ea'' : EA, ∑ b : Reg n, ∑ eb'' : EB,
          (if ea = ea'' ∧ eb = eb'' then
            ∏ j : Fin n,
              if x j = false then
                star (Cslib.Quantum.bell.ofLp (r j, a j)) * (if q j = b j then 1 else 0)
              else
                star (Cslib.Quantum.bell.ofLp (r j, b j)) * (if q j = a j then 1 else 0)
          else 0) *
          star (if ea = ea'' ∧ eb = eb'' then
            ∏ j : Fin n,
              if x j = false then
                star (Cslib.Quantum.bell.ofLp (r j, a j)) * (if q' j = b j then 1 else 0)
              else
                star (Cslib.Quantum.bell.ofLp (r j, b j)) * (if q' j = a j then 1 else 0)
          else 0) =
        ∑ f : Fin n → SingleIdx, ∏ j : Fin n, g j (f j) := by
      have h1 :
          ∑ r : Reg n, ∑ a : Reg n, ∑ ea'' : EA, ∑ b : Reg n, ∑ eb'' : EB,
            (if ea = ea'' ∧ eb = eb'' then
              ∏ j : Fin n,
                if x j = false then
                  star (Cslib.Quantum.bell.ofLp (r j, a j)) * (if q j = b j then 1 else 0)
                else
                  star (Cslib.Quantum.bell.ofLp (r j, b j)) * (if q j = a j then 1 else 0)
            else 0) *
            star (if ea = ea'' ∧ eb = eb'' then
              ∏ j : Fin n,
                if x j = false then
                  star (Cslib.Quantum.bell.ofLp (r j, a j)) * (if q' j = b j then 1 else 0)
                else
                  star (Cslib.Quantum.bell.ofLp (r j, b j)) * (if q' j = a j then 1 else 0)
            else 0) =
          ∑ r : Reg n, ∑ a : Reg n, ∑ b : Reg n, ∏ j : Fin n, g j (r j, a j, b j) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single ea]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single eb]
          · simp only [and_self, ↓reduceIte, star_prod, ← Finset.prod_mul_distrib, g]
            refine Finset.prod_congr rfl fun j _ => ?_
            cases hx : x j
            · simp only [↓reduceIte, bellProj_eq_pureState, Cslib.Quantum.pureState_apply,
                star_mul, apply_ite star, star_one, star_zero, star_star]
              ring
            · simp only [Bool.true_eq_false, ↓reduceIte, bellProj_eq_pureState,
                Cslib.Quantum.pureState_apply, star_mul, apply_ite star, star_one, star_zero,
                star_star]
              ring
          · intro eb'' _ hne; simp [Ne.symm hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro ea'' _ hne
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun eb'' _ => ?_
          simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [h1]
      let e : (Reg n × Reg n × Reg n) ≃ (Fin n → SingleIdx) :=
        { toFun := fun p j => (p.1 j, p.2.1 j, p.2.2 j)
          invFun := fun f => (fun j => (f j).1, fun j => (f j).2.1, fun j => (f j).2.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun _ => rfl }
      have hprod : ∑ r : Reg n, ∑ a : Reg n, ∑ b : Reg n, ∏ j : Fin n, g j (r j, a j, b j) =
          ∑ p : Reg n × Reg n × Reg n, ∏ j : Fin n, g j (e p j) := by
        simp only [Fintype.sum_prod_type, e]
        rfl
      rw [hprod]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hcollapse, ← Fintype.prod_sum g]
    have hcoord : ∀ j : Fin n,
        (∑ t : SingleIdx, g j t) = (if q j = q' j then (1 : ℂ) else 0) := by
      intro j
      simp only [g, Fintype.sum_prod_type, bellProj_apply, Fintype.sum_bool]
      cases hx : x j <;> cases hq : q j <;> cases hq' : q' j <;> simp <;> norm_num
    simp_rw [hcoord]
    by_cases hqq : q = q'
    · subst hqq
      simp
    · have hne : (q, ea, eb) ≠ (q', ea, eb) := fun h => hqq (by simpa using congrArg Prod.fst h)
      rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
      have hex : ∃ j : Fin n, q j ≠ q' j := by
        by_contra hall
        push Not at hall
        exact hqq (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · have hne : (q, ea, eb) ≠ (q', ea', eb') := by
      intro h
      exact he ⟨by simpa using congrArg (fun p => p.2.1) h,
        by simpa using congrArg (fun p => p.2.2) h⟩
    rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun ea'' _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun eb'' _ => ?_
    by_cases h1 : ea = ea'' ∧ eb = eb''
    · have h2 : ¬ (ea' = ea'' ∧ eb' = eb'') := by
        rintro ⟨h2a, h2b⟩
        exact he ⟨h1.1.trans h2a.symm, h1.2.trans h2b.symm⟩
      simp [h2]
    · simp [h1]

theorem acceptProj_posSemidef {n : ℕ} {EA EB : Type*}
    [Finite EA] [DecidableEq EA] [Finite EB] [DecidableEq EB]
    (x : Challenge n) :
    (acceptProj (EA := EA) (EB := EB) x).PosSemidef := by
  let _ := Fintype.ofFinite EA
  let _ := Fintype.ofFinite EB
  rw [← bellContract_conjTranspose_mul_self x]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem acceptProj_isHermitian {n : ℕ} {EA EB : Type*}
    [Finite EA] [DecidableEq EA] [Finite EB] [DecidableEq EB]
    (x : Challenge n) :
    (acceptProj (EA := EA) (EB := EB) x).IsHermitian :=
  (acceptProj_posSemidef x).isHermitian

theorem acceptProj_mul_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (x : Challenge n) :
    acceptProj (EA := EA) (EB := EB) x * acceptProj x = acceptProj x := by
  rw [← bellContract_conjTranspose_mul_self x]
  calc ((bellContract x)ᴴ * bellContract x) * ((bellContract x)ᴴ * bellContract x)
    _ = (bellContract x)ᴴ * (bellContract x * (bellContract x)ᴴ) * bellContract x := by
      simp only [Matrix.mul_assoc]
    _ = (bellContract x)ᴴ * (1 : Matrix (ResidualIdx n EA EB) (ResidualIdx n EA EB) ℂ) *
          bellContract x := by rw [bellContract_mul_conjTranspose_self]
    _ = (bellContract x)ᴴ * bellContract x := by rw [Matrix.mul_one]

/-! ### Success maps `A_x`, conjugated projectors `P_x`, and block Gram matrix `[M_{x,y}]` -/

theorem successMap_conjTranspose_mul_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    (successMap resp x)ᴴ * successMap resp x = conjugatedProj resp x := by
  rw [successMap_eq, conjugatedProj_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (bellContract x)ᴴ, bellContract_conjTranspose_mul_self, Matrix.mul_assoc]

theorem successMap_mul_conjTranspose_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    successMap resp x * (successMap resp x)ᴴ = 1 := by
  have hS : responseOp resp x * (responseOp resp x)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (responseOp_mem_unitaryGroup resp x)
  rw [successMap_eq, Matrix.conjTranspose_mul]
  calc bellContract x * responseOp resp x * ((responseOp resp x)ᴴ * (bellContract x)ᴴ)
    _ = bellContract x * (responseOp resp x * (responseOp resp x)ᴴ) * (bellContract x)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = bellContract x * (1 : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ) *
          (bellContract x)ᴴ := by rw [hS]
    _ = bellContract x * (bellContract x)ᴴ := by rw [Matrix.mul_one]
    _ = 1 := bellContract_mul_conjTranspose_self x

theorem l2_opNorm_successMap_le_one {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    ‖successMap resp x‖ ≤ 1 := by
  have hsq : ‖successMap resp x‖ * ‖successMap resp x‖ ≤ 1 := by
    rw [← l2_opNorm_mul_conjTranspose_self, successMap_mul_conjTranspose_self]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (successMap resp x)]

theorem l2_opNorm_successMap {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Nonempty EA] [Nonempty EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    ‖successMap resp x‖ = 1 := by
  have hsq : ‖successMap resp x‖ * ‖successMap resp x‖ = 1 := by
    rw [← l2_opNorm_mul_conjTranspose_self, successMap_mul_conjTranspose_self, l2_opNorm_one_eq]
  nlinarith [norm_nonneg (successMap resp x)]

theorem conjugatedProj_posSemidef {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    (conjugatedProj resp x).PosSemidef := by
  rw [← successMap_conjTranspose_mul_self resp x]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem conjugatedProj_isHermitian {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    (conjugatedProj resp x).IsHermitian :=
  (conjugatedProj_posSemidef resp x).isHermitian

theorem conjugatedProj_mul_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    conjugatedProj resp x * conjugatedProj resp x = conjugatedProj resp x := by
  rw [← successMap_conjTranspose_mul_self resp x]
  calc ((successMap resp x)ᴴ * successMap resp x) * ((successMap resp x)ᴴ * successMap resp x)
    _ = (successMap resp x)ᴴ * (successMap resp x * (successMap resp x)ᴴ) * successMap resp x := by
      simp only [Matrix.mul_assoc]
    _ = (successMap resp x)ᴴ * (1 : Matrix (ResidualIdx n EA EB) (ResidualIdx n EA EB) ℂ) *
          successMap resp x := by rw [successMap_mul_conjTranspose_self]
    _ = (successMap resp x)ᴴ * successMap resp x := by rw [Matrix.mul_one]

theorem l2_opNorm_conjugatedProj_le_one {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    ‖conjugatedProj resp x‖ ≤ 1 := by
  rw [← successMap_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self]
  have h := l2_opNorm_successMap_le_one resp x
  nlinarith [norm_nonneg (successMap resp x)]

theorem sumConjugatedProj_posSemidef {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    (sumConjugatedProj resp).PosSemidef := by
  rw [sumConjugatedProj_eq]
  exact posSemidef_finset_sum Finset.univ _ fun x _ => conjugatedProj_posSemidef resp x

theorem blockGramEntry_eq_relResponseOp {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    blockGramEntry resp x y =
      bellContract x * relResponseOp resp x y * (bellContract y)ᴴ := by
  rw [blockGramEntry_eq, successMap_eq, successMap_eq, relResponseOp_eq,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem blockGramEntry_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    blockGramEntry resp x x = 1 := by
  rw [blockGramEntry_eq, successMap_mul_conjTranspose_self]

theorem blockGramEntry_conjTranspose {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    (blockGramEntry resp x y)ᴴ = blockGramEntry resp y x := by
  rw [blockGramEntry_eq, blockGramEntry_eq, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem conjugatedProj_mul_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    conjugatedProj resp x * conjugatedProj resp y =
      (successMap resp x)ᴴ * blockGramEntry resp x y * successMap resp y := by
  rw [← successMap_conjTranspose_mul_self resp x, ← successMap_conjTranspose_mul_self resp y,
    blockGramEntry_eq]
  simp only [Matrix.mul_assoc]

theorem blockGramEntry_eq_conjugatedProj_mul {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    blockGramEntry resp x y =
      successMap resp x * (conjugatedProj resp x * conjugatedProj resp y) *
        (successMap resp y)ᴴ := by
  rw [conjugatedProj_mul_eq]
  calc blockGramEntry resp x y
    _ = (1 : Matrix (ResidualIdx n EA EB) (ResidualIdx n EA EB) ℂ) * blockGramEntry resp x y *
          (1 : Matrix (ResidualIdx n EA EB) (ResidualIdx n EA EB) ℂ) := by
        rw [Matrix.one_mul, Matrix.mul_one]
    _ = (successMap resp x * (successMap resp x)ᴴ) * blockGramEntry resp x y *
          (successMap resp y * (successMap resp y)ᴴ) := by
        rw [successMap_mul_conjTranspose_self, successMap_mul_conjTranspose_self]
    _ = successMap resp x * ((successMap resp x)ᴴ * blockGramEntry resp x y * successMap resp y) *
          (successMap resp y)ᴴ := by
        simp only [Matrix.mul_assoc]

/-- `‖M_{x,y}‖ = ‖P_x P_y‖` (Section 3). -/
theorem l2_opNorm_blockGramEntry_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    ‖blockGramEntry resp x y‖ = ‖conjugatedProj resp x * conjugatedProj resp y‖ := by
  have hx : ‖successMap resp x‖ ≤ 1 := l2_opNorm_successMap_le_one resp x
  have hy : ‖successMap resp y‖ ≤ 1 := l2_opNorm_successMap_le_one resp y
  have hx' : ‖(successMap resp x)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hy' : ‖(successMap resp y)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  apply le_antisymm
  · rw [blockGramEntry_eq_conjugatedProj_mul resp x y]
    calc ‖successMap resp x * (conjugatedProj resp x * conjugatedProj resp y) *
            (successMap resp y)ᴴ‖
      _ ≤ ‖successMap resp x * (conjugatedProj resp x * conjugatedProj resp y)‖ *
            ‖(successMap resp y)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖successMap resp x‖ * ‖conjugatedProj resp x * conjugatedProj resp y‖) *
            ‖(successMap resp y)ᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖conjugatedProj resp x * conjugatedProj resp y‖) * 1 := by gcongr
      _ = ‖conjugatedProj resp x * conjugatedProj resp y‖ := by ring
  · rw [conjugatedProj_mul_eq resp x y]
    calc ‖(successMap resp x)ᴴ * blockGramEntry resp x y * successMap resp y‖
      _ ≤ ‖(successMap resp x)ᴴ * blockGramEntry resp x y‖ * ‖successMap resp y‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(successMap resp x)ᴴ‖ * ‖blockGramEntry resp x y‖) * ‖successMap resp y‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖blockGramEntry resp x y‖) * 1 := by gcongr
      _ = ‖blockGramEntry resp x y‖ := by ring

/-! ### Stacked success operator `𝒜` and norm equality -/

theorem stackedSuccessOp_conjTranspose_mul_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    (stackedSuccessOp resp)ᴴ * stackedSuccessOp resp = sumConjugatedProj resp := by
  ext h1 h2
  rw [sumConjugatedProj_eq, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← successMap_conjTranspose_mul_self resp x, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_apply, stackedSuccessOp_apply]

theorem stackedSuccessOp_mul_conjTranspose_self {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    stackedSuccessOp resp * (stackedSuccessOp resp)ᴴ = blockGramMatrix resp := by
  ext ⟨x, k⟩ ⟨y, k'⟩
  rw [Matrix.mul_apply, blockGramMatrix_apply, blockGramEntry_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Matrix.conjTranspose_apply, stackedSuccessOp_apply]

/-- `‖∑_x A_x^\dagger A_x‖ = ‖[M_{x,y}]_{x,y}‖` (Section 2). -/
theorem l2_opNorm_sumConjugatedProj_eq_blockGram {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    ‖sumConjugatedProj resp‖ = ‖blockGramMatrix resp‖ := by
  rw [← stackedSuccessOp_conjTranspose_mul_self, ← stackedSuccessOp_mul_conjTranspose_self,
    l2_opNorm_mul_conjTranspose_self_eq]

/-! ### Winning probability, register transport, and Eq. `eq:gram` -/

theorem trace_acceptProj_conj_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (ρ : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ)
    (x : Challenge n) :
    (acceptProj x * responseOp resp x * ρ * (responseOp resp x)ᴴ).trace =
      (conjugatedProj resp x * ρ).trace := by
  rw [conjugatedProj_eq]
  calc (acceptProj x * responseOp resp x * ρ * (responseOp resp x)ᴴ).trace
    _ = ((responseOp resp x)ᴴ * (acceptProj x * responseOp resp x * ρ)).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((responseOp resp x)ᴴ * acceptProj x * responseOp resp x * ρ).trace := by
      simp only [Matrix.mul_assoc]

theorem winProb_eq_trace_sumConjugatedProj {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) :
    winProb s = ((2 : ℝ) ^ n)⁻¹ * ((sumConjugatedProj s.responses * s.state).trace).re := by
  rw [winProb_eq, sumConjugatedProj_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_acceptProj_conj_eq]

theorem winProb_nonneg {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) :
    0 ≤ winProb s := by
  rw [winProb_eq_trace_sumConjugatedProj]
  exact mul_nonneg (by positivity)
    (posSemidef_trace_mul_density_re_nonneg (sumConjugatedProj_posSemidef s.responses)
      s.isDensityMatrix)

theorem winProb_le_l2_opNorm_sumConjugatedProj {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) :
    winProb s ≤ ((2 : ℝ) ^ n)⁻¹ * ‖sumConjugatedProj s.responses‖ := by
  rw [winProb_eq_trace_sumConjugatedProj]
  gcongr
  exact posSemidef_trace_mul_density_re_le (sumConjugatedProj_posSemidef s.responses)
    s.isDensityMatrix

theorem winProb_le_l2_opNorm_blockGramMatrix {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) :
    winProb s ≤ ((2 : ℝ) ^ n)⁻¹ * ‖blockGramMatrix s.responses‖ := by
  rw [← l2_opNorm_sumConjugatedProj_eq_blockGram]
  exact winProb_le_l2_opNorm_sumConjugatedProj s

theorem l2_opNorm_blockGramMatrix_le_two_pow {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    ‖blockGramMatrix resp‖ ≤ (2 : ℝ) ^ n := by
  rw [← l2_opNorm_sumConjugatedProj_eq_blockGram, sumConjugatedProj_eq]
  calc ‖∑ x : Challenge n, conjugatedProj resp x‖
    _ ≤ ∑ x : Challenge n, ‖conjugatedProj resp x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : Challenge n, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => l2_opNorm_conjugatedProj_le_one resp x
    _ = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi]

theorem winProb_le_one {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) :
    winProb s ≤ 1 := by
  calc winProb s
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖blockGramMatrix s.responses‖ := winProb_le_l2_opNorm_blockGramMatrix s
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := by gcongr; exact l2_opNorm_blockGramMatrix_le_two_pow _
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem exists_strategy_winProb_eq_l2_opNorm {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Nonempty EA] [Nonempty EB]
    (resp : ResponseUnitaries n EA EB) :
    ∃ s : Strategy n EA EB,
      s.responses = resp ∧ winProb s = ((2 : ℝ) ^ n)⁻¹ * ‖blockGramMatrix resp‖ := by
  obtain ⟨ψ, hψ, htr⟩ :=
    exists_pureState_trace_mul_eq_l2_opNorm (sumConjugatedProj_posSemidef resp)
  refine ⟨⟨Cslib.Quantum.pureState ψ, Cslib.Quantum.isDensityMatrix_pureState hψ, resp⟩, rfl, ?_⟩
  rw [winProb_eq_trace_sumConjugatedProj, htr, l2_opNorm_sumConjugatedProj_eq_blockGram]

/-- The trivial challenge-independent response family where every local unitary is the identity. -/
def trivialResponses (n : ℕ) (EA EB : Type*)
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] :
    ResponseUnitaries n EA EB where
  alice _ := 1
  bob _ := 1

theorem trivialResponses_isChallengeIndependent (n : ℕ) (EA EB : Type*)
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] :
    IsChallengeIndependent (trivialResponses n EA EB) := by
  rw [isChallengeIndependent_iff]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Transport along bijections of private registers -/

private def reindexUnitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) : Matrix.unitaryGroup β ℂ :=
  ⟨Matrix.reindex e e (U : Matrix α α ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      reindex_mul]
    have hU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU]
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]⟩

/-- Transport response unitaries along equivalences `eA : EA ≃ EA'` and `eB : EB ≃ EB'`. -/
def transportResponses {n : ℕ} {EA EB EA' EB' : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Fintype EA'] [DecidableEq EA'] [Fintype EB'] [DecidableEq EB']
    (eA : EA ≃ EA') (eB : EB ≃ EB') (resp : ResponseUnitaries n EA EB) :
    ResponseUnitaries n EA' EB' where
  alice x := reindexUnitary (Equiv.prodCongr (Equiv.refl (Reg n)) eA) (resp.alice x)
  bob x := reindexUnitary (Equiv.prodCongr (Equiv.refl (Reg n)) eB) (resp.bob x)

/-- Equivalence of full index types induced by private-register bijections `eA, eB`. -/
def fullIdxEquiv (n : ℕ) {EA EB EA' EB' : Type*} (eA : EA ≃ EA') (eB : EB ≃ EB') :
    FullIdx n EA EB ≃ FullIdx n EA' EB' :=
  Equiv.prodCongr (Equiv.refl (Reg n))
    (Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl (Reg n)) eA)
      (Equiv.prodCongr (Equiv.refl (Reg n)) eB))

/-- Transport a full strategy along private-register bijections `eA : EA ≃ EA'`, `eB : EB ≃ EB'`. -/
def transportStrategy {n : ℕ} {EA EB EA' EB' : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Fintype EA'] [DecidableEq EA'] [Fintype EB'] [DecidableEq EB']
    (eA : EA ≃ EA') (eB : EB ≃ EB') (s : Strategy n EA EB) :
    Strategy n EA' EB' where
  state := Matrix.reindex (fullIdxEquiv n eA eB) (fullIdxEquiv n eA eB) s.state
  isDensityMatrix := by
    let e := fullIdxEquiv n eA eB
    refine ⟨?_, ?_⟩
    · exact s.isDensityMatrix.posSemidef.submatrix e.symm
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp e.symm (fun i => s.state i i)]
      simpa only [Matrix.trace, Matrix.diag_apply] using s.isDensityMatrix.trace_eq_one
  responses := transportResponses eA eB s.responses

theorem isChallengeIndependent_transportResponses {n : ℕ} {EA EB EA' EB' : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Fintype EA'] [DecidableEq EA'] [Fintype EB'] [DecidableEq EB']
    (eA : EA ≃ EA') (eB : EB ≃ EB') (resp : ResponseUnitaries n EA EB) :
    IsChallengeIndependent (transportResponses eA eB resp) ↔ IsChallengeIndependent resp := by
  rw [isChallengeIndependent_iff, isChallengeIndependent_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · apply Subtype.ext
      have hx := congrArg Subtype.val (hA x y)
      exact (Matrix.reindex (Equiv.prodCongr (Equiv.refl (Reg n)) eA)
        (Equiv.prodCongr (Equiv.refl (Reg n)) eA)).injective hx
    · apply Subtype.ext
      have hx := congrArg Subtype.val (hB x y)
      exact (Matrix.reindex (Equiv.prodCongr (Equiv.refl (Reg n)) eB)
        (Equiv.prodCongr (Equiv.refl (Reg n)) eB)).injective hx
  · rintro ⟨hA, hB⟩
    exact ⟨fun x y => by simp [transportResponses, hA x y],
      fun x y => by simp [transportResponses, hB x y]⟩

theorem winProb_transportStrategy {n : ℕ} {EA EB EA' EB' : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Fintype EA'] [DecidableEq EA'] [Fintype EB'] [DecidableEq EB']
    (eA : EA ≃ EA') (eB : EB ≃ EB') (s : Strategy n EA EB) :
    winProb (transportStrategy eA eB s) = winProb s := by
  let e := fullIdxEquiv n eA eB
  have hPi : ∀ x : Challenge n,
      acceptProj (EA := EA') (EB := EB') x = Matrix.reindex e e (acceptProj x) := by
    intro x
    ext ⟨r, ⟨a, ea'⟩, ⟨b, eb'⟩⟩ ⟨r', ⟨a', ea''⟩, ⟨b', eb''⟩⟩
    simp only [acceptProj_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e, fullIdxEquiv,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, Equiv.apply_eq_iff_eq]
  have hS : ∀ x : Challenge n,
      responseOp (transportResponses eA eB s.responses) x =
        Matrix.reindex e e (responseOp s.responses x) := by
    intro x
    ext ⟨r, ⟨a, ea'⟩, ⟨b, eb'⟩⟩ ⟨r', ⟨a', ea''⟩, ⟨b', eb''⟩⟩
    simp only [responseOp_eq, transportResponses, reindexUnitary, Matrix.kroneckerMap_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, e, fullIdxEquiv, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  rw [winProb_eq, winProb_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have htr :
      (acceptProj (EA := EA') (EB := EB') x *
        responseOp (transportStrategy eA eB s).responses x *
        (transportStrategy eA eB s).state *
        (responseOp (transportStrategy eA eB s).responses x)ᴴ).trace =
      (acceptProj x * responseOp s.responses x * s.state * (responseOp s.responses x)ᴴ).trace := by
    have hresp : (transportStrategy eA eB s).responses = transportResponses eA eB s.responses := rfl
    rw [hresp, hPi x, hS x]
    change (Matrix.reindex e e (acceptProj x) *
      Matrix.reindex e e (responseOp s.responses x) *
      Matrix.reindex e e s.state *
      (Matrix.reindex e e (responseOp s.responses x))ᴴ).trace = _
    rw [Matrix.conjTranspose_reindex, reindex_mul, reindex_mul, reindex_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    let M : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      acceptProj x * responseOp s.responses x * s.state * (responseOp s.responses x)ᴴ
    exact Equiv.sum_comp e.symm (fun i => M i i)
  rw [htr]

/-- Every strategy over arbitrary finite nonempty private registers `E_A, E_B` has winning
probability at most `gameValue n`. -/
theorem winProb_le_gameValue {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Nonempty EA] [Nonempty EB]
    (s : Strategy n EA EB) :
    winProb s ≤ gameValue n := by
  rw [gameValue_eq_sSup]
  have hbdd : BddAbove { v : ℝ |
      ∃ (dA dB : ℕ+) (s' : Strategy n (Fin dA) (Fin dB)), winProb s' = v } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨dA, dB, s', rfl⟩
    exact winProb_le_one s'
  let dA : ℕ+ := ⟨Fintype.card EA, Fintype.card_pos⟩
  let dB : ℕ+ := ⟨Fintype.card EB, Fintype.card_pos⟩
  let eA : EA ≃ Fin dA := Fintype.equivFin EA
  let eB : EB ≃ Fin dB := Fintype.equivFin EB
  refine le_csSup hbdd ⟨dA, dB, transportStrategy eA eB s, ?_⟩
  exact winProb_transportStrategy eA eB s

/-- Every challenge-independent strategy over arbitrary finite nonempty private registers `E_A, E_B`
has winning probability at most `challengeIndependentValue n`. -/
theorem winProb_le_challengeIndependentValue {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    [Nonempty EA] [Nonempty EB]
    (s : Strategy n EA EB) (h : IsChallengeIndependent s.responses) :
    winProb s ≤ challengeIndependentValue n := by
  rw [challengeIndependentValue_eq_sSup]
  have hbdd : BddAbove { v : ℝ |
      ∃ (dA dB : ℕ+) (s' : Strategy n (Fin dA) (Fin dB)),
        IsChallengeIndependent s'.responses ∧ winProb s' = v } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨dA, dB, s', _, rfl⟩
    exact winProb_le_one s'
  let dA : ℕ+ := ⟨Fintype.card EA, Fintype.card_pos⟩
  let dB : ℕ+ := ⟨Fintype.card EB, Fintype.card_pos⟩
  let eA : EA ≃ Fin dA := Fintype.equivFin EA
  let eB : EB ≃ Fin dB := Fintype.equivFin EB
  refine le_csSup hbdd ⟨dA, dB, transportStrategy eA eB s, ?_, ?_⟩
  · exact (isChallengeIndependent_transportResponses eA eB s.responses).mpr h
  · exact winProb_transportStrategy eA eB s

/-- **Eq. `eq:gram`**: The unrestricted `n`-copy game value equals `2^{-n}` times the supremum
of the operator norm of the block Gram matrix `[M_{x,y}]_{x,y}` over all response unitaries. -/
theorem gameValue_eq_blockGram_sup (n : ℕ) :
    gameValue n =
      ((2 : ℝ) ^ n)⁻¹ *
        sSup { v : ℝ |
          ∃ (dA dB : ℕ+) (resp : ResponseUnitaries n (Fin dA) (Fin dB)),
            ‖blockGramMatrix resp‖ = v } := by
  let S₁ := { v : ℝ | ∃ (dA dB : ℕ+) (s : Strategy n (Fin dA) (Fin dB)), winProb s = v }
  let S₂ := { v : ℝ |
    ∃ (dA dB : ℕ+) (resp : ResponseUnitaries n (Fin dA) (Fin dB)),
      ‖blockGramMatrix resp‖ = v }
  have hS₂_ne : S₂.Nonempty :=
    ⟨‖blockGramMatrix (trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)))‖,
      1, 1, trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)), rfl⟩
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨(2 : ℝ) ^ n, ?_⟩
    rintro _ ⟨dA, dB, resp, rfl⟩
    exact l2_opNorm_blockGramMatrix_le_two_pow resp
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨s, _, _⟩ :=
      exists_strategy_winProb_eq_l2_opNorm (trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)))
    exact ⟨winProb s, 1, 1, s, rfl⟩
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨1, ?_⟩
    rintro _ ⟨dA, dB, s, rfl⟩
    exact winProb_le_one s
  rw [gameValue_eq_sSup]
  apply le_antisymm
  · refine csSup_le hS₁_ne ?_
    rintro _ ⟨dA, dB, s, rfl⟩
    calc winProb s
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖blockGramMatrix s.responses‖ :=
        winProb_le_l2_opNorm_blockGramMatrix s
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * sSup S₂ := by
        gcongr
        exact le_csSup hS₂_bdd ⟨dA, dB, s.responses, rfl⟩
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [inv_mul_le_iff₀ hpos]
    refine csSup_le hS₂_ne ?_
    rintro _ ⟨dA, dB, resp, rfl⟩
    obtain ⟨s, _, hs⟩ := exists_strategy_winProb_eq_l2_opNorm resp
    have hle : winProb s ≤ sSup S₁ := le_csSup hS₁_bdd ⟨dA, dB, s, rfl⟩
    rw [hs] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    simpa [mul_inv_cancel_left₀ hpos.ne'] using hmul

end Papers.arxiv_2608_00930
