module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic

/-!
# Ground-State Structure of the Periodic Motzkin Spin-1 Chain

Formalizes Appendix D of Shunsuke Sengoku
and Haruki Watanabe, *Absence of nontrivial local conserved quantities in a class of
$U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`), proving Pronko's conjecture on
$H^{\mathrm{PBC}} = H^{(1)}$ under standard Lean axioms.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`), Appendix D:
  - `\label{eq:moves}`: `MotzkinMove`, `MotzkinRel`
  - `\label{eq:ff-step1}`--`\label{eq:ff-step4}`: `motzkinRel_canonicalMotzkinConfig`
  - `\label{conj:motzkin}`: `pronko_motzkin_conjecture`, `finrank_ker_motzkinPBC`
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

section WeightsAndTotalSz

/-- Single-site $S^z$ weight (`u = 0 ↦ +1`, `f = 1 ↦ 0`, `d = 2 ↦ -1`). -/
def motzkinStepWeight : Fin 3 → ℤ | 0 => 1 | 1 => 0 | 2 => -1

@[simp] theorem motzkinStepWeight_zero : motzkinStepWeight 0 = 1 := by rfl
@[simp] theorem motzkinStepWeight_one : motzkinStepWeight 1 = 0 := by rfl
@[simp] theorem motzkinStepWeight_two : motzkinStepWeight 2 = -1 := by rfl

theorem motzkinStepWeight_bounds (a : Fin 3) :
    -1 ≤ motzkinStepWeight a ∧ motzkinStepWeight a ≤ 1 := by fin_cases a <;> decide

/-- Total magnetization weight $S^z(c) = \sum_{i=0}^{N-1} w(c_i)$ of `c : ZMod N → Fin 3`. -/
def motzkinConfigWeight {N : ℕ} (c : ZMod N → Fin 3) : ℤ :=
  ∑ i : Fin N, motzkinStepWeight (c (i : ZMod N))

theorem motzkinConfigWeight_def {N : ℕ} (c : ZMod N → Fin 3) :
    motzkinConfigWeight c = ∑ i : Fin N, motzkinStepWeight (c (i : ZMod N)) := by rfl

private def finEquivZMod (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun k := (k : ZMod N); invFun i := ⟨i.val, ZMod.val_lt i⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt); right_inv i := ZMod.natCast_zmod_val i

theorem motzkinConfigWeight_eq_sum_zmod {N : ℕ} [NeZero N] (c : ZMod N → Fin 3) :
    motzkinConfigWeight c = ∑ i : ZMod N, motzkinStepWeight (c i) :=
  Fintype.sum_equiv (finEquivZMod N) _ _ fun _ ↦ rfl

theorem motzkinConfigWeight_bounds {N : ℕ} (c : ZMod N → Fin 3) :
    -(N : ℤ) ≤ motzkinConfigWeight c ∧ motzkinConfigWeight c ≤ N := by
  rw [motzkinConfigWeight_def]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ ↦
    (motzkinStepWeight_bounds (c i)).1
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ ↦
    (motzkinStepWeight_bounds (c i)).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, mul_neg] at h1 h2
  exact ⟨h1, h2⟩

private lemma opE0_apply (a b : Fin 3) :
    opE0 a b = if a = b then (motzkinStepWeight a : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [opE0_def]

/-- Entrywise formula showing `totalSz N` is diagonal with entries `motzkinConfigWeight x`. -/
theorem totalSz_apply (N : ℕ) [NeZero N] (x y : ZMod N → Fin 3) :
    totalSz N x y = if x = y then (motzkinConfigWeight x : ℂ) else 0 := by
  have hsite : ∀ i : ZMod N,
      Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opE0 x y =
        if x = y then (motzkinStepWeight (x i) : ℂ) else 0 := fun i ↦ by
    rw [subsystemLift_eq_piKronecker_update, Matrix.piKronecker_apply]; split_ifs with h
    · subst h; rw [Finset.prod_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [opE0_apply]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      by_cases hki : k = i
      · subst hki; simp [opE0_apply, hk]
      · simp [hki, hk]
  rw [totalSz_def, Matrix.sum_apply]; simp_rw [hsite]
  by_cases h : x = y <;> simp [h, motzkinConfigWeight_eq_sum_zmod]

/-- `totalSz N` equals the diagonal matrix of total configuration magnetization weights. -/
theorem totalSz_eq_diagonal (N : ℕ) [NeZero N] :
    totalSz N = Matrix.diagonal (fun c ↦ (motzkinConfigWeight c : ℂ)) := by
  ext x y; rw [totalSz_apply, Matrix.diagonal_apply]

/-- Computational-basis configurations `Pi.single c 1` are eigenstates of `totalSz N`. -/
theorem totalSz_mulVec_single (N : ℕ) [NeZero N] (c : ZMod N → Fin 3) :
    totalSz N *ᵥ Pi.single c (1 : ℂ) = (motzkinConfigWeight c : ℂ) • Pi.single c 1 := by
  ext x; rw [totalSz_eq_diagonal, Matrix.mulVec_diagonal]; by_cases hxc : x = c <;> simp [hxc]

private lemma commutator_opE0_single (a c : Fin 3) :
    ⁅opE0, Matrix.single a c (1 : ℂ)⁆ =
      ((motzkinStepWeight a - motzkinStepWeight c : ℤ) : ℂ) • Matrix.single a c 1 := by
  ext u v; rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul,
    Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm]) (by simp),
    Finset.sum_eq_single c (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  simp only [opE0_apply, Matrix.single_apply]
  by_cases h1 : a = u <;> by_cases h2 : c = v
  · subst h1; subst h2; simp
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2]

private lemma commutator_totalSz_subsystemLift_single {N : ℕ} [NeZero N] (i : ZMod N)
    (a c : Fin 3) :
    ⁅totalSz N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i (Matrix.single a c (1 : ℂ))⁆ =
      ((motzkinStepWeight a - motzkinStepWeight c : ℤ) : ℂ) •
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) i (Matrix.single a c 1) := by
  rw [totalSz_def]
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [← Ring.lie_def, subsystemLift_commutator (α := fun _ ↦ Fin 3), commutator_opE0_single,
      Matrix.subsystemLift_smul]
  · intro j _ hji
    rw [← Ring.lie_def]
    exact commutator_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hji _ _
  · simp

private lemma commutator_totalSz_twoSiteProj {N : ℕ} [NeZero N] (i j : ZMod N)
    (v : Fin 3 → Fin 3 → ℂ) (w0 : ℤ)
    (hv : ∀ a b : Fin 3, v a b ≠ 0 → motzkinStepWeight a + motzkinStepWeight b = w0) :
    ⁅totalSz N, twoSiteProj N i j v⁆ = 0 := by
  have hbond : ∀ a b c d : Fin 3,
      ⁅totalSz N, bondOp i j (Matrix.single a c (1 : ℂ)) (Matrix.single b d 1)⁆ =
        ((motzkinStepWeight a + motzkinStepWeight b -
          (motzkinStepWeight c + motzkinStepWeight d) : ℤ) : ℂ) •
            bondOp i j (Matrix.single a c 1) (Matrix.single b d 1) := fun a b c d ↦ by
    have hmul : ∀ X Y Z : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
        ⁅X, Y * Z⁆ = ⁅X, Y⁆ * Z + Y * ⁅X, Z⁆ := fun _ _ _ ↦ by
      simp only [Ring.lie_def]; noncomm_ring
    rw [bondOp_def, hmul (totalSz N) _ _, commutator_totalSz_subsystemLift_single,
      commutator_totalSz_subsystemLift_single, smul_mul_assoc, mul_smul_comm, ← add_smul]
    push_cast; ring_nf
  rw [twoSiteProj_def, Ring.lie_def]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
    Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def, hbond]
  by_cases hab : v a b = 0; · simp [hab]
  by_cases hcd : v c d = 0; · simp [hcd]
  rw [hv a b hab, hv c d hcd, sub_self, Int.cast_zero, zero_smul, smul_zero]

/-- $U(1)$ conservation for each local Motzkin bond term `motzkinLocal N t i`. -/
theorem commutator_totalSz_motzkinLocal (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    ⁅totalSz N, motzkinLocal N t i⁆ = 0 := by
  have hU : ⁅totalSz N, motzkinProjU N t i⁆ = 0 := by
    rw [motzkinProjU_def]; refine commutator_totalSz_twoSiteProj i (i + 1) _ 1 fun a b _ ↦ ?_
    fin_cases a <;> fin_cases b <;> simp_all [motzkinKetU_apply]
  have hD : ⁅totalSz N, motzkinProjD N t i⁆ = 0 := by
    rw [motzkinProjD_def]; refine commutator_totalSz_twoSiteProj i (i + 1) _ (-1) fun a b _ ↦ ?_
    fin_cases a <;> fin_cases b <;> simp_all [motzkinKetD_apply]
  have hF : ⁅totalSz N, motzkinProjF N t i⁆ = 0 := by
    rw [motzkinProjF_def]; refine commutator_totalSz_twoSiteProj i (i + 1) _ 0 fun a b _ ↦ ?_
    fin_cases a <;> fin_cases b <;> simp_all [motzkinKetF_apply]
  rw [motzkinLocal_def, Ring.lie_def, mul_add, mul_add, add_mul, add_mul, add_sub_add_comm,
    add_sub_add_comm, ← Ring.lie_def, ← Ring.lie_def, ← Ring.lie_def, hU, hD, hF, add_zero,
    add_zero]

/-- $U(1)$ conservation `[totalSz N, motzkinPBC N] = 0` for the periodic Motzkin chain. -/
@[simp] theorem commutator_totalSz_motzkinPBC (N : ℕ) [NeZero N] :
    ⁅totalSz N, motzkinPBC N⁆ = 0 := by
  rw [motzkinPBC_def, motzkinHamiltonian_def]
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Ring.lie_def, commutator_totalSz_motzkinLocal]

/-- Equivalent order `[motzkinPBC N, totalSz N] = 0`. -/
@[simp] theorem commutator_motzkinPBC_totalSz (N : ℕ) [NeZero N] :
    ⁅motzkinPBC N, totalSz N⁆ = 0 := by
  rw [Ring.lie_def, ← neg_eq_zero, neg_sub, ← Ring.lie_def, commutator_totalSz_motzkinPBC]

end WeightsAndTotalSz

section PositiveSemidefiniteAndKernel

private lemma site_ne_add_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := by
  intro h; have h1 : (1 : ZMod N) = 0 := by linear_combination -h
  have hle := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1))
  omega

/-- Hermiticity of `twoSiteProj N i j v` when `i ≠ j`. -/
theorem twoSiteProj_conjTranspose {N : ℕ} [NeZero N] {i j : ZMod N} (hij : i ≠ j)
    (v : Fin 3 → Fin 3 → ℂ) : (twoSiteProj N i j v)ᴴ = twoSiteProj N i j v := by
  ext x y; rw [Matrix.conjTranspose_apply, twoSiteProj_apply hij, twoSiteProj_apply hij]
  split_ifs with h1 h2 h3
  · simp [mul_comm]
  · exact absurd (fun k hki hkj ↦ (h1 k hki hkj).symm) h2
  · exact absurd (fun k hki hkj ↦ (h3 k hki hkj).symm) h1
  · simp

/-- Hermiticity of each local Motzkin bond term `motzkinLocal N t i` for `N ≥ 2`. -/
theorem motzkinLocal_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ) (i : ZMod N) :
    (motzkinLocal N t i)ᴴ = motzkinLocal N t i := by
  have hij := site_ne_add_one hN i
  rw [motzkinLocal_def, motzkinProjU_def, motzkinProjD_def, motzkinProjF_def,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, twoSiteProj_conjTranspose hij,
    twoSiteProj_conjTranspose hij, twoSiteProj_conjTranspose hij]

/-- Hermiticity of `motzkinPBC N` for `N ≥ 2`. -/
theorem motzkinPBC_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (motzkinPBC N)ᴴ = motzkinPBC N := by
  rw [motzkinPBC_def, motzkinHamiltonian_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ motzkinLocal_conjTranspose hN 1 i

private abbrev setPair {N : ℕ} (z : ZMod N → Fin 3) (i j : ZMod N) (a b : Fin 3) :
    ZMod N → Fin 3 := Function.update (Function.update z i a) j b

private lemma setPair_apply {N : ℕ} (z : ZMod N → Fin 3) {i j : ZMod N} (hij : i ≠ j)
    (a b : Fin 3) (k : ZMod N) :
    setPair z i j a b k = if k = j then b else if k = i then a else z k := by
  by_cases h1 : k = j
  · subst h1; simp
  · by_cases h2 : k = i
    · subst h2; simp [hij]
    · simp [h1, h2]

private lemma setPair_self {N : ℕ} (x : ZMod N → Fin 3) {i j : ZMod N} (hij : i ≠ j) :
    setPair x i j (x i) (x j) = x := by
  ext k; rw [setPair_apply _ hij]; by_cases h1 : k = j
  · simp [h1]
  · by_cases h2 : k = i <;> simp [h1, h2, hij]

private def pairEquiv {N : ℕ} {i j : ZMod N} (hij : i ≠ j) :
    (ZMod N → Fin 3) ≃ {z : ZMod N → Fin 3 // z i = 0 ∧ z j = 0} × (Fin 3 × Fin 3) where
  toFun x := (⟨fun k ↦ if k = i ∨ k = j then 0 else x k, by simp, by simp⟩, (x i, x j))
  invFun p := setPair p.1.1 i j p.2.1 p.2.2
  left_inv x := by
    ext k; dsimp only; rw [setPair_apply _ hij]; by_cases h1 : k = j
    · simp [h1]
    · by_cases h2 : k = i <;> simp [h1, h2, hij]
  right_inv p := by
    rcases p with ⟨⟨z, hzi, hzj⟩, a, b⟩; refine Prod.ext (Subtype.ext (funext fun k ↦ ?_)) ?_
    · dsimp only; rw [setPair_apply _ hij]; by_cases h1 : k = j
      · simp [h1, hzj]
      · by_cases h2 : k = i <;> simp [h1, h2, hzi]
    · ext <;> simp [hij]

private lemma setPair_pairEquiv_fst {N : ℕ} {i j : ZMod N} (hij : i ≠ j)
    (x : ZMod N → Fin 3) (a b : Fin 3) :
    setPair (pairEquiv hij x).1.1 i j a b = setPair x i j a b := by
  ext k; dsimp only [pairEquiv]; rw [setPair_apply _ hij, setPair_apply _ hij]
  by_cases h1 : k = j; · simp [h1]
  · by_cases h2 : k = i <;> simp [h1, h2]

/-- Action of `twoSiteProj N i j v` on `ψ` when `i ≠ j`. -/
theorem twoSiteProj_mulVec_apply {N : ℕ} [NeZero N] {i j : ZMod N} (hij : i ≠ j)
    (v : Fin 3 → Fin 3 → ℂ) (ψ : (ZMod N → Fin 3) → ℂ) (x : ZMod N → Fin 3) :
    (twoSiteProj N i j v *ᵥ ψ) x = v (x i) (x j) * ∑ a : Fin 3, ∑ b : Fin 3,
      star (v a b) * ψ (Function.update (Function.update x i a) j b) := by
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (pairEquiv hij).symm _ _ fun _ ↦ rfl,
    Fintype.sum_prod_type, Finset.sum_eq_single (pairEquiv hij x).1]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    change twoSiteProj N i j v x (setPair (pairEquiv hij x).1.1 i j a b) *
      ψ (setPair (pairEquiv hij x).1.1 i j a b) = _
    rw [setPair_pairEquiv_fst hij, twoSiteProj_apply hij,
      ite_eq_left_iff.mpr fun nh ↦ absurd (fun k hki hkj ↦ by simp [hki, hkj]) nh]
    simp [hij, mul_assoc]
  · intro z _ hne; rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    change twoSiteProj N i j v x (setPair z.1 i j a b) * ψ (setPair z.1 i j a b) = 0
    rw [twoSiteProj_apply hij]; split_ifs with hagree
    · exfalso; apply hne; refine Subtype.ext (funext fun k ↦ ?_)
      change z.1 k = if k = i ∨ k = j then 0 else x k
      by_cases hk : k = i ∨ k = j
      · rcases hk with rfl | rfl <;> simp [z.2.1, z.2.2]
      · have hki : k ≠ i := fun h ↦ hk (.inl h)
        have hkj : k ≠ j := fun h ↦ hk (.inr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hagree k hki hkj, setPair_apply _ hij]
        simp [hki, hkj]
    · simp
  · simp

/-- Exact sum-of-squares formula for `star ψ ⬝ᵥ (twoSiteProj N i j v *ᵥ ψ)` when `i ≠ j`. -/
theorem dotProduct_twoSiteProj_mulVec {N : ℕ} [NeZero N] {i j : ZMod N} (hij : i ≠ j)
    (v : Fin 3 → Fin 3 → ℂ) (ψ : (ZMod N → Fin 3) → ℂ) :
    star ψ ⬝ᵥ (twoSiteProj N i j v *ᵥ ψ) =
      ∑ z : {z : ZMod N → Fin 3 // z i = 0 ∧ z j = 0},
        (Complex.normSq (∑ a : Fin 3, ∑ b : Fin 3,
          star (v a b) * ψ (Function.update (Function.update z.1 i a) j b)) : ℂ) := by
  rw [dotProduct, ← Fintype.sum_equiv (pairEquiv hij).symm _ _ fun _ ↦ rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [Fintype.sum_prod_type]
  let S : ℂ := ∑ a : Fin 3, ∑ b : Fin 3,
    star (v a b) * ψ (Function.update (Function.update z.1 i a) j b)
  have hsp : ∀ a' b' a b : Fin 3, setPair (setPair z.1 i j a' b') i j a b = setPair z.1 i j a b :=
    fun a' b' a b ↦ by
      ext k; rw [setPair_apply _ hij, setPair_apply _ hij, setPair_apply _ hij]
      by_cases h1 : k = j; · simp [h1]
      · by_cases h2 : k = i <;> simp [h1, h2]
  have hterm : ∀ a' b' : Fin 3, star (ψ (setPair z.1 i j a' b')) *
      (twoSiteProj N i j v *ᵥ ψ) (setPair z.1 i j a' b') =
      (star (ψ (setPair z.1 i j a' b')) * v a' b') * S := fun a' b' ↦ by
    rw [twoSiteProj_mulVec_apply hij]; simp_rw [hsp a' b']
    rw [show setPair z.1 i j a' b' i = a' by simp [hij], show setPair z.1 i j a' b' j = b' by simp]
    change star (ψ (setPair z.1 i j a' b')) * (v a' b' * S) = _; rw [mul_assoc]
  calc ∑ a' : Fin 3, ∑ b' : Fin 3,
        (star ψ ((pairEquiv hij).symm (z, (a', b'))) *
          (twoSiteProj N i j v *ᵥ ψ) ((pairEquiv hij).symm (z, (a', b'))))
      = (∑ a' : Fin 3, ∑ b' : Fin 3, star (ψ (setPair z.1 i j a' b')) * v a' b') * S := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a' _ ↦
            Finset.sum_congr rfl fun b' _ ↦ hterm a' b'
    _ = star S * S := by congr 1; dsimp [S]; simp [mul_comm]
    _ = (Complex.normSq S : ℂ) := by rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Positive semidefiniteness of `twoSiteProj N i j v` when `i ≠ j`. -/
theorem twoSiteProj_psd {N : ℕ} [NeZero N] {i j : ZMod N} (hij : i ≠ j)
    (v : Fin 3 → Fin 3 → ℂ) (ψ : (ZMod N → Fin 3) → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (twoSiteProj N i j v *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (twoSiteProj N i j v *ᵥ ψ)).im = 0 := by
  rw [dotProduct_twoSiteProj_mulVec hij, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _,
    Finset.sum_eq_zero fun _ _ ↦ Complex.ofReal_im _⟩

private lemma twoSiteProj_eq_zero_of_re_dot_eq_zero {N : ℕ} [NeZero N] {i j : ZMod N}
    (hij : i ≠ j) (v : Fin 3 → Fin 3 → ℂ) (ψ : (ZMod N → Fin 3) → ℂ)
    (hre : (star ψ ⬝ᵥ (twoSiteProj N i j v *ᵥ ψ)).re = 0) (z : ZMod N → Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3,
      star (v a b) * ψ (Function.update (Function.update z i a) j b) = 0 := by
  rw [dotProduct_twoSiteProj_mulVec hij, Complex.re_sum] at hre
  have hz0 := ((Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ by
    simpa using Complex.normSq_nonneg _).mp hre) (pairEquiv hij z).1 (Finset.mem_univ _)
  rw [Complex.ofReal_re, Complex.normSq_eq_zero] at hz0
  simpa [setPair_pairEquiv_fst hij z] using hz0

theorem twoSiteProj_mulVec_eq_zero_iff {N : ℕ} [NeZero N] {i j : ZMod N} (hij : i ≠ j)
    (v : Fin 3 → Fin 3 → ℂ) (ψ : (ZMod N → Fin 3) → ℂ) :
    twoSiteProj N i j v *ᵥ ψ = 0 ↔ ∀ z : ZMod N → Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      star (v a b) * ψ (Function.update (Function.update z i a) j b) = 0 :=
  ⟨fun h z ↦ twoSiteProj_eq_zero_of_re_dot_eq_zero hij v ψ
      (by rw [h, dotProduct_zero, Complex.zero_re]) z,
   fun h ↦ by ext x; rw [twoSiteProj_mulVec_apply hij, h x, mul_zero, Pi.zero_apply]⟩

/-- Positive semidefiniteness of each local Motzkin bond term `motzkinLocal N t i` (`2 ≤ N`). -/
theorem motzkinLocal_psd {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ) (i : ZMod N)
    (ψ : (ZMod N → Fin 3) → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (motzkinLocal N t i *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (motzkinLocal N t i *ᵥ ψ)).im = 0 := by
  have hij := site_ne_add_one hN i
  rw [motzkinLocal_def, motzkinProjU_def, motzkinProjD_def, motzkinProjF_def]
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Complex.add_im]
  have hU := twoSiteProj_psd hij (motzkinKetU t) ψ
  have hD := twoSiteProj_psd hij (motzkinKetD t) ψ
  have hF := twoSiteProj_psd hij (motzkinKetF t) ψ
  exact ⟨by linarith [hU.1, hD.1, hF.1], by linarith [hU.2, hD.2, hF.2]⟩

/-- Positive semidefiniteness of the periodic Motzkin Hamiltonian `motzkinPBC N` (`2 ≤ N`). -/
theorem motzkinPBC_psd {N : ℕ} [NeZero N] (hN : 2 ≤ N) (ψ : (ZMod N → Fin 3) → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (motzkinPBC N *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (motzkinPBC N *ᵥ ψ)).im = 0 := by
  rw [motzkinPBC_def, motzkinHamiltonian_def, Matrix.sum_mulVec, dotProduct_sum,
    Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun i _ ↦ (motzkinLocal_psd hN 1 i ψ).1,
    Finset.sum_eq_zero fun i _ ↦ (motzkinLocal_psd hN 1 i ψ).2⟩

private lemma motzkinLocal_proj_re_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N)
    {ψ : (ZMod N → Fin 3) → ℂ} (h : (star ψ ⬝ᵥ (motzkinLocal N 1 i *ᵥ ψ)).re = 0) :
    (star ψ ⬝ᵥ (twoSiteProj N i (i + 1) (motzkinKetU 1) *ᵥ ψ)).re = 0 ∧
    (star ψ ⬝ᵥ (twoSiteProj N i (i + 1) (motzkinKetD 1) *ᵥ ψ)).re = 0 ∧
    (star ψ ⬝ᵥ (twoSiteProj N i (i + 1) (motzkinKetF 1) *ᵥ ψ)).re = 0 := by
  have hij := site_ne_add_one hN i
  rw [motzkinLocal_def, motzkinProjU_def, motzkinProjD_def, motzkinProjF_def] at h
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at h
  have hU := (twoSiteProj_psd hij (motzkinKetU 1) ψ).1
  have hD := (twoSiteProj_psd hij (motzkinKetD 1) ψ).1
  have hF := (twoSiteProj_psd hij (motzkinKetF 1) ψ).1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Frustration-free kernel equivalence: `motzkinPBC N *ᵥ ψ = 0 ↔ ∀ i, motzkinLocal N 1 i *ᵥ ψ = 0`
(`2 ≤ N`). -/
theorem motzkinPBC_mulVec_eq_zero_iff_local {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (ψ : (ZMod N → Fin 3) → ℂ) :
    motzkinPBC N *ᵥ ψ = 0 ↔ ∀ i : ZMod N, motzkinLocal N 1 i *ᵥ ψ = 0 := by
  constructor
  · intro h i
    have hre : (star ψ ⬝ᵥ (motzkinPBC N *ᵥ ψ)).re = 0 := by
      rw [h, dotProduct_zero, Complex.zero_re]
    rw [motzkinPBC_def, motzkinHamiltonian_def, Matrix.sum_mulVec, dotProduct_sum,
      Complex.re_sum] at hre
    have hloc := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (motzkinLocal_psd hN 1 j ψ).1).mp hre i (Finset.mem_univ i)
    have ⟨hU, hD, hF⟩ := motzkinLocal_proj_re_zero hN i hloc
    have hij := site_ne_add_one hN i
    have hz : ∀ v : Fin 3 → Fin 3 → ℂ, (star ψ ⬝ᵥ (twoSiteProj N i (i + 1) v *ᵥ ψ)).re = 0 →
        twoSiteProj N i (i + 1) v *ᵥ ψ = 0 := fun v hv ↦
      (twoSiteProj_mulVec_eq_zero_iff hij v ψ).mpr
        (twoSiteProj_eq_zero_of_re_dot_eq_zero hij v ψ hv)
    rw [motzkinLocal_def, motzkinProjU_def, motzkinProjD_def, motzkinProjF_def,
      Matrix.add_mulVec, Matrix.add_mulVec, hz _ hU, hz _ hD, hz _ hF, add_zero, add_zero]
  · intro h; rw [motzkinPBC_def, motzkinHamiltonian_def, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ h i

end PositiveSemidefiniteAndKernel

section LocalMovesAndNormalForm

private abbrev PairMove (a₁ b₁ a₂ b₂ : Fin 3) : Prop :=
  (a₁ = 0 ∧ b₁ = 1 ∧ a₂ = 1 ∧ b₂ = 0) ∨ (a₁ = 1 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 1) ∨
  (a₁ = 2 ∧ b₁ = 1 ∧ a₂ = 1 ∧ b₂ = 2) ∨ (a₁ = 1 ∧ b₁ = 2 ∧ a₂ = 2 ∧ b₂ = 1) ∨
  (a₁ = 0 ∧ b₁ = 2 ∧ a₂ = 1 ∧ b₂ = 1) ∨ (a₁ = 1 ∧ b₁ = 1 ∧ a₂ = 0 ∧ b₂ = 2)

/-- Single reversible local move `g_U, g_D, g_F` on `(i, i + 1)`. -/
def MotzkinMove (N : ℕ) (c₁ c₂ : ZMod N → Fin 3) : Prop :=
  ∃ i : ZMod N, (∀ k : ZMod N, k ≠ i → k ≠ i + 1 → c₁ k = c₂ k) ∧
    ((c₁ i = 0 ∧ c₁ (i + 1) = 1 ∧ c₂ i = 1 ∧ c₂ (i + 1) = 0) ∨
     (c₁ i = 1 ∧ c₁ (i + 1) = 0 ∧ c₂ i = 0 ∧ c₂ (i + 1) = 1) ∨
     (c₁ i = 2 ∧ c₁ (i + 1) = 1 ∧ c₂ i = 1 ∧ c₂ (i + 1) = 2) ∨
     (c₁ i = 1 ∧ c₁ (i + 1) = 2 ∧ c₂ i = 2 ∧ c₂ (i + 1) = 1) ∨
     (c₁ i = 0 ∧ c₁ (i + 1) = 2 ∧ c₂ i = 1 ∧ c₂ (i + 1) = 1) ∨
     (c₁ i = 1 ∧ c₁ (i + 1) = 1 ∧ c₂ i = 0 ∧ c₂ (i + 1) = 2))

theorem motzkinMove_def (N : ℕ) (c₁ c₂ : ZMod N → Fin 3) :
    MotzkinMove N c₁ c₂ ↔
      ∃ i : ZMod N, (∀ k : ZMod N, k ≠ i → k ≠ i + 1 → c₁ k = c₂ k) ∧
        ((c₁ i = 0 ∧ c₁ (i + 1) = 1 ∧ c₂ i = 1 ∧ c₂ (i + 1) = 0) ∨
         (c₁ i = 1 ∧ c₁ (i + 1) = 0 ∧ c₂ i = 0 ∧ c₂ (i + 1) = 1) ∨
         (c₁ i = 2 ∧ c₁ (i + 1) = 1 ∧ c₂ i = 1 ∧ c₂ (i + 1) = 2) ∨
         (c₁ i = 1 ∧ c₁ (i + 1) = 2 ∧ c₂ i = 2 ∧ c₂ (i + 1) = 1) ∨
         (c₁ i = 0 ∧ c₁ (i + 1) = 2 ∧ c₂ i = 1 ∧ c₂ (i + 1) = 1) ∨
         (c₁ i = 1 ∧ c₁ (i + 1) = 1 ∧ c₂ i = 0 ∧ c₂ (i + 1) = 2)) := by rfl

/-- Symmetry of single local Motzkin moves. -/
theorem motzkinMove_symm {N : ℕ} {c₁ c₂ : ZMod N → Fin 3} (h : MotzkinMove N c₁ c₂) :
    MotzkinMove N c₂ c₁ := by
  rcases h with ⟨i, hrest, hcase⟩
  refine ⟨i, fun k hki hkj ↦ (hrest k hki hkj).symm, ?_⟩
  rcases hcase with h | h | h | h | h | h <;> simp [h]

/-- Equivalence relation generated by the reversible local Motzkin moves. -/
def MotzkinRel (N : ℕ) : (ZMod N → Fin 3) → (ZMod N → Fin 3) → Prop :=
  Relation.EqvGen (MotzkinMove N)

theorem motzkinRel_def (N : ℕ) (c₁ c₂ : ZMod N → Fin 3) :
    MotzkinRel N c₁ c₂ ↔ Relation.EqvGen (MotzkinMove N) c₁ c₂ := by rfl

theorem motzkinMove_weight {N : ℕ} [NeZero N] {c₁ c₂ : ZMod N → Fin 3}
    (h : MotzkinMove N c₁ c₂) : motzkinConfigWeight c₁ = motzkinConfigWeight c₂ := by
  rcases h with ⟨i, hrest, hcase⟩
  have hij : i ≠ i + 1 := by
    intro heq; have h1 := congrArg c₁ heq; have h2 := congrArg c₂ heq
    rcases hcase with h | h | h | h | h | h <;>
      first | (rw [h.1, h.2.1] at h1; exact absurd h1 (by decide))
            | (rw [h.2.2.1, h.2.2.2] at h2; exact absurd h2 (by decide))
  rw [motzkinConfigWeight_eq_sum_zmod, motzkinConfigWeight_eq_sum_zmod, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  have hsub : ∑ k : ZMod N, (motzkinStepWeight (c₁ k) - motzkinStepWeight (c₂ k)) =
      ∑ k ∈ ({i, i + 1} : Finset (ZMod N)),
        (motzkinStepWeight (c₁ k) - motzkinStepWeight (c₂ k)) := by
    refine (Finset.sum_subset (Finset.subset_univ {i, i + 1}) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hrest k hk.1 hk.2, sub_self]
  rw [hsub, Finset.sum_pair hij]
  rcases hcase with h | h | h | h | h | h <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Total magnetization weight is invariant under `MotzkinRel`. -/
theorem motzkinRel_weight {N : ℕ} [NeZero N] {c₁ c₂ : ZMod N → Fin 3}
    (h : MotzkinRel N c₁ c₂) : motzkinConfigWeight c₁ = motzkinConfigWeight c₂ := by
  induction h with
  | rel _ _ h => exact motzkinMove_weight h | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma fiberSum_ket {N : ℕ} (v : Fin 3 → Fin 3 → ℂ) (a₁ b₁ a₂ b₂ : Fin 3)
    (h0 : v a₁ b₁ = 1) (h1 : v a₂ b₂ = -1)
    (hother : ∀ a b, (a, b) ≠ (a₁, b₁) → (a, b) ≠ (a₂, b₂) → v a b = 0)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (ψ : (ZMod N → Fin 3) → ℂ) (i j : ZMod N)
    (z : ZMod N → Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3,
        star (v a b) * ψ (Function.update (Function.update z i a) j b) =
      ψ (setPair z i j a₁ b₁) - ψ (setPair z i j a₂ b₂) := by
  let f : Fin 3 × Fin 3 → ℂ := fun p ↦
    star (v p.1 p.2) * ψ (Function.update (Function.update z i p.1) j p.2)
  change (∑ a : Fin 3, ∑ b : Fin 3, f (a, b)) = _
  rw [← Fintype.sum_prod_type f, ← Finset.sum_subset (Finset.subset_univ {(a₁, b₁), (a₂, b₂)})
    (fun p _ hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [f, hother p.1 p.2 hp.1 hp.2]), Finset.sum_pair hne]
  simp [f, h0, h1, sub_eq_add_neg]

private lemma motzkinLocal_mulVec_eq_zero_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (i : ZMod N) (ψ : (ZMod N → Fin 3) → ℂ) :
    motzkinLocal N 1 i *ᵥ ψ = 0 ↔
      (∀ z, ψ (setPair z i (i + 1) 0 1) = ψ (setPair z i (i + 1) 1 0)) ∧
      (∀ z, ψ (setPair z i (i + 1) 1 2) = ψ (setPair z i (i + 1) 2 1)) ∧
      (∀ z, ψ (setPair z i (i + 1) 0 2) = ψ (setPair z i (i + 1) 1 1)) := by
  have hij := site_ne_add_one hN i
  have hUeq := fiberSum_ket (motzkinKetU 1) 0 1 1 0 (by simp [motzkinKetU_apply])
    (by simp [motzkinKetU_apply])
    (fun a b h1 h2 ↦ by fin_cases a <;> fin_cases b <;> simp_all [motzkinKetU_apply])
    (by decide) ψ
  have hDeq := fiberSum_ket (motzkinKetD 1) 1 2 2 1 (by simp [motzkinKetD_apply])
    (by simp [motzkinKetD_apply])
    (fun a b h1 h2 ↦ by fin_cases a <;> fin_cases b <;> simp_all [motzkinKetD_apply])
    (by decide) ψ
  have hFeq := fiberSum_ket (motzkinKetF 1) 0 2 1 1 (by simp [motzkinKetF_apply])
    (by simp [motzkinKetF_apply])
    (fun a b h1 h2 ↦ by fin_cases a <;> fin_cases b <;> simp_all [motzkinKetF_apply])
    (by decide) ψ
  constructor
  · intro h
    have ⟨hU, hD, hF⟩ :=
      motzkinLocal_proj_re_zero hN i (ψ := ψ) (by rw [h, dotProduct_zero, Complex.zero_re])
    refine ⟨fun z ↦ sub_eq_zero.mp ?_, fun z ↦ sub_eq_zero.mp ?_, fun z ↦ sub_eq_zero.mp ?_⟩
    · rw [← hUeq i (i + 1) z]; exact twoSiteProj_eq_zero_of_re_dot_eq_zero hij _ _ hU z
    · rw [← hDeq i (i + 1) z]; exact twoSiteProj_eq_zero_of_re_dot_eq_zero hij _ _ hD z
    · rw [← hFeq i (i + 1) z]; exact twoSiteProj_eq_zero_of_re_dot_eq_zero hij _ _ hF z
  · rintro ⟨h1, h2, h3⟩
    rw [motzkinLocal_def, motzkinProjU_def, motzkinProjD_def, motzkinProjF_def,
      Matrix.add_mulVec, Matrix.add_mulVec,
      (twoSiteProj_mulVec_eq_zero_iff hij _ _).mpr fun z ↦ by rw [hUeq, h1 z, sub_self],
      (twoSiteProj_mulVec_eq_zero_iff hij _ _).mpr fun z ↦ by rw [hDeq, h2 z, sub_self],
      (twoSiteProj_mulVec_eq_zero_iff hij _ _).mpr fun z ↦ by rw [hFeq, h3 z, sub_self],
      add_zero, add_zero]

/-- Kernel characterization: `ψ` is a zero-energy state of
`motzkinPBC N` if and only if `ψ` is constant on every `MotzkinRel` equivalence class. -/
theorem mem_ker_motzkinPBC_iff_motzkinRel {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (ψ : (ZMod N → Fin 3) → ℂ) :
    motzkinPBC N *ᵥ ψ = 0 ↔ ∀ c₁ c₂ : ZMod N → Fin 3, MotzkinRel N c₁ c₂ → ψ c₁ = ψ c₂ := by
  rw [motzkinPBC_mulVec_eq_zero_iff_local hN]; constructor
  · intro h c₁ c₂ hrel
    have hmove : ∀ c₁ c₂, MotzkinMove N c₁ c₂ → ψ c₁ = ψ c₂ := fun c₁ c₂ hm ↦ by
      rcases hm with ⟨i, hrest, hcase⟩; have hij := site_ne_add_one hN i
      obtain ⟨hU, hD, hF⟩ := (motzkinLocal_mulVec_eq_zero_iff hN i ψ).mp (h i)
      have hc1 : setPair c₁ i (i + 1) (c₁ i) (c₁ (i + 1)) = c₁ := setPair_self c₁ hij
      have hc2 : setPair c₁ i (i + 1) (c₂ i) (c₂ (i + 1)) = c₂ := by
        ext k; rw [setPair_apply _ hij]; by_cases h1 : k = i + 1
        · simp [h1]
        · by_cases h2 : k = i <;> simp [h1, h2, hij, hrest]
      rcases hcase with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ |
        ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rw [← hc1, ← hc2, a, b, c, d]
      · exact hU c₁
      · exact (hU c₁).symm
      · exact (hD c₁).symm
      · exact hD c₁
      · exact hF c₁
      · exact (hF c₁).symm
    induction hrel with
    | rel _ _ hm => exact hmove _ _ hm | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hconst i; have hij := site_ne_add_one hN i
    have hmk : ∀ a₁ b₁ a₂ b₂ : Fin 3, PairMove a₁ b₁ a₂ b₂ →
        ∀ z, ψ (setPair z i (i + 1) a₁ b₁) = ψ (setPair z i (i + 1) a₂ b₂) :=
      fun a₁ b₁ a₂ b₂ hp z ↦ hconst _ _ (.rel _ _
        ⟨i, fun k hki hkj ↦ by simp [hki, hkj], by simpa [hij] using hp⟩)
    rw [motzkinLocal_mulVec_eq_zero_iff hN]
    exact ⟨hmk 0 1 1 0 (.inl ⟨rfl, rfl, rfl, rfl⟩),
      hmk 1 2 2 1 (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))),
      hmk 0 2 1 1 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩

/-- Canonical representative configuration in the $S^z = n$ sector: $(u^n f^{N-n})$ for
$n \ge 0$, and $(d^{|n|} f^{N-|n|})$ for $n < 0$. -/
def canonicalMotzkinConfig (N : ℕ) (n : ℤ) : ZMod N → Fin 3 := fun i ↦
  if 0 ≤ n then (if (i.val : ℤ) < n then 0 else 1)
  else (if (i.val : ℤ) < -n then 2 else 1)

theorem canonicalMotzkinConfig_def (N : ℕ) (n : ℤ) :
    canonicalMotzkinConfig N n = fun i ↦
      if 0 ≤ n then (if (i.val : ℤ) < n then 0 else 1)
      else (if (i.val : ℤ) < -n then 2 else 1) := by rfl

private lemma sum_ite_lt (N m : ℕ) (hm : m ≤ N) :
    ∑ k : Fin N, (if k.val < m then (1 : ℤ) else 0) = m := by
  have h1 : (Finset.univ.filter fun k : Fin N ↦ k.val < m) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [Finset.sum_boole, h1, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Total magnetization weight of `canonicalMotzkinConfig N n` equals `n` for `-N ≤ n ≤ N`. -/
theorem motzkinConfigWeight_canonicalMotzkinConfig {N : ℕ} (n : ℤ)
    (hlo : -(N : ℤ) ≤ n) (hhi : n ≤ N) :
    motzkinConfigWeight (canonicalMotzkinConfig N n) = n := by
  rw [motzkinConfigWeight_def, canonicalMotzkinConfig_def]; split_ifs with hn
  · have hite : ∀ k : Fin N, motzkinStepWeight (if ((k : ZMod N).val : ℤ) < n then 0 else 1) =
        if k.val < n.toNat then (1 : ℤ) else 0 := fun k ↦ by
      rw [ZMod.val_natCast_of_lt k.isLt]; split_ifs <;> simp <;> omega
    simp_rw [hite]; rw [sum_ite_lt N n.toNat (by omega), Int.toNat_of_nonneg hn]
  · have hite : ∀ k : Fin N, motzkinStepWeight (if ((k : ZMod N).val : ℤ) < -n then 2 else 1) =
        -(if k.val < (-n).toNat then (1 : ℤ) else 0) := fun k ↦ by
      rw [ZMod.val_natCast_of_lt k.isLt]; split_ifs <;> simp <;> omega
    simp_rw [hite, Finset.sum_neg_distrib]
    rw [sum_ite_lt N (-n).toNat (by omega), Int.toNat_of_nonneg (by omega), neg_neg]

private def configToList (N : ℕ) (c : ZMod N → Fin 3) : List (Fin 3) :=
  List.ofFn fun k : Fin N ↦ c (k : ZMod N)

private def listToConfig (N : ℕ) (l : List (Fin 3)) : ZMod N → Fin 3 := fun i ↦ (l[i.val]?).getD 1

private lemma listToConfig_configToList {N : ℕ} [NeZero N] (c : ZMod N → Fin 3) :
    listToConfig N (configToList N c) = c := by
  ext i; simp [listToConfig, configToList, ZMod.val_lt i]

private def ListAdjMove (l₁ l₂ : List (Fin 3)) : Prop :=
  ∃ p q : List (Fin 3), ∃ a₁ b₁ a₂ b₂ : Fin 3,
    PairMove a₁ b₁ a₂ b₂ ∧ l₁ = p ++ [a₁, b₁] ++ q ∧ l₂ = p ++ [a₂, b₂] ++ q

private def ListWrapMove (l₁ l₂ : List (Fin 3)) : Prop :=
  ∃ mid : List (Fin 3), ∃ a₁ b₁ a₂ b₂ : Fin 3,
    PairMove a₁ b₁ a₂ b₂ ∧ l₁ = b₁ :: mid ++ [a₁] ∧ l₂ = b₂ :: mid ++ [a₂]

private def ListMove (l₁ l₂ : List (Fin 3)) : Prop := ListAdjMove l₁ l₂ ∨ ListWrapMove l₁ l₂
private abbrev ListAdjRel := Relation.EqvGen ListAdjMove
private abbrev ListRel := Relation.EqvGen ListMove

private lemma listAdjRel_to_listRel {l₁ l₂ : List (Fin 3)} (h : ListAdjRel l₁ l₂) :
    ListRel l₁ l₂ := by
  induction h with
  | rel _ _ hm => exact .rel _ _ (.inl hm) | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private lemma listAdjRel_append (p q : List (Fin 3)) {l₁ l₂ : List (Fin 3)}
    (h : ListAdjRel l₁ l₂) : ListAdjRel (p ++ l₁ ++ q) (p ++ l₂ ++ q) := by
  induction h with
  | rel _ _ hm =>
    rcases hm with ⟨p', q', a₁, b₁, a₂, b₂, hp, rfl, rfl⟩
    exact .rel _ _ ⟨p ++ p', q' ++ q, a₁, b₁, a₂, b₂, hp,
      by simp [List.append_assoc], by simp [List.append_assoc]⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private lemma listAdjRel_append_left (p : List (Fin 3)) {l₁ l₂ : List (Fin 3)}
    (h : ListAdjRel l₁ l₂) : ListAdjRel (p ++ l₁) (p ++ l₂) := by
  simpa using listAdjRel_append p [] h

private lemma listAdjRel_append_right (q : List (Fin 3)) {l₁ l₂ : List (Fin 3)}
    (h : ListAdjRel l₁ l₂) : ListAdjRel (l₁ ++ q) (l₂ ++ q) := by
  simpa using listAdjRel_append [] q h

private lemma listRel_length {l₁ l₂ : List (Fin 3)} (h : ListRel l₁ l₂) :
    l₁.length = l₂.length := by
  induction h with
  | rel _ _ hm =>
    rcases hm with ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> simp
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma listMove_to_motzkinMove {N : ℕ} (hN : 2 ≤ N) {l₁ l₂ : List (Fin 3)}
    (hl : l₁.length = N) (h : ListMove l₁ l₂) :
    MotzkinMove N (listToConfig N l₁) (listToConfig N l₂) := by
  have : NeZero N := ⟨by omega⟩
  rcases h with ⟨p, q, a₁, b₁, a₂, b₂, hp, rfl, rfl⟩ | ⟨mid, a₁, b₁, a₂, b₂, hp, rfl, rfl⟩
  · have hlen : p.length + q.length + 2 = N := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
    let i : ZMod N := (p.length : ZMod N)
    have hival : i.val = p.length := ZMod.val_natCast_of_lt (by omega)
    have hi1eq : i + 1 = ((p.length + 1 : ℕ) : ZMod N) := by simp [i, Nat.cast_add]
    have hi1val : (i + 1).val = p.length + 1 := by rw [hi1eq, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨i, fun k hki hkj ↦ ?_, ?_⟩
    · have hk0 : k.val ≠ p.length := fun hk ↦ hki (by rw [← ZMod.natCast_zmod_val k, hk])
      have hk1 : k.val ≠ p.length + 1 := fun hk ↦
        hkj (by rw [← ZMod.natCast_zmod_val k, hk, hi1eq])
      dsimp only [listToConfig]; rw [List.append_assoc, List.append_assoc]
      by_cases hkp : k.val < p.length
      · rw [List.getElem?_append_left hkp, List.getElem?_append_left hkp]
      · have hlen12 : ∀ a b : Fin 3, ([a, b] : List (Fin 3)).length ≤ k.val - p.length :=
          fun _ _ ↦ by simp; omega
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (hlen12 a₁ b₁),
          List.getElem?_append_right (by omega), List.getElem?_append_right (hlen12 a₂ b₂)]
        simp only [List.length_cons, List.length_nil]
    · have h0 : ∀ a b : Fin 3, (p ++ ([a, b] ++ q))[p.length]? = some a := fun a b ↦ by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
      have h1 : ∀ a b : Fin 3, (p ++ ([a, b] ++ q))[p.length + 1]? = some b := fun a b ↦ by
        rw [List.getElem?_append_right (by omega), show p.length + 1 - p.length = 1 by omega]; simp
      simpa [listToConfig, hival, hi1val, List.append_assoc, h0, h1] using hp
  · have hlen : mid.length + 2 = N := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hl; omega
    let i : ZMod N := ((N - 1 : ℕ) : ZMod N)
    have hival : i.val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have hi1 : i + 1 = 0 := by
      have heq : ((N - 1 : ℕ) : ZMod N) + 1 = (N : ZMod N) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      simp [i, heq]
    refine ⟨i, fun k hki hkj ↦ ?_, ?_⟩
    · have hk0 : k.val ≠ 0 := fun hk ↦ hkj (by rw [hi1, ← ZMod.natCast_zmod_val k, hk]; simp)
      have hkN1 : k.val ≠ N - 1 := fun hk ↦ hki (by rw [← ZMod.natCast_zmod_val k, hk])
      have hkN : k.val < N := ZMod.val_lt k
      obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 ∧ m < mid.length := ⟨k.val - 1, by omega, by omega⟩
      simp only [listToConfig, List.cons_append, hm.1, List.getElem?_cons_succ,
        List.getElem?_append_left hm.2]
    · have hN1 : N - 1 = mid.length + 1 := by omega
      simp only [listToConfig, hival, hi1, ZMod.val_zero, List.cons_append, hN1,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _),
        Nat.sub_self, Option.getD_some]
      exact hp

private lemma listRel_to_motzkinRel {N : ℕ} (hN : 2 ≤ N) {l₁ l₂ : List (Fin 3)}
    (hl : l₁.length = N) (h : ListRel l₁ l₂) :
    MotzkinRel N (listToConfig N l₁) (listToConfig N l₂) := by
  induction h with
  | rel _ _ hm => exact .rel _ _ (listMove_to_motzkinMove hN hl hm) | refl _ => exact .refl _
  | symm _ _ hab ih => exact .symm _ _ (ih ((listRel_length hab).trans hl))
  | trans _ _ _ hab _ ih1 ih2 =>
    exact .trans _ _ _ (ih1 hl) (ih2 ((listRel_length hab).symm.trans hl))

private lemma bubbleOneRight (w : List (Fin 3)) (hw : ∀ x ∈ w, x = 0 ∨ x = 2) :
    ListAdjRel (1 :: w) (w ++ [1]) := by
  induction w with
  | nil => exact .refl _
  | cons x xs ih =>
    have hstep : ListAdjMove (1 :: x :: xs) (x :: 1 :: xs) := by
      rcases hw x (by simp) with rfl | rfl
      · exact ⟨[], xs, 1, 0, 0, 1, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩), rfl, rfl⟩
      · exact ⟨[], xs, 1, 2, 2, 1, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))), rfl, rfl⟩
    exact .trans _ _ _ (.rel _ _ hstep)
      (listAdjRel_append_left [x] (ih fun y hy ↦ hw y (by simp [hy])))

private lemma bubbleOnesRight (nF : ℕ) (w : List (Fin 3)) (hw : ∀ x ∈ w, x = 0 ∨ x = 2) :
    ListAdjRel (List.replicate nF 1 ++ w) (w ++ List.replicate nF 1) := by
  induction nF with
  | zero => simp only [List.replicate_zero, List.nil_append, List.append_nil]; exact .refl _
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have h2 := listAdjRel_append_right (List.replicate k 1) (bubbleOneRight w hw)
    simp only [List.append_assoc] at h2
    exact .trans _ _ _ (listAdjRel_append_left [1] ih) h2

private lemma list_step1 (l : List (Fin 3)) :
    ∃ w : List (Fin 3), ∃ nF : ℕ,
      (∀ x ∈ w, x = 0 ∨ x = 2) ∧ ListAdjRel l (w ++ List.replicate nF 1) := by
  induction l with
  | nil => exact ⟨[], 0, by simp, .refl _⟩
  | cons a ls ih =>
    rcases ih with ⟨w, nF, hw, hrel⟩; have h1 := listAdjRel_append_left [a] hrel
    fin_cases a
    · refine ⟨0 :: w, nF, fun x hx ↦ ?_, h1⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inl rfl
      · exact hw x hm
    · have h2 := listAdjRel_append_right (List.replicate nF 1) (bubbleOneRight w hw)
      simp only [List.append_assoc] at h2
      have heq : w ++ [1] ++ List.replicate nF 1 = w ++ List.replicate (nF + 1) 1 := by
        simp [List.append_assoc, List.replicate_succ]
      exact ⟨w, nF + 1, hw, .trans _ _ _ h1 (heq ▸ h2)⟩
    · refine ⟨2 :: w, nF, fun x hx ↦ ?_, h1⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inr rfl
      · exact hw x hm

private lemma exists_replicate_or_adj_02 (w : List (Fin 3)) (hw : ∀ x ∈ w, x = 0 ∨ x = 2) :
    (∃ m1 m2 : ℕ, w = List.replicate m1 2 ++ List.replicate m2 0) ∨
      (∃ p q : List (Fin 3), w = p ++ [0, 2] ++ q) := by
  induction w with
  | nil => exact .inl ⟨0, 0, rfl⟩
  | cons a ws ih =>
    rcases ih (fun y hy ↦ hw y (by simp [hy])) with ⟨m1, m2, rfl⟩ | ⟨p, q, rfl⟩
    · rcases hw a (by simp) with rfl | rfl
      · rcases m1 with _ | m1'
        · exact .inl ⟨0, m2 + 1, by simp [List.replicate_succ]⟩
        · exact .inr ⟨[], List.replicate m1' 2 ++ List.replicate m2 0,
            by simp [List.replicate_succ]⟩
      · exact .inl ⟨m1 + 1, m2, by simp [List.replicate_succ]⟩
    · exact .inr ⟨a :: p, q, by simp [List.append_assoc]⟩

private lemma list_step2_aux : ∀ k : ℕ, ∀ w : List (Fin 3),
    w.length ≤ k → (∀ x ∈ w, x = 0 ∨ x = 2) → ∃ m1 m2 nF : ℕ,
      ListAdjRel w (List.replicate m1 2 ++ List.replicate m2 0 ++ List.replicate nF 1)
  | 0, w, hlen, _ => by
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0; exact ⟨0, 0, 0, .refl _⟩
  | k + 1, w, hlen, hw => by
    rcases exists_replicate_or_adj_02 w hw with ⟨m1, m2, rfl⟩ | ⟨p, q, rfl⟩
    · exact ⟨m1, m2, 0, by simp only [List.replicate_zero, List.append_nil]; exact .refl _⟩
    · have hq : ∀ x ∈ q, x = 0 ∨ x = 2 := fun x hx ↦ hw x (by simp [hx])
      have hmove : ListAdjMove (p ++ [0, 2] ++ q) (p ++ [1, 1] ++ q) :=
        ⟨p, q, 0, 2, 1, 1, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))), rfl, rfl⟩
      have h1 : ListAdjRel (p ++ [1, 1] ++ q) ((p ++ q) ++ List.replicate 2 1) := by
        simpa [List.append_assoc] using listAdjRel_append_left p (bubbleOnesRight 2 q hq)
      have hpq : ∀ x ∈ p ++ q, x = 0 ∨ x = 2 := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx <;> exact hw x (by simp [hx])
      have hpq_len : (p ++ q).length ≤ k := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
      rcases list_step2_aux k (p ++ q) hpq_len hpq with ⟨m1, m2, nF, hih⟩
      have htot := Relation.EqvGen.trans _ _ _ (.rel _ _ hmove)
        (.trans _ _ _ h1 (listAdjRel_append_right _ hih))
      simp only [List.append_assoc, ← List.replicate_add] at htot
      exact ⟨m1, m2, nF + 2, by simpa [List.append_assoc] using htot⟩

private lemma list_step34_step (m1 m2 nF : ℕ) :
    ListRel (List.replicate (m1 + 1) 2 ++ List.replicate nF 1 ++ List.replicate (m2 + 1) 0)
      (List.replicate m1 2 ++ List.replicate (nF + 2) 1 ++ List.replicate m2 0) := by
  have h2 : ∀ x ∈ List.replicate m1 (2 : Fin 3), x = 0 ∨ x = 2 :=
    fun _ hx ↦ .inr (List.mem_replicate.mp hx).2
  have h0 : ∀ x ∈ List.replicate m2 (0 : Fin 3), x = 0 ∨ x = 2 :=
    fun _ hx ↦ .inl (List.mem_replicate.mp hx).2
  let mid : List (Fin 3) := List.replicate m1 2 ++ List.replicate nF 1 ++ List.replicate m2 0
  have heq_src : List.replicate (m1 + 1) 2 ++ List.replicate nF 1 ++ List.replicate (m2 + 1) 0 =
      2 :: mid ++ [0] := by
    dsimp [mid]; rw [List.replicate_succ, List.replicate_succ' (a := (0 : Fin 3))]
    simp [List.append_assoc]
  have hwrap : ListMove (2 :: mid ++ [0]) (1 :: mid ++ [1]) :=
    .inr ⟨mid, 0, 2, 1, 1, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))), rfl, rfl⟩
  have ha1 := listAdjRel_append_right (List.replicate nF 1 ++ List.replicate m2 0 ++ [1])
    (bubbleOneRight _ h2)
  have ha2 := listAdjRel_append_left (List.replicate m1 2 ++ [1] ++ List.replicate nF 1)
    (Relation.EqvGen.symm _ _ (bubbleOneRight _ h0))
  have ha := Relation.EqvGen.trans _ _ _ (by simpa [List.append_assoc] using ha1) ha2
  have ha' : ListAdjRel (1 :: mid ++ [1])
      (List.replicate m1 2 ++ List.replicate (nF + 2) 1 ++ List.replicate m2 0) := by
    convert ha using 1
    · dsimp [mid]; simp only [List.append_assoc]
    · rw [List.replicate_succ (n := nF + 1), List.replicate_succ' (n := nF),
        ← List.singleton_append (l := List.replicate nF 1 ++ [1]),
        ← List.singleton_append (l := List.replicate m2 0)]
      simp only [List.append_assoc]
  exact heq_src ▸ .trans _ _ _ (.rel _ _ hwrap) (listAdjRel_to_listRel ha')

private lemma list_step34 : ∀ m1 m2 nF : ℕ,
    (m1 ≤ m2 → ListRel (List.replicate m1 2 ++ List.replicate nF 1 ++ List.replicate m2 0)
      (List.replicate (m2 - m1) 0 ++ List.replicate (nF + 2 * m1) 1)) ∧
    (m2 < m1 → ListRel (List.replicate m1 2 ++ List.replicate nF 1 ++ List.replicate m2 0)
      (List.replicate (m1 - m2) 2 ++ List.replicate (nF + 2 * m2) 1))
  | 0, m2, nF => ⟨fun _ ↦ by
      have h0 : ∀ x ∈ List.replicate m2 (0 : Fin 3), x = 0 ∨ x = 2 :=
        fun _ hx ↦ .inl (List.mem_replicate.mp hx).2
      simpa using listAdjRel_to_listRel (bubbleOnesRight nF _ h0), fun h ↦ absurd h (by omega)⟩
  | m1 + 1, 0, nF => ⟨fun h ↦ absurd h (by omega), fun _ ↦ by
      simp only [Nat.sub_zero, mul_zero, add_zero, List.replicate_zero, List.append_nil]
      exact .refl _⟩
  | m1 + 1, m2 + 1, nF => by
    have ih := list_step34 m1 m2 (nF + 2)
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · have hrel := Relation.EqvGen.trans _ _ _ (list_step34_step m1 m2 nF) (ih.1 (by omega))
      rwa [show m2 - m1 = (m2 + 1) - (m1 + 1) by omega,
        show nF + 2 + 2 * m1 = nF + 2 * (m1 + 1) by omega] at hrel
    · have hrel := Relation.EqvGen.trans _ _ _ (list_step34_step m1 m2 nF) (ih.2 (by omega))
      rwa [show m1 - m2 = (m1 + 1) - (m2 + 1) by omega,
        show nF + 2 + 2 * m2 = nF + 2 * (m2 + 1) by omega] at hrel

private lemma listToConfig_replicate {N : ℕ} [NeZero N] (m : ℕ) (hm : m ≤ N) (a : Fin 3) :
    listToConfig N (List.replicate m a ++ List.replicate (N - m) 1) =
      fun i ↦ if i.val < m then a else 1 := by
  ext i; have hiN : i.val < N := ZMod.val_lt i; dsimp [listToConfig]
  by_cases him : i.val < m
  · rw [List.getElem?_append_left (by simp [him]), List.getElem?_replicate]; simp [him]
  · have his : i.val - m < N - m := by omega
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]; simp [him, his]

/-- Four-step normal-form reduction: every configuration `c` (`2 ≤ N`)
is move-equivalent to `canonicalMotzkinConfig N (motzkinConfigWeight c)`. -/
theorem motzkinRel_canonicalMotzkinConfig {N : ℕ} (hN : 2 ≤ N) (c : ZMod N → Fin 3) :
    MotzkinRel N c (canonicalMotzkinConfig N (motzkinConfigWeight c)) := by
  have : NeZero N := ⟨by omega⟩
  have hclen : (configToList N c).length = N := by simp [configToList]
  rcases list_step1 (configToList N c) with ⟨w, nF0, hw, h1⟩
  rcases list_step2_aux w.length w (le_refl _) hw with ⟨m1, m2, nF1, h2⟩
  have h0 : ∀ x ∈ List.replicate m2 (0 : Fin 3), x = 0 ∨ x = 2 :=
    fun _ hx ↦ .inl (List.mem_replicate.mp hx).2
  have h12 : ListRel (configToList N c)
      (List.replicate m1 2 ++ List.replicate (nF1 + nF0) 1 ++ List.replicate m2 0) := by
    have h2' := listAdjRel_append_right (List.replicate nF0 1) h2
    simp only [List.append_assoc, ← List.replicate_add] at h2'
    have hshift := listAdjRel_append_left (List.replicate m1 2)
      (Relation.EqvGen.symm _ _ (bubbleOnesRight (nF1 + nF0) _ h0))
    have ha := Relation.EqvGen.trans _ _ _ h1 (.trans _ _ _
      (by simpa [List.append_assoc] using h2') (by simpa [List.append_assoc] using hshift))
    exact listAdjRel_to_listRel (by simpa [List.append_assoc] using ha)
  have hlen12 : m1 + (nF1 + nF0) + m2 = N := by
    have := (listRel_length h12).symm.trans hclen
    simpa [List.length_append, List.length_replicate, add_assoc] using this
  have hcfg : listToConfig N (configToList N c) = c := listToConfig_configToList c
  by_cases hm : m1 ≤ m2
  · have hmot := listRel_to_motzkinRel hN hclen
      (.trans _ _ _ h12 ((list_step34 m1 m2 (nF1 + nF0)).1 hm))
    rw [hcfg, show nF1 + nF0 + 2 * m1 = N - (m2 - m1) by omega,
      listToConfig_replicate (m2 - m1) (by omega) 0] at hmot
    have hcan : (fun i : ZMod N ↦ if i.val < m2 - m1 then (0 : Fin 3) else 1) =
        canonicalMotzkinConfig N ((m2 - m1 : ℕ) : ℤ) := by
      ext i; simp only [canonicalMotzkinConfig, Int.natCast_nonneg, ↓reduceIte, Int.ofNat_lt]
    rw [hcan] at hmot
    rwa [(motzkinRel_weight hmot).trans
      (motzkinConfigWeight_canonicalMotzkinConfig _ (by omega) (by omega))]
  · have hlt : m2 < m1 := by omega
    have hmot := listRel_to_motzkinRel hN hclen
      (.trans _ _ _ h12 ((list_step34 m1 m2 (nF1 + nF0)).2 hlt))
    rw [hcfg, show nF1 + nF0 + 2 * m2 = N - (m1 - m2) by omega,
      listToConfig_replicate (m1 - m2) (by omega) 2] at hmot
    have hcan : (fun i : ZMod N ↦ if i.val < m1 - m2 then (2 : Fin 3) else 1) =
        canonicalMotzkinConfig N (-((m1 - m2 : ℕ) : ℤ)) := by
      ext i; have hneg : ¬ (0 : ℤ) ≤ -((m1 - m2 : ℕ) : ℤ) := by omega
      simp only [canonicalMotzkinConfig, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, neg_neg,
        Int.ofNat_lt]
    rw [hcan] at hmot
    rwa [(motzkinRel_weight hmot).trans
      (motzkinConfigWeight_canonicalMotzkinConfig _ (by omega) (by omega))]

end LocalMovesAndNormalForm

section GroundStatesAndDegeneracy

/-- Equal-weight superposition $|v_n\rangle = \sum_{S^z(c) = n} |c\rangle$ of configurations of
weight $n$. -/
def motzkinGroundState (N : ℕ) (n : ℤ) : (ZMod N → Fin 3) → ℂ := fun c ↦
  if motzkinConfigWeight c = n then 1 else 0

theorem motzkinGroundState_def (N : ℕ) (n : ℤ) :
    motzkinGroundState N n = fun c ↦ if motzkinConfigWeight c = n then 1 else 0 := by rfl

@[simp] theorem motzkinGroundState_apply (N : ℕ) (n : ℤ) (c : ZMod N → Fin 3) :
    motzkinGroundState N n c = if motzkinConfigWeight c = n then 1 else 0 := by rfl

/-- `motzkinGroundState N n` is an eigenstate of `totalSz N` with eigenvalue `n`. -/
theorem totalSz_motzkinGroundState (N : ℕ) [NeZero N] (n : ℤ) :
    totalSz N *ᵥ motzkinGroundState N n = (n : ℂ) • motzkinGroundState N n := by
  ext c; rw [totalSz_eq_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    motzkinGroundState_apply]
  by_cases h : motzkinConfigWeight c = n <;> simp [h]

/-- Each ground state `motzkinGroundState N n` with `-N ≤ n ≤ N` is nonzero. -/
theorem motzkinGroundState_ne_zero {N : ℕ} (n : ℤ) (hlo : -(N : ℤ) ≤ n) (hhi : n ≤ N) :
    motzkinGroundState N n ≠ 0 := by
  intro hzero; have hval := congr_fun hzero (canonicalMotzkinConfig N n)
  rw [motzkinGroundState_apply, motzkinConfigWeight_canonicalMotzkinConfig n hlo hhi,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Pi.zero_apply] at hval
  exact one_ne_zero hval

/-- Frustration-free zero-energy property of `motzkinGroundState N n` (`2 ≤ N`). -/
theorem motzkinGroundState_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) (n : ℤ) :
    (∀ i : ZMod N, motzkinLocal N 1 i *ᵥ motzkinGroundState N n = 0) ∧
      motzkinPBC N *ᵥ motzkinGroundState N n = 0 := by
  have hpbc : motzkinPBC N *ᵥ motzkinGroundState N n = 0 := by
    rw [mem_ker_motzkinPBC_iff_motzkinRel hN]
    intro c₁ c₂ hrel; simp only [motzkinGroundState_apply, motzkinRel_weight hrel]
  exact ⟨(motzkinPBC_mulVec_eq_zero_iff_local hN _).mp hpbc, hpbc⟩

/-- The `2 * N + 1` sector ground states `motzkinGroundState N n` (`-N ≤ n ≤ N`) are
`ℂ`-linearly independent. -/
theorem linearIndependent_motzkinGroundState (N : ℕ) :
    LinearIndependent ℂ
      (fun n : {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ↦ motzkinGroundState N n.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hsum m
  have heval := congr_fun hsum (canonicalMotzkinConfig N m.1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hm := Finset.mem_Icc.mp m.2
  have hw := motzkinConfigWeight_canonicalMotzkinConfig m.1 hm.1 hm.2
  rw [Finset.sum_eq_single m] at heval
  · simpa [motzkinGroundState_apply, hw] using heval
  · intro n _ hnm; simp [motzkinGroundState_apply, hw, hnm.symm]
  · simp

/-- Zero-energy states of `motzkinPBC N` (`2 ≤ N`) are precisely `ℂ`-linear combinations of
`{motzkinGroundState N n | -N ≤ n ≤ N}`. -/
theorem ker_motzkinPBC_eq_span {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LinearMap.ker (Matrix.mulVecLin (motzkinPBC N)) =
      Submodule.span ℂ (Set.range fun n : {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ↦
        motzkinGroundState N n.1) := by
  apply le_antisymm
  · intro ψ hψ
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_ker_motzkinPBC_iff_motzkinRel hN] at hψ
    have hdecomp : ψ = ∑ n : {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)},
        ψ (canonicalMotzkinConfig N n.1) • motzkinGroundState N n.1 := by
      ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, motzkinGroundState_apply]
      let m : {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} :=
        ⟨motzkinConfigWeight c, Finset.mem_Icc.mpr (motzkinConfigWeight_bounds c)⟩
      rw [Finset.sum_eq_single m]
      · simp only [m, ↓reduceIte, mul_one]; exact hψ c _ (motzkinRel_canonicalMotzkinConfig hN c)
      · intro n _ hnm; have hne : motzkinConfigWeight c ≠ n.1 := fun h ↦ hnm (Subtype.ext h.symm)
        simp [hne]
      · simp
    rw [hdecomp]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (motzkinGroundState_eq_zero hN n.1).2

/-- Exact `(2 * N + 1)`-fold ground-state degeneracy of `motzkinPBC N` (`2 ≤ N`). -/
theorem finrank_ker_motzkinPBC {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (motzkinPBC N))) = 2 * N + 1 := by
  rw [ker_motzkinPBC_eq_span hN, finrank_span_eq_card (linearIndependent_motzkinGroundState N),
    Fintype.card_coe, Int.card_Icc]
  omega

/-- **Pronko's Conjecture** (`\label{conj:motzkin}`, Appendix D): for `2 ≤ N`, `motzkinPBC N` is
frustration-free, its kernel is spanned by the `2 * N + 1` linearly independent sector
superpositions `motzkinGroundState N n` (`-N ≤ n ≤ N`) of `totalSz N` eigenvalue `n`, and its
ground-state degeneracy equals `2 * N + 1`. -/
theorem pronko_motzkin_conjecture {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ N →
      motzkinGroundState N n ≠ 0 ∧
      totalSz N *ᵥ motzkinGroundState N n = (n : ℂ) • motzkinGroundState N n ∧
      (∀ i : ZMod N, motzkinLocal N 1 i *ᵥ motzkinGroundState N n = 0) ∧
      motzkinPBC N *ᵥ motzkinGroundState N n = 0) ∧
    LinearIndependent ℂ
      (fun n : {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ↦ motzkinGroundState N n.1) ∧
    LinearMap.ker (Matrix.mulVecLin (motzkinPBC N)) =
      Submodule.span ℂ (Set.range fun n : {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ↦
        motzkinGroundState N n.1) ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (motzkinPBC N))) = 2 * N + 1 :=
  ⟨fun n hlo hhi ↦ ⟨motzkinGroundState_ne_zero n hlo hhi, totalSz_motzkinGroundState N n,
      motzkinGroundState_eq_zero hN n⟩,
    linearIndependent_motzkinGroundState N, ker_motzkinPBC_eq_span hN, finrank_ker_motzkinPBC hN⟩

end GroundStatesAndDegeneracy

end Papers.arxiv_2608_17548
