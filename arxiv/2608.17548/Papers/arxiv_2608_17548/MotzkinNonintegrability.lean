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

public import Papers.arxiv_2608_17548.MotzkinDoubling

import Mathlib.Tactic

/-!
# Nonintegrability of the Area-Weighted and Standard Periodic Motzkin Spin-1 Chains

Formalizes Appendix C.4 of Shunsuke Sengoku and Haruki Watanabe,
*Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains*
(`arXiv:2608.17548v1`), ruling out $3$-local operators with $\mathrm{len}([Q, H^{(t)}]) \le 2$
and all $k$-local conserved quantities with $3 \le k \le N / 2$ for both $H^{(t)}$ ($t \ne 0$) and
$H^{\mathrm{PBC}} = H^{(1)}$ under standard Lean axioms.

## Main declarations

- `motzkinM1`, `motzkinM2`, `motzkinPolyP`, `motzkinDet`: Step-2 obstruction polynomials.
- `motzkinDet_eq_mul_polyP`, `motzkinDet_t_eq`: determinant factorization
  $\mathcal{D} = (\mu_1 - \mu_2) P$ and specialization $\mathcal{D}^{(t)} = -t^4 / 4$.
- `motzkin_no_threeLocal_of_commutator_le`: absence of $3$-local operators $Q$ with
  `spin1Len N ⁅Q, motzkinHamiltonian N t⁆ ≤ 2` when `6 ≤ N` and `t ≠ 0`.
- `no_kLocalConserved_motzkinHamiltonian`, `no_kLocalConserved_motzkinPBC`: absence of
  $k$-local conserved quantities (`3 ≤ k`, `2 * k ≤ N`) for $H^{(t)}$ ($t \neq 0$) and
  $H^{\mathrm{PBC}} = H^{(1)}$.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`), Appendix C.4:
  - `\label{eq:M2-full}`, `\label{eq:step2-FEE}` (`lines 1761-1827`)
  - `\label{eq:M1-full}`, `\label{eq:step2-EEF}` (`lines 1829-1895`)
  - `\label{eq:Delta-fact}`, `\label{eq:P-def}` (`lines 1898-1927`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section Step2Determinant

/-- Step-2 polynomial $\mathcal{M}_1(e_1, f_1, \mu_1, \mu_2)$ from the
`E_{+1} E_{+1} F_{-2}` equation. -/
def motzkinM1 (e1 f1 μ1 μ2 : ℂ) : ℂ :=
  -e1 ^ 3 - 2 * e1 ^ 2 * f1 + 3 * e1 * f1 ^ 2 + e1 * μ1 ^ 2 -
    2 * e1 * μ1 * μ2 - 3 * e1 * μ2 ^ 2 + 4 * f1 * μ1 ^ 2

/-- Step-2 polynomial $\mathcal{M}_2(e_1, f_1, \mu_1, \mu_2)$ from the
`F_{+2} E_{-1} E_{-1}` equation. -/
def motzkinM2 (e1 f1 μ1 μ2 : ℂ) : ℂ :=
  e1 ^ 3 + 2 * e1 ^ 2 * f1 - 3 * e1 * f1 ^ 2 + 3 * e1 * μ1 ^ 2 +
    2 * e1 * μ1 * μ2 - e1 * μ2 ^ 2 - 4 * f1 * μ2 ^ 2

/-- Cubic factor $P(e_1, f_1, \mu_1, \mu_2)$ in the determinant factorization. -/
def motzkinPolyP (e1 f1 μ1 μ2 : ℂ) : ℂ :=
  e1 ^ 3 + 2 * e1 ^ 2 * f1 - 3 * e1 * f1 ^ 2 + 3 * e1 * μ1 ^ 2 +
    6 * e1 * μ1 * μ2 + 3 * e1 * μ2 ^ 2 + 4 * f1 * μ1 * μ2

/-- Step-2 obstruction determinant $\mathcal{D} = \mu_2 \mathcal{M}_1 + \mu_1 \mathcal{M}_2$. -/
def motzkinDet (e1 f1 μ1 μ2 : ℂ) : ℂ :=
  μ2 * motzkinM1 e1 f1 μ1 μ2 + μ1 * motzkinM2 e1 f1 μ1 μ2

theorem motzkinM1_def (e1 f1 μ1 μ2 : ℂ) : motzkinM1 e1 f1 μ1 μ2 =
    -e1 ^ 3 - 2 * e1 ^ 2 * f1 + 3 * e1 * f1 ^ 2 + e1 * μ1 ^ 2 -
      2 * e1 * μ1 * μ2 - 3 * e1 * μ2 ^ 2 + 4 * f1 * μ1 ^ 2 := by rfl

theorem motzkinM2_def (e1 f1 μ1 μ2 : ℂ) : motzkinM2 e1 f1 μ1 μ2 =
    e1 ^ 3 + 2 * e1 ^ 2 * f1 - 3 * e1 * f1 ^ 2 + 3 * e1 * μ1 ^ 2 +
      2 * e1 * μ1 * μ2 - e1 * μ2 ^ 2 - 4 * f1 * μ2 ^ 2 := by rfl

theorem motzkinPolyP_def (e1 f1 μ1 μ2 : ℂ) : motzkinPolyP e1 f1 μ1 μ2 =
    e1 ^ 3 + 2 * e1 ^ 2 * f1 - 3 * e1 * f1 ^ 2 + 3 * e1 * μ1 ^ 2 +
      6 * e1 * μ1 * μ2 + 3 * e1 * μ2 ^ 2 + 4 * f1 * μ1 * μ2 := by rfl

theorem motzkinDet_def (e1 f1 μ1 μ2 : ℂ) :
    motzkinDet e1 f1 μ1 μ2 = μ2 * motzkinM1 e1 f1 μ1 μ2 + μ1 * motzkinM2 e1 f1 μ1 μ2 := by rfl

/-- Factorization $\mathcal{D} = (\mu_1 - \mu_2) P(e_1, f_1, \mu_1, \mu_2)$. -/
theorem motzkinDet_eq_mul_polyP (e1 f1 μ1 μ2 : ℂ) :
    motzkinDet e1 f1 μ1 μ2 = (μ1 - μ2) * motzkinPolyP e1 f1 μ1 μ2 := by
  simp only [motzkinDet_def, motzkinM1_def, motzkinM2_def, motzkinPolyP_def]; ring

/-- Evaluation of $\mathcal{D}$ on the area-weighted Motzkin parameters:
$\mathcal{D}^{(t)} = -t^4 / 4$. -/
theorem motzkinDet_t_eq (t : ℝ) :
    motzkinDet (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t)
        (motzkinParamMu2 t) =
      -((t : ℂ) ^ 4 / 4) := by
  simp only [motzkinDet_def, motzkinM1_def, motzkinM2_def, motzkinParamE1_apply,
    motzkinParamF1_apply, motzkinParamMu1_apply, motzkinParamMu2_apply]
  ring

end Step2Determinant

section WeightZeroWitness

private lemma site_ne_one' {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

private lemma site_ne_two' {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i ≠ i + 2 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma repr_sum_apply_m {N : ℕ} [NeZero N] {β : Type*} (s : Finset β)
    (f : β → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis spin1Basis).repr (f x) α := by
  change (Finsupp.lapply α (R := ℂ)) ((piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x)) = _
  rw [map_sum, map_sum]; rfl

private lemma sum_lie_m {β A : Type*} [Ring A] (s : Finset β) (f : β → A) (y : A) :
    ⁅∑ x ∈ s, f x, y⁆ = ∑ x ∈ s, ⁅f x, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum_m {β A : Type*} [Ring A] (x : A) (s : Finset β) (f : β → A) :
    ⁅x, ∑ y ∈ s, f y⁆ = ∑ y ∈ s, ⁅x, f y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_lie_of_comm {A : Type*} [Ring A] {x y z : A} (hxz : x * z = z * x) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ := by
  have h1 : x * (z * y) = z * (x * y) := by rw [← mul_assoc, hxz, mul_assoc]
  have h2 : (y * z) * x = (y * x) * z := by rw [mul_assoc, ← hxz, ← mul_assoc]
  simp only [Ring.lie_def, mul_sub, sub_mul, h1, h2]; noncomm_ring

private def totalStringWeight {N : ℕ} [NeZero N] (α : ZMod N → Option Spin1Tag) : ℤ :=
  ∑ i : ZMod N, optionWeight (α i)

private lemma commutator_totalSz_piKroneckerBasis {N : ℕ} [NeZero N]
    (α : ZMod N → Option Spin1Tag) :
    ⁅totalSz N, piKroneckerBasis spin1Basis α⁆ =
      (totalStringWeight α : ℂ) • piKroneckerBasis spin1Basis α := by
  have hsite : ∀ i : ZMod N,
      ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opE0, piKroneckerBasis spin1Basis α⁆ =
        (optionWeight (α i) : ℂ) • piKroneckerBasis spin1Basis α := fun i ↦ by
    let f : ZMod N → Matrix (Fin 3) (Fin 3) ℂ := fun j ↦ spin1Basis (α j)
    have hL : Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opE0 * Matrix.piKronecker f =
        Matrix.piKronecker (Function.update f i (opE0 * spin1Basis (α i))) := by
      rw [subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul]
      congr 1; funext j; by_cases h : j = i <;> simp [f, h]
    have hR : Matrix.piKronecker f * Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opE0 =
        Matrix.piKronecker (Function.update f i (spin1Basis (α i) * opE0)) := by
      rw [subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul]
      congr 1; funext j; by_cases h : j = i <;> simp [f, h]
    have hneg : -Matrix.piKronecker (Function.update f i (spin1Basis (α i) * opE0)) =
        Matrix.piKronecker (Function.update f i (-(spin1Basis (α i) * opE0))) := by
      simpa using (piKronecker_update_smul f i (-1 : ℂ) (spin1Basis (α i) * opE0)).symm
    rw [piKroneckerBasis_apply, show (fun j ↦ spin1Basis (α j)) = f from rfl, Ring.lie_def,
      hL, hR, sub_eq_add_neg, hneg, ← piKronecker_update_add, ← sub_eq_add_neg,
      ← Ring.lie_def, commutator_opE0_spin1Basis, piKronecker_update_smul,
      Function.update_eq_self]
  rw [totalSz_def, sum_lie_m]
  simp_rw [hsite, ← Finset.sum_smul, ← Int.cast_sum, totalStringWeight]

private lemma repr_commutator_totalSz {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr ⁅totalSz N, M⁆ α =
      (totalStringWeight α : ℂ) * (piKroneckerBasis spin1Basis).repr M α := by
  conv_lhs => rw [← (piKroneckerBasis spin1Basis).sum_repr M]
  rw [lie_sum_m, repr_sum_apply_m]
  simp_rw [lie_smul, commutator_totalSz_piKroneckerBasis, smul_smul, map_smul,
    Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single α (fun β _ hβ ↦ by rw [Finsupp.single_eq_of_ne hβ.symm, mul_zero])
    (by simp)]
  simp [mul_comm]

private noncomputable def weightZeroProj {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  ∑ α : ZMod N → Option Spin1Tag,
    (if totalStringWeight α = 0 then (piKroneckerBasis spin1Basis).repr M α else 0) •
      piKroneckerBasis spin1Basis α

private lemma repr_weightZeroProj {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (weightZeroProj M) α =
      if totalStringWeight α = 0 then (piKroneckerBasis spin1Basis).repr M α else 0 := by
  rw [weightZeroProj, repr_sum_apply_m, Finset.sum_eq_single α (fun β _ hβ ↦ by
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hβ.symm, smul_zero]) (by simp)]
  split_ifs <;> simp

private lemma weightZeroProj_eq_self_of_comm {N : ℕ} [NeZero N]
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (h : ⁅totalSz N, X⁆ = 0) :
    weightZeroProj X = X := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α
  rw [repr_weightZeroProj]; split_ifs with hw
  · rfl
  · have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M α) h
    rw [repr_commutator_totalSz, map_zero, Finsupp.zero_apply] at hr
    exact ((mul_eq_zero.mp hr).resolve_left (Int.cast_ne_zero.mpr hw)).symm

private lemma commutator_totalSz_weightZeroProj {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ⁅totalSz N, weightZeroProj M⁆ = 0 := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α
  rw [repr_commutator_totalSz, repr_weightZeroProj, map_zero, Finsupp.zero_apply]
  split_ifs with hw <;> simp [hw]

private lemma weightZeroProj_commutator {N : ℕ} [NeZero N]
    {H : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hH : ⁅totalSz N, H⁆ = 0)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ⁅weightZeroProj M, H⁆ = weightZeroProj ⁅M, H⁆ := by
  have hszH : totalSz N * H = H * totalSz N := sub_eq_zero.mp hH
  have hcomm_wz : ⁅totalSz N, ⁅weightZeroProj M, H⁆⁆ = 0 := by
    rw [lie_lie_of_comm hszH, commutator_totalSz_weightZeroProj, zero_lie]
  have hdecomp : M - weightZeroProj M = ∑ β : ZMod N → Option Spin1Tag,
      (if totalStringWeight β = 0 then 0 else (piKroneckerBasis spin1Basis).repr M β) •
        piKroneckerBasis spin1Basis β := by
    apply (piKroneckerBasis spin1Basis).repr.injective; ext α
    rw [map_sub, Finsupp.sub_apply, repr_weightZeroProj, repr_sum_apply_m,
      Finset.sum_eq_single α (fun β _ hβ ↦ by
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hβ.symm, smul_zero]) (by simp)]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]; split_ifs <;> ring
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_weightZeroProj]
  by_cases hw : totalStringWeight α = 0
  · simp only [hw, ↓reduceIte]
    have hrem : (piKroneckerBasis spin1Basis).repr ⁅M - weightZeroProj M, H⁆ α = 0 := by
      rw [hdecomp, sum_lie_m, repr_sum_apply_m]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hwβ : totalStringWeight β = 0
      · simp [hwβ]
      · simp only [hwβ, ↓reduceIte]
        have hjac : ⁅totalSz N, ⁅piKroneckerBasis spin1Basis β, H⁆⁆ =
            (totalStringWeight β : ℂ) • ⁅piKroneckerBasis spin1Basis β, H⁆ := by
          rw [lie_lie_of_comm hszH, commutator_totalSz_piKroneckerBasis, smul_lie]
        have hr := congrArg (fun X ↦ (piKroneckerBasis spin1Basis).repr X α) hjac
        rw [repr_commutator_totalSz, hw, Int.cast_zero, zero_mul, map_smul, Finsupp.smul_apply,
          smul_eq_mul] at hr
        rw [(mul_eq_zero.mp hr.symm).resolve_left (Int.cast_ne_zero.mpr hwβ), mul_zero]
    have hr := congrArg (fun X ↦ (piKroneckerBasis spin1Basis).repr X α)
      (sub_lie M (weightZeroProj M) H).symm
    rw [map_sub, Finsupp.sub_apply, hrem] at hr; exact (sub_eq_zero.mp hr).symm
  · simp only [hw, ↓reduceIte]
    have hr := congrArg (fun X ↦ (piKroneckerBasis spin1Basis).repr X α) hcomm_wz
    rw [repr_commutator_totalSz, map_zero, Finsupp.zero_apply] at hr
    exact (mul_eq_zero.mp hr).resolve_left (Int.cast_ne_zero.mpr hw)

private lemma opLen_weightZeroProj_le {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    opLen spin1Basis (weightZeroProj M) ≤ opLen spin1Basis M := by
  rw [opLen_le_iff]; intro α hnz; rw [repr_weightZeroProj] at hnz
  split_ifs at hnz with hw
  · exact (opLen_le_iff spin1Basis M _).mp le_rfl α hnz
  · exact absurd rfl hnz

private lemma weightZeroProj_strictlyLocalProj {N : ℕ} [NeZero N] (k : ℕ)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    strictlyLocalProj spin1Basis k (weightZeroProj M) =
      weightZeroProj (strictlyLocalProj spin1Basis k M) := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α
  by_cases h : stringLen α = k <;>
    simp [repr_strictlyLocalProj_of_eq, repr_strictlyLocalProj_of_ne, h, repr_weightZeroProj]

private lemma weightZeroProj_conjTranspose {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    (weightZeroProj M)ᴴ = weightZeroProj (Mᴴ) := by
  have hadj : ∀ α : ZMod N → Option Spin1Tag,
      totalStringWeight (Option.map Spin1Tag.adj ∘ α) = -totalStringWeight α := fun α ↦ by
    have h1 : ∀ x : Option Spin1Tag, optionWeight (Option.map Spin1Tag.adj x) = -optionWeight x :=
      fun x ↦ by rcases x with _ | a <;> simp
    simp only [totalStringWeight, Function.comp_apply, h1, Finset.sum_neg_distrib]
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α
  rw [repr_spin1Basis_conjTranspose, repr_weightZeroProj, repr_weightZeroProj,
    repr_spin1Basis_conjTranspose, hadj]
  by_cases hw : totalStringWeight α = 0 <;> simp [hw]

private lemma weightZeroProj_translateOp {N : ℕ} [NeZero N] (r : ZMod N)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    translateOp r (weightZeroProj M) = weightZeroProj (translateOp r M) := by
  have hsh : ∀ α : ZMod N → Option Spin1Tag,
      totalStringWeight (fun j ↦ α (j + r)) = totalStringWeight α := fun α ↦
    Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α
  rw [repr_spin1Basis_translateOp, repr_weightZeroProj, repr_weightZeroProj,
    repr_spin1Basis_translateOp, hsh]

private lemma stringLen_optionAdj' {N : ℕ} [NeZero N] (α : ZMod N → Option Spin1Tag) :
    stringLen (Option.map Spin1Tag.adj ∘ α) = stringLen α := by
  have hs : stringSupport (Option.map Spin1Tag.adj ∘ α) = stringSupport α := by
    ext k; rcases h : α k with _ | a <;> simp [h]
  apply le_antisymm <;> rw [stringLen_le_iff]
  · obtain ⟨i, hi⟩ := (stringLen_le_iff α _).mp le_rfl; exact ⟨i, hs ▸ hi⟩
  · obtain ⟨i, hi⟩ := (stringLen_le_iff (Option.map Spin1Tag.adj ∘ α) _).mp le_rfl
    exact ⟨i, hs ▸ hi⟩

private lemma opLen_conjTranspose_le' {N : ℕ} [NeZero N] {k : ℕ}
    {M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hM : opLen spin1Basis M ≤ k) :
    opLen spin1Basis (Mᴴ) ≤ k := by
  rw [opLen_le_iff]; intro α hnz; rw [repr_spin1Basis_conjTranspose, star_ne_zero] at hnz
  exact (stringLen_optionAdj' α) ▸ (opLen_le_iff spin1Basis M _).mp hM _ hnz

private lemma strictlyLocalProj_conjTranspose' {N : ℕ} [NeZero N] (k : ℕ)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    (strictlyLocalProj spin1Basis k M)ᴴ = strictlyLocalProj spin1Basis k (Mᴴ) := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_spin1Basis_conjTranspose]
  by_cases h : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq _ _ _ ((stringLen_optionAdj' α).trans h),
      repr_strictlyLocalProj_of_eq _ _ _ h, repr_spin1Basis_conjTranspose]
  · rw [repr_strictlyLocalProj_of_ne _ _ _ (fun hc ↦ h ((stringLen_optionAdj' α).symm.trans hc)),
      repr_strictlyLocalProj_of_ne _ _ _ h, star_zero]

private lemma stringLen_shift' {N : ℕ} [NeZero N] (r : ZMod N) (α : ZMod N → Option Spin1Tag) :
    stringLen (fun j ↦ α (j + r)) = stringLen α := by
  have hsub : ∀ (r : ZMod N) (β : ZMod N → Option Spin1Tag),
      stringLen (fun j ↦ β (j + r)) ≤ stringLen β := fun r β ↦ by
    obtain ⟨i, hi⟩ := (stringLen_le_iff β _).mp le_rfl
    refine (stringLen_le_iff _ _).mpr ⟨i - r, fun j hj ↦ ?_⟩
    obtain ⟨m, hm, hmr⟩ := mem_periodicArc_iff.mp
      (hi ((mem_stringSupport_iff β (j + r)).mpr ((mem_stringSupport_iff _ j).mp hj)))
    exact mem_periodicArc_iff.mpr ⟨m, hm, by linear_combination hmr⟩
  exact le_antisymm (hsub r α) (by simpa using hsub (-r) (fun j ↦ α (j + r)))

private lemma strictlyLocalProj_translateOp' {N : ℕ} [NeZero N] (r : ZMod N) (k : ℕ)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    translateOp r (strictlyLocalProj spin1Basis k M) =
      strictlyLocalProj spin1Basis k (translateOp r M) := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_spin1Basis_translateOp]
  by_cases h : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq _ _ _ ((stringLen_shift' r α).trans h),
      repr_strictlyLocalProj_of_eq _ _ _ h, repr_spin1Basis_translateOp]
  · rw [repr_strictlyLocalProj_of_ne _ _ _ (fun hc ↦ h ((stringLen_shift' r α).symm.trans hc)),
      repr_strictlyLocalProj_of_ne _ _ _ h]

private lemma translateOp_conjTranspose' {N : ℕ} (r : ZMod N)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    (translateOp r M)ᴴ = translateOp r (Mᴴ) := by
  ext x y; simp [translateOp_def, Matrix.conjTranspose_apply]

private lemma translateOp_translateOp' {N : ℕ} (r₁ r₂ : ZMod N)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    translateOp r₁ (translateOp r₂ M) = translateOp (r₁ + r₂) M := by
  ext x y; simp only [translateOp_def, Matrix.submatrix_apply]
  congr 1 <;> funext j <;> congr 1 <;> ring

private lemma opLen_univ_sum_le' {N : ℕ} [NeZero N] {k : ℕ}
    (f : ZMod N → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)
    (hf : ∀ r : ZMod N, opLen spin1Basis (f r) ≤ k) :
    opLen spin1Basis (∑ r : ZMod N, f r) ≤ k := by
  rw [opLen_le_iff]; intro α hnz; rw [repr_sum_apply_m] at hnz
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  exact (opLen_le_iff _ _ _).mp (hf r) α hr

private lemma motzkin_canonical_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) {t : ℝ} (ht : t ≠ 0)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ : spin1Len N Q = 3)
    (hQH : spin1Len N ⁅Q, motzkinHamiltonian N t⁆ ≤ 2) :
    ∃ Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      Q'ᴴ = -Q' ∧ (∀ r : ZMod N, translateOp r Q' = Q') ∧
      (∀ α, totalStringWeight α ≠ 0 → (piKroneckerBasis spin1Basis).repr Q' α = 0) ∧
      opLen spin1Basis Q' ≤ 3 ∧
      strictlyLocalProj spin1Basis 3 Q' = iteratedDoublingSum (motzkinH2 N t) 3 ∧
      spin1Len N ⁅Q', motzkinHamiltonian N t⁆ ≤ 2 := by
  have h2 : 2 ≤ N := by omega
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Hsum := ∑ j : ZMod N, (motzkinH2 N t j + motzkinH1 N t j)
  have hH2 := motzkinH2_mem_strictlyLocalAtSubmodule h2 t
  have hH1 := motzkinH1_mem_supportSubmodule (N := N) t
  rw [spin1Len_def] at hQ hQH
  obtain ⟨hQle, hproj_ne⟩ :=
    (opLen_eq_iff_le_and_strictlyLocalProj_ne_zero spin1Basis (by omega) Q).mp hQ
  have hproj_comm : opLen spin1Basis ⁅strictlyLocalProj spin1Basis 3 Q, Hsum⁆ ≤ 3 := by
    have hrem : opLen spin1Basis ⁅Q - strictlyLocalProj spin1Basis 3 Q, Hsum⁆ ≤ 3 := by
      simpa [Hsum] using opLen_commutator_le_succ spin1Basis spin1Basis_none hH2 hH1
        (opLen_sub_strictlyLocalProj_le spin1Basis hQle)
    have hQH' : opLen spin1Basis ⁅Q, Hsum⁆ ≤ 2 := by
      simpa [Hsum, commutator_motzkinHamiltonian_eq h2 t Q] using hQH
    rw [show ⁅strictlyLocalProj spin1Basis 3 Q, Hsum⁆ = ⁅Q, Hsum⁆ +
        (-1 : ℂ) • ⁅Q - strictlyLocalProj spin1Basis 3 Q, Hsum⁆ by
      rw [sub_lie, neg_one_smul]; abel]
    exact (opLen_add_le spin1Basis _ _).trans
      (max_le (hQH'.trans (by omega)) ((opLen_smul_le spin1Basis _ _).trans hrem))
  obtain ⟨c, hc_proj⟩ := eq_smul_iteratedDoublingSum_of_mem_commutatorBounded spin1Basis
    spin1Basis_none spin1Basis_trace_some hH2 hH1 (isLocallyCommutatorInjective_motzkinH2 h2 ht)
    (fun X hX ↦ motzkin_commutatorBoundedSubmodule_two (by omega) ht
      (by simpa [mem_commutatorBoundedSubmodule_iff, commutator_motzkinHamiltonian_eq h2 t]
        using hX))
    (m := 3) (by omega) hN ((mem_commutatorBoundedSubmodule_iff spin1Basis Hsum 3 _).mpr
      ⟨strictlyLocalProj_mem spin1Basis 3 Q, hproj_comm⟩)
  have hc : c ≠ 0 := fun h0 ↦ hproj_ne (by simpa [h0] using hc_proj)
  let X3 := iteratedDoublingSum (motzkinH2 N t) 3
  have hX3_herm : X3ᴴ = -X3 := by
    rw [show X3 = iteratedDoublingSum (motzkinH2 N t) 3 from rfl, iteratedDoublingSum_def,
      Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two]
    simp only [Nat.reduceSub, Nat.cast_one, Ring.lie_def, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, motzkinH2_conjTranspose h2]; abel
  have hX3_trans : ∀ r : ZMod N, translateOp r X3 = X3 := fun r ↦ by
    rw [show X3 = iteratedDoublingSum (motzkinH2 N t) 3 from rfl, iteratedDoublingSum_def,
      ← translateAlgEquiv_apply N, map_sum]
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun i ↦ ?_
    change (translateAlgEquiv N r) (iteratedDoublingAt (motzkinH2 N t) 3 i) =
      iteratedDoublingAt (motzkinH2 N t) 3 (i + r)
    rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two,
      iteratedDoublingAt_succ _ (by omega) (i + r), iteratedDoublingAt_two]
    simp only [Nat.reduceSub, Nat.cast_one, Ring.lie_def]
    simp_rw [map_sub, map_mul, translateAlgEquiv_apply N, translateOp_motzkinH2,
      show i + 1 + r = i + r + 1 by ring]
  have hX3_sz : ⁅totalSz N, X3⁆ = 0 := by
    rw [show X3 = iteratedDoublingSum (motzkinH2 N t) 3 from rfl, iteratedDoublingSum_def,
      lie_sum_m]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two]
    simp only [Nat.reduceSub, Nat.cast_one]
    rw [lie_lie_of_comm (sub_eq_zero.mp (commutator_totalSz_motzkinH2 N t (i + 1))),
      commutator_totalSz_motzkinH2, zero_lie]
  have hH_herm : (motzkinHamiltonian N t)ᴴ = motzkinHamiltonian N t := by
    rw [motzkinHamiltonian_def, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ motzkinLocal_conjTranspose h2 t i
  let Q₁ := c⁻¹ • Q
  have hQ₁_len : opLen spin1Basis Q₁ ≤ 3 := (opLen_smul_le spin1Basis c⁻¹ Q).trans hQle
  have hQ₁_proj : strictlyLocalProj spin1Basis 3 Q₁ = X3 := by
    rw [map_smul, hc_proj, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hQ₁_comm : opLen spin1Basis ⁅Q₁, motzkinHamiltonian N t⁆ ≤ 2 := by
    dsimp only [Q₁]; rw [smul_lie]; exact (opLen_smul_le _ _ _).trans hQH
  let Q₂ := ((1 : ℂ) / 2) • (Q₁ - Q₁ᴴ)
  have hQ₂_herm : Q₂ᴴ = -Q₂ := by
    simp only [Q₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]
    rw [← smul_neg, neg_sub]
  have hQ₂_len : opLen spin1Basis Q₂ ≤ 3 := by
    refine (opLen_smul_le _ _ _).trans ?_
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Q₁ᴴ)]
    exact (opLen_add_le _ _ _).trans
      (max_le hQ₁_len ((opLen_smul_le _ _ _).trans (opLen_conjTranspose_le' hQ₁_len)))
  have hQ₂_proj : strictlyLocalProj spin1Basis 3 Q₂ = X3 := by
    rw [map_smul, map_sub, hQ₁_proj, ← strictlyLocalProj_conjTranspose', hQ₁_proj,
      hX3_herm, sub_neg_eq_add, ← two_smul ℂ X3, smul_smul]; norm_num
  have hQ₂_comm : opLen spin1Basis ⁅Q₂, motzkinHamiltonian N t⁆ ≤ 2 := by
    have hconj : ⁅Q₁ᴴ, motzkinHamiltonian N t⁆ = -⁅Q₁, motzkinHamiltonian N t⁆ᴴ := by
      conv_lhs => rw [← hH_herm]
      simp only [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, neg_sub]
    rw [show ⁅Q₂, motzkinHamiltonian N t⁆ = ((1 : ℂ) / 2) •
        (⁅Q₁, motzkinHamiltonian N t⁆ + ⁅Q₁, motzkinHamiltonian N t⁆ᴴ) by
      dsimp only [Q₂]; rw [smul_lie, sub_lie, hconj, sub_neg_eq_add]]
    exact (opLen_smul_le _ _ _).trans
      ((opLen_add_le _ _ _).trans (max_le hQ₁_comm (opLen_conjTranspose_le' hQ₁_comm)))
  let Q₃ := ((1 : ℂ) / N) • ∑ r : ZMod N, translateOp r Q₂
  have hQ₃_herm : Q₃ᴴ = -Q₃ := by
    dsimp only [Q₃]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp_rw [translateOp_conjTranspose', hQ₂_herm, ← translateAlgEquiv_apply, map_neg,
      Finset.sum_neg_distrib, smul_neg]; simp
  have hQ₃_trans : ∀ r : ZMod N, translateOp r Q₃ = Q₃ := fun r ↦ by
    rw [← translateAlgEquiv_apply, map_smul, map_sum]; congr 1
    simp only [translateAlgEquiv_apply, translateOp_translateOp']
    exact Fintype.sum_equiv (Equiv.addLeft r) _ _ fun _ ↦ rfl
  have hQ₃_len : opLen spin1Basis Q₃ ≤ 3 :=
    (opLen_smul_le _ _ _).trans (opLen_univ_sum_le' _ fun r ↦ by
      simpa [opLen_translateOp] using hQ₂_len)
  have hQ₃_proj : strictlyLocalProj spin1Basis 3 Q₃ = X3 := by
    rw [map_smul, map_sum]
    have hsum : (∑ r : ZMod N, strictlyLocalProj spin1Basis 3 (translateOp r Q₂)) =
        (N : ℂ) • X3 := by
      have : ∀ r, strictlyLocalProj spin1Basis 3 (translateOp r Q₂) = X3 := fun r ↦ by
        rw [← strictlyLocalProj_translateOp', hQ₂_proj]; exact hX3_trans r
      simp [this, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, smul_smul, one_div, inv_mul_cancel₀ hNc, one_smul]
  have hQ₃_comm : opLen spin1Basis ⁅Q₃, motzkinHamiltonian N t⁆ ≤ 2 := by
    have hce : ⁅Q₃, motzkinHamiltonian N t⁆ =
        ((1 : ℂ) / N) • ∑ r : ZMod N, translateOp r ⁅Q₂, motzkinHamiltonian N t⁆ := by
      dsimp only [Q₃]; rw [smul_lie, sum_lie_m]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_lhs => rw [← translateOp_motzkinHamiltonian N t r]
      simp only [Ring.lie_def, ← translateAlgEquiv_apply, ← map_mul, ← map_sub]
    rw [hce]; exact (opLen_smul_le _ _ _).trans (opLen_univ_sum_le' _ fun r ↦ by
      simpa [opLen_translateOp] using hQ₂_comm)
  let Q' := weightZeroProj Q₃
  refine ⟨Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Q']; rw [weightZeroProj_conjTranspose, hQ₃_herm]
    apply (piKroneckerBasis spin1Basis).repr.injective; ext α
    simp only [repr_weightZeroProj, map_neg, Finsupp.neg_apply]; split_ifs <;> simp
  · intro r; dsimp only [Q']; rw [weightZeroProj_translateOp, hQ₃_trans r]
  · intro α hα; dsimp only [Q']; rw [repr_weightZeroProj, ite_eq_right_iff]
    exact fun h0 ↦ absurd h0 hα
  · exact (opLen_weightZeroProj_le Q₃).trans hQ₃_len
  · dsimp only [Q']; rw [weightZeroProj_strictlyLocalProj, hQ₃_proj]
    exact weightZeroProj_eq_self_of_comm hX3_sz
  · dsimp only [Q']; rw [spin1Len_def,
      weightZeroProj_commutator (commutator_totalSz_motzkinHamiltonian N t) Q₃]
    exact (opLen_weightZeroProj_le _).trans hQ₃_comm

end WeightZeroWitness

section ThreeSiteReductionAndEval

private lemma periodicArc3_eq_of_subset' {N : ℕ} (hN : 6 ≤ N) {i j : ZMod N}
    (hi : i ∈ periodicArc N j 3) (hi2 : i + 2 ∈ periodicArc N j 3) : j = i := by
  obtain ⟨r₀, _, h₀⟩ := mem_periodicArc_iff.mp hi
  obtain ⟨r₂, _, h₂⟩ := mem_periodicArc_iff.mp hi2
  have heq : j + ((r₀ + 2 : ℕ) : ZMod N) = j + (r₂ : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc, h₀, h₂]
  have := periodicArc_injOn (by omega : 5 ≤ N) j (by omega : r₀ + 2 < 5) (by omega : r₂ < 5) heq
  have : r₀ = 0 := by omega
  simpa [this] using h₀

private lemma mem_tripleKey_support' {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) (z : ZMod N) :
    tripleKey i a b c z ≠ none ↔ z = i ∨ z = i + 1 ∨ z = i + 2 := by
  rw [tripleKey_apply]; split_ifs <;> simp_all

private lemma threeSite_diff_ne_three' {N : ℕ} (hN : 6 ≤ N) {i x y : ZMod N}
    (hx : x = i ∨ x = i + 1 ∨ x = i + 2) (hy : y = i ∨ y = i + 1 ∨ y = i + 2) : x + 3 ≠ y := by
  intro heq
  have harc : ∀ z, z = i ∨ z = i + 1 ∨ z = i + 2 → ∃ r : ℕ, r < 3 ∧ z = i + (r : ZMod N) :=
    fun z hz ↦ by
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨2, by omega, by simp⟩
  obtain ⟨r, _, hxr⟩ := harc x hx; obtain ⟨s, _, hys⟩ := harc y hy
  have heq' : i + ((r + 3 : ℕ) : ZMod N) = i + (s : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc, ← hxr, ← hys, heq]
  have := periodicArc_injOn hN i (by omega : r + 3 < 6) (by omega : s < 6) heq'
  omega

private lemma repr_tripleKey_eq_zero_of_mem_supportSubmodule {N : ℕ} [NeZero N] (hN : 6 ≤ N)
    {i j : ZMod N} (hji : j ≠ i) (a b c : Spin1Tag)
    {M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hM : M ∈ supportSubmodule spin1Basis (periodicArc N j 3)) :
    (piKroneckerBasis spin1Basis).repr M (tripleKey i a b c) = 0 := by
  by_contra hnz
  have hsub := (mem_supportSubmodule_iff ..).mp hM (tripleKey i a b c) hnz
  exact hji (periodicArc3_eq_of_subset' hN
    (hsub ((mem_stringSupport_iff _ _).mpr ((mem_tripleKey_support' i a b c i).mpr (Or.inl rfl))))
    (hsub ((mem_stringSupport_iff _ _).mpr
      ((mem_tripleKey_support' i a b c _).mpr (Or.inr (Or.inr rfl))))))

private lemma repr_G3_motzkinH2_eq_zero_of_ne {N : ℕ} [NeZero N] (hN : 6 ≤ N) (t : ℝ)
    (i j k : ZMod N) (a b c : Spin1Tag) (hkeep : ¬ (j = i ∧ (k = i ∨ k = i + 1))) :
    (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (motzkinH2 N t) 3 j, motzkinH2 N t k⁆ (tripleKey i a b c) = 0 := by
  have hH2 := motzkinH2_mem_strictlyLocalAtSubmodule (by omega : 2 ≤ N) t
  have hG3 : ∀ m, iteratedDoublingAt (motzkinH2 N t) 3 m ∈
      strictlyLocalAtSubmodule spin1Basis 3 m :=
    iteratedDoublingAt_mem_strictlyLocalAt spin1Basis spin1Basis_none spin1Basis_trace_some
      hH2 (by omega) (by omega)
  have hG3s : ∀ m, iteratedDoublingAt (motzkinH2 N t) 3 m ∈
      supportSubmodule spin1Basis (periodicArc N m 3) :=
    fun m ↦ strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 m (hG3 m)
  by_cases hk : k = j ∨ k = j + 1
  · have hmem : ⁅iteratedDoublingAt (motzkinH2 N t) 3 j, motzkinH2 N t k⁆ ∈
        supportSubmodule spin1Basis (periodicArc N j 3) := by
      refine supportSubmodule_mono spin1Basis (Finset.union_subset (Finset.Subset.refl _) ?_)
        (commutator_mem_supportSubmodule_union spin1Basis spin1Basis_none (hG3s j)
          (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 2 k (hH2 k)))
      intro z hz; obtain ⟨r, _, hrz⟩ := mem_periodicArc_iff.mp hz
      rcases hk with rfl | rfl
      · exact mem_periodicArc_iff.mpr ⟨r, by omega, hrz⟩
      · exact mem_periodicArc_iff.mpr
          ⟨1 + r, by omega, by rw [Nat.cast_add, Nat.cast_one]; linear_combination hrz⟩
    by_cases hji : j = i
    · subst hji; exact absurd ⟨rfl, hk⟩ hkeep
    · exact repr_tripleKey_eq_zero_of_mem_supportSubmodule hN hji a b c hmem
  · push Not at hk; by_contra hnz
    by_cases hjm1 : k = j - 1
    · subst hjm1
      have hG3' : iteratedDoublingAt (motzkinH2 N t) 3 ((j - 1) + 1) ∈
          strictlyLocalAtSubmodule spin1Basis 3 ((j - 1) + 1) := by
        rw [sub_add_cancel]; exact hG3 j
      have hmem := commutator_mem_strictlyLocalAt_of_left_overlap spin1Basis spin1Basis_none
        spin1Basis_trace_some (l := 3) (by omega) hN (i := j - 1) hG3' (hH2 (j - 1))
      rw [sub_add_cancel] at hmem
      have hst := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hmem _ hnz)
      exact threeSite_diff_ne_three' hN ((mem_tripleKey_support' i a b c (j - 1)).mp hst.2.2.1)
        ((mem_tripleKey_support' i a b c _).mp hst.2.2.2) (by simp)
    · by_cases hjp2 : k = j + 2
      · subst hjp2
        have hmem := commutator_mem_strictlyLocalAt_of_right_overlap spin1Basis spin1Basis_none
          spin1Basis_trace_some (l := 3) (by omega) hN (i := j)
          (hG3 j) (by simpa [add_assoc, one_add_one_eq_two] using hH2 (j + 2))
        have hst := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hmem _ hnz)
        exact threeSite_diff_ne_three' hN ((mem_tripleKey_support' i a b c j).mp hst.2.2.1)
          ((mem_tripleKey_support' i a b c _).mp hst.2.2.2) (by simp)
      · have hdisj : Disjoint (periodicArc N j 3) (periodicArc N k 2) := by
          rw [Finset.disjoint_left]; intro z hzj hzk
          obtain ⟨r, _, hrz⟩ := mem_periodicArc_iff.mp hzj
          obtain ⟨s, _, hsz⟩ := mem_periodicArc_iff.mp hzk
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
            simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at hrz hsz
          · exact hk.1 (by linear_combination hsz - hrz)
          · exact hjm1 (by linear_combination hsz - hrz)
          · exact hk.2 (by linear_combination hsz - hrz)
          · exact hk.1 (by linear_combination hsz - hrz)
          · exact hjp2 (by linear_combination hsz - hrz)
          · exact hk.2 (by linear_combination hsz - hrz)
        exact hnz (by rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint spin1Basis
          spin1Basis_none hdisj (hG3s j) (strictlyLocalAtSubmodule_le_supportSubmodule
            spin1Basis 2 k (hH2 k)), map_zero, Finsupp.zero_apply])

private lemma sum_eq_add_two' {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) (f : ZMod N → ℂ)
    (hf : ∀ k, k ≠ i → k ≠ i + 1 → f k = 0) : ∑ k : ZMod N, f k = f i + f (i + 1) := by
  have h01 := site_ne_one' hN i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun k hk ↦ hf k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)), add_zero]

private lemma sum_eq_add_three' {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : ZMod N) (f : ZMod N → ℂ)
    (hf : ∀ k, k ≠ i → k ≠ i + 1 → k ≠ i + 2 → f k = 0) :
    ∑ k : ZMod N, f k = f i + f (i + 1) + f (i + 2) := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' hN i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩),
    Finset.sum_eq_zero (fun k hk ↦ hf k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hk))) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)), add_zero]; ring

private lemma motzkin_threeSite_comm_eq_zero {N : ℕ} [NeZero N] (hN : 6 ≤ N) (t : ℝ)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ_len : opLen spin1Basis Q ≤ 3)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = iteratedDoublingSum (motzkinH2 N t) 3)
    (hQ_comm : spin1Len N ⁅Q, motzkinHamiltonian N t⁆ ≤ 2) (i : ZMod N) (a b c : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr
      (⁅iteratedDoublingAt (motzkinH2 N t) 3 i,
          motzkinH2 N t i + motzkinH2 N t (i + 1) +
            motzkinH1 N t i + motzkinH1 N t (i + 1) + motzkinH1 N t (i + 2)⁆ +
        ⁅localPartAt spin1Basis 2 i (strictlyLocalProj spin1Basis 2 Q), motzkinH2 N t (i + 1)⁆ +
        ⁅localPartAt spin1Basis 2 (i + 1) (strictlyLocalProj spin1Basis 2 Q), motzkinH2 N t i⁆)
      (tripleKey i a b c) = 0 := by
  have h2 : 2 ≤ N := by omega
  have hH2 := motzkinH2_mem_strictlyLocalAtSubmodule h2 t
  have hH1 := motzkinH1_mem_supportSubmodule (N := N) t
  let Hsum := ∑ j : ZMod N, (motzkinH2 N t j + motzkinH1 N t j)
  let X3 := strictlyLocalProj spin1Basis 3 Q
  let X2 := strictlyLocalProj spin1Basis 2 Q
  let R1 := Q - X3 - X2
  have hR1_len : opLen spin1Basis R1 ≤ 1 := by
    rw [opLen_le_iff]; intro α hnz
    have hqle := (opLen_le_iff spin1Basis Q 3).mp hQ_len α
    have hne : stringLen α ≠ 2 ∧ stringLen α ≠ 3 ∧ (piKroneckerBasis spin1Basis).repr Q α ≠ 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · simp [R1, X3, X2, repr_strictlyLocalProj_of_eq _ _ _ h,
          repr_strictlyLocalProj_of_ne _ _ _ (by omega : stringLen α ≠ 3)] at hnz
      · simp [R1, X3, X2, repr_strictlyLocalProj_of_eq _ _ _ h,
          repr_strictlyLocalProj_of_ne _ _ _ (by omega : stringLen α ≠ 2)] at hnz
      · apply hnz; simp only [R1, X3, X2, map_sub, Finsupp.sub_apply]
        by_cases h2'' : stringLen α = 2 <;> by_cases h3'' : stringLen α = 3 <;>
          simp [h, repr_strictlyLocalProj_of_eq, repr_strictlyLocalProj_of_ne, h2'', h3'']
    have := hqle hne.2.2; omega
  have hproj3_eq : strictlyLocalProj spin1Basis 3 ⁅X3 + X2, Hsum⁆ = 0 := by
    have hcomm_Q : strictlyLocalProj spin1Basis 3 ⁅Q, Hsum⁆ = 0 :=
      strictlyLocalProj_eq_zero_of_opLen_lt spin1Basis
        (Nat.lt_succ_of_le (by simpa [Hsum, spin1Len_def, commutator_motzkinHamiltonian_eq h2 t]
          using hQ_comm))
    have hcomm_R1 : strictlyLocalProj spin1Basis 3 ⁅R1, Hsum⁆ = 0 :=
      strictlyLocalProj_eq_zero_of_opLen_lt spin1Basis
        ((opLen_commutator_le_succ spin1Basis spin1Basis_none hH2 hH1 hR1_len).trans_lt
          (by omega))
    rw [show Q = X3 + X2 + R1 by simp [R1], add_lie, map_add, hcomm_R1, add_zero] at hcomm_Q
    exact hcomm_Q
  have hstr_len : stringLen (tripleKey i a b c) = 3 := by
    refine IsStringAt.stringLen_eq (k := 3) (i := i) ?_ (by omega)
    have h02 := (site_ne_two' (by omega) i).symm
    have h12 : i + 2 ≠ i + 1 := fun h ↦ (site_ne_one' h2 i).symm (by linear_combination h)
    refine (isStringAt_def ..).mpr ⟨by omega, fun z hz ↦ ?_, by simp [tripleKey_apply],
      by simp [tripleKey_apply, h02, h12]⟩
    rw [mem_stringSupport_iff, mem_tripleKey_support'] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩
    · exact mem_periodicArc_iff.mpr ⟨1, by omega, by simp⟩
    · exact mem_periodicArc_iff.mpr ⟨2, by omega, by simp⟩
  have hrepr_zero : (piKroneckerBasis spin1Basis).repr ⁅X3, Hsum⁆ (tripleKey i a b c) +
      (piKroneckerBasis spin1Basis).repr (strictlyLocalProj spin1Basis 3 ⁅X2, Hsum⁆)
        (tripleKey i a b c) = 0 := by
    have h0 := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (tripleKey i a b c))
      hproj3_eq
    rw [add_lie, map_add, map_add, Finsupp.add_apply,
      repr_strictlyLocalProj_of_eq _ _ _ hstr_len] at h0; simpa using h0
  have hG3s : ∀ m, iteratedDoublingAt (motzkinH2 N t) 3 m ∈
      supportSubmodule spin1Basis (periodicArc N m 3) := fun m ↦
    strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 m
      (iteratedDoublingAt_mem_strictlyLocalAt spin1Basis spin1Basis_none spin1Basis_trace_some
        hH2 (by omega) (by omega) m)
  have hH1_zero : ∀ j k : ZMod N, ¬ (j = i ∧ k ∈ periodicArc N i 3) →
      (piKroneckerBasis spin1Basis).repr
        ⁅iteratedDoublingAt (motzkinH2 N t) 3 j, motzkinH1 N t k⁆ (tripleKey i a b c) = 0 := by
    intro j k hk
    by_cases hkj : k ∈ periodicArc N j 3
    · exact repr_tripleKey_eq_zero_of_mem_supportSubmodule hN (fun h ↦ hk ⟨h, h ▸ hkj⟩) a b c
        (supportSubmodule_mono spin1Basis
          (Finset.union_subset (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hkj))
          (commutator_mem_supportSubmodule_union spin1Basis spin1Basis_none (hG3s j) (hH1 k)))
    · rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint spin1Basis spin1Basis_none
        (Finset.disjoint_singleton_right.mpr hkj) (hG3s j) (hH1 k), map_zero, Finsupp.zero_apply]
  have hX3_part : (piKroneckerBasis spin1Basis).repr ⁅X3, Hsum⁆ (tripleKey i a b c) =
      (piKroneckerBasis spin1Basis).repr ⁅iteratedDoublingAt (motzkinH2 N t) 3 i,
        motzkinH2 N t i + motzkinH2 N t (i + 1) +
          motzkinH1 N t i + motzkinH1 N t (i + 1) + motzkinH1 N t (i + 2)⁆
        (tripleKey i a b c) := by
    rw [show X3 = ∑ j, iteratedDoublingAt (motzkinH2 N t) 3 j by
        rw [← iteratedDoublingSum_def]; exact hQ_proj, sum_lie_m, repr_sum_apply_m,
      Finset.sum_eq_single i]
    · rw [show Hsum = ∑ k, (motzkinH2 N t k + motzkinH1 N t k) from rfl, lie_sum_m,
        repr_sum_apply_m]
      simp_rw [lie_add, map_add, Finsupp.add_apply, Finset.sum_add_distrib]
      rw [sum_eq_add_two' h2 i _ (fun k h0 h1 ↦
          repr_G3_motzkinH2_eq_zero_of_ne hN t i i k a b c fun ⟨_, hk⟩ ↦ by
            rcases hk with rfl | rfl <;> contradiction),
        sum_eq_add_three' (by omega) i _ (fun k h0 h1 h2' ↦ hH1_zero i k fun ⟨_, hm⟩ ↦ by
          obtain ⟨r, hr, hrk⟩ := mem_periodicArc_iff.mp hm
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at hrk <;>
            [exact h0 hrk.symm; exact h1 hrk.symm; exact h2' hrk.symm])]
      ring
    · intro j _ hji
      rw [show Hsum = ∑ k, (motzkinH2 N t k + motzkinH1 N t k) from rfl, lie_sum_m,
        repr_sum_apply_m]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [lie_add, map_add, Finsupp.add_apply,
          repr_G3_motzkinH2_eq_zero_of_ne hN t i j k a b c (fun ⟨h, _⟩ ↦ hji h),
          hH1_zero j k (fun ⟨h, _⟩ ↦ hji h), add_zero]
    · simp
  have hX2_part : (piKroneckerBasis spin1Basis).repr
      (strictlyLocalProj spin1Basis 3 ⁅X2, Hsum⁆) (tripleKey i a b c) =
      (piKroneckerBasis spin1Basis).repr
        (⁅localPartAt spin1Basis 2 i X2, motzkinH2 N t (i + 1)⁆ +
          ⁅localPartAt spin1Basis 2 (i + 1) X2, motzkinH2 N t i⁆) (tripleKey i a b c) := by
    rw [show Hsum = ∑ k, (motzkinH2 N t k + motzkinH1 N t k) from rfl,
      strictlyLocalProj_commutator_eq spin1Basis spin1Basis_none spin1Basis_trace_some hH2 hH1
        (l := 2) (by omega) (by omega) (strictlyLocalProj_mem spin1Basis 2 Q), repr_sum_apply_m]
    simp only [Nat.reduceSub, Nat.cast_one]; rw [Finset.sum_eq_single i]
    · intro j _ hji
      exact repr_tripleKey_eq_zero_of_mem_supportSubmodule hN hji a b c (Submodule.add_mem _
        (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 j
          (commutator_mem_strictlyLocalAt_of_right_overlap spin1Basis spin1Basis_none
            spin1Basis_trace_some (l := 2) (by omega) (by omega)
            (localPartAt_mem spin1Basis 2 j X2) (by simpa using hH2 (j + 1))))
        (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 j
          (commutator_mem_strictlyLocalAt_of_left_overlap spin1Basis spin1Basis_none
            spin1Basis_trace_some (l := 2) (by omega) (by omega)
            (localPartAt_mem spin1Basis 2 (j + 1) X2) (hH2 j))))
    · simp
  simp only [map_add, Finsupp.add_apply] at hX2_part ⊢; dsimp only [X2] at hX2_part
  rw [← hX3_part, add_assoc, ← hX2_part]; exact hrepr_zero

private def sTagInt' : Spin1Tag → Fin 3 → Fin 3 → ℤ
  | .ep1, 0, 1 => 1 | .ep1, 1, 2 => 1 | .e0, 0, 0 => 1 | .e0, 2, 2 => -1
  | .em1, 1, 0 => 1 | .em1, 2, 1 => 1 | .fp2, 0, 2 => 1 | .fp1, 0, 1 => 1 | .fp1, 1, 2 => -1
  | .f0, 0, 0 => 1 | .f0, 1, 1 => -2 | .f0, 2, 2 => 1 | .fm1, 1, 0 => 1 | .fm1, 2, 1 => -1
  | .fm2, 2, 0 => 1 | _, _, _ => 0

private lemma sTagInt_eq' (a : Spin1Tag) (i j : Fin 3) :
    spin1TagMatrix a i j = (sTagInt' a i j : ℂ) := by
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [sTagInt', opEp1_def, opE0_def, opEm1_def, opFp2_def, opFp1_def, opF0_def, opFm1_def,
      opFm2_def]

private def mulCoord6' (a b c : Spin1Tag) : ℤ :=
  let m (i j : Fin 3) : ℤ :=
    sTagInt' a i 0 * sTagInt' b 0 j + sTagInt' a i 1 * sTagInt' b 1 j +
      sTagInt' a i 2 * sTagInt' b 2 j
  match c with
  | .ep1 => 3 * (m 0 1 + m 1 2) | .e0 => 3 * (m 0 0 - m 2 2) | .em1 => 3 * (m 1 0 + m 2 1)
  | .fp2 => 6 * m 0 2 | .fp1 => 3 * (m 0 1 - m 1 2) | .f0 => m 0 0 - 2 * m 1 1 + m 2 2
  | .fm1 => 3 * (m 1 0 - m 2 1) | .fm2 => 6 * m 2 0

private lemma spin1Coord_mul_eq' (a b c : Spin1Tag) :
    spin1Coord (spin1TagMatrix a * spin1TagMatrix b) (some c) = (mulCoord6' a b c : ℂ) / 6 := by
  apply eq_div_of_mul_eq (by norm_num); rw [mul_comm]
  cases c <;> simp only [mulCoord6', spin1Coord_ep1, spin1Coord_e0, spin1Coord_em1, spin1Coord_fp2,
    spin1Coord_fp1, spin1Coord_f0, spin1Coord_fm1, spin1Coord_fm2, Matrix.mul_apply, sTagInt_eq',
    Fin.sum_univ_three] <;> push_cast <;> ring

private def threeSiteOp' {N : ℕ} [NeZero N] (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  Matrix.subsystemLift i A * Matrix.subsystemLift (i + 1) B * Matrix.subsystemLift (i + 2) C

private lemma threeSiteOp'_def {N : ℕ} [NeZero N] (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    threeSiteOp' i A B C =
      Matrix.subsystemLift i A * Matrix.subsystemLift (i + 1) B *
        Matrix.subsystemLift (i + 2) C := rfl

private lemma threeSiteOp'_eq_piKronecker {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    threeSiteOp' i A B C = Matrix.piKronecker (fun k ↦
      if k = i then A else if k = i + 1 then B else if k = i + 2 then C else 1) := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  have hnd : ([i, i + 1, i + 2] : List (ZMod N)).Nodup := by simp [h01, h02, h12]
  have hprod := piKronecker_eq_list_prod_subsystemLift [i, i + 1, i + 2] hnd (fun k ↦
      if k = i then A else if k = i + 1 then B else if k = i + 2 then C else 1)
    (fun k hk ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [hk.1, hk.2.1, hk.2.2])
  rw [← hprod]; simp [threeSiteOp', h01.symm, h02.symm, h12.symm, mul_assoc]

private lemma repr_threeSiteOp' {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (threeSiteOp' i A B C) (tripleKey i a b c) =
      spin1Coord A (some a) * spin1Coord B (some b) * spin1Coord C (some c) := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [threeSiteOp'_eq_piKronecker hN, piKroneckerBasis_repr_piKronecker,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr
      ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩)]
  have hrest : (∏ k ∈ ((Finset.univ.erase i).erase (i + 1)).erase (i + 2),
      spin1Basis.repr (if k = i then A else if k = i + 1 then B
        else if k = i + 2 then C else 1) (tripleKey i a b c k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [tripleKey_apply, Finset.ne_of_mem_erase hk,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)),
        ← spin1Basis_none]
  rw [hrest, mul_one, ← mul_assoc]; simp [tripleKey_apply, h01.symm, h02.symm, h12.symm]

private lemma spin1Coord_tag' (x a : Spin1Tag) :
    spin1Coord (spin1TagMatrix x) (some a) = if x = a then 1 else 0 := by
  rw [← spin1Basis_repr_apply, ← spin1Basis_some, Module.Basis.repr_self, Finsupp.single_apply]
  simp

private lemma comm_threeSiteOp_bond0' {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp' i A B C, bondOp i (i + 1) P Q⁆ =
      threeSiteOp' i (A * P) (B * Q) C - threeSiteOp' i (P * A) (Q * B) C := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  simp only [Ring.lie_def, threeSiteOp', bondOp_def, mul_assoc]
  rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02.symm C P).left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm B P).left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12.symm C Q).eq,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm Q A).left_comm]
  simp only [← mul_assoc, ← Matrix.subsystemLift_mul]

private lemma comm_threeSiteOp_bond1' {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp' i A B C, bondOp (i + 1) (i + 2) P Q⁆ =
      threeSiteOp' i A (B * P) (C * Q) - threeSiteOp' i A (P * B) (Q * C) := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  simp only [Ring.lie_def, threeSiteOp', bondOp_def, mul_assoc]
  rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12.symm C P).left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02 A Q).symm.left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12 B Q).symm.left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01 A P).symm.left_comm]
  simp only [← mul_assoc, ← Matrix.subsystemLift_mul]

private lemma comm_threeSiteOp_site0' {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C F : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp' i A B C, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i F⁆ =
      threeSiteOp' i ⁅A, F⁆ B C := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  rw [Ring.lie_def, threeSiteOp', threeSiteOp', ← subsystemLift_commutator (α := fun _ ↦ Fin 3),
    Ring.lie_def, sub_mul, sub_mul,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02.symm C F).right_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm B F).right_comm,
    mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) i F),
    mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) i F)]

private lemma comm_threeSiteOp_site1' {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C F : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp' i A B C, Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) F⁆ =
      threeSiteOp' i A ⁅B, F⁆ C := by
  have h01 := site_ne_one' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [Ring.lie_def, threeSiteOp', threeSiteOp', ← subsystemLift_commutator (α := fun _ ↦ Fin 3),
    Ring.lie_def, mul_sub, sub_mul,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12.symm C F).right_comm,
    ← mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) F),
    ← mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) F),
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm F A).eq, mul_assoc]
  simp only [mul_assoc]

private lemma comm_threeSiteOp_site2' {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C F : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp' i A B C, Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) F⁆ =
      threeSiteOp' i A B ⁅C, F⁆ := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  simp only [Ring.lie_def, threeSiteOp', mul_assoc]
  rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02 A F).symm.left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12 B F).symm.left_comm,
    ← mul_sub, ← mul_sub,
    ← Ring.lie_def (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) C),
    subsystemLift_commutator (α := fun _ ↦ Fin 3), Ring.lie_def]

private noncomputable def motzkinVar (t : ℝ) : Fin 9 → ℂ
  | 0 => motzkinParamE0 t | 1 => motzkinParamF0 t
  | 2 => motzkinParamSigma t | 3 => motzkinParamTau t
  | 4 => motzkinParamE1 t | 5 => motzkinParamF1 t
  | 6 => motzkinParamMu1 t | 7 => motzkinParamMu2 t
  | 8 => -((t : ℂ) ^ 2 / 3)

private def motzkinPairs : List (Spin1Tag × Spin1Tag × Fin 9) :=
  [(.e0, .e0, 0), (.f0, .f0, 1), (.e0, .f0, 2), (.f0, .e0, 3),
   (.ep1, .em1, 4), (.em1, .ep1, 4), (.fp1, .fm1, 5), (.fm1, .fp1, 5),
   (.ep1, .fm1, 6), (.em1, .fp1, 6), (.fp1, .em1, 7), (.fm1, .ep1, 7)]

private lemma list_sum_lie' {α A : Type*} [Ring A] (L : List α) (f : α → A) (y : A) :
    ⁅(L.map f).sum, y⁆ = (L.map fun x ↦ ⁅f x, y⁆).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [add_lie, ih]

private lemma lie_list_sum' {α A : Type*} [Ring A] (x : A) (L : List α) (f : α → A) :
    ⁅x, (L.map f).sum⁆ = (L.map fun y ↦ ⁅x, f y⁆).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [lie_add, ih]

private lemma repr_list_sum' {N : ℕ} [NeZero N] {β : Type*} (L : List β)
    (f : β → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (L.map f).sum α =
      (L.map fun x ↦ (piKroneckerBasis spin1Basis).repr (f x) α).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma mul_list_sum' {α : Type*} (c : ℂ) (L : List α) (f : α → ℂ) :
    c * (L.map f).sum = (L.map fun x ↦ c * f x).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [mul_add, ih]

private lemma motzkinH2_eq_listSum {N : ℕ} [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinH2 N t i = (motzkinPairs.map fun p ↦ motzkinVar t p.2.2 •
      bondOp i (i + 1) (spin1TagMatrix p.1) (spin1TagMatrix p.2.1)).sum := by
  rw [motzkinH2_def]
  simp only [motzkinPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    motzkinVar, spin1TagMatrix_e0, spin1TagMatrix_f0, spin1TagMatrix_ep1, spin1TagMatrix_em1,
    spin1TagMatrix_fp1, spin1TagMatrix_fm1, smul_add]; abel

private def motzkinG3List : List (ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9) :=
  motzkinPairs.flatMap fun (a, b, i1) ↦
    (motzkinPairs.map fun (c, d, i2) ↦
      let cm := spin1CommInt b c
      (cm.1, a, cm.2, d, i1, i2)).filter (·.1 ≠ 0)

private lemma list_sum_filter_ne_zero_mat {N : ℕ} {α : Type*} (L : List (ℤ × α))
    (f : ℤ × α → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (hf0 : ∀ u, f (0, u) = 0) :
    ((L.filter (·.1 ≠ 0)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, ne_eq, decide_not] at ih ⊢
    by_cases h : hd.1 = 0
    · simp [h, ih, show f hd = f (0, hd.2) from by rw [← h], hf0]
    · simp [h, ih]

private lemma list_sum_flatMap_mat {N : ℕ} {α β : Type*} (L : List α)
    (g : α → List β) (f : β → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ((L.flatMap g).map f).sum = (L.map fun x ↦ ((g x).map f).sum).sum := by
  induction L with | nil => rfl | cons _ _ ih => simp [List.map_append, ih]

private lemma motzkinG3_eq_listSum {N : ℕ} [NeZero N] (hN : 6 ≤ N) (t : ℝ) (i : ZMod N) :
    iteratedDoublingAt (motzkinH2 N t) 3 i =
      (motzkinG3List.map fun g ↦
        ((g.1 : ℂ) * motzkinVar t g.2.2.2.2.1 * motzkinVar t g.2.2.2.2.2) •
          threeSiteOp' i (spin1TagMatrix g.2.1) (spin1TagMatrix g.2.2.1)
            (spin1TagMatrix g.2.2.2.1)).sum := by
  have h01 := site_ne_one' (by omega) i; have h02 := site_ne_two' (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two]
  simp only [Nat.reduceSub, Nat.cast_one]
  rw [motzkinH2_eq_listSum t i, motzkinH2_eq_listSum t (i + 1), motzkinG3List,
    list_sum_flatMap_mat, list_sum_lie']
  congr 1; refine List.map_congr_left fun ⟨a, b, i1⟩ _ ↦ ?_
  rw [list_sum_filter_ne_zero_mat _ _ (by simp), lie_list_sum', List.map_map]; congr 1
  refine List.map_congr_left fun ⟨c, d, i2⟩ _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_lie, lie_smul, add_assoc, one_add_one_eq_two,
    commutator_bondOp_right_overlap h01 h12 h02, commutator_spin1TagMatrix, spin1Comm_eq_int,
    Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc, threeSiteOp', smul_smul, smul_smul]
  congr 1; ring

private def sort3' (x y z : Fin 9) : Fin 9 × Fin 9 × Fin 9 :=
  let (x₁, y₁) := if x ≤ y then (x, y) else (y, x)
  if z ≤ x₁ then (z, x₁, y₁) else if z ≤ y₁ then (x₁, z, y₁) else (x₁, y₁, z)

private def evalCubicList' : List (ℤ × Fin 9 × Fin 9 × Fin 9) → (Fin 9 → ℂ) → ℂ
  | [], _ => 0
  | t :: ts, v => (t.1 : ℂ) * (v t.2.1 * v t.2.2.1 * v t.2.2.2) + evalCubicList' ts v

private lemma evalCubicList'_append (L₁ L₂ : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList' (L₁ ++ L₂) v = evalCubicList' L₁ v + evalCubicList' L₂ v := by
  induction L₁ with
  | nil => simp [evalCubicList']
  | cons _ _ ih => simp [evalCubicList', ih, add_assoc]

private lemma evalCubicList'_map {β : Type*} (L : List β) (g : β → ℤ × Fin 9 × Fin 9 × Fin 9)
    (v : Fin 9 → ℂ) :
    evalCubicList' (L.map g) v =
      (L.map fun b ↦ ((g b).1 : ℂ) * (v (g b).2.1 * v (g b).2.2.1 * v (g b).2.2.2)).sum := by
  induction L with | nil => simp [evalCubicList'] | cons _ _ ih => simp [evalCubicList', ih]

private lemma evalCubicList'_flatMap {β : Type*} (L : List β)
    (g : β → List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList' (L.flatMap g) v = (L.map fun b ↦ evalCubicList' (g b) v).sum := by
  induction L with | nil => rfl | cons _ _ ih => simp [evalCubicList'_append, ih]

private def ltKey' (a b : Fin 9 × Fin 9 × Fin 9) : Bool :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

private def insertTerm' (c : ℤ) (k : Fin 9 × Fin 9 × Fin 9) :
    List (ℤ × Fin 9 × Fin 9 × Fin 9) → List (ℤ × Fin 9 × Fin 9 × Fin 9)
  | [] => if c = 0 then [] else [(c, k)]
  | (c', k') :: rest =>
      if k = k' then if c' + c = 0 then rest else (c' + c, k') :: rest
      else if ltKey' k k' then if c = 0 then (c', k') :: rest else (c, k) :: (c', k') :: rest
      else (c', k') :: insertTerm' c k rest

private lemma evalCubicList'_insertTerm (c : ℤ) (x y z : Fin 9)
    (L : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList' (insertTerm' c (sort3' x y z) L) v =
      (c : ℂ) * (v x * v y * v z) + evalCubicList' L v := by
  have hs : v (sort3' x y z).1 * v (sort3' x y z).2.1 * v (sort3' x y z).2.2 =
      v x * v y * v z := by dsimp only [sort3']; split_ifs <;> ring
  induction L with
  | nil => dsimp [insertTerm']; split_ifs with hc <;> simp [evalCubicList', hc, hs]
  | cons hd tl ih =>
    rcases hd with ⟨c', k'⟩; dsimp [insertTerm']; split_ifs with hk hs' _ hc
    · have hz : (c' : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hs'
      simp only [evalCubicList', ← hk, hs]
      calc evalCubicList' tl v = ((c' : ℂ) + (c : ℂ)) * (v x * v y * v z) + evalCubicList' tl v :=
            by rw [hz, zero_mul, zero_add]
        _ = _ := by ring
    · simp only [evalCubicList', ← hk, hs]; push_cast; ring
    · simp [evalCubicList', hc]
    · simp only [evalCubicList', hs]
    · simp only [evalCubicList', ih]; ring

private def foldTerms' : List (ℤ × Fin 9 × Fin 9 × Fin 9) → List (ℤ × Fin 9 × Fin 9 × Fin 9)
  | [] => []
  | t :: ts => insertTerm' t.1 (sort3' t.2.1 t.2.2.1 t.2.2.2) (foldTerms' ts)

private lemma evalCubicList'_foldTerms (L : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList' (foldTerms' L) v = evalCubicList' L v := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [foldTerms', evalCubicList'_insertTerm, ih, evalCubicList']

private lemma evalCubicList'_filter_ne_zero (L : List (ℤ × Fin 9 × Fin 9 × Fin 9))
    (v : Fin 9 → ℂ) : evalCubicList' (L.filter fun t ↦ t.1 ≠ 0) v = evalCubicList' L v := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, ne_eq, decide_not] at ih ⊢
    by_cases h : hd.1 = 0 <;> simp [h, evalCubicList', ih]

private lemma evalCubicList'_flatMap_filter {β γ : Type*} (L : List β) (p : β → Bool)
    (M : List γ) (f : β → γ → ℤ × Fin 9 × Fin 9 × Fin 9) (v : Fin 9 → ℂ)
    (hp : ∀ x ∈ L, p x = false → ∀ y ∈ M, (f x y).1 = 0) :
    evalCubicList' ((L.filter p).flatMap fun x ↦ ((M.map (f x)).filter (·.1 ≠ 0))) v =
      (L.map fun x ↦ (M.map fun y ↦
        ((f x y).1 : ℂ) * (v (f x y).2.1 * v (f x y).2.2.1 * v (f x y).2.2.2)).sum).sum := by
  rw [evalCubicList'_flatMap]; simp_rw [evalCubicList'_filter_ne_zero, evalCubicList'_map]
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p hd
    · have h0 : (M.map fun y ↦ ((f hd y).1 : ℂ) *
          (v (f hd y).2.1 * v (f hd y).2.2.1 * v (f hd y).2.2.2)).sum = 0 :=
        List.sum_eq_zero fun z hz ↦ by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; simp [hp hd (by simp) h y hy]
      simp [h0, ih fun x hx ↦ hp x (by simp [hx])]
    · simp [ih fun x hx ↦ hp x (by simp [hx])]

private def mTerm1 (a b c : Spin1Tag)
    (g : ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9)
    (p : Spin1Tag × Spin1Tag × Fin 9) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  (if g.2.2.2.1 = c then g.1 * (mulCoord6' g.2.1 p.1 a * mulCoord6' g.2.2.1 p.2.1 b -
    mulCoord6' p.1 g.2.1 a * mulCoord6' p.2.1 g.2.2.1 b) else 0,
    g.2.2.2.2.1, g.2.2.2.2.2, p.2.2)

private def mTerm2 (a b c : Spin1Tag)
    (g : ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9)
    (p : Spin1Tag × Spin1Tag × Fin 9) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  (if g.2.1 = a then g.1 * (mulCoord6' g.2.2.1 p.1 b * mulCoord6' g.2.2.2.1 p.2.1 c -
    mulCoord6' p.1 g.2.2.1 b * mulCoord6' p.2.1 g.2.2.2.1 c) else 0,
    g.2.2.2.2.1, g.2.2.2.2.2, p.2.2)

private def mTerm3 (a b c : Spin1Tag) (g : ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9) :
    ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm := spin1CommInt g.2.1 .f0
  (if cm.2 = a ∧ g.2.2.1 = b ∧ g.2.2.2.1 = c then 36 * g.1 * cm.1 else 0,
    g.2.2.2.2.1, g.2.2.2.2.2, 8)

private def mTerm4 (a b c : Spin1Tag) (g : ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9) :
    ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm := spin1CommInt g.2.2.1 .f0
  (if g.2.1 = a ∧ cm.2 = b ∧ g.2.2.2.1 = c then 36 * g.1 * cm.1 else 0,
    g.2.2.2.2.1, g.2.2.2.2.2, 8)

private def mTerm5 (a b c : Spin1Tag) (g : ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9) :
    ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm := spin1CommInt g.2.2.2.1 .f0
  (if g.2.1 = a ∧ g.2.2.1 = b ∧ cm.2 = c then 36 * g.1 * cm.1 else 0,
    g.2.2.2.2.1, g.2.2.2.2.2, 8)

private def mCommX3List (a b c : Spin1Tag) : List (ℤ × Fin 9 × Fin 9 × Fin 9) :=
  ((motzkinG3List.filter (·.2.2.2.1 == c)).flatMap fun g ↦
    (motzkinPairs.map (mTerm1 a b c g)).filter (·.1 ≠ 0)) ++
  ((motzkinG3List.filter (·.2.1 == a)).flatMap fun g ↦
    (motzkinPairs.map (mTerm2 a b c g)).filter (·.1 ≠ 0)) ++
  (motzkinG3List.map (mTerm3 a b c)).filter (·.1 ≠ 0) ++
  (motzkinG3List.map (mTerm4 a b c)).filter (·.1 ≠ 0) ++
  (motzkinG3List.map (mTerm5 a b c)).filter (·.1 ≠ 0)

private lemma repr_comm_X3_site {N : ℕ} [NeZero N] (hN : 6 ≤ N) (t : ℝ) (i : ZMod N)
    (a b c : Spin1Tag) (k : ZMod N)
    (tm : (ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9) → ℤ × Fin 9 × Fin 9 × Fin 9)
    (htm : ∀ g : ℤ × Spin1Tag × Spin1Tag × Spin1Tag × Fin 9 × Fin 9,
      36 * (piKroneckerBasis spin1Basis).repr
        ⁅threeSiteOp' i (spin1TagMatrix g.2.1) (spin1TagMatrix g.2.2.1)
          (spin1TagMatrix g.2.2.2.1),
          Matrix.subsystemLift (α := fun _ ↦ Fin 3) k opF0⁆ (tripleKey i a b c) *
        ((g.1 : ℂ) * motzkinVar t g.2.2.2.2.1 * motzkinVar t g.2.2.2.2.2) *
        motzkinVar t 8 =
        ((tm g).1 : ℂ) * (motzkinVar t (tm g).2.1 * motzkinVar t (tm g).2.2.1 *
          motzkinVar t (tm g).2.2.2)) :
    (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (motzkinH2 N t) 3 i, motzkinH1 N t k⁆ (tripleKey i a b c) =
      (motzkinG3List.map fun g ↦ ((tm g).1 : ℂ) * (motzkinVar t (tm g).2.1 *
        motzkinVar t (tm g).2.2.1 * motzkinVar t (tm g).2.2.2)).sum := by
  rw [motzkinG3_eq_listSum hN t i, motzkinH1_def, lie_smul, map_smul, Finsupp.smul_apply,
    smul_eq_mul, list_sum_lie', repr_list_sum', mul_list_sum', mul_list_sum']; congr 1
  refine List.map_congr_left fun g _ ↦ ?_
  rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul, ← htm g,
    show motzkinVar t 8 = -((t : ℂ) ^ 2 / 3) from rfl]; ring

private lemma motzkin_commX3_repr_eq {N : ℕ} [NeZero N] (hN : 6 ≤ N) (t : ℝ) (i : ZMod N)
    (a b c : Spin1Tag) :
    (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (motzkinH2 N t) 3 i,
        motzkinH2 N t i + motzkinH2 N t (i + 1) +
          motzkinH1 N t i + motzkinH1 N t (i + 1) + motzkinH1 N t (i + 2)⁆
      (tripleKey i a b c) = evalCubicList' (foldTerms' (mCommX3List a b c)) (motzkinVar t) := by
  have h1 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (motzkinH2 N t) 3 i, motzkinH2 N t i⁆ (tripleKey i a b c) =
      (motzkinG3List.map fun g ↦ (motzkinPairs.map fun p ↦ ((mTerm1 a b c g p).1 : ℂ) *
        (motzkinVar t (mTerm1 a b c g p).2.1 * motzkinVar t (mTerm1 a b c g p).2.2.1 *
          motzkinVar t (mTerm1 a b c g p).2.2.2)).sum).sum := by
    rw [motzkinG3_eq_listSum hN t i, motzkinH2_eq_listSum t i, list_sum_lie', repr_list_sum',
      mul_list_sum']; congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    rw [lie_list_sum', repr_list_sum', mul_list_sum']; congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp_rw [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [comm_threeSiteOp_bond0' hN, map_sub, Finsupp.sub_apply]
    simp_rw [repr_threeSiteOp' hN, spin1Coord_tag', spin1Coord_mul_eq']; rw [mTerm1]
    by_cases hc : g.2.2.2.1 = c <;> simp [hc]; ring
  have h2 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (motzkinH2 N t) 3 i, motzkinH2 N t (i + 1)⁆ (tripleKey i a b c) =
      (motzkinG3List.map fun g ↦ (motzkinPairs.map fun p ↦ ((mTerm2 a b c g p).1 : ℂ) *
        (motzkinVar t (mTerm2 a b c g p).2.1 * motzkinVar t (mTerm2 a b c g p).2.2.1 *
          motzkinVar t (mTerm2 a b c g p).2.2.2)).sum).sum := by
    rw [motzkinG3_eq_listSum hN t i, motzkinH2_eq_listSum t (i + 1), list_sum_lie',
      repr_list_sum', mul_list_sum']; congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    rw [lie_list_sum', repr_list_sum', mul_list_sum']; congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp_rw [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [add_assoc, one_add_one_eq_two, comm_threeSiteOp_bond1' hN, map_sub, Finsupp.sub_apply]
    simp_rw [repr_threeSiteOp' hN, spin1Coord_tag', spin1Coord_mul_eq']; rw [mTerm2]
    by_cases ha : g.2.1 = a <;> simp [ha]; ring
  have h3 := repr_comm_X3_site hN t i a b c i (mTerm3 a b c) fun g ↦ by
    rw [comm_threeSiteOp_site0' hN, ← spin1TagMatrix_f0, commutator_spin1TagMatrix,
      spin1Comm_eq_int, threeSiteOp', Matrix.subsystemLift_smul, smul_mul_assoc, smul_mul_assoc,
      ← threeSiteOp', map_smul, Finsupp.smul_apply, smul_eq_mul, repr_threeSiteOp' hN]
    simp_rw [spin1Coord_tag']; rw [mTerm3]
    by_cases h1' : (spin1CommInt g.2.1 .f0).2 = a <;> by_cases h2' : g.2.2.1 = b <;>
      by_cases h3' : g.2.2.2.1 = c <;> simp [h1', h2', h3']; ring
  have h4 := repr_comm_X3_site hN t i a b c (i + 1) (mTerm4 a b c) fun g ↦ by
    rw [comm_threeSiteOp_site1' hN, ← spin1TagMatrix_f0, commutator_spin1TagMatrix,
      spin1Comm_eq_int, threeSiteOp', Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc,
      ← threeSiteOp', map_smul, Finsupp.smul_apply, smul_eq_mul, repr_threeSiteOp' hN]
    simp_rw [spin1Coord_tag']; rw [mTerm4]
    by_cases h1' : g.2.1 = a <;> by_cases h2' : (spin1CommInt g.2.2.1 .f0).2 = b <;>
      by_cases h3' : g.2.2.2.1 = c <;> simp [h1', h2', h3']; ring
  have h5 := repr_comm_X3_site hN t i a b c (i + 2) (mTerm5 a b c) fun g ↦ by
    rw [comm_threeSiteOp_site2' hN, ← spin1TagMatrix_f0, commutator_spin1TagMatrix,
      spin1Comm_eq_int, threeSiteOp', Matrix.subsystemLift_smul, mul_smul_comm, ← threeSiteOp',
      map_smul, Finsupp.smul_apply, smul_eq_mul, repr_threeSiteOp' hN]
    simp_rw [spin1Coord_tag']; rw [mTerm5]
    by_cases h1' : g.2.1 = a <;> by_cases h2' : g.2.2.1 = b <;>
      by_cases h3' : (spin1CommInt g.2.2.2.1 .f0).2 = c <;> simp [h1', h2', h3']; ring
  simp only [lie_add, map_add, Finsupp.add_apply, mul_add]
  rw [h1, h2, h3, h4, h5, evalCubicList'_foldTerms, mCommX3List]; simp only [evalCubicList'_append]
  rw [evalCubicList'_flatMap_filter _ _ _ _ _ (fun g _ hgc p _ ↦ by
      simp only [beq_eq_false_iff_ne, ne_eq] at hgc; simp [mTerm1, hgc]),
    evalCubicList'_flatMap_filter _ _ _ _ _ (fun g _ hga p _ ↦ by
      simp only [beq_eq_false_iff_ne, ne_eq] at hga; simp [mTerm2, hga]),
    evalCubicList'_filter_ne_zero, evalCubicList'_filter_ne_zero, evalCubicList'_filter_ne_zero,
    evalCubicList'_map, evalCubicList'_map, evalCubicList'_map]

private lemma mCommX3_fp2_em1_em1 :
    foldTerms' (mCommX3List .fp2 .em1 .em1) =
      [(36, 4, 4, 4), (72, 4, 4, 5), (-108, 4, 5, 5), (108, 4, 6, 6), (72, 4, 6, 7),
        (-36, 4, 7, 7), (-144, 5, 7, 7)] := by decide

private lemma mCommX3_ep1_ep1_fm2 :
    foldTerms' (mCommX3List .ep1 .ep1 .fm2) =
      [(-36, 4, 4, 4), (-72, 4, 4, 5), (108, 4, 5, 5), (36, 4, 6, 6), (-72, 4, 6, 7),
        (-108, 4, 7, 7), (144, 5, 6, 6)] := by decide

end ThreeSiteReductionAndEval

section NonintegrabilityMain

private lemma twoSiteKey_isStringAt {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N) (p q : Spin1Tag) :
    IsStringAt N 2 i (twoSiteKey i p q) := by
  have h01 := site_ne_one' (by omega) i
  refine (isStringAt_def ..).mpr ⟨by omega, fun z hz ↦ ?_, by simp [twoSiteKey_apply],
    by simp [twoSiteKey_apply, h01.symm]⟩
  rw [mem_stringSupport_iff, twoSiteKey_apply] at hz
  by_cases hz0 : z = i; · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp [hz0]⟩
  · by_cases hz1 : z = i + 1; · exact mem_periodicArc_iff.mpr ⟨1, by omega, by simp [hz1]⟩
    · simp [hz0, hz1] at hz

private lemma qCoeffAt_twoSiteKey_zero_of_weight_ne {N : ℕ} [NeZero N] (hN : 6 ≤ N)
    {Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hw0 : ∀ α, totalStringWeight α ≠ 0 → (piKroneckerBasis spin1Basis).repr Q' α = 0)
    (i : ZMod N) {a b : Spin1Tag} (hw : a.weight + b.weight ≠ 0) :
    qCoeffAt Q' i a b = 0 := by
  have h01 := site_ne_one' (by omega) i
  have htw : totalStringWeight (twoSiteKey i a b) = a.weight + b.weight := by
    rw [totalStringWeight, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero (fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simp [twoSiteKey_apply, hk.1, hk.2]), add_zero]
    simp [twoSiteKey_apply, h01.symm]
  rw [qCoeffAt_def]; exact hw0 (twoSiteKey i a b) (by rwa [htw])

private lemma spin1CommInt_coord_skew (p q b : Spin1Tag) :
    (if (spin1CommInt p q).2 = b then ((spin1CommInt p q).1 : ℂ) else 0) =
      -(if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) := by
  have h : (((spin1CommInt p q).1 : ℂ)) • spin1TagMatrix (spin1CommInt p q).2 =
      -((((spin1CommInt q p).1 : ℂ)) • spin1TagMatrix (spin1CommInt q p).2) := by
    have h1 := commutator_spin1TagMatrix p q; have h2 := commutator_spin1TagMatrix q p
    rw [spin1Comm_eq_int] at h1 h2; rw [← h1, ← h2, lie_skew]
  have h2 := congrArg (fun M ↦ spin1Basis.repr M (some b)) h
  simpa only [← spin1Basis_some, map_smul, map_neg, Finsupp.smul_apply, Finsupp.neg_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Option.some.injEq, smul_eq_mul, mul_ite,
    mul_one, mul_zero] using h2

/-- Absence of $3$-local operators $Q$ satisfying $\mathrm{len}([Q, H^{(t)}]) \le 2$ for the
area-weighted periodic Motzkin chain (`6 ≤ N`, `t ≠ 0`). -/
theorem motzkin_no_threeLocal_of_commutator_le {N : ℕ} [NeZero N] (hN : 6 ≤ N) {t : ℝ}
    (ht : t ≠ 0) (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (hQ : spin1Len N Q = 3) :
    ¬ spin1Len N ⁅Q, motzkinHamiltonian N t⁆ ≤ 2 := by
  intro hQH
  obtain ⟨Q', _, hQ'_trans, hQ'_w0, hQ'_len, hQ'_proj, hQ'_comm⟩ :=
    motzkin_canonical_witness hN ht hQ hQH
  have h01 := site_ne_one' (by omega) (0 : ZMod N)
  have h02 := site_ne_two' (by omega) (0 : ZMod N)
  have h12 : (0 : ZMod N) + 1 ≠ (0 : ZMod N) + 2 := fun h ↦ h01 (by linear_combination h)
  let X2 := strictlyLocalProj spin1Basis 2 Q'
  have hX2_comm : ∀ a b c : Spin1Tag,
      (piKroneckerBasis spin1Basis).repr
        (⁅localPartAt spin1Basis 2 0 X2, motzkinH2 N t 1⁆ +
          ⁅localPartAt spin1Basis 2 1 X2, motzkinH2 N t 0⁆) (tripleKey 0 a b c) =
        (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p c *
            (if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 0 a q) +
          (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t a p *
            (if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 1 q c) := fun a b c ↦ by
    have hq_eq : ∀ j x y, qCoeffAt X2 j x y = qCoeffAt Q' j x y := fun j x y ↦ by
      dsimp only [X2]; rw [qCoeffAt_def, qCoeffAt_def]
      exact repr_strictlyLocalProj_of_eq _ _ _
        (IsStringAt.stringLen_eq (twoSiteKey_isStringAt hN j x y) (by omega))
    have hL : (piKroneckerBasis spin1Basis).repr
        ⁅localPartAt spin1Basis 2 0 X2, motzkinH2 N t 1⁆ (tripleKey 0 a b c) =
        ∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p c *
          (if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) *
          qCoeffAt Q' 0 a q := by
      rw [show motzkinH2 N t 1 = motzkinH2 N t (0 + 1) by simp,
        localPartAt_two_expand_motzkin (by omega) X2 0, motzkinH2_eq_sum]
      simp_rw [sum_lie_m, lie_sum_m, smul_lie, lie_smul, repr_sum_apply_m, map_smul,
        Finsupp.smul_apply, smul_eq_mul, add_assoc, one_add_one_eq_two,
        commutator_bondOp_right_overlap h01 h12 h02, commutator_spin1TagMatrix, spin1Comm_eq_int,
        Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc, map_smul, Finsupp.smul_apply,
        smul_eq_mul, ← threeSiteOp'_def (N := N) 0, repr_threeSiteOp' hN, spin1Coord_tag', hq_eq]
      rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_eq_single c
        (fun s _ hsc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsc]) (by simp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [↓reduceIte, mul_one]; split_ifs <;> ring
    have hR : (piKroneckerBasis spin1Basis).repr
        ⁅localPartAt spin1Basis 2 1 X2, motzkinH2 N t 0⁆ (tripleKey 0 a b c) =
        ∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t a p *
          (if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) *
          qCoeffAt Q' 1 q c := by
      rw [show localPartAt spin1Basis 2 1 X2 = localPartAt spin1Basis 2 (0 + 1) X2 by simp,
        localPartAt_two_expand_motzkin (by omega) X2 (0 + 1), motzkinH2_eq_sum]
      simp_rw [sum_lie_m, lie_sum_m, smul_lie, lie_smul, repr_sum_apply_m, map_smul,
        Finsupp.smul_apply, smul_eq_mul, add_assoc, one_add_one_eq_two,
        commutator_bondOp_left_overlap h01 h12 h02, commutator_spin1TagMatrix, spin1Comm_eq_int,
        Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc, map_neg, Finsupp.neg_apply,
        map_smul, Finsupp.smul_apply, smul_eq_mul, ← threeSiteOp'_def (N := N) 0,
        repr_threeSiteOp' hN, spin1Coord_tag', hq_eq, show (0 : ZMod N) + 1 = 1 by simp]
      rw [Finset.sum_comm, Finset.sum_eq_single c (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single a (fun s _ hsa ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsa])
        (by simp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hskew : -(↑(spin1CommInt p q).1 * if (spin1CommInt p q).2 = b then (1 : ℂ) else 0) =
          if (spin1CommInt q p).2 = b then ↑(spin1CommInt q p).1 else 0 := by
        simp only [mul_ite, mul_one, mul_zero, spin1CommInt_coord_skew p q b, neg_neg]
      simp only [↓reduceIte, mul_one, one_mul]; rw [hskew]; ring
    rw [map_add, Finsupp.add_apply, hL, hR]
  have hshift : qCoeffAt Q' 1 .fp2 .fm2 = qCoeffAt Q' 0 .fp2 .fm2 := by
    rw [qCoeffAt_def, qCoeffAt_def]; conv_lhs => rw [← hQ'_trans 1, repr_spin1Basis_translateOp]
    have e0 : ∀ k : ZMod N, k + 1 = 1 ↔ k = 0 :=
      fun k ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [h]⟩
    have e1 : ∀ k : ZMod N, k + 1 = 1 + 1 ↔ k = 1 :=
      fun k ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [h]⟩
    congr 1; funext k; simp only [twoSiteKey_apply, e0, e1, zero_add]
  have hstep_eq : ∀ a b c : Spin1Tag,
      (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
        ⁅iteratedDoublingAt (motzkinH2 N t) 3 0,
          motzkinH2 N t 0 + motzkinH2 N t (0 + 1) +
            motzkinH1 N t 0 + motzkinH1 N t (0 + 1) + motzkinH1 N t (0 + 2)⁆
        (tripleKey 0 a b c) +
      (36 : ℂ) * ((∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p c *
            (if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 0 a q) +
          (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t a p *
            (if (spin1CommInt q p).2 = b then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 1 q c)) = 0 := fun a b c ↦ by
    have h0 := congrArg ((36 : ℂ) * ·)
      (motzkin_threeSite_comm_eq_zero hN t hQ'_len hQ'_proj hQ'_comm 0 a b c)
    simp only [map_add, Finsupp.add_apply, mul_add, mul_zero] at h0
    rw [add_assoc, ← mul_add, ← Finsupp.add_apply, ← map_add] at h0
    have hX2' := hX2_comm a b c; dsimp only [X2] at hX2'
    rw [show ⁅localPartAt spin1Basis 2 0 (strictlyLocalProj spin1Basis 2 Q'),
          motzkinH2 N t (0 + 1)⁆ +
        ⁅localPartAt spin1Basis 2 (0 + 1) (strictlyLocalProj spin1Basis 2 Q'),
          motzkinH2 N t 0⁆ =
        ⁅localPartAt spin1Basis 2 0 (strictlyLocalProj spin1Basis 2 Q'), motzkinH2 N t 1⁆ +
        ⁅localPartAt spin1Basis 2 1 (strictlyLocalProj spin1Basis 2 Q'),
          motzkinH2 N t 0⁆ by simp, hX2'] at h0
    exact h0
  have heq_fee :
      motzkinM2 (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t) (motzkinParamMu2 t) +
        motzkinParamMu2 t * qCoeffAt Q' 0 .fp2 .fm2 = 0 := by
    have hstep := hstep_eq .fp2 .em1 .em1
    rw [motzkin_commX3_repr_eq hN t 0 .fp2 .em1 .em1, mCommX3_fp2_em1_em1] at hstep
    have hX2_fee :
        (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p .em1 *
            (if (spin1CommInt q p).2 = .em1 then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 0 .fp2 q) +
          (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t .fp2 p *
            (if (spin1CommInt q p).2 = .em1 then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 1 q .em1) =
          motzkinParamMu2 t * qCoeffAt Q' 0 .fp2 .fm2 := by
      rw [Finset.sum_eq_single .fm2 (fun q _ hq ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [qCoeffAt_twoSiteKey_zero_of_weight_ne hN hQ'_w0 0
            (by revert hq; cases q <;> decide), mul_zero]) (by simp),
        Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun p _ ↦ by
          cases p <;> simp [motzkinBondCoeff_def]), add_zero,
        Finset.sum_eq_single .fp1 (fun p _ hp ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by revert hp h; cases p <;> decide))]; simp)
          (by simp),
        show spin1CommInt .fm2 .fp1 = (1, .em1) by decide]
      simp [motzkinBondCoeff_def]
    rw [hX2_fee] at hstep
    have hM2 : evalCubicList' [(36, 4, 4, 4), (72, 4, 4, 5), (-108, 4, 5, 5), (108, 4, 6, 6),
        (72, 4, 6, 7), (-36, 4, 7, 7), (-144, 5, 7, 7)] (motzkinVar t) =
        36 * motzkinM2 (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t)
          (motzkinParamMu2 t) := by simp only [evalCubicList', motzkinVar, motzkinM2_def]; ring
    rw [hM2] at hstep; linear_combination hstep / 36
  have heq_eef :
      motzkinM1 (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t) (motzkinParamMu2 t) -
        motzkinParamMu1 t * qCoeffAt Q' 0 .fp2 .fm2 = 0 := by
    have hstep := hstep_eq .ep1 .ep1 .fm2
    rw [motzkin_commX3_repr_eq hN t 0 .ep1 .ep1 .fm2, mCommX3_ep1_ep1_fm2] at hstep
    have hX2_eef :
        (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p .fm2 *
            (if (spin1CommInt q p).2 = .ep1 then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 0 .ep1 q) +
          (∑ q : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t .ep1 p *
            (if (spin1CommInt q p).2 = .ep1 then ((spin1CommInt q p).1 : ℂ) else 0) *
            qCoeffAt Q' 1 q .fm2) =
          -motzkinParamMu1 t * qCoeffAt Q' 0 .fp2 .fm2 := by
      rw [Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun p _ ↦ by
          cases p <;> simp [motzkinBondCoeff_def]), zero_add,
        Finset.sum_eq_single .fp2 (fun q _ hq ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [qCoeffAt_twoSiteKey_zero_of_weight_ne hN hQ'_w0 1
            (by revert hq; cases q <;> decide), mul_zero]) (by simp), hshift,
        Finset.sum_eq_single .fm1 (fun p _ hp ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by revert hp h; cases p <;> decide))]; simp)
          (by simp),
        show spin1CommInt .fp2 .fm1 = (-1, .ep1) by decide]
      simp [motzkinBondCoeff_def]
    rw [hX2_eef] at hstep
    have hM1 : evalCubicList' [(-36, 4, 4, 4), (-72, 4, 4, 5), (108, 4, 5, 5), (36, 4, 6, 6),
        (-72, 4, 6, 7), (-108, 4, 7, 7), (144, 5, 6, 6)] (motzkinVar t) =
        36 * motzkinM1 (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t)
          (motzkinParamMu2 t) := by simp only [evalCubicList', motzkinVar, motzkinM1_def]; ring
    rw [hM1] at hstep; linear_combination hstep / 36
  have hdet0 : motzkinDet (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t)
      (motzkinParamMu2 t) = 0 := by
    rw [motzkinDet_def]
    linear_combination motzkinParamMu2 t * heq_eef + motzkinParamMu1 t * heq_fee
  rw [motzkinDet_t_eq] at hdet0
  exact div_ne_zero (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr ht)) (by norm_num)
    (neg_eq_zero.mp hdet0)

/-- Nonintegrability of the area-weighted periodic Motzkin spin-1 chain:
for any `t ≠ 0`, `3 ≤ k`, and `2 * k ≤ N`, `motzkinHamiltonian N t` admits no `k`-local conserved
quantity. -/
theorem no_kLocalConserved_motzkinHamiltonian {N k : ℕ} [NeZero N] (hk3 : 3 ≤ k)
    (hkN : 2 * k ≤ N) {t : ℝ} (ht : t ≠ 0)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ¬ IsKLocalConserved N (motzkinHamiltonian N t) k Q := fun hQ ↦ by
  have hN2 : 2 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  rcases (isKLocalConserved_iff N _ k Q).mp hQ with ⟨hQlen, hQcomm⟩
  rw [spin1Len_def] at hQlen
  rw [commutator_motzkinHamiltonian_eq hN2 t Q] at hQcomm
  exact no_local_conserved_of_no_three_local spin1Basis spin1Basis_none spin1Basis_trace_some
    (motzkinH2_mem_strictlyLocalAtSubmodule hN2 t) (motzkinH1_mem_supportSubmodule t)
    (isLocallyCommutatorInjective_motzkinH2 hN2 ht)
    (fun X hX ↦ motzkin_commutatorBoundedSubmodule_two hN4 ht
      (by simpa [mem_commutatorBoundedSubmodule_iff, commutator_motzkinHamiltonian_eq hN2 t]
        using hX))
    (fun R hR3 hRH2 ↦ motzkin_no_threeLocal_of_commutator_le hN6 ht R
      (by simpa [spin1Len_def] using hR3)
      (by simpa [spin1Len_def, commutator_motzkinHamiltonian_eq hN2 t] using hRH2))
    hk3 hkN Q ⟨hQlen, hQcomm⟩

/-- Nonintegrability of the undeformed periodic Motzkin spin-1 chain (`t = 1`,
`motzkinPBC N = motzkinHamiltonian N 1`): for `3 ≤ k` and `2 * k ≤ N`, `motzkinPBC N` admits no
`k`-local conserved quantity. -/
theorem no_kLocalConserved_motzkinPBC {N k : ℕ} [NeZero N] (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ¬ IsKLocalConserved N (motzkinPBC N) k Q := by
  rw [motzkinPBC_def]
  exact no_kLocalConserved_motzkinHamiltonian hk3 hkN one_ne_zero Q

end NonintegrabilityMain

end Papers.arxiv_2608_17548

end
