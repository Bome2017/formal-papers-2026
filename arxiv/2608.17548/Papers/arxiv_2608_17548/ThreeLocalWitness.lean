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
public import PaperLib.LinearAlgebra.QuantumInformation.IteratedDoubling

import Mathlib.Tactic

/-!
# Three-Local Witness Normalization and Anchored Length-3 Commutator Reduction

This module formalizes witness normalization and the anchored length-$3$ commutator reduction in
Section V and Appendix A of Shunsuke Sengoku and Haruki
Watanabe, *Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1
chains* (`arXiv:2608.17548v1`) under standard Lean axioms.

## Main declarations

- `conjCouplings`: coupling conjugation exchanging $+m \leftrightarrow -m$.
- `twoSiteKey`, `tripleKey`: two- and three-site product-basis string keys anchored at site `i`.
- `qCoeffAt`, `qCoeff`: site-indexed and site-`0` two-site coordinates in `spin1Basis`.
- `threeLocal_canonical_witness`: normalization of a $3$-local witness $Q$ with nonzero doubling
  projection and $\mathrm{len}([Q, H]) \le 2$ to an anti-Hermitian, translation-invariant
  witness $Q'$ with unit doubling projection.
- `threeSite_comm_eq_zero`: reduction of the length-$3$ basis string coefficient in `[Q, H]` at
  site `i` to the anchored $X^{(3)}$ and $X^{(2)}$ overlap commutators.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`), Appendix A:
  - `\label{app:Ceq}` (`line 1058`): `threeLocal_canonical_witness`
  - `\label{eq:Ei-dagger}` (`line 1098`): `conjCouplings`
  - Length-3 commutator localization (`line 1060`): `threeSite_comm_eq_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

section ConjugationAndStrings

/-- Conjugation of `U1Couplings` exchanging $+m \leftrightarrow -m$. -/
def conjCouplings (J : U1Couplings) : U1Couplings := ⟨J.e0, J.em1, J.f0, J.fm1, J.fm2, J.h⟩

theorem conjCouplings_def (J : U1Couplings) :
    conjCouplings J = ⟨J.e0, J.em1, J.f0, J.fm1, J.fm2, J.h⟩ := by rfl

@[simp] theorem conjCouplings_e0 (J : U1Couplings) : (conjCouplings J).e0 = J.e0 := by rfl
@[simp] theorem conjCouplings_ep1 (J : U1Couplings) : (conjCouplings J).ep1 = J.em1 := by rfl
@[simp] theorem conjCouplings_f0 (J : U1Couplings) : (conjCouplings J).f0 = J.f0 := by rfl
@[simp] theorem conjCouplings_fp1 (J : U1Couplings) : (conjCouplings J).fp1 = J.fm1 := by rfl
@[simp] theorem conjCouplings_fp2 (J : U1Couplings) : (conjCouplings J).fp2 = J.fm2 := by rfl
@[simp] theorem conjCouplings_h (J : U1Couplings) : (conjCouplings J).h = J.h := by rfl
theorem conjCouplings_em1 (J : U1Couplings) : (conjCouplings J).em1 = J.ep1 := by
  simp [conjCouplings_def]
theorem conjCouplings_fm1 (J : U1Couplings) : (conjCouplings J).fm1 = J.fp1 := by
  simp [conjCouplings_def]
theorem conjCouplings_fm2 (J : U1Couplings) : (conjCouplings J).fm2 = J.fp2 := by
  simp [conjCouplings_def]
@[simp] theorem conjCouplings_coeff (J : U1Couplings) (a : Spin1Tag) :
    (conjCouplings J).coeff a = star (J.coeff a) := by
  cases a <;> simp [Complex.conj_ofReal]
@[simp] theorem conjCouplings_conjCouplings (J : U1Couplings) :
    conjCouplings (conjCouplings J) = J := by ext <;> simp [conjCouplings_def]

/-- Two-site product-basis index placing `a` at `i` and `b` at `i + 1`. -/
def twoSiteKey {N : ℕ} (i : ZMod N) (a b : Spin1Tag) : ZMod N → Option Spin1Tag :=
  fun k ↦ if k = i then some a else if k = i + 1 then some b else none

theorem twoSiteKey_apply {N : ℕ} (i : ZMod N) (a b : Spin1Tag) (k : ZMod N) :
    twoSiteKey i a b k =
      if k = i then some a else if k = i + 1 then some b else none := by rfl

/-- Three-site product-basis index placing `a, b, c` at `i, i + 1, i + 2`. -/
def tripleKey {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) : ZMod N → Option Spin1Tag :=
  fun k ↦ if k = i then some a else if k = i + 1 then some b else if k = i + 2 then some c else none

theorem tripleKey_apply {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) (k : ZMod N) :
    tripleKey i a b c k =
      if k = i then some a else if k = i + 1 then some b else
        if k = i + 2 then some c else none := by rfl

/-- Two-site coordinate of `Q` placing `a` at site `i` and `b` at `i + 1` in `spin1Basis`. -/
noncomputable def qCoeffAt {N : ℕ} [NeZero N]
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (i : ZMod N) (a b : Spin1Tag) : ℂ :=
  (piKroneckerBasis spin1Basis).repr Q (twoSiteKey i a b)

theorem qCoeffAt_def {N : ℕ} [NeZero N]
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (i : ZMod N) (a b : Spin1Tag) :
    qCoeffAt Q i a b = (piKroneckerBasis spin1Basis).repr Q (twoSiteKey i a b) := by rfl

/-- Site-`0` two-site coordinate `qCoeffAt Q 0 a b` for translation-invariant operators. -/
noncomputable def qCoeff {N : ℕ} [NeZero N]
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (a b : Spin1Tag) : ℂ := qCoeffAt Q 0 a b

theorem qCoeff_def {N : ℕ} [NeZero N]
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (a b : Spin1Tag) :
    qCoeff Q a b = qCoeffAt Q 0 a b := by rfl

end ConjugationAndStrings

section Normalization

private def optionAdj : Option Spin1Tag → Option Spin1Tag := Option.map Spin1Tag.adj

private lemma optionAdj_invol (x : Option Spin1Tag) : optionAdj (optionAdj x) = x := by
  rcases x with _ | a <;> simp [optionAdj]

private lemma spin1Basis_conjTranspose (x : Option Spin1Tag) :
    (spin1Basis x)ᴴ = spin1Basis (optionAdj x) := by rcases x with _ | a <;> simp [optionAdj]

private lemma repr_sum_apply {N : ℕ} [NeZero N] {β : Type*} (s : Finset β)
    (f : β → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis spin1Basis).repr (f x) α := by
  change (Finsupp.lapply α (R := ℂ)) ((piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x)) = _
  rw [map_sum, map_sum]; rfl

private lemma sum_M_lie {β A : Type*} [Ring A] (s : Finset β) (f : β → A) (y : A) :
    ⁅∑ x ∈ s, f x, y⁆ = ∑ x ∈ s, ⁅f x, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_M_sum {β A : Type*} [Ring A] (x : A) (s : Finset β) (f : β → A) :
    ⁅x, ∑ y ∈ s, f y⁆ = ∑ y ∈ s, ⁅x, f y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma smul_M_lie {α : Type*} [Fintype α] (c : ℂ) (X Y : Matrix α α ℂ) :
    ⁅c • X, Y⁆ = c • ⁅X, Y⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma add_M_lie {α : Type*} [Fintype α] (X Y Z : Matrix α α ℂ) :
    ⁅X + Y, Z⁆ = ⁅X, Z⁆ + ⁅Y, Z⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma lie_M_add {α : Type*} [Fintype α] (X Y Z : Matrix α α ℂ) :
    ⁅X, Y + Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ := by simp only [Ring.lie_def, mul_add, add_mul]; abel

private lemma sub_M_lie {α : Type*} [Fintype α] (X Y Z : Matrix α α ℂ) :
    ⁅X - Y, Z⁆ = ⁅X, Z⁆ - ⁅Y, Z⁆ := by simp only [Ring.lie_def, sub_mul, mul_sub]; abel

/-- Coordinate action of Hermitian conjugation `Mᴴ` in `piKroneckerBasis spin1Basis`. -/
theorem repr_spin1Basis_conjTranspose {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (Mᴴ) α =
      star ((piKroneckerBasis spin1Basis).repr M (Option.map Spin1Tag.adj ∘ α)) := by
  change (piKroneckerBasis spin1Basis).repr (Mᴴ) α =
    star ((piKroneckerBasis spin1Basis).repr M (optionAdj ∘ α))
  have hM : Mᴴ = ∑ β, star ((piKroneckerBasis spin1Basis).repr M (optionAdj ∘ β)) •
      piKroneckerBasis (ι := ZMod N) spin1Basis β := by
    conv_lhs => rw [← (piKroneckerBasis spin1Basis).sum_repr M]
    rw [Matrix.conjTranspose_sum]
    refine Fintype.sum_equiv ⟨(optionAdj ∘ ·), (optionAdj ∘ ·),
      fun β ↦ funext fun k ↦ optionAdj_invol (β k),
      fun β ↦ funext fun k ↦ optionAdj_invol (β k)⟩ _ _ fun β ↦ ?_
    simp only [Matrix.conjTranspose_smul, piKroneckerBasis_apply, Matrix.piKronecker_conjTranspose,
      spin1Basis_conjTranspose, Equiv.coe_fn_mk]
    have hfun : optionAdj ∘ optionAdj ∘ β = β := funext fun k ↦ optionAdj_invol (β k)
    rw [hfun]; rfl
  rw [hM, repr_sum_apply, Finset.sum_eq_single α
    (fun β _ h ↦ by
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h.symm,
        smul_zero])
    (by simp)]
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

private lemma stringLen_optionAdj {N : ℕ} [NeZero N] (α : ZMod N → Option Spin1Tag) :
    stringLen (Option.map Spin1Tag.adj ∘ α) = stringLen α := by
  have hs : stringSupport (Option.map Spin1Tag.adj ∘ α) = stringSupport α := by
    ext k; rcases h : α k with _ | a <;> simp [h]
  apply le_antisymm <;> rw [stringLen_le_iff]
  · obtain ⟨i, hi⟩ := (stringLen_le_iff α _).mp le_rfl; exact ⟨i, hs ▸ hi⟩
  · obtain ⟨i, hi⟩ := (stringLen_le_iff (Option.map Spin1Tag.adj ∘ α) _).mp le_rfl
    exact ⟨i, hs ▸ hi⟩

private lemma spin1Len_conjTranspose {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) : spin1Len N (Mᴴ) = spin1Len N M := by
  rw [spin1Len_def, spin1Len_def]
  apply le_antisymm <;> rw [opLen_le_iff] <;> intro α hnz
  · rw [repr_spin1Basis_conjTranspose, star_ne_zero] at hnz
    exact (stringLen_optionAdj α) ▸ (opLen_le_iff spin1Basis M _).mp le_rfl _ hnz
  · have hnz' : (piKroneckerBasis spin1Basis).repr (Mᴴ) (Option.map Spin1Tag.adj ∘ α) ≠ 0 := by
      have ha : Option.map Spin1Tag.adj ∘ (Option.map Spin1Tag.adj ∘ α) = α :=
        funext fun k ↦ optionAdj_invol (α k)
      rw [repr_spin1Basis_conjTranspose, ha, star_ne_zero]; exact hnz
    exact (stringLen_optionAdj α) ▸ (opLen_le_iff spin1Basis (Mᴴ) _).mp le_rfl _ hnz'

private lemma strictlyLocalProj_conjTranspose {N : ℕ} [NeZero N] (k : ℕ)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    (strictlyLocalProj spin1Basis k M)ᴴ = strictlyLocalProj spin1Basis k (Mᴴ) := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_spin1Basis_conjTranspose]
  by_cases h : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq _ _ _ ((stringLen_optionAdj α).trans h),
      repr_strictlyLocalProj_of_eq _ _ _ h, repr_spin1Basis_conjTranspose]
  · rw [repr_strictlyLocalProj_of_ne _ _ _ (fun hc ↦ h ((stringLen_optionAdj α).symm.trans hc)),
      repr_strictlyLocalProj_of_ne _ _ _ h, star_zero]

/-- Coordinate action of lattice translation `translateOp r M` in `piKroneckerBasis spin1Basis`. -/
theorem repr_spin1Basis_translateOp {N : ℕ} [NeZero N] (r : ZMod N)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (translateOp r M) α =
      (piKroneckerBasis spin1Basis).repr M (fun j ↦ α (j + r)) := by
  have hM : translateOp r M =
      ∑ β, (piKroneckerBasis spin1Basis).repr M (fun j ↦ β (j + r)) •
        piKroneckerBasis (ι := ZMod N) spin1Basis β := by
    conv_lhs =>
      rw [← (piKroneckerBasis spin1Basis).sum_repr M, ← translateAlgEquiv_apply N, map_sum]
    refine Fintype.sum_equiv ⟨fun β j ↦ β (j - r), fun β j ↦ β (j + r),
      fun β ↦ funext fun j ↦ by simp, fun β ↦ funext fun j ↦ by simp⟩ _ _ fun β ↦ ?_
    simp_rw [map_smul, translateAlgEquiv_apply N, piKroneckerBasis_apply, translateOp_piKronecker]
    dsimp only [Equiv.coe_fn_mk]
    have hβ : (fun j ↦ β (j + r - r)) = β := funext fun j ↦ by simp
    rw [hβ]
  rw [hM, repr_sum_apply, Finset.sum_eq_single α
    (fun β _ h ↦ by
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h.symm,
        smul_zero])
    (by simp)]
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

private lemma stringLen_shift {N : ℕ} [NeZero N] (r : ZMod N) (α : ZMod N → Option Spin1Tag) :
    stringLen (fun j ↦ α (j + r)) = stringLen α := by
  have hsub : ∀ (r : ZMod N) (β : ZMod N → Option Spin1Tag),
      stringLen (fun j ↦ β (j + r)) ≤ stringLen β := fun r β ↦ by
    obtain ⟨i, hi⟩ := (stringLen_le_iff β _).mp le_rfl
    refine (stringLen_le_iff _ _).mpr ⟨i - r, fun j hj ↦ ?_⟩
    obtain ⟨m, hm, hmr⟩ := mem_periodicArc_iff.mp
      (hi ((mem_stringSupport_iff β (j + r)).mpr ((mem_stringSupport_iff _ j).mp hj)))
    exact mem_periodicArc_iff.mpr ⟨m, hm, by linear_combination hmr⟩
  exact le_antisymm (hsub r α) (by simpa using hsub (-r) (fun j ↦ α (j + r)))

private lemma strictlyLocalProj_translateOp {N : ℕ} [NeZero N] (r : ZMod N) (k : ℕ)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    translateOp r (strictlyLocalProj spin1Basis k M) =
      strictlyLocalProj spin1Basis k (translateOp r M) := by
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_spin1Basis_translateOp]
  by_cases h : stringLen α = k
  · rw [repr_strictlyLocalProj_of_eq _ _ _ ((stringLen_shift r α).trans h),
      repr_strictlyLocalProj_of_eq _ _ _ h, repr_spin1Basis_translateOp]
  · rw [repr_strictlyLocalProj_of_ne _ _ _ (fun hc ↦ h ((stringLen_shift r α).symm.trans hc)),
      repr_strictlyLocalProj_of_ne _ _ _ h]

private lemma translateOp_conjTranspose {N : ℕ} (r : ZMod N)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) : (translateOp r M)ᴴ = translateOp r (Mᴴ) := by
  ext x y; simp [translateOp_def, Matrix.conjTranspose_apply]

private lemma translateOp_translateOp {N : ℕ} (r₁ r₂ : ZMod N)
    (M : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    translateOp r₁ (translateOp r₂ M) = translateOp (r₁ + r₂) M := by
  ext x y; simp only [translateOp_def, Matrix.submatrix_apply]
  congr 1 <;> funext j <;> congr 1 <;> ring

private lemma iteratedDoublingSum_three_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (J : U1Couplings) :
    (iteratedDoublingSum (u1H2 N J) 3)ᴴ = -iteratedDoublingSum (u1H2 N J) 3 := by
  rw [iteratedDoublingSum_def, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two]
  simp only [Nat.reduceSub, Nat.cast_one, Ring.lie_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, u1H2_conjTranspose hN]
  abel

private lemma translateOp_iteratedDoublingSum_three {N : ℕ} [NeZero N] (J : U1Couplings)
    (r : ZMod N) :
    translateOp r (iteratedDoublingSum (u1H2 N J) 3) = iteratedDoublingSum (u1H2 N J) 3 := by
  rw [iteratedDoublingSum_def, ← translateAlgEquiv_apply N, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun i ↦ ?_
  change (translateAlgEquiv N r) (iteratedDoublingAt (u1H2 N J) 3 i) =
    iteratedDoublingAt (u1H2 N J) 3 (i + r)
  rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two,
    iteratedDoublingAt_succ _ (by omega) (i + r), iteratedDoublingAt_two]
  simp only [Nat.reduceSub, Nat.cast_one, Ring.lie_def]
  simp_rw [map_sub, map_mul, translateAlgEquiv_apply N, translateOp_u1H2,
    show i + 1 + r = i + r + 1 by ring]

private lemma opLen_univ_sum_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : ZMod N → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)
    (hf : ∀ r : ZMod N, opLen spin1Basis (f r) ≤ k) :
    opLen spin1Basis (∑ r : ZMod N, f r) ≤ k := by
  rw [opLen_le_iff]; intro α hnz; rw [repr_sum_apply] at hnz
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  exact (opLen_le_iff _ _ _).mp (hf r) α hr

/-- Normalization of a $3$-local witness `Q` with nonzero $3$-local doubling projection and
`spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2` to an anti-Hermitian, translation-invariant witness `Q'`
with unit coefficient on `iteratedDoublingSum (u1H2 N J) 3` (`\label{app:Ceq}`, line 1058). -/
theorem threeLocal_canonical_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ_len : opLen spin1Basis Q ≤ 3)
    {c : ℂ} (hc : c ≠ 0)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = c • iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) :
    ∃ Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      Q'ᴴ = -Q' ∧ (∀ r : ZMod N, translateOp r Q' = Q') ∧
      opLen spin1Basis Q' ≤ 3 ∧
      strictlyLocalProj spin1Basis 3 Q' = iteratedDoublingSum (u1H2 N J) 3 ∧
      spin1Len N ⁅Q', u1Hamiltonian N J⁆ ≤ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let X3 := iteratedDoublingSum (u1H2 N J) 3
  let Q₁ := c⁻¹ • Q
  have hQ₁_len : opLen spin1Basis Q₁ ≤ 3 := (opLen_smul_le spin1Basis c⁻¹ Q).trans hQ_len
  have hQ₁_proj : strictlyLocalProj spin1Basis 3 Q₁ = X3 := by
    rw [map_smul, hQ_proj, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hQ₁_comm : opLen spin1Basis ⁅Q₁, u1Hamiltonian N J⁆ ≤ 2 := by
    dsimp only [Q₁]; rw [smul_M_lie]
    exact (opLen_smul_le _ _ _).trans (by simpa [spin1Len_def] using hQ_comm)
  let Q₂ := ((1 : ℂ) / 2) • (Q₁ - Q₁ᴴ)
  have hQ₂_herm : Q₂ᴴ = -Q₂ := by
    simp only [Q₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]
    rw [← smul_neg, neg_sub]
  have hQ₂_len : opLen spin1Basis Q₂ ≤ 3 := by
    refine (opLen_smul_le _ _ _).trans ?_
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Q₁ᴴ)]
    refine (opLen_add_le _ _ _).trans (max_le hQ₁_len ((opLen_smul_le _ _ _).trans ?_))
    simpa [spin1Len_def] using (spin1Len_conjTranspose Q₁).trans_le
      (by simpa [spin1Len_def] using hQ₁_len)
  have hQ₂_proj : strictlyLocalProj spin1Basis 3 Q₂ = X3 := by
    rw [map_smul, map_sub, hQ₁_proj, ← strictlyLocalProj_conjTranspose, hQ₁_proj,
      iteratedDoublingSum_three_conjTranspose hN2, sub_neg_eq_add, ← two_smul ℂ X3, smul_smul]
    norm_num
  have hQ₂_comm : opLen spin1Basis ⁅Q₂, u1Hamiltonian N J⁆ ≤ 2 := by
    have hconj : ⁅Q₁ᴴ, u1Hamiltonian N J⁆ = -⁅Q₁, u1Hamiltonian N J⁆ᴴ := by
      conv_lhs => rw [← u1Hamiltonian_conjTranspose hN2 J]
      simp only [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, neg_sub]
    have hce : ⁅Q₂, u1Hamiltonian N J⁆ =
        ((1 : ℂ) / 2) • (⁅Q₁, u1Hamiltonian N J⁆ + ⁅Q₁, u1Hamiltonian N J⁆ᴴ) := by
      dsimp only [Q₂]; rw [smul_M_lie, sub_M_lie, hconj, sub_neg_eq_add]
    rw [hce]; refine (opLen_smul_le _ _ _).trans ((opLen_add_le _ _ _).trans (max_le hQ₁_comm ?_))
    simpa [spin1Len_def] using (spin1Len_conjTranspose ⁅Q₁, u1Hamiltonian N J⁆).trans_le
      (by simpa [spin1Len_def] using hQ₁_comm)
  let Q' := ((1 : ℂ) / N) • ∑ r : ZMod N, translateOp r Q₂
  refine ⟨Q', ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Q']; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp_rw [translateOp_conjTranspose, hQ₂_herm, ← translateAlgEquiv_apply N, map_neg,
      Finset.sum_neg_distrib, smul_neg]
    simp
  · intro r; rw [← translateAlgEquiv_apply N, map_smul, map_sum]; congr 1
    simp only [translateAlgEquiv_apply N, translateOp_translateOp]
    exact Fintype.sum_equiv (Equiv.addLeft r) _ _ fun _ ↦ rfl
  · exact (opLen_smul_le _ _ _).trans (opLen_univ_sum_le _ fun r ↦ by
      simpa [opLen_translateOp] using hQ₂_len)
  · rw [map_smul, map_sum]
    have hsum : (∑ r : ZMod N, strictlyLocalProj spin1Basis 3 (translateOp r Q₂)) =
        (N : ℂ) • X3 := by
      have : ∀ r, strictlyLocalProj spin1Basis 3 (translateOp r Q₂) = X3 := fun r ↦ by
        rw [← strictlyLocalProj_translateOp, hQ₂_proj]
        exact translateOp_iteratedDoublingSum_three J r
      simp [this, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, smul_smul, one_div, inv_mul_cancel₀ hNc, one_smul]
  · have hce : ⁅Q', u1Hamiltonian N J⁆ =
        ((1 : ℂ) / N) • ∑ r : ZMod N, translateOp r ⁅Q₂, u1Hamiltonian N J⁆ := by
      dsimp only [Q']; rw [smul_M_lie, sum_M_lie]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_lhs => rw [← translateOp_u1Hamiltonian N J r]
      simp_rw [Ring.lie_def, ← translateAlgEquiv_apply N]
      simp only [← map_mul, ← map_sub]
    rw [hce, spin1Len_def]
    exact (opLen_smul_le _ _ _).trans (opLen_univ_sum_le _ fun r ↦ by
      simpa [opLen_translateOp] using hQ₂_comm)

end Normalization

section LocalSiteReduction

private lemma u1H2_mem_strictlyLocalAt {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings)
    (i : ZMod N) : u1H2 N J i ∈ strictlyLocalAtSubmodule spin1Basis 2 i := by
  rw [u1H2_def]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (bondOp_mem_strictlyLocalAtSubmodule_two spin1Basis spin1Basis_none spin1Basis_trace_some
      hN i (spin1TagMatrix_trace a) (spin1TagMatrix_trace a.adj))

private lemma u1H1_mem_support {N : ℕ} [NeZero N] (J : U1Couplings) (i : ZMod N) :
    u1H1 N J i ∈ supportSubmodule spin1Basis {i} := by
  rw [u1H1_def]
  exact Submodule.smul_mem _ _
    (subsystemLift_mem_supportSubmodule spin1Basis spin1Basis_none i opF0)

private lemma site_ne_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

private lemma site_ne_two {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i ≠ i + 2 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma periodicArc3_eq_of_subset {N : ℕ} (hN : 6 ≤ N) {i j : ZMod N}
    (hi : i ∈ periodicArc N j 3) (hi2 : i + 2 ∈ periodicArc N j 3) : j = i := by
  obtain ⟨r₀, _, h₀⟩ := mem_periodicArc_iff.mp hi
  obtain ⟨r₂, _, h₂⟩ := mem_periodicArc_iff.mp hi2
  have heq : j + ((r₀ + 2 : ℕ) : ZMod N) = j + (r₂ : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc, h₀, h₂]
  have := periodicArc_injOn (by omega : 5 ≤ N) j (by omega : r₀ + 2 < 5) (by omega : r₂ < 5) heq
  have : r₀ = 0 := by omega
  simpa [this] using h₀

private lemma mem_tripleKey_support {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) (z : ZMod N) :
    tripleKey i a b c z ≠ none ↔ z = i ∨ z = i + 1 ∨ z = i + 2 := by
  rw [tripleKey_apply]; split_ifs <;> simp_all

private lemma threeSite_diff_ne_three {N : ℕ} (hN : 6 ≤ N) {i x y : ZMod N}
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

private lemma repr_G3_u1H2_eq_zero_of_ne {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (i j k : ZMod N) (a b c : Spin1Tag) (hkeep : ¬ (j = i ∧ (k = i ∨ k = i + 1))) :
    (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 j, u1H2 N J k⁆ (tripleKey i a b c) = 0 := by
  have hH2 := u1H2_mem_strictlyLocalAt (by omega : 2 ≤ N) J
  have hG3 : ∀ m, iteratedDoublingAt (u1H2 N J) 3 m ∈ strictlyLocalAtSubmodule spin1Basis 3 m :=
    iteratedDoublingAt_mem_strictlyLocalAt spin1Basis spin1Basis_none spin1Basis_trace_some
      hH2 (by omega) (by omega)
  have hG3s : ∀ m, iteratedDoublingAt (u1H2 N J) 3 m ∈
      supportSubmodule spin1Basis (periodicArc N m 3) :=
    fun m ↦ strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 m (hG3 m)
  by_cases hk : k = j ∨ k = j + 1
  · have hmem : ⁅iteratedDoublingAt (u1H2 N J) 3 j, u1H2 N J k⁆ ∈
        supportSubmodule spin1Basis (periodicArc N j 3) := by
      refine supportSubmodule_mono spin1Basis (Finset.union_subset (Finset.Subset.refl _) ?_)
        (commutator_mem_supportSubmodule_union spin1Basis spin1Basis_none (hG3s j)
          (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 2 k (hH2 k)))
      intro z hz; obtain ⟨r, _, hrz⟩ := mem_periodicArc_iff.mp hz
      rcases hk with rfl | rfl
      · exact mem_periodicArc_iff.mpr ⟨r, by omega, hrz⟩
      · exact mem_periodicArc_iff.mpr
          ⟨1 + r, by omega, by rw [Nat.cast_add, Nat.cast_one]; linear_combination hrz⟩
    by_contra hnz
    have hsub := (mem_supportSubmodule_iff ..).mp hmem (tripleKey i a b c) hnz
    have hji := periodicArc3_eq_of_subset hN
      (hsub ((mem_tripleKey_support i a b c i).mpr (Or.inl rfl) |> (mem_stringSupport_iff _ _).mpr))
      (hsub ((mem_tripleKey_support i a b c _).mpr (Or.inr (Or.inr rfl)) |>
        (mem_stringSupport_iff _ _).mpr))
    subst hji; exact hkeep ⟨rfl, hk⟩
  · push Not at hk; by_contra hnz
    by_cases hjm1 : k = j - 1
    · subst hjm1
      have hG3' : iteratedDoublingAt (u1H2 N J) 3 ((j - 1) + 1) ∈
          strictlyLocalAtSubmodule spin1Basis 3 ((j - 1) + 1) := by
        rw [sub_add_cancel]; exact hG3 j
      have hmem := commutator_mem_strictlyLocalAt_of_left_overlap spin1Basis spin1Basis_none
        spin1Basis_trace_some (l := 3) (by omega) hN (i := j - 1) hG3' (hH2 (j - 1))
      rw [sub_add_cancel] at hmem
      have hst := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hmem _ hnz)
      have h1 := (mem_tripleKey_support i a b c (j - 1)).mp hst.2.2.1
      have h2 := (mem_tripleKey_support i a b c _).mp hst.2.2.2
      exact threeSite_diff_ne_three hN h1 h2 (by simp)
    · by_cases hjp2 : k = j + 2
      · subst hjp2
        have hmem := commutator_mem_strictlyLocalAt_of_right_overlap spin1Basis spin1Basis_none
          spin1Basis_trace_some (l := 3) (by omega) hN (i := j)
          (hG3 j) (by simpa [add_assoc, one_add_one_eq_two] using hH2 (j + 2))
        have hst := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hmem _ hnz)
        have h1 := (mem_tripleKey_support i a b c j).mp hst.2.2.1
        have h2 := (mem_tripleKey_support i a b c _).mp hst.2.2.2
        exact threeSite_diff_ne_three hN h1 h2 (by simp)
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

private lemma sum_eq_add_two {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) (f : ZMod N → ℂ)
    (hf : ∀ k, k ≠ i → k ≠ i + 1 → f k = 0) : ∑ k : ZMod N, f k = f i + f (i + 1) := by
  have h01 := site_ne_one hN i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun k hk ↦ hf k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)), add_zero]

private lemma sum_eq_add_three {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : ZMod N) (f : ZMod N → ℂ)
    (hf : ∀ k, k ≠ i → k ≠ i + 1 → k ≠ i + 2 → f k = 0) :
    ∑ k : ZMod N, f k = f i + f (i + 1) + f (i + 2) := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two hN i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩),
    Finset.sum_eq_zero (fun k hk ↦ hf k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hk))) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)), add_zero]; ring

/-- Reduction of the length-$3$ coordinate `(piKroneckerBasis spin1Basis).repr ⁅Q, H⁆ (tripleKey i
a b c)` to the anchored $X^{(3)}$ and $X^{(2)}$ commutators at site `i`. -/
theorem threeSite_comm_eq_zero {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ_len : opLen spin1Basis Q ≤ 3)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) (i : ZMod N) (a b c : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr
      (⁅iteratedDoublingAt (u1H2 N J) 3 i,
          u1H2 N J i + u1H2 N J (i + 1) + u1H1 N J i + u1H1 N J (i + 1) + u1H1 N J (i + 2)⁆ +
        ⁅localPartAt spin1Basis 2 i (strictlyLocalProj spin1Basis 2 Q), u1H2 N J (i + 1)⁆ +
        ⁅localPartAt spin1Basis 2 (i + 1) (strictlyLocalProj spin1Basis 2 Q), u1H2 N J i⁆)
      (tripleKey i a b c) = 0 := by
  have hH2 := u1H2_mem_strictlyLocalAt (by omega : 2 ≤ N) J
  have hH1 := u1H1_mem_support (N := N) J
  let X3 := strictlyLocalProj spin1Basis 3 Q
  let X2 := strictlyLocalProj spin1Basis 2 Q
  let R1 := Q - X3 - X2
  have hR1_len : opLen spin1Basis R1 ≤ 1 := by
    rw [opLen_le_iff]; intro α hnz
    have hqle := (opLen_le_iff spin1Basis Q 3).mp hQ_len α
    have h2 : stringLen α ≠ 2 := fun h ↦ by
      simp [R1, X3, X2, repr_strictlyLocalProj_of_eq _ _ _ h,
        repr_strictlyLocalProj_of_ne _ _ _ (by omega : stringLen α ≠ 3)] at hnz
    have h3 : stringLen α ≠ 3 := fun h ↦ by
      simp [R1, X3, X2, repr_strictlyLocalProj_of_eq _ _ _ h,
        repr_strictlyLocalProj_of_ne _ _ _ (by omega : stringLen α ≠ 2)] at hnz
    have hqnz : (piKroneckerBasis spin1Basis).repr Q α ≠ 0 := fun hq ↦ by
      apply hnz; simp only [R1, X3, X2, map_sub, Finsupp.sub_apply]
      by_cases h2' : stringLen α = 2 <;> by_cases h3' : stringLen α = 3 <;>
        simp [hq, repr_strictlyLocalProj_of_eq, repr_strictlyLocalProj_of_ne, h2', h3']
    have := hqle hqnz; omega
  have hproj3_eq : strictlyLocalProj spin1Basis 3 ⁅X3 + X2, u1Hamiltonian N J⁆ = 0 := by
    have hcomm_Q : strictlyLocalProj spin1Basis 3 ⁅Q, u1Hamiltonian N J⁆ = 0 :=
      strictlyLocalProj_eq_zero_of_opLen_lt spin1Basis
        (Nat.lt_succ_of_le (by simpa [spin1Len_def] using hQ_comm))
    have hcomm_R1 : strictlyLocalProj spin1Basis 3 ⁅R1, u1Hamiltonian N J⁆ = 0 := by
      refine strictlyLocalProj_eq_zero_of_opLen_lt spin1Basis ?_
      rw [u1Hamiltonian_def]
      exact (opLen_commutator_le_succ spin1Basis spin1Basis_none hH2 hH1 hR1_len).trans_lt
        (by omega)
    have hQeq : Q = X3 + X2 + R1 := by simp [R1]
    rw [hQeq, add_M_lie, map_add, hcomm_R1, add_zero] at hcomm_Q; exact hcomm_Q
  have hstr_len : stringLen (tripleKey i a b c) = 3 := by
    refine IsStringAt.stringLen_eq (k := 3) (i := i) ?_ (by omega)
    have h02 := (site_ne_two (by omega) i).symm
    have h12 : i + 2 ≠ i + 1 := fun h ↦ (site_ne_one (by omega) i).symm (by linear_combination h)
    refine (isStringAt_def ..).mpr ⟨by omega, fun z hz ↦ ?_, by simp [tripleKey_apply],
      by simp [tripleKey_apply, h02, h12]⟩
    rw [mem_stringSupport_iff, mem_tripleKey_support] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩
    · exact mem_periodicArc_iff.mpr ⟨1, by omega, by simp⟩
    · exact mem_periodicArc_iff.mpr ⟨2, by omega, by simp⟩
  have hrepr_zero :
      (piKroneckerBasis spin1Basis).repr ⁅X3, u1Hamiltonian N J⁆ (tripleKey i a b c) +
        (piKroneckerBasis spin1Basis).repr (strictlyLocalProj spin1Basis 3 ⁅X2, u1Hamiltonian N J⁆)
          (tripleKey i a b c) = 0 := by
    have h0 := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (tripleKey i a b c)) hproj3_eq
    rw [add_M_lie, map_add, map_add, Finsupp.add_apply,
      repr_strictlyLocalProj_of_eq _ _ _ hstr_len] at h0
    simpa using h0
  have hG3s : ∀ m, iteratedDoublingAt (u1H2 N J) 3 m ∈
      supportSubmodule spin1Basis (periodicArc N m 3) := fun m ↦
    strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 m
      (iteratedDoublingAt_mem_strictlyLocalAt spin1Basis spin1Basis_none spin1Basis_trace_some
        hH2 (by omega) (by omega) m)
  have hH1_zero : ∀ j k : ZMod N, ¬ (j = i ∧ k ∈ periodicArc N i 3) →
      (piKroneckerBasis spin1Basis).repr
        ⁅iteratedDoublingAt (u1H2 N J) 3 j, u1H1 N J k⁆ (tripleKey i a b c) = 0 := by
    intro j k hk
    by_cases hkj : k ∈ periodicArc N j 3
    · have hji : j ≠ i := fun h ↦ hk ⟨h, h ▸ hkj⟩
      have hmem : ⁅iteratedDoublingAt (u1H2 N J) 3 j, u1H1 N J k⁆ ∈
          supportSubmodule spin1Basis (periodicArc N j 3) :=
        supportSubmodule_mono spin1Basis
          (Finset.union_subset (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hkj))
          (commutator_mem_supportSubmodule_union spin1Basis spin1Basis_none (hG3s j) (hH1 k))
      by_contra hnz
      have hsub := (mem_supportSubmodule_iff ..).mp hmem (tripleKey i a b c) hnz
      exact hji (periodicArc3_eq_of_subset hN
        (hsub ((mem_stringSupport_iff _ _).mpr
          ((mem_tripleKey_support i a b c i).mpr (Or.inl rfl))))
        (hsub ((mem_stringSupport_iff _ _).mpr
          ((mem_tripleKey_support i a b c _).mpr (Or.inr (Or.inr rfl))))))
    · rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint spin1Basis spin1Basis_none
        (Finset.disjoint_singleton_right.mpr hkj) (hG3s j) (hH1 k), map_zero, Finsupp.zero_apply]
  have hX3_part : (piKroneckerBasis spin1Basis).repr ⁅X3, u1Hamiltonian N J⁆ (tripleKey i a b c) =
      (piKroneckerBasis spin1Basis).repr ⁅iteratedDoublingAt (u1H2 N J) 3 i,
        u1H2 N J i + u1H2 N J (i + 1) + u1H1 N J i + u1H1 N J (i + 1) + u1H1 N J (i + 2)⁆
        (tripleKey i a b c) := by
    have hX3eq : X3 = ∑ j, iteratedDoublingAt (u1H2 N J) 3 j := by
      rw [← iteratedDoublingSum_def]; exact hQ_proj
    rw [hX3eq, sum_M_lie, repr_sum_apply, Finset.sum_eq_single i]
    · rw [u1Hamiltonian_def, lie_M_sum, repr_sum_apply]
      simp_rw [lie_M_add, map_add, Finsupp.add_apply, Finset.sum_add_distrib]
      rw [sum_eq_add_two (by omega) i _ (fun k h0 h1 ↦
          repr_G3_u1H2_eq_zero_of_ne hN J i i k a b c fun ⟨_, hk⟩ ↦ by
            rcases hk with rfl | rfl <;> contradiction),
        sum_eq_add_three (by omega) i _ (fun k h0 h1 h2 ↦ hH1_zero i k fun ⟨_, hm⟩ ↦ by
          obtain ⟨r, hr, hrk⟩ := mem_periodicArc_iff.mp hm
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
            simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at hrk <;>
            [exact h0 hrk.symm; exact h1 hrk.symm; exact h2 hrk.symm])]
      ring
    · intro j _ hji; rw [u1Hamiltonian_def, lie_M_sum, repr_sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [lie_M_add, map_add, Finsupp.add_apply,
          repr_G3_u1H2_eq_zero_of_ne hN J i j k a b c (fun ⟨h, _⟩ ↦ hji h),
          hH1_zero j k (fun ⟨h, _⟩ ↦ hji h), add_zero]
    · simp
  have hX2_part : (piKroneckerBasis spin1Basis).repr
      (strictlyLocalProj spin1Basis 3 ⁅X2, u1Hamiltonian N J⁆) (tripleKey i a b c) =
      (piKroneckerBasis spin1Basis).repr
        (⁅localPartAt spin1Basis 2 i X2, u1H2 N J (i + 1)⁆ +
          ⁅localPartAt spin1Basis 2 (i + 1) X2, u1H2 N J i⁆) (tripleKey i a b c) := by
    rw [u1Hamiltonian_def, strictlyLocalProj_commutator_eq spin1Basis spin1Basis_none
      spin1Basis_trace_some hH2 hH1 (l := 2) (by omega) (by omega)
      (strictlyLocalProj_mem spin1Basis 2 Q), repr_sum_apply]
    simp only [Nat.reduceSub, Nat.cast_one]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hmem : ⁅localPartAt spin1Basis 2 j X2, u1H2 N J (j + 1)⁆ +
          ⁅localPartAt spin1Basis 2 (j + 1) X2, u1H2 N J j⁆ ∈
            supportSubmodule spin1Basis (periodicArc N j 3) :=
        Submodule.add_mem _
          (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 j
            (commutator_mem_strictlyLocalAt_of_right_overlap spin1Basis spin1Basis_none
              spin1Basis_trace_some (l := 2) (by omega) (by omega)
              (localPartAt_mem spin1Basis 2 j X2) (by simpa using hH2 (j + 1))))
          (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 3 j
            (commutator_mem_strictlyLocalAt_of_left_overlap spin1Basis spin1Basis_none
              spin1Basis_trace_some (l := 2) (by omega) (by omega)
              (localPartAt_mem spin1Basis 2 (j + 1) X2) (hH2 j)))
      by_contra hnz
      have hsub := (mem_supportSubmodule_iff ..).mp hmem (tripleKey i a b c) hnz
      exact hji (periodicArc3_eq_of_subset hN
        (hsub ((mem_stringSupport_iff _ _).mpr
          ((mem_tripleKey_support i a b c i).mpr (Or.inl rfl))))
        (hsub ((mem_stringSupport_iff _ _).mpr
          ((mem_tripleKey_support i a b c _).mpr (Or.inr (Or.inr rfl))))))
    · simp
  simp only [map_add, Finsupp.add_apply] at hX2_part ⊢
  dsimp only [X2] at hX2_part
  rw [← hX3_part, add_assoc, ← hX2_part]
  exact hrepr_zero

end LocalSiteReduction

end Papers.arxiv_2608_17548

end
