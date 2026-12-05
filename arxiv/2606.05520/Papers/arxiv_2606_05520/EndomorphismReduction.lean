module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.End
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2606_05520.PrimePowerSetup

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Coset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Cyclic Endomorphism Operators, Shear Reductions, and Prime-Power Specialization

This module formalizes the algebraic endomorphism operators $(T_1, T_2, S)$, the cyclic second
cohomology quotient model $\bigl(\ker T_1 \cap \ker T_2\bigr) / \mathrm{Im}(S)$, the explicit
$2$-cocycle formulas $(\alpha_\gamma, f_{\mathfrak{f}_0})$, the two shear coordinate reductions
via $\Phi(x, y) = (x + cy, y)$ and $\Phi(x, y) = (x, y + cx)$, the prime-power specialization to
multiplication endomorphisms on $\mathbb{Z}/p^r\mathbb{Z}$, and reusable coset-transversal
criteria from `arXiv:2606.05520v1`. All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.IsCyclicEndPair`,
  `Papers.arxiv_2606_05520.sub_mul_pow_of_comm_rel`,
  `Papers.arxiv_2606_05520.add_mul_pow_of_comm_rel`,
  `Papers.arxiv_2606_05520.isCyclicEndPair_iff_three`: cyclic endomorphism compatibility
  system on an abelian group $I$ and binomial-type power formulas under $BA - AB = BAB$.
- `Papers.arxiv_2606_05520.normEnd`, `Papers.arxiv_2606_05520.T1End`,
  `Papers.arxiv_2606_05520.T2End`, `Papers.arxiv_2606_05520.SEnd`,
  `Papers.arxiv_2606_05520.SEnd_mem_ker`, `Papers.arxiv_2606_05520.CyclicH2Model`:
  cyclic cohomology operators on $I \times I$, inclusion $\mathrm{Im}(S) \subseteq \ker T_1 \cap
  \ker T_2$, and the resulting cocycle-modulo-coboundary quotient group.
- `Papers.arxiv_2606_05520.alphaCocycle`, `Papers.arxiv_2606_05520.fCocycle`,
  `Papers.arxiv_2606_05520.fCocycle_eq_geom_sum`: explicit cyclic $2$-cocycle maps on
  $\mathbb{Z}/d\mathbb{Z}$ and geometric-sum compression of $f_{\mathfrak{f}_0}$.
- `Papers.arxiv_2606_05520.PhiA`, `Papers.arxiv_2606_05520.tildeT1A`,
  `Papers.arxiv_2606_05520.tildeT2A`, `Papers.arxiv_2606_05520.tildeSA`,
  `Papers.arxiv_2606_05520.PhiABarEquiv`, `Papers.arxiv_2606_05520.PhiB`,
  `Papers.arxiv_2606_05520.tildeT1B`, `Papers.arxiv_2606_05520.tildeT2B`,
  `Papers.arxiv_2606_05520.tildeSB`, `Papers.arxiv_2606_05520.PhiBBarEquiv`: shear
  automorphisms, transformed operators, induced quotient isomorphisms, and simplified operator
  identities for the cases $c(BA + A - 1) = d \cdot 1$ and $BA + A - 1 = cd \cdot 1$.
- `Papers.arxiv_2606_05520.mulEnd`, `Papers.arxiv_2606_05520.isCyclicEndPair_mulEnd_iff`,
  `Papers.arxiv_2606_05520.T1Zp`, `Papers.arxiv_2606_05520.T2Zp`,
  `Papers.arxiv_2606_05520.SZp`, `Papers.arxiv_2606_05520.H2ModelZp`,
  `Papers.arxiv_2606_05520.IsCompleteCosetRepSet`: specialization to multiplication
  endomorphisms on $\mathbb{Z}/p^r\mathbb{Z}$ and finite-cardinality coset-representative
  criteria.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Subsection 1.5 (`\label{sub 1.11}`, equations `\label{condiciones para A y B}`, lines 425–463):
    `IsCyclicEndPair`, `sub_mul_pow_of_comm_rel`, `add_mul_pow_of_comm_rel`,
    `isCyclicEndPair_iff_three`, `normEnd`, `T1End`, `T2End`, `SEnd`, `SEnd_mem_ker`,
    `CyclicH2Model`, `alphaCocycle`, `fCocycle`, `fCocycle_eq_geom_sum`.
  - Subsubsection 1.5.1, case a (`\label{two particular cases}`, equations `\label{paco1}`,
    `\label{eq2}`–`\label{eq4}`, lines 470–512): `PhiA`, `tildeT1A`,
    `tildeT2A`, `tildeSA`, `PhiABarEquiv`, `tildeT1A_apply`, `tildeT2A_apply`, `tildeSA_apply`,
    `caseA_c_mul_BA_sub_B`, `caseA_c_mul_B_add_A_sub_one`, `caseA_c_BA_eq_c_AB_and_c_B_sq`.
  - Subsubsection 1.5.1, case b (equations `\label{paco2}`, `\label{eqq2'}`–`\label{eqq4'}`,
    lines 515–569):
    `PhiB`, `tildeT1B`, `tildeT2B`, `tildeSB`, `PhiBBarEquiv`, `tildeT1B_apply`,
    `tildeT2B_apply`, `tildeSB_apply`, `caseB_BA_sub_B`, `caseB_B_add_A`,
    `caseB_BA_eq_AB_and_B_sq`, `caseB_geom_operator_eq`, `tildeT1B_eq_simplified`,
    `tildeT2B_eq_simplified`.
  - Section 2 setup (equations `\label{pep2pr}`, lines 597–623) and finite
    coset-transversal arguments (lines 1235–1243, 1411–1439, 1463–1490): `mulEnd`,
    `isCyclicEndPair_mulEnd_iff`, `T1Zp`, `T2Zp`, `SZp`, `H2ModelZp`, `IsCompleteCosetRepSet`,
    `isCompleteCosetRepSet_iff_bijective_quotientMk`, `isCompleteCosetRepSet_of_card`,
    `IsCompleteCosetRepSet.map_addEquiv`, `IsCompleteCosetRepSet.map_PhiA`,
    `IsCompleteCosetRepSet.map_PhiB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05520

/-! ### General cyclic endomorphism pairs and power identities -/

/-- Compatibility system on endomorphisms $A, B \in \mathrm{End}(I)$ of an abelian group $I$
parameterizing cyclic actions of order $d$: $A^d = 1$, $(A - AB)^d = 1$, $dB = 0$, and
$BA - AB = BAB$. -/
def IsCyclicEndPair {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) : Prop :=
  A ^ d = 1 ∧ (A - A * B) ^ d = 1 ∧ d • B = 0 ∧ B * A - A * B = B * A * B

/-- Definitional equality for `IsCyclicEndPair`. -/
theorem isCyclicEndPair_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) :
    IsCyclicEndPair d A B =
      (A ^ d = 1 ∧ (A - A * B) ^ d = 1 ∧ d • B = 0 ∧ B * A - A * B = B * A * B) := by rfl

/-- Logical equivalence for `IsCyclicEndPair`. -/
@[simp, grind =]
theorem isCyclicEndPair_iff {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} :
    IsCyclicEndPair d A B ↔
      A ^ d = 1 ∧ (A - A * B) ^ d = 1 ∧ d • B = 0 ∧ B * A - A * B = B * A * B := by rfl

/-- Under $BA - AB = BAB$ in any ring, $(A - AB)^n = A^n - n \cdot A^n B$ for all
$n \in \mathbb{N}$. -/
theorem sub_mul_pow_of_comm_rel {R : Type*} [Ring R] {A B : R}
    (hbab : B * A - A * B = B * A * B) (n : ℕ) :
    (A - A * B) ^ n = A ^ n - n • (A ^ n * B) := by
  have hrel : B * A - B * A * B = A * B := by
    calc B * A - B * A * B = B * A - (B * A - A * B) := by rw [← hbab]
      _ = A * B := by abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ]
    have hstep : n • (A ^ n * B) * A - n • (A ^ n * B) * (A * B) = n • (A ^ (n + 1) * B) := by
      rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub]
      congr 1
      calc A ^ n * B * A - A ^ n * B * (A * B)
          = A ^ n * (B * A - B * A * B) := by noncomm_ring
        _ = A ^ n * (A * B) := by rw [hrel]
        _ = A ^ (n + 1) * B := by rw [pow_succ]; noncomm_ring
    rw [show A ^ n * (A * B) = A ^ (n + 1) * B by rw [pow_succ, mul_assoc], hstep, succ_nsmul]
    abel

/-- Under $BA - AB = BAB$ in any ring, $(A + BA)^n = A^n + n \cdot B A^n$ for all
$n \in \mathbb{N}$. -/
theorem add_mul_pow_of_comm_rel {R : Type*} [Ring R] {A B : R}
    (hbab : B * A - A * B = B * A * B) (n : ℕ) :
    (A + B * A) ^ n = A ^ n + n • (B * A ^ n) := by
  have hrel : A * B + B * A * B = B * A := eq_of_sub_eq_zero (by rw [← hbab]; abel)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, mul_add, mul_add, ← pow_succ']
    have hstep : A * n • (B * A ^ n) + B * A * n • (B * A ^ n) = n • (B * A ^ (n + 1)) := by
      rw [mul_smul_comm, mul_smul_comm, ← smul_add]
      congr 1
      calc A * (B * A ^ n) + B * A * (B * A ^ n)
          = (A * B + B * A * B) * A ^ n := by noncomm_ring
        _ = (B * A) * A ^ n := by rw [hrel]
        _ = B * A ^ (n + 1) := by rw [pow_succ']; noncomm_ring
    rw [show B * A * A ^ n = B * A ^ (n + 1) by rw [pow_succ', mul_assoc]]
    calc A ^ (n + 1) + A * n • (B * A ^ n) + (B * A ^ (n + 1) + B * A * n • (B * A ^ n))
        = A ^ (n + 1) + B * A ^ (n + 1) + (A * n • (B * A ^ n) + B * A * n • (B * A ^ n)) := by
          abel
      _ = A ^ (n + 1) + (n + 1) • (B * A ^ (n + 1)) := by rw [hstep, succ_nsmul]; abel

/-- In `IsCyclicEndPair d A B`, the condition $(A - AB)^d = 1$ is automatic from $A^d = 1$,
$dB = 0$, and $BA - AB = BAB$. -/
theorem isCyclicEndPair_iff_three {I : Type*} [AddCommGroup I] (d : ℕ)
    (A B : AddMonoid.End I) :
    IsCyclicEndPair d A B ↔ A ^ d = 1 ∧ d • B = 0 ∧ B * A - A * B = B * A * B := by
  rw [isCyclicEndPair_iff]
  constructor
  · rintro ⟨ha, _, hdb, hbab⟩
    exact ⟨ha, hdb, hbab⟩
  · rintro ⟨ha, hdb, hbab⟩
    refine ⟨ha, ?_, hdb, hbab⟩
    rw [sub_mul_pow_of_comm_rel hbab d, ha, one_mul, hdb, sub_zero]

/-! ### Cyclic cohomology operators $N(A), T_1, T_2, S$ and explicit $2$-cocycles -/

private lemma end_add_apply {I : Type*} [AddCommGroup I] (f g : AddMonoid.End I) (x : I) :
    (f + g) x = f x + g x := rfl

private lemma end_sub_apply {I : Type*} [AddCommGroup I] (f g : AddMonoid.End I) (x : I) :
    (f - g) x = f x - g x := rfl

private lemma end_neg_apply {I : Type*} [AddCommGroup I] (f : AddMonoid.End I) (x : I) :
    (-f) x = -f x := rfl

private lemma end_mul_apply {I : Type*} [AddCommGroup I] (f g : AddMonoid.End I) (x : I) :
    (f * g) x = f (g x) := rfl

private lemma end_nsmul_apply {I : Type*} [AddCommGroup I] (n : ℕ) (f : AddMonoid.End I)
    (x : I) : (n • f) x = n • f x := rfl

private lemma end_zsmul_apply {I : Type*} [AddCommGroup I] (c : ℤ) (f : AddMonoid.End I)
    (x : I) : (c • f) x = c • f x := rfl

private lemma end_sum_apply {I ι : Type*} [AddCommGroup I] (s : Finset ι)
    (f : ι → AddMonoid.End I) (x : I) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, end_add_apply, ih]

/-- Norm endomorphism $N(A) = \sum_{l = 0}^{d - 1} A^l$ on an abelian group $I$. -/
def normEnd {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) : AddMonoid.End I :=
  ∑ l ∈ Finset.range d, A ^ l

/-- Definitional unfolding of `normEnd`. -/
theorem normEnd_def {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) :
    normEnd d A = ∑ l ∈ Finset.range d, A ^ l := by rfl

/-- Pointwise evaluation of `normEnd`. -/
@[simp, grind =]
theorem normEnd_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) (x : I) :
    normEnd d A x = ∑ l ∈ Finset.range d, (A ^ l) x := by
  rw [normEnd_def, end_sum_apply]

/-- First cyclic cocycle constraint homomorphism $T_1(\gamma, f_0) = d f_0 + (1 - A)\gamma$. -/
def T1End {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) : I × I →+ I :=
  AddMonoidHom.mk' (fun p ↦ d • p.2 + (1 - A) p.1) fun p q ↦ by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add]; abel

/-- Unapplied definitional equality for `T1End`. -/
theorem T1End_def {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) :
    (T1End d A : I × I → I) = fun p ↦ d • p.2 + (1 - A) p.1 := by rfl

/-- Pointwise evaluation of `T1End`. -/
@[simp, grind =]
theorem T1End_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) (p : I × I) :
    T1End d A p = d • p.2 + (1 - A) p.1 := by rfl

/-- Reindexing $\sum_{j = 1}^{d - 1} j \cdot g(j) = \sum_{j = 0}^{d - 1} j \cdot g(j)$ in any
additive commutative monoid, since the $j = 0$ term vanishes. -/
theorem sum_Ico_one_nsmul_eq_sum_range {M : Type*} [AddCommMonoid M] (d : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.Ico 1 d, j • g j = ∑ j ∈ Finset.range d, j • g j := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico hd,
      Finset.sum_insert (by simp), zero_smul, zero_add]; rfl

/-- Second cyclic cocycle constraint homomorphism
$T_2(\gamma, f_0) = B\bigl(\sum_{j = 1}^{d - 1} j A^j f_0\bigr) + N(A) f_0 - B\gamma$. -/
def T2End {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) : I × I →+ I :=
  AddMonoidHom.mk'
    (fun p ↦ B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) p.2) + normEnd d A p.2 - B p.1)
    fun p q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Finset.sum_add_distrib]; abel

/-- Unapplied definitional equality for `T2End`. -/
theorem T2End_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) :
    (T2End d A B : I × I → I) =
      fun p ↦ B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) p.2) + normEnd d A p.2 - B p.1 := by rfl

/-- Pointwise evaluation of `T2End`. -/
@[simp, grind =]
theorem T2End_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (p : I × I) :
    T2End d A B p = B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) p.2) + normEnd d A p.2 - B p.1 := by
  rfl

/-- Cyclic coboundary homomorphism $S(t) = (d t, (BA) t + A t - t)$. -/
def SEnd {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) : I →+ I × I :=
  AddMonoidHom.mk' (fun t ↦ (d • t, (B * A) t + A t - t)) fun t₁ t₂ ↦ by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add]; abel

/-- Unapplied definitional equality for `SEnd`. -/
theorem SEnd_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) :
    (SEnd d A B : I → I × I) = fun t ↦ (d • t, (B * A) t + A t - t) := by rfl

/-- Pointwise evaluation of `SEnd`. -/
@[simp, grind =]
theorem SEnd_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (t : I) :
    SEnd d A B t = (d • t, (B * A) t + A t - t) := by rfl

/-- Under $BA - AB = BAB$, the operator $B \sum_{j = 1}^{d - 1} j A^j + N(A)$ equals the
geometric sum $\sum_{j = 0}^{d - 1} (A + BA)^j$. -/
theorem geom_sum_add_mul_eq_T2_operator {I : Type*} [AddCommGroup I] (d : ℕ)
    {A B : AddMonoid.End I} (hbab : B * A - A * B = B * A * B) :
    B * (∑ j ∈ Finset.Ico 1 d, j • A ^ j) + normEnd d A =
      ∑ j ∈ Finset.range d, (A + B * A) ^ j := by
  rw [sum_Ico_one_nsmul_eq_sum_range, Finset.mul_sum, normEnd_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_mul_pow_of_comm_rel hbab j, mul_smul_comm, add_comm]

/-- For any cyclic endomorphism pair $(A, B)$, every coboundary generator $S(t)$ lies in
$\ker(T_1) \cap \ker(T_2)$. -/
theorem SEnd_mem_ker {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    (hAB : IsCyclicEndPair d A B) (t : I) :
    SEnd d A B t ∈ (T1End d A).ker ⊓ (T2End d A B).ker := by
  obtain ⟨ha, _, hdb, hbab⟩ := hAB
  have hdb_apply : ∀ x : I, d • B x = 0 := fun x ↦ by
    simpa only [end_nsmul_apply, AddMonoid.End.zero_apply] using DFunLike.congr_fun hdb x
  rw [AddSubgroup.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [AddMonoidHom.mem_ker, T1End_apply, SEnd_apply]
    simp only [end_sub_apply, AddMonoid.End.one_apply, end_mul_apply, map_nsmul, smul_sub,
      smul_add, hdb_apply]
    abel
  · rw [AddMonoidHom.mem_ker, T2End_apply, SEnd_apply]
    set y : I := ((A + B * A) - 1) t
    have hy : (B * A) t + A t - t = y := by
      dsimp [y]
      simp only [end_sub_apply, end_add_apply, end_mul_apply, AddMonoid.End.one_apply]
      abel
    have hop : B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) y) + normEnd d A y =
        (∑ j ∈ Finset.range d, (A + B * A) ^ j) y := by
      have h := DFunLike.congr_fun (geom_sum_add_mul_eq_T2_operator d hbab) y
      simpa only [end_add_apply, end_mul_apply, end_sum_apply, end_nsmul_apply] using h
    have hDpow : (A + B * A) ^ d = 1 := by
      rw [add_mul_pow_of_comm_rel hbab d, ha, mul_one, hdb, add_zero]
    have hgeom : (∑ j ∈ Finset.range d, (A + B * A) ^ j) y = 0 := by
      change ((∑ j ∈ Finset.range d, (A + B * A) ^ j) * ((A + B * A) - 1)) t = 0
      rw [geom_sum_mul, hDpow, sub_self, AddMonoid.End.zero_apply]
    rw [hy, hop, hgeom, map_nsmul, hdb_apply, sub_self]

/-- Inclusion $\mathrm{Im}(S) \le \ker(T_1) \sqcap \ker(T_2)$ for a cyclic endomorphism pair. -/
theorem SEnd_range_le_ker {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    (hAB : IsCyclicEndPair d A B) :
    (SEnd d A B).range ≤ (T1End d A).ker ⊓ (T2End d A B).ker := by
  rintro _ ⟨t, rfl⟩; exact SEnd_mem_ker hAB t

/-- Cyclic second cohomology quotient group $\bigl(\ker(T_1) \cap \ker(T_2)\bigr) /
\mathrm{Im}(S)$ associated to $(d, A, B)$. -/
abbrev CyclicH2Model {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) : Type _ :=
  ↥((T1End d A).ker ⊓ (T2End d A B).ker) ⧸
    (SEnd d A B).range.comap ((T1End d A).ker ⊓ (T2End d A B).ker).subtype

/-- Normalized group $2$-cocycle $\alpha_\gamma : \mathbb{Z}/d\mathbb{Z} \times
\mathbb{Z}/d\mathbb{Z} \to I$ sending $(h, h')$ to $\gamma$ when $h.\mathrm{val} + h'.\mathrm{val}
\ge d$ and to $0$ otherwise. -/
def alphaCocycle {I : Type*} [AddCommGroup I] (d : ℕ) (γ : I) (h h' : ZMod d) : I :=
  if h.val + h'.val ≥ d then γ else 0

/-- Unapplied definitional equality for `alphaCocycle`. -/
theorem alphaCocycle_def {I : Type*} [AddCommGroup I] (d : ℕ) (γ : I) :
    alphaCocycle d γ = fun h h' ↦ if h.val + h'.val ≥ d then γ else 0 := by rfl

/-- Pointwise evaluation of `alphaCocycle`. -/
@[simp, grind =]
theorem alphaCocycle_apply {I : Type*} [AddCommGroup I] (d : ℕ) (γ : I) (h h' : ZMod d) :
    alphaCocycle d γ h h' = if d ≤ h.val + h'.val then γ else 0 := by rfl

/-- Left normalization $\alpha_\gamma(0, h') = 0$ for $d \ne 0$. -/
theorem alphaCocycle_zero_left {I : Type*} [AddCommGroup I] (d : ℕ) [NeZero d] (γ : I)
    (h' : ZMod d) : alphaCocycle d γ 0 h' = 0 := by
  rw [alphaCocycle_apply, ZMod.val_zero, zero_add, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le_of_gt (ZMod.val_lt h'))

/-- Right normalization $\alpha_\gamma(h, 0) = 0$ for $d \ne 0$. -/
theorem alphaCocycle_zero_right {I : Type*} [AddCommGroup I] (d : ℕ) [NeZero d] (γ : I)
    (h : ZMod d) : alphaCocycle d γ h 0 = 0 := by
  rw [alphaCocycle_apply, ZMod.val_zero, add_zero, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le_of_gt (ZMod.val_lt h))

/-- Explicit linear cycle-set $2$-cocycle component
$f_{f_0}(h, h') = \sum_{j = 0}^{h - 1} h' A^{h - j - 1} f_0 +
\sum_{j = 1}^{h - 1} j h' B(A^j f_0)$ for $h, h' \in \mathbb{Z}/d\mathbb{Z}$. -/
def fCocycle {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (f₀ : I)
    (h h' : ZMod d) : I :=
  ∑ j ∈ Finset.range h.val, h'.val • (A ^ (h.val - j - 1)) f₀ +
    ∑ j ∈ Finset.Ico 1 h.val, (j * h'.val) • B ((A ^ j) f₀)

/-- Unapplied definitional equality for `fCocycle`. -/
theorem fCocycle_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (f₀ : I) :
    fCocycle d A B f₀ = fun h h' ↦
      ∑ j ∈ Finset.range h.val, h'.val • (A ^ (h.val - j - 1)) f₀ +
        ∑ j ∈ Finset.Ico 1 h.val, (j * h'.val) • B ((A ^ j) f₀) := by rfl

/-- Pointwise evaluation of `fCocycle`. -/
@[simp, grind =]
theorem fCocycle_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (f₀ : I)
    (h h' : ZMod d) :
    fCocycle d A B f₀ h h' =
      ∑ j ∈ Finset.range h.val, h'.val • (A ^ (h.val - j - 1)) f₀ +
        ∑ j ∈ Finset.Ico 1 h.val, (j * h'.val) • B ((A ^ j) f₀) := by rfl

/-- Left normalization $f_{f_0}(0, h') = 0$. -/
theorem fCocycle_zero_left {I : Type*} [AddCommGroup I] (d : ℕ)
    (A B : AddMonoid.End I) (f₀ : I) (h' : ZMod d) :
    fCocycle d A B f₀ 0 h' = 0 := by simp [fCocycle_apply]

/-- Right normalization $f_{f_0}(h, 0) = 0$. -/
theorem fCocycle_zero_right {I : Type*} [AddCommGroup I] (d : ℕ)
    (A B : AddMonoid.End I) (f₀ : I) (h : ZMod d) :
    fCocycle d A B f₀ h 0 = 0 := by simp [fCocycle_apply]

/-- Under $BA - AB = BAB$, $f_{f_0}(h, h')$ compresses to the geometric sum
$h'.\mathrm{val} \cdot \sum_{j = 0}^{h.\mathrm{val} - 1} (A + BA)^j f_0$. -/
theorem fCocycle_eq_geom_sum {I : Type*} [AddCommGroup I] (d : ℕ)
    {A B : AddMonoid.End I} (hbab : B * A - A * B = B * A * B) (f₀ : I) (h h' : ZMod d) :
    fCocycle d A B f₀ h h' = h'.val • ∑ j ∈ Finset.range h.val, ((A + B * A) ^ j) f₀ := by
  rw [fCocycle_apply]
  have h1 : ∑ j ∈ Finset.range h.val, h'.val • (A ^ (h.val - j - 1)) f₀ =
      h'.val • ∑ j ∈ Finset.range h.val, (A ^ j) f₀ := by
    rw [Finset.smul_sum, ← Finset.sum_range_reflect (fun j ↦ h'.val • (A ^ j) f₀) h.val]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.sub_right_comm]
  have h2 : ∑ j ∈ Finset.Ico 1 h.val, (j * h'.val) • B ((A ^ j) f₀) =
      h'.val • ∑ j ∈ Finset.range h.val, j • (B * A ^ j) f₀ := by
    have hrew : ∑ j ∈ Finset.Ico 1 h.val, (j * h'.val) • B ((A ^ j) f₀) =
        ∑ j ∈ Finset.Ico 1 h.val, j • (h'.val • (B * A ^ j) f₀) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]; rfl
    rw [hrew, sum_Ico_one_nsmul_eq_sum_range, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm j h'.val _
  rw [h1, h2, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_mul_pow_of_comm_rel hbab j, end_add_apply, end_nsmul_apply]

/-! ### Coordinate-change quotient equivalence and two shear cases -/

private def kerConjEquiv {M I : Type*} [AddCommGroup M] [AddCommGroup I]
    (T₁ T₂ : M →+ I) (Φ : M ≃+ M) :
    ↥((T₁.comp Φ.toAddMonoidHom).ker ⊓ (T₂.comp Φ.toAddMonoidHom).ker) ≃+
      ↥(T₁.ker ⊓ T₂.ker) where
  toFun x := ⟨Φ x.1, x.2⟩
  invFun y := ⟨Φ.symm y.1, by
    obtain ⟨hy1, hy2⟩ := y.2
    exact ⟨by simpa using hy1, by simpa using hy2⟩⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add Φ x₁.1 x₂.1)

private noncomputable def quotientConjEquiv {M I : Type*} [AddCommGroup M] [AddCommGroup I]
    (T₁ T₂ : M →+ I) (S : I →+ M) (Φ : M ≃+ M) :
    ↥((T₁.comp Φ.toAddMonoidHom).ker ⊓ (T₂.comp Φ.toAddMonoidHom).ker) ⧸
        (Φ.symm.toAddMonoidHom.comp S).range.comap
          ((T₁.comp Φ.toAddMonoidHom).ker ⊓ (T₂.comp Φ.toAddMonoidHom).ker).subtype ≃+
      ↥(T₁.ker ⊓ T₂.ker) ⧸ S.range.comap (T₁.ker ⊓ T₂.ker).subtype :=
  QuotientAddGroup.congr
    ((Φ.symm.toAddMonoidHom.comp S).range.comap
      ((T₁.comp Φ.toAddMonoidHom).ker ⊓ (T₂.comp Φ.toAddMonoidHom).ker).subtype)
    (S.range.comap (T₁.ker ⊓ T₂.ker).subtype)
    (kerConjEquiv T₁ T₂ Φ)
    (by
      ext y
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
        AddMonoidHom.mem_range, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
        Function.comp_apply]
      constructor
      · rintro ⟨x, ⟨t, ht⟩, rfl⟩
        exact ⟨t, by calc S t = Φ (Φ.symm (S t)) := (Φ.apply_symm_apply (S t)).symm
          _ = Φ x.1 := by rw [ht]⟩
      · rintro ⟨t, ht⟩
        refine ⟨(kerConjEquiv T₁ T₂ Φ).symm y, ⟨t, ?_⟩,
          (kerConjEquiv T₁ T₂ Φ).apply_symm_apply y⟩
        change Φ.symm (S t) = Φ.symm y.1
        rw [ht])

/-- First shear automorphism $\Phi(x, y) = (x + cy, y)$ of $I \times I$ for $c \in \mathbb{Z}$. -/
def PhiA (I : Type*) [AddCommGroup I] (c : ℤ) : (I × I) ≃+ (I × I) where
  toFun p := (p.1 + c • p.2, p.2)
  invFun p := (p.1 - c • p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [smul_add]; abel

/-- Evaluation of `PhiA`. -/
@[simp, grind =]
theorem PhiA_apply (I : Type*) [AddCommGroup I] (c : ℤ) (p : I × I) :
    PhiA I c p = (p.1 + c • p.2, p.2) := by rfl

/-- Evaluation of `(PhiA I c).symm`. -/
@[simp, grind =]
theorem PhiA_symm_apply (I : Type*) [AddCommGroup I] (c : ℤ) (p : I × I) :
    (PhiA I c).symm p = (p.1 - c • p.2, p.2) := by rfl

/-- Shear-transformed operator $\widetilde{T}_1 = T_1 \circ \Phi$ for
$\Phi(x, y) = (x + cy, y)$. -/
def tildeT1A {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) (c : ℤ) :
    I × I →+ I :=
  (T1End d A).comp (PhiA I c).toAddMonoidHom

/-- Shear-transformed operator $\widetilde{T}_2 = T_2 \circ \Phi$ for
$\Phi(x, y) = (x + cy, y)$. -/
def tildeT2A {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    I × I →+ I :=
  (T2End d A B).comp (PhiA I c).toAddMonoidHom

/-- Shear-transformed coboundary map $\widetilde{S} = \Phi^{-1} \circ S$ for
$\Phi(x, y) = (x + cy, y)$. -/
def tildeSA {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    I →+ I × I :=
  (PhiA I c).symm.toAddMonoidHom.comp (SEnd d A B)

/-- Definitional unfolding of `tildeT1A`. -/
theorem tildeT1A_def {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) (c : ℤ) :
    tildeT1A d A c = (T1End d A).comp (PhiA I c).toAddMonoidHom := by rfl

/-- Definitional unfolding of `tildeT2A`. -/
theorem tildeT2A_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    tildeT2A d A B c = (T2End d A B).comp (PhiA I c).toAddMonoidHom := by rfl

/-- Definitional unfolding of `tildeSA`. -/
theorem tildeSA_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    tildeSA d A B c = (PhiA I c).symm.toAddMonoidHom.comp (SEnd d A B) := by rfl

/-- Kernel membership equivalence under `PhiA`. -/
theorem PhiA_mem_ker_iff {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    {p : I × I} :
    PhiA I c p ∈ (T1End d A).ker ⊓ (T2End d A B).ker ↔
      p ∈ (tildeT1A d A c).ker ⊓ (tildeT2A d A B c).ker := by rfl

/-- Induced quotient isomorphism $\overline{\Phi} :
\bigl(\ker \widetilde{T}_1 \cap \ker \widetilde{T}_2\bigr) / \mathrm{Im}(\widetilde{S}) \simeq
\bigl(\ker T_1 \cap \ker T_2\bigr) / \mathrm{Im}(S)$ for $\Phi(x, y) = (x + cy, y)$. -/
noncomputable def PhiABarEquiv {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I)
    (c : ℤ) :
    ↥((tildeT1A d A c).ker ⊓ (tildeT2A d A B c).ker) ⧸
        (tildeSA d A B c).range.comap
          ((tildeT1A d A c).ker ⊓ (tildeT2A d A B c).ker).subtype ≃+
      CyclicH2Model d A B :=
  quotientConjEquiv (T1End d A) (T2End d A B) (SEnd d A B) (PhiA I c)

/-- Evaluation of `PhiABarEquiv` on coset representatives. -/
theorem PhiABarEquiv_mk {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ)
    (x : ↥((tildeT1A d A c).ker ⊓ (tildeT2A d A B c).ker)) :
    PhiABarEquiv d A B c (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨PhiA I c x.1, PhiA_mem_ker_iff.mpr x.2⟩ := by rfl

/-- Under $c(BA + A - 1) = d \cdot 1$, $\widetilde{T}_1(x, y) = (1 - A)x + c B(Ay)$. -/
theorem tildeT1A_apply {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    (hc : c • (B * A + A - 1) = (d : ℤ) • (1 : AddMonoid.End I)) (x y : I) :
    tildeT1A d A c (x, y) = (1 - A) x + c • B (A y) := by
  have hcy : c • (B (A y) + A y - y) = d • y := by
    simpa only [end_zsmul_apply, end_nsmul_apply, end_sub_apply, end_add_apply, end_mul_apply,
      AddMonoid.End.one_apply, natCast_zsmul] using DFunLike.congr_fun hc y
  rw [tildeT1A_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, PhiA_apply, T1End_apply]
  simp only [map_add, map_zsmul, end_sub_apply, AddMonoid.End.one_apply, ← hcy, smul_sub,
    smul_add]
  abel

/-- Formula $\widetilde{T}_2(x, y) = B\bigl(\sum_{j = 1}^{d - 1} j A^j y\bigr) + N(A)y - cBy - Bx$
for $\Phi(x, y) = (x + cy, y)$. -/
@[simp, grind =]
theorem tildeT2A_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ)
    (x y : I) :
    tildeT2A d A B c (x, y) =
      B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) y) + normEnd d A y - c • B y - B x := by
  rw [tildeT2A_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, PhiA_apply, T2End_apply,
    map_add, map_zsmul]
  abel

/-- Under $c(BA + A - 1) = d \cdot 1$, $\widetilde{S}(t) = (0, B(At) + At - t)$. -/
theorem tildeSA_apply {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    (hc : c • (B * A + A - 1) = (d : ℤ) • (1 : AddMonoid.End I)) (t : I) :
    tildeSA d A B c t = (0, B (A t) + A t - t) := by
  have hct : c • (B (A t) + A t - t) = d • t := by
    simpa only [end_zsmul_apply, end_nsmul_apply, end_sub_apply, end_add_apply, end_mul_apply,
      AddMonoid.End.one_apply, natCast_zsmul] using DFunLike.congr_fun hc t
  rw [tildeSA_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, SEnd_apply,
    PhiA_symm_apply]
  simp only [end_mul_apply, hct, sub_self]

/-- Under `IsCyclicEndPair d A B` and $c(BA + A - 1) = d \cdot 1$, $c(BA - B) = 0$. -/
theorem caseA_c_mul_BA_sub_B {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : c • (B * A + A - 1) = (d : ℤ) • (1 : AddMonoid.End I)) :
    c • (B * A - B) = 0 := by
  obtain ⟨_, _, hdb, hbab⟩ := hAB
  have hfac : B * A - B = (B * A + A - 1) * B := by
    calc B * A - B = (B * A - A * B) + A * B - B := by abel
      _ = B * A * B + A * B - B := by rw [hbab]
      _ = (B * A + A - 1) * B := by noncomm_ring
  rw [hfac, ← smul_mul_assoc, hc, smul_mul_assoc, one_mul, natCast_zsmul, hdb]

/-- Under `IsCyclicEndPair d A B` and $c(BA + A - 1) = d \cdot 1$, $c(B + A - 1) = d \cdot 1$. -/
theorem caseA_c_mul_B_add_A_sub_one {I : Type*} [AddCommGroup I] {d : ℕ}
    {A B : AddMonoid.End I} {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : c • (B * A + A - 1) = (d : ℤ) • (1 : AddMonoid.End I)) :
    c • (B + A - 1) = (d : ℤ) • (1 : AddMonoid.End I) := by
  have hsub := caseA_c_mul_BA_sub_B hAB hc
  calc c • (B + A - 1) = c • ((B * A + A - 1) - (B * A - B)) := by congr 1; abel
    _ = c • (B * A + A - 1) - c • (B * A - B) := smul_sub c _ _
    _ = (d : ℤ) • (1 : AddMonoid.End I) := by rw [hc, hsub, sub_zero]

/-- Under `IsCyclicEndPair d A B` and $c(BA + A - 1) = d \cdot 1$,
$cBA = cB$, $cAB = cB$, and $c B^2 = 0$. -/
theorem caseA_c_BA_eq_c_AB_and_c_B_sq {I : Type*} [AddCommGroup I] {d : ℕ}
    {A B : AddMonoid.End I} {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : c • (B * A + A - 1) = (d : ℤ) • (1 : AddMonoid.End I)) :
    c • (B * A) = c • B ∧ c • (A * B) = c • B ∧ c • (B ^ 2) = 0 := by
  have hdb : d • B = 0 := hAB.2.2.1
  have h1 := caseA_c_mul_BA_sub_B hAB hc
  have h2 := caseA_c_mul_B_add_A_sub_one hAB hc
  have hcBA : c • (B * A) = c • B := sub_eq_zero.mp (by rwa [← smul_sub])
  have hcB2 : c • (B ^ 2) = 0 := by
    have hmul := congrArg (B * ·) h2
    rw [mul_smul_comm, mul_smul_comm, mul_one, natCast_zsmul, hdb,
      show B * (B + A - 1) = B ^ 2 + (B * A - B) by noncomm_ring, smul_add, h1, add_zero] at hmul
    exact hmul
  have hcAB : c • (A * B) = c • B := by
    have hmul := congrArg (· * B) h2
    rw [smul_mul_assoc, smul_mul_assoc, one_mul, natCast_zsmul, hdb,
      show (B + A - 1) * B = B ^ 2 + (A * B - B) by noncomm_ring, smul_add, hcB2, zero_add,
      smul_sub] at hmul
    exact sub_eq_zero.mp hmul
  exact ⟨hcBA, hcAB, hcB2⟩

/-- Second shear automorphism $\Phi(x, y) = (x, y + cx)$ of $I \times I$ for
$c \in \mathbb{Z}$. -/
def PhiB (I : Type*) [AddCommGroup I] (c : ℤ) : (I × I) ≃+ (I × I) where
  toFun p := (p.1, p.2 + c • p.1)
  invFun p := (p.1, p.2 - c • p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [smul_add]; abel

/-- Evaluation of `PhiB`. -/
@[simp, grind =]
theorem PhiB_apply (I : Type*) [AddCommGroup I] (c : ℤ) (p : I × I) :
    PhiB I c p = (p.1, p.2 + c • p.1) := by rfl

/-- Evaluation of `(PhiB I c).symm`. -/
@[simp, grind =]
theorem PhiB_symm_apply (I : Type*) [AddCommGroup I] (c : ℤ) (p : I × I) :
    (PhiB I c).symm p = (p.1, p.2 - c • p.1) := by rfl

/-- Shear-transformed operator $\widetilde{T}_1 = T_1 \circ \Phi$ for
$\Phi(x, y) = (x, y + cx)$. -/
def tildeT1B {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) (c : ℤ) :
    I × I →+ I :=
  (T1End d A).comp (PhiB I c).toAddMonoidHom

/-- Shear-transformed operator $\widetilde{T}_2 = T_2 \circ \Phi$ for
$\Phi(x, y) = (x, y + cx)$. -/
def tildeT2B {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    I × I →+ I :=
  (T2End d A B).comp (PhiB I c).toAddMonoidHom

/-- Shear-transformed coboundary map $\widetilde{S} = \Phi^{-1} \circ S$ for
$\Phi(x, y) = (x, y + cx)$. -/
def tildeSB {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    I →+ I × I :=
  (PhiB I c).symm.toAddMonoidHom.comp (SEnd d A B)

/-- Definitional unfolding of `tildeT1B`. -/
theorem tildeT1B_def {I : Type*} [AddCommGroup I] (d : ℕ) (A : AddMonoid.End I) (c : ℤ) :
    tildeT1B d A c = (T1End d A).comp (PhiB I c).toAddMonoidHom := by rfl

/-- Definitional unfolding of `tildeT2B`. -/
theorem tildeT2B_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    tildeT2B d A B c = (T2End d A B).comp (PhiB I c).toAddMonoidHom := by rfl

/-- Definitional unfolding of `tildeSB`. -/
theorem tildeSB_def {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ) :
    tildeSB d A B c = (PhiB I c).symm.toAddMonoidHom.comp (SEnd d A B) := by rfl

/-- Kernel membership equivalence under `PhiB`. -/
theorem PhiB_mem_ker_iff {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    {p : I × I} :
    PhiB I c p ∈ (T1End d A).ker ⊓ (T2End d A B).ker ↔
      p ∈ (tildeT1B d A c).ker ⊓ (tildeT2B d A B c).ker := by rfl

/-- Induced quotient isomorphism $\overline{\Phi} :
\bigl(\ker \widetilde{T}_1 \cap \ker \widetilde{T}_2\bigr) / \mathrm{Im}(\widetilde{S}) \simeq
\bigl(\ker T_1 \cap \ker T_2\bigr) / \mathrm{Im}(S)$ for $\Phi(x, y) = (x, y + cx)$. -/
noncomputable def PhiBBarEquiv {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I)
    (c : ℤ) :
    ↥((tildeT1B d A c).ker ⊓ (tildeT2B d A B c).ker) ⧸
        (tildeSB d A B c).range.comap
          ((tildeT1B d A c).ker ⊓ (tildeT2B d A B c).ker).subtype ≃+
      CyclicH2Model d A B :=
  quotientConjEquiv (T1End d A) (T2End d A B) (SEnd d A B) (PhiB I c)

/-- Evaluation of `PhiBBarEquiv` on coset representatives. -/
theorem PhiBBarEquiv_mk {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ)
    (x : ↥((tildeT1B d A c).ker ⊓ (tildeT2B d A B c).ker)) :
    PhiBBarEquiv d A B c (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨PhiB I c x.1, PhiB_mem_ker_iff.mpr x.2⟩ := by rfl

/-- Under $BA + A - 1 = cd \cdot 1$, $\widetilde{T}_1(x, y) = B(Ax) + dy$. -/
theorem tildeT1B_apply {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) (x y : I) :
    tildeT1B d A c (x, y) = B (A x) + d • y := by
  have hcx : B (A x) + A x - x = (c * (d : ℤ)) • x := by
    simpa only [end_zsmul_apply, end_sub_apply, end_add_apply, end_mul_apply,
      AddMonoid.End.one_apply] using DFunLike.congr_fun hc x
  have hcdx : d • (c • x) = (c * (d : ℤ)) • x := by
    rw [← natCast_zsmul, smul_smul, mul_comm]
  rw [tildeT1B_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, PhiB_apply, T1End_apply]
  simp only [smul_add, end_sub_apply, AddMonoid.End.one_apply, hcdx, ← hcx]
  abel

/-- Formula $\widetilde{T}_2(x, y) = B\bigl(\sum_{j = 1}^{d - 1} j A^j y\bigr) + N(A)y +
c B\bigl(\sum_{j = 1}^{d - 1} j A^j x\bigr) + c N(A)x - Bx$ for $\Phi(x, y) = (x, y + cx)$. -/
@[simp, grind =]
theorem tildeT2B_apply {I : Type*} [AddCommGroup I] (d : ℕ) (A B : AddMonoid.End I) (c : ℤ)
    (x y : I) :
    tildeT2B d A B c (x, y) =
      B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) y) + normEnd d A y +
        c • B (∑ j ∈ Finset.Ico 1 d, j • (A ^ j) x) + c • normEnd d A x - B x := by
  rw [tildeT2B_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, PhiB_apply, T2End_apply]
  simp only [map_add, map_zsmul, smul_add, Finset.sum_add_distrib]
  have hcomm : ∀ j : ℕ, j • (c • (A ^ j) x) = c • (j • (A ^ j) x) :=
    fun j ↦ smul_comm j c ((A ^ j) x)
  simp only [hcomm, ← Finset.smul_sum, map_zsmul]
  abel

/-- Under $BA + A - 1 = cd \cdot 1$, $\widetilde{S}(t) = (dt, 0)$. -/
theorem tildeSB_apply {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) (t : I) :
    tildeSB d A B c t = (d • t, 0) := by
  have hct : (B * A) t + A t - t = c • (d • t) := by
    simpa only [end_zsmul_apply, end_nsmul_apply, end_sub_apply, end_add_apply,
      AddMonoid.End.one_apply, mul_smul, natCast_zsmul] using DFunLike.congr_fun hc t
  rw [tildeSB_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, SEnd_apply,
    PhiB_symm_apply, hct, sub_self]

/-- Under `IsCyclicEndPair d A B` and $BA + A - 1 = cd \cdot 1$, $BA - B = 0$. -/
theorem caseB_BA_sub_B {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    (hAB : IsCyclicEndPair d A B)
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) :
    B * A - B = 0 := by
  obtain ⟨_, _, hdb, hbab⟩ := hAB
  calc B * A - B = (B * A - A * B) + A * B - B := by abel
    _ = (B * A + A - 1) * B := by rw [hbab]; noncomm_ring
    _ = ((c * (d : ℤ)) • (1 : AddMonoid.End I)) * B := by rw [hc]
    _ = c • (d • B) := by rw [smul_mul_assoc, one_mul, mul_smul, natCast_zsmul]
    _ = 0 := by rw [hdb, smul_zero]

/-- Under `IsCyclicEndPair d A B` and $BA + A - 1 = cd \cdot 1$,
$B + A = (cd + 1) \cdot 1$. -/
theorem caseB_B_add_A {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I} {c : ℤ}
    (hAB : IsCyclicEndPair d A B)
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) :
    B + A = (c * (d : ℤ) + 1) • (1 : AddMonoid.End I) := by
  have hsub := caseB_BA_sub_B hAB hc
  have hBA : B + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I) := by
    calc B + A - 1 = (B * A + A - 1) - (B * A - B) := by abel
      _ = (c * (d : ℤ)) • (1 : AddMonoid.End I) := by rw [hc, hsub, sub_zero]
  calc B + A = (B + A - 1) + 1 := by abel
    _ = (c * (d : ℤ)) • (1 : AddMonoid.End I) + (1 : ℤ) • (1 : AddMonoid.End I) := by
      rw [hBA, one_smul]
    _ = (c * (d : ℤ) + 1) • (1 : AddMonoid.End I) := (add_smul _ _ _).symm

/-- Under `IsCyclicEndPair d A B` and $BA + A - 1 = cd \cdot 1$,
$BA = B$, $AB = B$, and $B^2 = 0$. -/
theorem caseB_BA_eq_AB_and_B_sq {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) :
    B * A = B ∧ A * B = B ∧ B ^ 2 = 0 := by
  have hdb : d • B = 0 := hAB.2.2.1
  have hBA : B * A = B := sub_eq_zero.mp (caseB_BA_sub_B hAB hc)
  have hsum := caseB_B_add_A hAB hc
  have hB2 : B ^ 2 = 0 := by
    have hmul := congrArg (B * ·) hsum
    rw [mul_add, ← sq, hBA, mul_smul_comm, mul_one, add_smul, one_smul, mul_smul, natCast_zsmul,
      hdb, smul_zero, zero_add] at hmul
    simpa using sub_eq_zero_of_eq hmul
  have hAB_eq : A * B = B := by
    have hmul := congrArg (· * B) hsum
    rw [add_mul, ← sq, hB2, zero_add, smul_mul_assoc, one_mul, add_smul, one_smul, mul_smul,
      natCast_zsmul, hdb, smul_zero, zero_add] at hmul
    exact hmul
  exact ⟨hBA, hAB_eq, hB2⟩

/-- Hockey-stick binomial operator identity in the case $BA + A - 1 = cd \cdot 1$:
$B \sum_{j = 1}^{d - 1} j A^j + N(A) = \sum_{l = 0}^{d - 1} \binom{d}{l + 1} c^l d^l \cdot 1$. -/
theorem caseB_geom_operator_eq {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) :
    B * (∑ j ∈ Finset.Ico 1 d, j • A ^ j) + normEnd d A =
      ∑ l ∈ Finset.range d,
        (Nat.choose d (l + 1) : ℤ) • (c ^ l * (d : ℤ) ^ l) • (1 : AddMonoid.End I) := by
  obtain ⟨hBA, _, _⟩ := caseB_BA_eq_AB_and_B_sq hAB hc
  have hD : A + B * A = ((1 + c * (d : ℤ) : ℤ) : AddMonoid.End I) := by
    rw [hBA, add_comm A B, caseB_B_add_A hAB hc, add_comm 1 (c * (d : ℤ)), zsmul_one]
  rw [geom_sum_add_mul_eq_T2_operator d hAB.2.2.2]
  have hcast_sum : ∑ j ∈ Finset.range d, (A + B * A) ^ j =
      ((∑ j ∈ Finset.range d, (1 + c * (d : ℤ)) ^ j : ℤ) : AddMonoid.End I) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hD, Int.cast_pow]
  rw [hcast_sum, sum_one_add_pow_eq (c * (d : ℤ)) d, Int.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_pow, ← zsmul_one, mul_smul]

/-- Simplified formula $\widetilde{T}_1(x, y) = Bx + dy$ under `IsCyclicEndPair d A B` and
$BA + A - 1 = cd \cdot 1$. -/
theorem tildeT1B_eq_simplified {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) (x y : I) :
    tildeT1B d A c (x, y) = B x + d • y := by
  obtain ⟨hBA, _, _⟩ := caseB_BA_eq_AB_and_B_sq hAB hc
  rw [tildeT1B_apply hc]
  change (B * A) x + d • y = B x + d • y
  rw [hBA]

/-- Simplified formula
$\widetilde{T}_2(x, y) = \sum_{l = 0}^{d - 1} \binom{d}{l + 1} c^l d^l (y + cx) - Bx$ under
`IsCyclicEndPair d A B` and $BA + A - 1 = cd \cdot 1$. -/
theorem tildeT2B_eq_simplified {I : Type*} [AddCommGroup I] {d : ℕ} {A B : AddMonoid.End I}
    {c : ℤ} (hAB : IsCyclicEndPair d A B)
    (hc : B * A + A - 1 = (c * (d : ℤ)) • (1 : AddMonoid.End I)) (x y : I) :
    tildeT2B d A B c (x, y) =
      (∑ l ∈ Finset.range d, (Nat.choose d (l + 1) : ℤ) • (c ^ l * (d : ℤ) ^ l) • (y + c • x)) -
        B x := by
  rw [tildeT2B_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, PhiB_apply, T2End_apply]
  have hop := DFunLike.congr_fun (caseB_geom_operator_eq hAB hc) (y + c • x)
  simpa only [end_add_apply, end_mul_apply, end_sum_apply, end_nsmul_apply, end_zsmul_apply,
    AddMonoid.End.one_apply] using congrArg (· - B x) hop

/-! ### Prime-power specialization on $\mathbb{Z}/p^r\mathbb{Z}$ -/

/-- Additive endomorphism of a commutative ring $R$ given by left multiplication by $a \in R$. -/
def mulEnd {R : Type*} [CommRing R] (a : R) : AddMonoid.End R :=
  AddMonoidHom.mulLeft a

/-- Unapplied definitional equality for `mulEnd`. -/
theorem mulEnd_def {R : Type*} [CommRing R] :
    mulEnd (R := R) = AddMonoidHom.mulLeft := by rfl

/-- Pointwise evaluation of `mulEnd`. -/
@[simp, grind =]
theorem mulEnd_apply {R : Type*} [CommRing R] (a x : R) :
    mulEnd a x = a * x := by rfl

/-- `mulEnd 0` is the zero endomorphism. -/
@[simp, grind =]
theorem mulEnd_zero {R : Type*} [CommRing R] : mulEnd (0 : R) = 0 := by ext; simp

/-- `mulEnd 1` is the identity endomorphism. -/
@[simp, grind =]
theorem mulEnd_one {R : Type*} [CommRing R] : mulEnd (1 : R) = 1 := by ext; simp

/-- `mulEnd` preserves addition. -/
@[simp, grind =]
theorem mulEnd_add {R : Type*} [CommRing R] (a b : R) :
    mulEnd (a + b) = mulEnd a + mulEnd b := by ext; simp [end_add_apply, add_mul]

/-- `mulEnd` preserves subtraction. -/
@[simp, grind =]
theorem mulEnd_sub {R : Type*} [CommRing R] (a b : R) :
    mulEnd (a - b) = mulEnd a - mulEnd b := by ext; simp [end_sub_apply, sub_mul]

/-- `mulEnd` preserves negation. -/
@[simp, grind =]
theorem mulEnd_neg {R : Type*} [CommRing R] (a : R) :
    mulEnd (-a) = -mulEnd a := by ext; simp [end_neg_apply]

/-- `mulEnd` preserves multiplication. -/
@[simp, grind =]
theorem mulEnd_mul {R : Type*} [CommRing R] (a b : R) :
    mulEnd (a * b) = mulEnd a * mulEnd b := by ext; simp [end_mul_apply, mul_assoc]

/-- `mulEnd` preserves natural-number powers. -/
@[simp, grind =]
theorem mulEnd_pow {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    mulEnd (a ^ n) = mulEnd a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mulEnd_mul, ih]

/-- `mulEnd` commutes with `ℕ`-scalar multiplication. -/
theorem mulEnd_nsmul {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    mulEnd (n • a) = n • mulEnd a := by ext; simp

/-- `mulEnd` commutes with `ℤ`-scalar multiplication. -/
theorem mulEnd_zsmul {R : Type*} [CommRing R] (c : ℤ) (a : R) :
    mulEnd (c • a) = c • mulEnd a := by ext; simp

/-- `mulEnd` is injective on any unital commutative ring. -/
theorem mulEnd_injective {R : Type*} [CommRing R] : Function.Injective (mulEnd (R := R)) := by
  intro a b hab
  simpa using DFunLike.congr_fun hab 1

/-- Equality of multiplication endomorphisms is equivalent to equality of elements. -/
@[simp, grind =]
theorem mulEnd_eq_iff {R : Type*} [CommRing R] {a b : R} :
    mulEnd a = mulEnd b ↔ a = b :=
  mulEnd_injective.eq_iff

/-- On $\mathbb{Z}/p^r\mathbb{Z}$, `normEnd (p ^ η) (mulEnd a)` equals multiplication by
`normElem p η r a`. -/
@[simp, grind =]
theorem normEnd_mulEnd (p η r : ℕ) (a : ZMod (p ^ r)) :
    normEnd (p ^ η) (mulEnd a) = mulEnd (normElem p η r a) := by
  ext x
  simp only [normEnd_apply, normElem_apply, ← mulEnd_pow, mulEnd_apply, Finset.sum_mul]

/-- For prime $p$ and $a, b \in \mathbb{Z}/p^r\mathbb{Z}$, $(A, B) = (\mathrm{mulEnd}(a),
\mathrm{mulEnd}(b))$ satisfies `IsCyclicEndPair (p ^ η)` if and only if $(a, b)$ satisfies
`IsAdmissiblePrimePowerPair p η r a b`. -/
theorem isCyclicEndPair_mulEnd_iff {p η r : ℕ} (hp : p.Prime) (a b : ZMod (p ^ r)) :
    IsCyclicEndPair (p ^ η) (mulEnd a) (mulEnd b) ↔ IsAdmissiblePrimePowerPair p η r a b := by
  rw [isCyclicEndPair_iff, ← admissible_endomorphism_eqns_iff_isAdmissiblePrimePowerPair hp a b]
  have h1 : mulEnd a ^ (p ^ η) = 1 ↔ a ^ (p ^ η) = 1 := by
    rw [← mulEnd_pow, ← mulEnd_one, mulEnd_eq_iff]
  have h2 : (mulEnd a - mulEnd a * mulEnd b) ^ (p ^ η) = 1 ↔ (a - a * b) ^ (p ^ η) = 1 := by
    rw [← mulEnd_mul, ← mulEnd_sub, ← mulEnd_pow, ← mulEnd_one, mulEnd_eq_iff]
  have h3 : (p ^ η) • mulEnd b = 0 ↔ ((p ^ η : ℕ) : ZMod (p ^ r)) * b = 0 := by
    rw [← mulEnd_nsmul, nsmul_eq_mul, ← mulEnd_zero, mulEnd_eq_iff]
  have h4 : mulEnd b * mulEnd a - mulEnd a * mulEnd b = mulEnd b * mulEnd a * mulEnd b ↔
      b * a - a * b = b * a * b := by
    rw [← mulEnd_mul, ← mulEnd_mul, ← mulEnd_mul, ← mulEnd_sub, mulEnd_eq_iff]
  rw [h1, h2, h3, h4]

/-- Prime-power specialization of $T_1$ on $\mathbb{Z}/p^r\mathbb{Z}$ for $d = p^\eta$ and
$A = \mathrm{mulEnd}(a)$. -/
def T1Zp (p η r : ℕ) (a : ZMod (p ^ r)) : ZMod (p ^ r) × ZMod (p ^ r) →+ ZMod (p ^ r) :=
  T1End (p ^ η) (mulEnd a)

/-- Prime-power specialization of $T_2$ on $\mathbb{Z}/p^r\mathbb{Z}$ for $d = p^\eta$,
$A = \mathrm{mulEnd}(a)$, and $B = \mathrm{mulEnd}(b)$. -/
def T2Zp (p η r : ℕ) (a b : ZMod (p ^ r)) : ZMod (p ^ r) × ZMod (p ^ r) →+ ZMod (p ^ r) :=
  T2End (p ^ η) (mulEnd a) (mulEnd b)

/-- Prime-power specialization of $S$ on $\mathbb{Z}/p^r\mathbb{Z}$ for $d = p^\eta$,
$A = \mathrm{mulEnd}(a)$, and $B = \mathrm{mulEnd}(b)$. -/
def SZp (p η r : ℕ) (a b : ZMod (p ^ r)) : ZMod (p ^ r) →+ ZMod (p ^ r) × ZMod (p ^ r) :=
  SEnd (p ^ η) (mulEnd a) (mulEnd b)

/-- Prime-power cyclic second cohomology quotient model on $\mathbb{Z}/p^r\mathbb{Z}$. -/
abbrev H2ModelZp (p η r : ℕ) (a b : ZMod (p ^ r)) :=
  CyclicH2Model (p ^ η) (mulEnd a) (mulEnd b)

/-- Definitional unfolding of `T1Zp`. -/
theorem T1Zp_def (p η r : ℕ) (a : ZMod (p ^ r)) :
    T1Zp p η r a = T1End (p ^ η) (mulEnd a) := by rfl

/-- Definitional unfolding of `T2Zp`. -/
theorem T2Zp_def (p η r : ℕ) (a b : ZMod (p ^ r)) :
    T2Zp p η r a b = T2End (p ^ η) (mulEnd a) (mulEnd b) := by rfl

/-- Definitional unfolding of `SZp`. -/
theorem SZp_def (p η r : ℕ) (a b : ZMod (p ^ r)) :
    SZp p η r a b = SEnd (p ^ η) (mulEnd a) (mulEnd b) := by rfl

/-- Pointwise evaluation of `T1Zp`. -/
@[simp, grind =]
theorem T1Zp_apply (p η r : ℕ) (a : ZMod (p ^ r)) (x : ZMod (p ^ r) × ZMod (p ^ r)) :
    T1Zp p η r a x = ((p ^ η : ℕ) : ZMod (p ^ r)) * x.2 + (1 - a) * x.1 := by
  rw [T1Zp_def, T1End_apply, ← mulEnd_one, ← mulEnd_sub, mulEnd_apply, nsmul_eq_mul]

/-- Pointwise evaluation of `T2Zp`. -/
@[simp, grind =]
theorem T2Zp_apply (p η r : ℕ) (a b : ZMod (p ^ r)) (x : ZMod (p ^ r) × ZMod (p ^ r)) :
    T2Zp p η r a b x =
      b * (∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * (a ^ j * x.2)) +
        normElem p η r a * x.2 - b * x.1 := by
  simp only [T2Zp_def, T2End_apply, ← mulEnd_pow, mulEnd_apply, normEnd_mulEnd, nsmul_eq_mul]

/-- Pointwise evaluation of `SZp`. -/
@[simp, grind =]
theorem SZp_apply (p η r : ℕ) (a b t : ZMod (p ^ r)) :
    SZp p η r a b t = (((p ^ η : ℕ) : ZMod (p ^ r)) * t, (b * a + a - 1) * t) := by
  rw [SZp_def, SEnd_apply, ← mulEnd_mul, mulEnd_apply, mulEnd_apply, nsmul_eq_mul]
  ext <;> ring

/-- For prime $p$ and an admissible pair $(a, b)$, `SZp p η r a b t` lies in
$\ker(T_1) \sqcap \ker(T_2)$. -/
theorem SZp_mem_ker {p η r : ℕ} (hp : p.Prime) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (t : ZMod (p ^ r)) :
    SZp p η r a b t ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker :=
  SEnd_mem_ker ((isCyclicEndPair_mulEnd_iff hp a b).mpr hadm) t

/-- Bridge from $c \cdot (ba + a - 1) = p^\eta$ in $\mathbb{Z}/p^r\mathbb{Z}$ to the endomorphism
relation $(c : \mathbb{Z}) \cdot (BA + A - 1) = p^\eta \cdot 1$ for `mulEnd`. -/
theorem mulEnd_caseA_hyp_of_mul_eq {p η r : ℕ} {a b : ZMod (p ^ r)} {c : ℤ}
    (hc : (c : ZMod (p ^ r)) * (b * a + a - 1) = ((p ^ η : ℕ) : ZMod (p ^ r))) :
    c • (mulEnd b * mulEnd a + mulEnd a - 1) =
      (p ^ η : ℤ) • (1 : AddMonoid.End (ZMod (p ^ r))) := by
  rw [← mulEnd_mul, ← mulEnd_one, ← mulEnd_add, ← mulEnd_sub, ← mulEnd_zsmul, ← mulEnd_zsmul,
    zsmul_eq_mul, zsmul_one, mulEnd_eq_iff, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, hc]

/-- Bridge from $ba + a - 1 = c \cdot p^\eta$ in $\mathbb{Z}/p^r\mathbb{Z}$ to the endomorphism
relation $BA + A - 1 = (c \cdot p^\eta) \cdot 1$ for `mulEnd`. -/
theorem mulEnd_caseB_hyp_of_eq_mul {p η r : ℕ} {a b : ZMod (p ^ r)} {c : ℤ}
    (hc : b * a + a - 1 = (c : ZMod (p ^ r)) * ((p ^ η : ℕ) : ZMod (p ^ r))) :
    mulEnd b * mulEnd a + mulEnd a - 1 =
      (c * (p ^ η : ℤ)) • (1 : AddMonoid.End (ZMod (p ^ r))) := by
  rw [← mulEnd_mul, ← mulEnd_one, ← mulEnd_add, ← mulEnd_sub, ← mulEnd_zsmul, zsmul_one,
    mulEnd_eq_iff, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, hc]

/-! ### Complete irredundant coset representative sets -/

/-- Predicate expressing that $R \subseteq M$ is a complete, irredundant set of coset
representatives of $K$ modulo $L$: $R \subseteq K$, distinct elements of $R$ are incongruent
modulo $L$, and every element of $K$ is congruent modulo $L$ to some element of $R$. -/
def IsCompleteCosetRepSet {M : Type*} [AddCommGroup M] (K L : AddSubgroup M) (R : Set M) :
    Prop :=
  R ⊆ K ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ - r₂ ∈ L → r₁ = r₂) ∧ ∀ x ∈ K, ∃ r ∈ R, x - r ∈ L

/-- Definitional equality for `IsCompleteCosetRepSet`. -/
theorem isCompleteCosetRepSet_def {M : Type*} [AddCommGroup M] (K L : AddSubgroup M)
    (R : Set M) :
    IsCompleteCosetRepSet K L R =
      (R ⊆ K ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ - r₂ ∈ L → r₁ = r₂) ∧
        ∀ x ∈ K, ∃ r ∈ R, x - r ∈ L) := by rfl

/-- Logical equivalence for `IsCompleteCosetRepSet`. -/
@[simp, grind =]
theorem isCompleteCosetRepSet_iff {M : Type*} [AddCommGroup M] {K L : AddSubgroup M}
    {R : Set M} :
    IsCompleteCosetRepSet K L R ↔
      R ⊆ K ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ - r₂ ∈ L → r₁ = r₂) ∧
        ∀ x ∈ K, ∃ r ∈ R, x - r ∈ L := by rfl

/-- Containment $R \subseteq K$ from `IsCompleteCosetRepSet K L R`. -/
theorem IsCompleteCosetRepSet.subset {M : Type*} [AddCommGroup M] {K L : AddSubgroup M}
    {R : Set M} (hR : IsCompleteCosetRepSet K L R) : R ⊆ K := hR.left

/-- Given $R \subseteq K$, `IsCompleteCosetRepSet K L R` holds if and only if the quotient
projection $r \mapsto \overline{r}$ from $R$ to $K / (L \cap K)$ is bijective. -/
theorem isCompleteCosetRepSet_iff_bijective_quotientMk {M : Type*} [AddCommGroup M]
    (K L : AddSubgroup M) {R : Set M} (hRK : R ⊆ K) :
    IsCompleteCosetRepSet K L R ↔
      Function.Bijective
        (fun r : R ↦ (QuotientAddGroup.mk ⟨r.1, hRK r.2⟩ : ↥K ⧸ L.comap K.subtype)) := by
  rw [isCompleteCosetRepSet_iff]
  constructor
  · rintro ⟨_, hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ heq
      rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at heq
      have hsub : r₁.1 - r₂.1 ∈ L := by
        simpa [sub_eq_add_neg, add_comm] using L.neg_mem heq
      exact Subtype.ext (hinj r₁.1 r₁.2 r₂.1 r₂.2 hsub)
    · intro q
      rcases QuotientAddGroup.mk_surjective q with ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨r, hr, hxr⟩ := hsurj x hx
      refine ⟨⟨r, hr⟩, ?_⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
      simpa [sub_eq_add_neg, add_comm] using hxr
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hRK, ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ hsub
      have heq : (QuotientAddGroup.mk ⟨r₁, hRK hr₁⟩ : ↥K ⧸ L.comap K.subtype) =
          QuotientAddGroup.mk ⟨r₂, hRK hr₂⟩ := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
        simpa [sub_eq_add_neg, add_comm] using L.neg_mem hsub
      exact congrArg Subtype.val (@hinj ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq)
    · intro x hx
      obtain ⟨⟨r, hr⟩, heq⟩ := hsurj (QuotientAddGroup.mk ⟨x, hx⟩)
      rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at heq
      exact ⟨r, hr, by simpa [sub_eq_add_neg, add_comm] using heq⟩

/-- Bijection $R \simeq K / (L \cap K)$ induced by a complete coset representative set $R$. -/
noncomputable def IsCompleteCosetRepSet.equivQuotient {M : Type*} [AddCommGroup M]
    {K L : AddSubgroup M} {R : Set M} (hR : IsCompleteCosetRepSet K L R) :
    R ≃ (↥K ⧸ L.comap K.subtype) :=
  Equiv.ofBijective (fun r : R ↦ QuotientAddGroup.mk ⟨r.1, hR.subset r.2⟩)
    ((isCompleteCosetRepSet_iff_bijective_quotientMk K L hR.subset).mp hR)

/-- Evaluation of `IsCompleteCosetRepSet.equivQuotient`. -/
theorem IsCompleteCosetRepSet.equivQuotient_apply {M : Type*} [AddCommGroup M]
    {K L : AddSubgroup M} {R : Set M} (hR : IsCompleteCosetRepSet K L R) (r : R) :
    hR.equivQuotient r = QuotientAddGroup.mk ⟨r.1, hR.subset r.2⟩ := by rfl

/-- Finite-cardinality pigeonhole criterion for complete coset representatives: when $M$ is
finite, $L \le K$, $R \subseteq K$, $|R| \cdot |L| = |K|$, and distinct elements of $R$ are
incongruent modulo $L$, $R$ is automatically a complete coset representative set. -/
theorem isCompleteCosetRepSet_of_card {M : Type*} [AddCommGroup M] [Finite M]
    {K L : AddSubgroup M} {R : Set M} (hLK : L ≤ K) (hRK : R ⊆ K)
    (hcard : Nat.card R * Nat.card L = Nat.card K)
    (hinj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ - r₂ ∈ L → r₁ = r₂) :
    IsCompleteCosetRepSet K L R := by
  rw [isCompleteCosetRepSet_iff_bijective_quotientMk K L hRK]
  set L' : AddSubgroup ↥K := L.comap K.subtype
  set π : R → ↥K ⧸ L' := fun r ↦ QuotientAddGroup.mk ⟨r.1, hRK r.2⟩
  have hπ_inj : Function.Injective π := by
    intro r₁ r₂ heq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at heq
    have hsub : r₁.1 - r₂.1 ∈ L := by
      simpa [sub_eq_add_neg, add_comm] using L.neg_mem heq
    exact Subtype.ext (hinj r₁.1 r₁.2 r₂.1 r₂.2 hsub)
  have hL_equiv : ↥L' ≃ ↥L :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hLK y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_L' : Nat.card L' = Nat.card L := Nat.card_congr hL_equiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L'
  rw [hcard_L', ← hcard] at hlag
  have hL_pos : 0 < Nat.card L := Nat.card_pos
  have hcard_eq : Nat.card R = Nat.card (↥K ⧸ L') := Nat.mul_right_cancel hL_pos hlag
  exact (Nat.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, hcard_eq⟩

/-- Transport of `IsCompleteCosetRepSet` along an additive isomorphism $e : M_1 \simeq+ M_2$. -/
theorem IsCompleteCosetRepSet.map_addEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    {K₁ L₁ : AddSubgroup M₁} {R : Set M₁} (hR : IsCompleteCosetRepSet K₁ L₁ R)
    (e : M₁ ≃+ M₂) :
    IsCompleteCosetRepSet (K₁.map e.toAddMonoidHom) (L₁.map e.toAddMonoidHom) (e '' R) := by
  obtain ⟨hRK, hinj, hsurj⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hRK hr, rfl⟩
  · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ ⟨l, hl, hl_eq⟩
    have hsub : r₁ - r₂ = l := e.injective (by simpa [map_sub] using hl_eq.symm)
    rw [hinj r₁ hr₁ r₂ hr₂ (hsub ▸ hl)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hxr⟩ := hsurj x hx
    exact ⟨e r, ⟨r, hr, rfl⟩, ⟨x - r, hxr, by simp [map_sub]⟩⟩

private lemma map_ker_inf_comp_addEquiv {M I : Type*} [AddCommGroup M] [AddCommGroup I]
    (T₁ T₂ : M →+ I) (Φ : M ≃+ M) :
    ((T₁.comp Φ.toAddMonoidHom).ker ⊓ (T₂.comp Φ.toAddMonoidHom).ker).map Φ.toAddMonoidHom =
      T₁.ker ⊓ T₂.ker := by
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_ker,
    AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
    fun hy ↦ ⟨Φ.symm y, by simpa only [Φ.apply_symm_apply] using hy, Φ.apply_symm_apply y⟩⟩

private lemma map_range_symm_comp_addEquiv {M I : Type*} [AddCommGroup M] [AddCommGroup I]
    (S : I →+ M) (Φ : M ≃+ M) :
    (Φ.symm.toAddMonoidHom.comp S).range.map Φ.toAddMonoidHom = S.range := by
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
  exact ⟨fun ⟨x, ⟨t, ht⟩, hxy⟩ ↦ ⟨t, by rw [← hxy, ← ht, Φ.apply_symm_apply]⟩,
    fun ⟨t, ht⟩ ↦ ⟨Φ.symm y, ⟨t, by rw [ht]⟩, Φ.apply_symm_apply y⟩⟩

/-- Transport of a complete coset representative set from the shear-transformed system
$(\widetilde{T}_1, \widetilde{T}_2, \widetilde{S})$ to $(T_1, T_2, S)$ via $\Phi_A$. -/
theorem IsCompleteCosetRepSet.map_PhiA {I : Type*} [AddCommGroup I] {d : ℕ}
    {A B : AddMonoid.End I} {c : ℤ} {R : Set (I × I)}
    (hR : IsCompleteCosetRepSet ((tildeT1A d A c).ker ⊓ (tildeT2A d A B c).ker)
      (tildeSA d A B c).range R) :
    IsCompleteCosetRepSet ((T1End d A).ker ⊓ (T2End d A B).ker) (SEnd d A B).range
      (PhiA I c '' R) := by
  have h := hR.map_addEquiv (PhiA I c)
  rwa [tildeT1A_def, tildeT2A_def, tildeSA_def, map_ker_inf_comp_addEquiv,
    map_range_symm_comp_addEquiv] at h

/-- Transport of a complete coset representative set from the shear-transformed system
$(\widetilde{T}_1, \widetilde{T}_2, \widetilde{S})$ to $(T_1, T_2, S)$ via $\Phi_B$. -/
theorem IsCompleteCosetRepSet.map_PhiB {I : Type*} [AddCommGroup I] {d : ℕ}
    {A B : AddMonoid.End I} {c : ℤ} {R : Set (I × I)}
    (hR : IsCompleteCosetRepSet ((tildeT1B d A c).ker ⊓ (tildeT2B d A B c).ker)
      (tildeSB d A B c).range R) :
    IsCompleteCosetRepSet ((T1End d A).ker ⊓ (T2End d A B).ker) (SEnd d A B).range
      (PhiB I c '' R) := by
  have h := hR.map_addEquiv (PhiB I c)
  rwa [tildeT1B_def, tildeT2B_def, tildeSB_def, map_ker_inf_comp_addEquiv,
    map_range_symm_comp_addEquiv] at h

end Papers.arxiv_2606_05520
