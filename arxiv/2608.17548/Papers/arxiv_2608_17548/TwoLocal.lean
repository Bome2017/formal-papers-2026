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
public import PaperLib.LinearAlgebra.QuantumInformation.LocalConserved

import Mathlib.Tactic

/-!
# Classification of $2$-Local Conserved Quantities and Hokkyo Reduction for Spin-1 Chains

Formalization of Sections III and IV of
Sengoku and Watanabe, *Absence of nontrivial local conserved quantities in a class of
$U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`).

## Main declarations

- `twoSiteStr`, `threeSiteStr`: two- and three-site product-basis strings on `ZMod N`.
- `isLocallyCommutatorInjective_u1H2`: Hokkyo Assumption `(A)`.
- `boundary_eq_coord`, `q_eq_zero_of_coeff_eq_zero`, `non_doubling_eq_zero`,
  `doubling_coeff_ratio`: coordinate equations and doubling ratio.
- `prop_doubling`, `prop_doubling_coeff`, `two_local_conserved_decomposition`: Proposition 1 and
  $2$-local conserved decomposition.
- `u1_commutatorBoundedSubmodule_two`, `iteratedDoublingAt_u1H2_three_eq`,
  `threeLocal_doubling_of_commutator_le`, `exists_three_local_of_kLocalConserved`,
  `no_kLocalConserved_of_no_three_local`: Assumption `(B)`, $3$-local doubling, and descent.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section HelpersAndStrings

/-- Identity element of `spin1Basis` (`spin1Basis none = 1`). -/
theorem spin1Basis_none_eq : spin1Basis none = 1 := spin1Basis_none

/-- Tracelessness of every nontrivial basis element `spin1Basis (some a)`. -/
theorem spin1Basis_trace_eq_zero : ∀ a : Spin1Tag, (spin1Basis (some a)).trace = 0 :=
  spin1Basis_trace_some

private lemma site_ne_succ {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have h0 := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

private lemma site_ne_add_two {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i ≠ i + 2 := fun h ↦ by
  have h0 := periodicArc_injOn hN i (r₁ := 0) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma site_succ_ne_add_two {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i + 1 ≠ i + 2 := fun h ↦ by
  have h0 := periodicArc_injOn hN i (r₁ := 1) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma add_one_add_one {N : ℕ} (i : ZMod N) : i + 1 + 1 = i + 2 := by ring

private lemma basis_repr_sum_apply {ι R M β : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (s : Finset β) (f : β → M) (x : ι) :
    b.repr (∑ i ∈ s, f i) x = ∑ i ∈ s, b.repr (f i) x := by
  change (Finsupp.lapply x (R := R)) (b.repr (∑ i ∈ s, f i)) = _
  rw [map_sum, map_sum]; rfl

private lemma sum_lie_univ {ι A : Type*} [Fintype ι] [Ring A] (f : ι → A) (y : A) :
    ⁅∑ i : ι, f i, y⁆ = ∑ i : ι, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum_univ {ι A : Type*} [Fintype ι] [Ring A] (x : A) (f : ι → A) :
    ⁅x, ∑ i : ι, f i⁆ = ∑ i : ι, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma opLen_sum_le {N : ℕ} [NeZero N] {σ τ R ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset ι)
    (f : ι → Matrix (ZMod N → σ) (ZMod N → σ) R) {l : ℕ}
    (hf : ∀ x ∈ s, opLen b (f x) ≤ l) : opLen b (∑ x ∈ s, f x) ≤ l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opLen_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (opLen_add_le b _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

/-- Each interaction `u1H2 N J j` lies in `strictlyLocalAtSubmodule spin1Basis 2 j` (`2 ≤ N`). -/
theorem u1H2_mem_strictlyLocalAtSubmodule {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings)
    (j : ZMod N) : u1H2 N J j ∈ strictlyLocalAtSubmodule spin1Basis 2 j := by
  rw [u1H2_def]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (bondOp_mem_strictlyLocalAtSubmodule_two spin1Basis spin1Basis_none spin1Basis_trace_some
      hN j (by simp) (by simp))

/-- Each single-site anisotropy `u1H1 N J j` lies in `supportSubmodule spin1Basis {j}`. -/
theorem u1H1_mem_supportSubmodule {N : ℕ} [NeZero N] (J : U1Couplings) (j : ZMod N) :
    u1H1 N J j ∈ supportSubmodule spin1Basis {j} := by
  rw [u1H1_def]
  exact Submodule.smul_mem _ _
    (subsystemLift_mem_supportSubmodule spin1Basis spin1Basis_none j opF0)

/-- Sum decomposition `(∑ j, (u1H2 N J j + u1H1 N J j)) = u1Hamiltonian N J`. -/
theorem sum_u1H2_add_u1H1_eq (N : ℕ) [NeZero N] (J : U1Couplings) :
    (∑ j : ZMod N, (u1H2 N J j + u1H1 N J j)) = u1Hamiltonian N J :=
  (u1Hamiltonian_def N J).symm

/-- Two-site product-basis string placing `a` at `i`, `b` at `i + 1`, and `none` elsewhere. -/
def twoSiteStr {N : ℕ} (i : ZMod N) (a b : Spin1Tag) : ZMod N → Option Spin1Tag :=
  fun k ↦ if k = i then some a else if k = i + 1 then some b else none

theorem twoSiteStr_def {N : ℕ} (i : ZMod N) (a b : Spin1Tag) :
    twoSiteStr i a b =
      fun k ↦ if k = i then some a else if k = i + 1 then some b else none := by rfl

theorem twoSiteStr_apply {N : ℕ} (i : ZMod N) (a b : Spin1Tag) (k : ZMod N) :
    twoSiteStr i a b k =
      if k = i then some a else if k = i + 1 then some b else none := by rfl

@[simp] theorem twoSiteStr_left {N : ℕ} (i : ZMod N) (a b : Spin1Tag) :
    twoSiteStr i a b i = some a := by simp [twoSiteStr_apply]

@[simp] theorem twoSiteStr_right {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) (a b : Spin1Tag) :
    twoSiteStr i a b (i + 1) = some b := by simp [twoSiteStr_apply, (site_ne_succ hN i).symm]

@[simp] theorem twoSiteStr_of_ne {N : ℕ} {i k : ZMod N} (hki : k ≠ i) (hk1 : k ≠ i + 1)
    (a b : Spin1Tag) : twoSiteStr i a b k = none := by simp [twoSiteStr_apply, hki, hk1]

theorem twoSiteStr_inj {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) {a₁ b₁ a₂ b₂ : Spin1Tag} :
    twoSiteStr i a₁ b₁ = twoSiteStr i a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := congrFun h i; have h2 := congrFun h (i + 1)
  simp only [twoSiteStr_left, twoSiteStr_right hN, Option.some.injEq] at h1 h2; exact ⟨h1, h2⟩

theorem isStringAt_twoSiteStr {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) (a b : Spin1Tag) :
    IsStringAt N 2 i (twoSiteStr i a b) := by
  rw [isStringAt_def]
  refine ⟨by omega, fun k hk ↦ ?_, by simp, by simp [twoSiteStr_right hN]⟩
  rw [mem_stringSupport_iff] at hk; rw [mem_periodicArc_iff]
  by_cases hki : k = i
  · exact ⟨0, by omega, by simp [hki]⟩
  · by_cases hk1 : k = i + 1
    · exact ⟨1, by omega, by simp [hk1]⟩
    · exact False.elim (hk (twoSiteStr_of_ne hki hk1 a b))

theorem isStringAt_two_iff_exists_twoSiteStr {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N)
    (α : ZMod N → Option Spin1Tag) :
    IsStringAt N 2 i α ↔ ∃ a b : Spin1Tag, α = twoSiteStr i a b := by
  refine ⟨?_, by rintro ⟨a, b, rfl⟩; exact isStringAt_twoSiteStr hN i a b⟩
  intro h; rw [isStringAt_def] at h; rcases h with ⟨_, hsub, hi0, hi1⟩
  simp only [Nat.reduceSub, Nat.cast_one] at hi1
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi0
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi1
  refine ⟨a, b, funext fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp [ha]
  · by_cases hk1 : k = i + 1
    · subst hk1; simp [hb, twoSiteStr_right hN]
    · rw [twoSiteStr_of_ne hki hk1]; by_contra hne
      obtain ⟨r, hr, hkr⟩ := mem_periodicArc_iff.mp (hsub ((mem_stringSupport_iff α k).mpr hne))
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp_all

theorem piKroneckerBasis_twoSiteStr {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N)
    (a b : Spin1Tag) :
    piKroneckerBasis spin1Basis (twoSiteStr i a b) =
      bondOp i (i + 1) (spin1TagMatrix a) (spin1TagMatrix b) := by
  rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    Matrix.piKronecker_mul, piKroneckerBasis_apply]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [site_ne_succ hN k]
  · by_cases hk1 : k = i + 1
    · subst hk1; simp [twoSiteStr_right hN, (site_ne_succ hN i).symm]
    · simp [hki, hk1]

/-- Three-site string placing `a, b, c` at `i, i + 1, i + 2` and `none` elsewhere. -/
def threeSiteStr {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) : ZMod N → Option Spin1Tag :=
  fun k ↦
    if k = i then some a else if k = i + 1 then some b else if k = i + 2 then some c else none

theorem threeSiteStr_def {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) :
    threeSiteStr i a b c = fun k ↦ if k = i then some a else if k = i + 1 then some b else
      if k = i + 2 then some c else none := by rfl

theorem threeSiteStr_apply {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) (k : ZMod N) :
    threeSiteStr i a b c k = if k = i then some a else if k = i + 1 then some b else
      if k = i + 2 then some c else none := by rfl

@[simp] theorem threeSiteStr_zero {N : ℕ} (i : ZMod N) (a b c : Spin1Tag) :
    threeSiteStr i a b c i = some a := by simp [threeSiteStr_apply]

@[simp] theorem threeSiteStr_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) (a b c : Spin1Tag) :
    threeSiteStr i a b c (i + 1) = some b := by
  simp [threeSiteStr_apply, (site_ne_succ hN i).symm]

@[simp] theorem threeSiteStr_two {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) (a b c : Spin1Tag) :
    threeSiteStr i a b c (i + 2) = some c := by
  simp [threeSiteStr_apply, (site_ne_add_two hN i).symm, (site_succ_ne_add_two hN i).symm]

@[simp] theorem threeSiteStr_of_ne {N : ℕ} {i k : ZMod N} (hk0 : k ≠ i) (hk1 : k ≠ i + 1)
    (hk2 : k ≠ i + 2) (a b c : Spin1Tag) : threeSiteStr i a b c k = none := by
  simp [threeSiteStr_apply, hk0, hk1, hk2]

theorem threeSiteStr_inj {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) {a₁ b₁ c₁ a₂ b₂ c₂ : Spin1Tag} :
    threeSiteStr i a₁ b₁ c₁ = threeSiteStr i a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h0 := congrFun h i; have h1 := congrFun h (i + 1); have h2 := congrFun h (i + 2)
  simp only [threeSiteStr_zero, threeSiteStr_one (by omega : 2 ≤ N), threeSiteStr_two hN,
    Option.some.injEq] at h0 h1 h2; exact ⟨h0, h1, h2⟩

theorem piKroneckerBasis_threeSiteStr {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : ZMod N)
    (a b c : Spin1Tag) :
    piKroneckerBasis spin1Basis (threeSiteStr i a b c) =
      Matrix.subsystemLift i (spin1TagMatrix a) *
        Matrix.subsystemLift (i + 1) (spin1TagMatrix b) *
        Matrix.subsystemLift (i + 2) (spin1TagMatrix c) := by
  rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    piKroneckerBasis_apply]
  congr 1; funext k
  by_cases hk0 : k = i
  · subst hk0; simp [site_ne_succ (by omega : 2 ≤ N) k, site_ne_add_two hN k]
  · by_cases hk1 : k = i + 1
    · subst hk1; simp [threeSiteStr_one (by omega : 2 ≤ N),
        (site_ne_succ (by omega : 2 ≤ N) i).symm, site_succ_ne_add_two hN i]
    · by_cases hk2 : k = i + 2
      · subst hk2; simp [threeSiteStr_two hN, (site_ne_add_two hN i).symm,
          (site_succ_ne_add_two hN i).symm]
      · simp [hk0, hk1, hk2]

end HelpersAndStrings

section AssumptionA

private lemma site_matrix_eq_zero_of_comm_e0_dir (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hAtr : A.trace = 0) (h0 : ⁅A, opE0⁆ = 0) (hd : ⁅A, opEm1⁆ = 0 ∨ ⁅A, opEp1⁆ = 0) :
    A = 0 := by
  have htr : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using hAtr
  have hc (i j : Fin 3) : ⁅A, opE0⁆ i j = 0 := congrFun (congrFun h0 i) j
  have h01 := hc 0 1; have h02 := hc 0 2; have h10 := hc 1 0
  have h12 := hc 1 2; have h20 := hc 2 0; have h21 := hc 2 1
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, opE0_def,
    Matrix.of_apply, Fin.isValue] at h01 h02 h10 h12 h20 h21
  norm_num at h01 h02 h10 h12 h20 h21
  have ha02 : A 0 2 = 0 := by linear_combination -h02 / 2
  have hdiag : A 0 0 = A 1 1 ∧ A 1 1 = A 2 2 := by
    rcases hd with h | h
    · have h1 := congrFun (congrFun h 1) 0; have h2 := congrFun (congrFun h 2) 1
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, opEm1_def,
        Matrix.of_apply, Fin.isValue] at h1 h2
      norm_num at h1 h2; exact ⟨by linear_combination -h1, by linear_combination -h2⟩
    · have h1 := congrFun (congrFun h 0) 1; have h2 := congrFun (congrFun h 1) 2
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, opEp1_def,
        Matrix.of_apply, Fin.isValue] at h1 h2
      norm_num at h1 h2; exact ⟨by linear_combination h1, by linear_combination h2⟩
  have ha11 : A 1 1 = 0 := by linear_combination (htr - hdiag.1 + hdiag.2) / 3
  have ha00 : A 0 0 = 0 := by linear_combination hdiag.1 + ha11
  have ha22 : A 2 2 = 0 := by linear_combination ha11 - hdiag.2
  ext r s; fin_cases r <;> fin_cases s <;> assumption

private lemma lie_subsystemLift_right_bondOp {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ZMod N)
    (A P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) (j + 1) A, bondOp j (j + 1) P Q⁆ =
      bondOp j (j + 1) P ⁅A, Q⁆ := by
  have hij := (site_ne_succ hN j).symm
  rw [bondOp_def, bondOp_def, Ring.lie_def, Ring.lie_def, Matrix.subsystemLift_sub, mul_sub]
  congr 1
  · rw [← mul_assoc, (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hij A P).eq,
      mul_assoc, ← Matrix.subsystemLift_mul]
  · rw [mul_assoc, ← Matrix.subsystemLift_mul]

private lemma lie_subsystemLift_left_bondOp {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ZMod N)
    (A P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j A, bondOp j (j + 1) P Q⁆ =
      bondOp j (j + 1) ⁅A, P⁆ Q := by
  have hij := site_ne_succ hN j
  rw [bondOp_def, bondOp_def, Ring.lie_def, Ring.lie_def, Matrix.subsystemLift_sub, sub_mul]
  congr 1
  · rw [← mul_assoc, ← Matrix.subsystemLift_mul]
  · rw [mul_assoc, (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hij.symm Q A).eq,
      ← mul_assoc, ← Matrix.subsystemLift_mul]

private lemma repr_bondOp_twoSiteStr {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ZMod N)
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (a b : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (bondOp j (j + 1) P Q) (twoSiteStr j a b) =
      spin1Basis.repr P (some a) * spin1Basis.repr Q (some b) := by
  have hne := site_ne_succ hN j
  have hpi : bondOp j (j + 1) P Q =
      Matrix.piKronecker (fun k ↦ if k = j then P else if k = j + 1 then Q else 1) := by
    rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul]
    congr 1; funext k
    by_cases hkj : k = j
    · subst hkj; simp [hne]
    · by_cases hk1 : k = j + 1
      · subst hk1; simp [hne.symm]
      · simp [hkj, hk1]
  rw [hpi, piKroneckerBasis_repr_piKronecker,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have hrest : (∏ k ∈ (Finset.univ.erase j).erase (j + 1),
      spin1Basis.repr (if k = j then P else if k = j + 1 then Q else 1)
        (twoSiteStr j a b k)) = 1 := Finset.prod_eq_one fun k hk ↦ by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.2, ite_eq_right_iff.mpr fun h ↦ absurd h hk.1,
      twoSiteStr_of_ne hk.2 hk.1, ← spin1Basis_none, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  rw [hrest, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    twoSiteStr_left, twoSiteStr_right hN]

private lemma comm_spin1Tag_eq_zero_of_repr_left {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (J : U1Couplings) (j : ZMod N) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hcomm : ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) (j + 1) A, u1H2 N J j⁆ = 0)
    {a : Spin1Tag} (ha : J.coeff a ≠ 0) :
    ⁅A, spin1TagMatrix a.adj⁆ = 0 := by
  apply spin1Basis.repr.injective; ext x; simp only [map_zero, Finsupp.zero_apply]
  rcases x with _ | d
  · exact repr_commutator_none_eq_zero spin1Basis spin1Basis_none spin1Basis_trace_some A _
  · have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteStr j a d)) hcomm
    rw [map_zero, Finsupp.zero_apply, u1H2_def, lie_sum_univ, basis_repr_sum_apply] at hr
    simp_rw [lie_smul, lie_subsystemLift_right_bondOp hN j, map_smul, Finsupp.smul_apply,
      smul_eq_mul, repr_bondOp_twoSiteStr hN j] at hr
    rw [Finset.sum_eq_single a _ (by simp), ← spin1Basis_some a, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_mul] at hr
    · exact (mul_eq_zero.mp hr).resolve_left ha
    · intro c _ hca; rw [← spin1Basis_some c, Module.Basis.repr_self, Finsupp.single_apply]
      simp [hca]

private lemma comm_spin1Tag_eq_zero_of_repr_right {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (J : U1Couplings) (j : ZMod N) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hcomm : ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j A, u1H2 N J j⁆ = 0)
    {a : Spin1Tag} (ha : J.coeff a ≠ 0) :
    ⁅A, spin1TagMatrix a⁆ = 0 := by
  apply spin1Basis.repr.injective; ext x; simp only [map_zero, Finsupp.zero_apply]
  rcases x with _ | d
  · exact repr_commutator_none_eq_zero spin1Basis spin1Basis_none spin1Basis_trace_some A _
  · have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteStr j d a.adj)) hcomm
    rw [map_zero, Finsupp.zero_apply, u1H2_def, lie_sum_univ, basis_repr_sum_apply] at hr
    simp_rw [lie_smul, lie_subsystemLift_left_bondOp hN j, map_smul, Finsupp.smul_apply,
      smul_eq_mul, repr_bondOp_twoSiteStr hN j] at hr
    rw [Finset.sum_eq_single a _ (by simp), ← spin1Basis_some a.adj, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at hr
    · exact (mul_eq_zero.mp hr).resolve_left ha
    · intro c _ hca; rw [← spin1Basis_some c.adj, Module.Basis.repr_self, Finsupp.single_apply]
      simp [show c.adj ≠ a.adj from fun h ↦ hca (by simpa using congrArg Spin1Tag.adj h)]

/-- Verification of Hokkyo Assumption `(A)` (`\label{eq:inj-assump}`, `line 604`) for `u1H2 N J`
when `2 ≤ N`, `(J.e0 : ℂ) ≠ 0`, and `J.ep1 ≠ 0`. -/
theorem isLocallyCommutatorInjective_u1H2 {N : ℕ} [NeZero N] (hN : 2 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) : IsLocallyCommutatorInjective (u1H2 N J) := by
  rw [isLocallyCommutatorInjective_def]; intro j A hAtr
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := comm_spin1Tag_eq_zero_of_repr_left hN J j A h (a := .e0) (by simpa using he0)
    have hm := comm_spin1Tag_eq_zero_of_repr_left hN J j A h (a := .ep1) (by simpa using hep1)
    simp only [Spin1Tag.adj_e0, spin1TagMatrix_e0, Spin1Tag.adj_ep1, spin1TagMatrix_em1] at h0 hm
    exact site_matrix_eq_zero_of_comm_e0_dir A hAtr h0 (Or.inl hm)
  · have h0 := comm_spin1Tag_eq_zero_of_repr_right hN J j A h (a := .e0) (by simpa using he0)
    have hp := comm_spin1Tag_eq_zero_of_repr_right hN J j A h (a := .ep1) (by simpa using hep1)
    simp only [spin1TagMatrix_e0, spin1TagMatrix_ep1] at h0 hp
    exact site_matrix_eq_zero_of_comm_e0_dir A hAtr h0 (Or.inr hp)

end AssumptionA

section BoundaryAndDoubling

private def spin1CommZ : Spin1Tag → Spin1Tag → ℤ × Spin1Tag
  | .ep1, .e0 => (-1, .ep1) | .ep1, .em1 => (1, .e0)   | .ep1, .fp1 => (-2, .fp2)
  | .ep1, .f0 => (-3, .fp1) | .ep1, .fm1 => (1, .f0)   | .ep1, .fm2 => (1, .fm1)
  | .e0, .ep1 => (1, .ep1)  | .e0, .em1 => (-1, .em1)  | .e0, .fp2 => (2, .fp2)
  | .e0, .fp1 => (1, .fp1)  | .e0, .fm1 => (-1, .fm1)  | .e0, .fm2 => (-2, .fm2)
  | .em1, .ep1 => (-1, .e0) | .em1, .e0 => (1, .em1)   | .em1, .fp2 => (-1, .fp1)
  | .em1, .fp1 => (-1, .f0) | .em1, .f0 => (3, .fm1)   | .em1, .fm1 => (2, .fm2)
  | .fp2, .e0 => (-2, .fp2) | .fp2, .em1 => (1, .fp1)  | .fp2, .fm1 => (-1, .ep1)
  | .fp2, .fm2 => (1, .e0)  | .fp1, .ep1 => (2, .fp2)  | .fp1, .e0 => (-1, .fp1)
  | .fp1, .em1 => (1, .f0)  | .fp1, .f0 => (-3, .ep1)  | .fp1, .fm1 => (1, .e0)
  | .fp1, .fm2 => (-1, .em1)| .f0, .ep1 => (3, .fp1)   | .f0, .em1 => (-3, .fm1)
  | .f0, .fp1 => (3, .ep1)  | .f0, .fm1 => (-3, .em1)  | .fm1, .ep1 => (-1, .f0)
  | .fm1, .e0 => (1, .fm1)  | .fm1, .em1 => (-2, .fm2) | .fm1, .fp2 => (1, .ep1)
  | .fm1, .fp1 => (-1, .e0) | .fm1, .f0 => (3, .em1)   | .fm2, .ep1 => (-1, .fm1)
  | .fm2, .e0 => (2, .fm2)  | .fm2, .fp2 => (-1, .e0) | .fm2, .fp1 => (1, .em1)
  | _, _ => (0, .e0)

private lemma spin1Comm_fst_eq (a b : Spin1Tag) :
    (spin1Comm a b).1 = ((spin1CommZ a b).1 : ℂ) := by
  cases a <;> cases b <;> (dsimp only [spin1CommZ]; push_cast; rfl)

private lemma spin1Comm_snd_eq (a b : Spin1Tag) : (spin1Comm a b).2 = (spin1CommZ a b).2 := by
  cases a <;> cases b <;> rfl

private lemma localPartAt_two_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N)
    (X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    localPartAt spin1Basis 2 i X =
      ∑ a : Spin1Tag, ∑ b : Spin1Tag,
        (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) •
          bondOp i (i + 1) (spin1TagMatrix a) (spin1TagMatrix b) := by
  classical
  let s := Finset.univ.filter (fun α : ZMod N → Option Spin1Tag ↦ IsStringAt N 2 i α)
  have hsub : localPartAt spin1Basis 2 i X =
      ∑ α ∈ s, (piKroneckerBasis spin1Basis).repr X α • piKroneckerBasis spin1Basis α := by
    conv_lhs => rw [← (piKroneckerBasis spin1Basis).sum_repr (localPartAt spin1Basis 2 i X)]
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun α : ZMod N → Option Spin1Tag ↦ IsStringAt N 2 i α) Finset.univ)]
    · exact Finset.sum_congr rfl fun α hα ↦
        by rw [repr_localPartAt_of_isStringAt spin1Basis 2 i X (Finset.mem_filter.mp hα).2]
    · intro α _ hnot
      rw [repr_localPartAt_of_not_isStringAt spin1Basis 2 i X
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), zero_smul]
  rw [hsub, ← Fintype.sum_prod_type']; symm
  refine Finset.sum_bij (fun p _ ↦ twoSiteStr i p.1 p.2)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, isStringAt_twoSiteStr hN i p.1 p.2⟩)
    (fun _ _ _ _ h ↦ Prod.ext ((twoSiteStr_inj hN i).mp h).1 ((twoSiteStr_inj hN i).mp h).2)
    (fun α hα ↦ by
      obtain ⟨a, b, rfl⟩ := (isStringAt_two_iff_exists_twoSiteStr hN i α).mp
        (Finset.mem_filter.mp hα).2
      exact ⟨(a, b), Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by rw [piKroneckerBasis_twoSiteStr hN i p.1 p.2])

private lemma neg_lie_subsystemLift_mid {N : ℕ} [NeZero N] (i : ZMod N)
    (A B C D : Matrix (Fin 3) (Fin 3) ℂ) :
    -(Matrix.subsystemLift (α := fun _ ↦ Fin 3) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) ⁅B, C⁆ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) D) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 3) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) ⁅C, B⁆ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) D := by
  rw [← neg_mul, ← mul_neg, ← Matrix.subsystemLift_neg, lie_skew C B]

/-- Boundary coordinate equation for a strictly `2`-local operator `X` whose commutator with
`u1Hamiltonian N J` has support length at most `2` (`4 ≤ N`). -/
theorem boundary_eq_coord {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2) (i : ZMod N) (x y z : Spin1Tag) :
    J.coeff z.adj *
        (∑ b : Spin1Tag, (if (spin1Comm b z.adj).2 = y then (spin1Comm b z.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (twoSiteStr i x b)) +
      J.coeff x *
        (∑ b : Spin1Tag, (if (spin1Comm b x.adj).2 = y then (spin1Comm b x.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (twoSiteStr (i + 1) b z)) = 0 := by
  have h2 : 2 ≤ N := by omega
  have h3 : 3 ≤ N := by omega
  have hbd := (opLen_commutator_le_iff_boundary spin1Basis spin1Basis_none spin1Basis_trace_some
    (u1H2_mem_strictlyLocalAtSubmodule h2 J) (u1H1_mem_supportSubmodule J)
    (l := 2) le_rfl hN hX).mp (by simpa [sum_u1H2_add_u1H1_eq, spin1Len_def] using hXH) i
  simp only [Nat.reduceSub, Nat.cast_one] at hbd
  have hrepr : (piKroneckerBasis spin1Basis).repr
      (⁅localPartAt spin1Basis 2 i X, u1H2 N J (i + 1)⁆ +
        ⁅localPartAt spin1Basis 2 (i + 1) X, u1H2 N J i⁆) (threeSiteStr i x y z) = 0 := by
    rw [hbd, map_zero, Finsupp.zero_apply]
  have h01 := site_ne_succ h2 i; have h12 := site_succ_ne_add_two h3 i
  have h02 := site_ne_add_two h3 i
  have hL : (piKroneckerBasis spin1Basis).repr ⁅localPartAt spin1Basis 2 i X, u1H2 N J (i + 1)⁆
      (threeSiteStr i x y z) = J.coeff z.adj * (∑ b : Spin1Tag,
        (if (spin1Comm b z.adj).2 = y then (spin1Comm b z.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (twoSiteStr i x b)) := by
    rw [localPartAt_two_eq h2 i X, u1H2_def, sum_lie_univ, basis_repr_sum_apply]
    simp_rw [sum_lie_univ, basis_repr_sum_apply, lie_sum_univ, basis_repr_sum_apply, smul_lie,
      lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, add_one_add_one,
      commutator_bondOp_right_overlap h01 h12 h02, commutator_spin1TagMatrix,
      Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc,
      ← piKroneckerBasis_threeSiteStr h3, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, threeSiteStr_inj h3 i]
    rw [Finset.sum_eq_single x _ (by simp)]
    · rw [Finset.sum_comm, Finset.sum_eq_single z.adj _ (by simp)]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Spin1Tag.adj_adj, and_true, true_and]; split_ifs <;> ring
      · exact fun c _ hc ↦ Finset.sum_eq_zero fun b _ ↦ by
          simp [show c.adj ≠ z from fun h ↦ hc (by simp [← h])]
    · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [ha]
  have hR : (piKroneckerBasis spin1Basis).repr ⁅localPartAt spin1Basis 2 (i + 1) X, u1H2 N J i⁆
      (threeSiteStr i x y z) = J.coeff x * (∑ b : Spin1Tag,
        (if (spin1Comm b x.adj).2 = y then (spin1Comm b x.adj).1 else 0) *
          (piKroneckerBasis spin1Basis).repr X (twoSiteStr (i + 1) b z)) := by
    rw [localPartAt_two_eq h2 (i + 1) X, u1H2_def, sum_lie_univ, basis_repr_sum_apply]
    simp_rw [sum_lie_univ, basis_repr_sum_apply, lie_sum_univ, basis_repr_sum_apply, smul_lie,
      lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, add_one_add_one,
      commutator_bondOp_left_overlap h01 h12 h02, neg_lie_subsystemLift_mid,
      commutator_spin1TagMatrix, Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc,
      ← piKroneckerBasis_threeSiteStr h3, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, threeSiteStr_inj h3 i]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z _ (by simp)]
    · rw [Finset.sum_eq_single x _ (by simp)]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [true_and, and_true]; split_ifs <;> ring
      · exact fun c _ hc ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hc]
    · exact fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hb]
  rw [map_add, Finsupp.add_apply, hL, hR] at hrepr; exact hrepr

private lemma site_matrix_coeff_eq_zero_of_comm (J : U1Couplings) (he0 : (J.e0 : ℂ) ≠ 0)
    (hep1 : J.ep1 ≠ 0) (f : Spin1Tag → ℂ)
    (hf : ∀ c y : Spin1Tag, J.coeff c ≠ 0 →
      (∑ b : Spin1Tag, (if (spin1Comm b c).2 = y then (spin1Comm b c).1 else 0) * f b) = 0) :
    ∀ b : Spin1Tag, f b = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := ∑ b : Spin1Tag, f b • spin1TagMatrix b
  have hAtr : A.trace = 0 := by simp [A, Matrix.trace_sum, Matrix.trace_smul]
  have hcomm : ∀ c : Spin1Tag, J.coeff c ≠ 0 → ⁅A, spin1TagMatrix c⁆ = 0 := fun c hc ↦ by
    apply spin1Basis.repr.injective; ext x; simp only [map_zero, Finsupp.zero_apply]
    rcases x with _ | y
    · exact repr_commutator_none_eq_zero spin1Basis spin1Basis_none spin1Basis_trace_some A _
    · have hexp : ⁅A, spin1TagMatrix c⁆ =
          ∑ b : Spin1Tag, (f b * (spin1Comm b c).1) • spin1Basis (some (spin1Comm b c).2) := by
        simp only [A, sum_lie_univ, smul_lie, commutator_spin1TagMatrix, smul_smul, spin1Basis_some]
      rw [hexp, basis_repr_sum_apply]
      convert hf c y hc using 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases h : (spin1Comm b c).2 = y <;> simp [h, mul_comm]
  have hA0 : A = 0 := site_matrix_eq_zero_of_comm_e0_dir A hAtr
    (by simpa [spin1TagMatrix_e0] using hcomm .e0 (by simpa using he0))
    (Or.inl (by simpa [spin1TagMatrix_em1] using hcomm .em1 (by simpa using hep1)))
  intro b
  have hr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ spin1Basis.repr M (some b)) hA0
  rw [map_zero, Finsupp.zero_apply] at hr; dsimp only [A] at hr
  rw [basis_repr_sum_apply, Finset.sum_eq_single b] at hr
  · simpa [← spin1Basis_some] using hr
  · intro c _ hcb
    rw [map_smul, Finsupp.smul_apply, ← spin1Basis_some c, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]; simp [hcb]
  · simp

/-- Vanishing of a coupling constant `J.coeff a = 0` forces every length-`2` basis string
containing `a` at either site to have zero coefficient in `X`. -/
theorem q_eq_zero_of_coeff_eq_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2) {a : Spin1Tag} (ha : J.coeff a = 0) :
    ∀ (i : ZMod N) (b : Spin1Tag),
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0 ∧
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i b a) = 0 := by
  have hL : ∀ i b, (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0 := fun i ↦
    site_matrix_coeff_eq_zero_of_comm J he0 hep1 _ fun c y hc ↦ by
      have hbd := boundary_eq_coord hN hX hXH i a y c.adj
      rw [ha, zero_mul, add_zero, Spin1Tag.adj_adj] at hbd
      exact (mul_eq_zero.mp hbd).resolve_left hc
  have hR : ∀ i b, (piKroneckerBasis spin1Basis).repr X (twoSiteStr i b a) = 0 := fun i b ↦ by
    have hstep : ∀ j b, (piKroneckerBasis spin1Basis).repr X (twoSiteStr (j + 1) b a) = 0 :=
      fun j ↦ site_matrix_coeff_eq_zero_of_comm J he0 hep1 _ fun c y hc ↦ by
        have hbd := boundary_eq_coord hN hX hXH j c.adj y a
        have ha' : J.coeff a.adj = 0 := by simp [ha]
        rw [ha', zero_mul, zero_add, Spin1Tag.adj_adj] at hbd
        exact (mul_eq_zero.mp hbd).resolve_left (by simpa using hc)
    simpa using hstep (i - 1) b
  exact fun i b ↦ ⟨hL i b, hR i b⟩

private def allTags : List Spin1Tag := [.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2]

private lemma mem_allTags (a : Spin1Tag) : a ∈ allTags := by cases a <;> decide

private def nonzeroTag : VanishingPattern → Spin1Tag → Bool
  | .p1, a => a == .ep1 || a == .e0 || a == .em1 || a == .f0
  | .p2, a => a != .fp1 && a != .fm1 | .p3, a => a != .f0
  | .p4, a => a != .fp2 && a != .fm2
  | .p5, a => a == .ep1 || a == .e0 || a == .em1 || a == .fp2 || a == .fm2
  | .p6, a => a == .ep1 || a == .e0 || a == .em1 || a == .fp1 || a == .fm1

private lemma coeff_eq_zero_of_nonzeroTag_false {J : U1Couplings} {p : VanishingPattern}
    (hp : p.Holds J) {a : Spin1Tag} (hf : nonzeroTag p a = false) : J.coeff a = 0 := by
  cases p <;> simp only [VanishingPattern.holds_p1, VanishingPattern.holds_p2,
    VanishingPattern.holds_p3, VanishingPattern.holds_p4, VanishingPattern.holds_p5,
    VanishingPattern.holds_p6] at hp <;> cases a <;> simp_all [nonzeroTag]

private lemma coeff_ne_zero_of_nonzeroTag_true {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0)
    (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J) {a : Spin1Tag}
    (ht : nonzeroTag p a = true) : J.coeff a ≠ 0 := by
  cases p <;> simp only [VanishingPattern.holds_p1, VanishingPattern.holds_p2,
    VanishingPattern.holds_p3, VanishingPattern.holds_p4, VanishingPattern.holds_p5,
    VanishingPattern.holds_p6] at hp <;> cases a <;> simp_all [nonzeroTag]

private def termL (p : VanishingPattern) (x y z b : Spin1Tag) : Bool :=
  nonzeroTag p z.adj && (spin1CommZ b z.adj).2 == y && (spin1CommZ b z.adj).1 != 0 &&
    nonzeroTag p x && nonzeroTag p b

private def termR (p : VanishingPattern) (x y z b : Spin1Tag) : Bool :=
  nonzeroTag p x && (spin1CommZ b x.adj).2 == y && (spin1CommZ b x.adj).1 != 0 &&
    nonzeroTag p b && nonzeroTag p z

private def canKillL (p : VanishingPattern) (a b : Spin1Tag) : Bool :=
  allTags.any fun y ↦ allTags.any fun z ↦
    termL p a y z b && allTags.all (fun b' ↦ b' == b || !termL p a y z b') &&
      allTags.all (fun b' ↦ !termR p a y z b')

private def canKillR (p : VanishingPattern) (a b : Spin1Tag) : Bool :=
  allTags.any fun x ↦ allTags.any fun y ↦
    termR p x y b a && allTags.all (fun b' ↦ !termL p x y b b') &&
      allTags.all (fun b' ↦ b' == a || !termR p x y b b')

private def killed1 (p : VanishingPattern) (a b : Spin1Tag) : Bool :=
  !(nonzeroTag p a && nonzeroTag p b) || canKillL p a b || canKillR p a b

private lemma q_eq_zero_of_killed1 {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2) {a b : Spin1Tag}
    (hk : killed1 p a b = true) :
    ∀ i : ZMod N, (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0 := by
  have hq := fun {t : Spin1Tag} (ht : nonzeroTag p t = false) ↦
    q_eq_zero_of_coeff_eq_zero hN he0 hep1 hX hXH (coeff_eq_zero_of_nonzeroTag_false hp ht)
  have htermL0 : ∀ x y z c i, termL p x y z c = false →
      J.coeff z.adj * ((if (spin1Comm c z.adj).2 = y then (spin1Comm c z.adj).1 else 0) *
        (piKroneckerBasis spin1Basis).repr X (twoSiteStr i x c)) = 0 := fun x y z c i hc ↦ by
    simp only [termL, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
    rcases hc with (((h1 | h2) | h3) | h4) | h5
    · simp [coeff_eq_zero_of_nonzeroTag_false hp h1]
    · simp [spin1Comm_snd_eq, h2]
    · simp [spin1Comm_fst_eq, h3]
    · simp [(hq h4 i c).1]
    · simp [(hq h5 i x).2]
  have htermR0 : ∀ x y z c i, termR p x y z c = false →
      J.coeff x * ((if (spin1Comm c x.adj).2 = y then (spin1Comm c x.adj).1 else 0) *
        (piKroneckerBasis spin1Basis).repr X (twoSiteStr (i + 1) c z)) = 0 :=
    fun x y z c i hc ↦ by
      simp only [termR, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
      rcases hc with (((h1 | h2) | h3) | h4) | h5
      · simp [coeff_eq_zero_of_nonzeroTag_false hp h1]
      · simp [spin1Comm_snd_eq, h2]
      · simp [spin1Comm_fst_eq, h3]
      · simp [(hq h4 (i + 1) z).1]
      · simp [(hq h5 (i + 1) c).2]
  simp only [killed1, canKillL, canKillR, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  rcases hk with (h0 | ⟨y, _, z, _, ⟨⟨htb, hL⟩, hR⟩⟩) | ⟨x, _, y, _, ⟨⟨hta, hL⟩, hR⟩⟩
  · intro i; rcases Bool.and_eq_false_iff.mp h0 with ha | hb
    · exact (hq ha i b).1
    · exact (hq hb i a).2
  · intro i; have hbd := boundary_eq_coord hN hX hXH i a y z
    rw [Finset.mul_sum, Finset.mul_sum] at hbd
    rw [Finset.sum_eq_zero (fun c _ ↦ htermR0 a y z c i (hR c (mem_allTags c))), add_zero,
      Finset.sum_eq_single b] at hbd
    · rcases (by simpa [termL] using htb) with ⟨⟨⟨⟨hz, hy⟩, hc⟩, _⟩, _⟩
      have h1 : (spin1Comm b z.adj).1 ≠ 0 := by rw [spin1Comm_fst_eq]; exact_mod_cast hc
      have h2 : (spin1Comm b z.adj).2 = y := by rw [spin1Comm_snd_eq]; exact hy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hbd
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hbd).resolve_left
        (coeff_ne_zero_of_nonzeroTag_true he0 hep1 hp hz))).resolve_left h1
    · exact fun c _ hcb ↦ (hL c (mem_allTags c)).elim (fun h ↦ absurd h hcb) (htermL0 a y z c i)
    · simp
  · intro i; have hbd := boundary_eq_coord hN hX hXH (i - 1) x y b
    rw [Finset.mul_sum, Finset.mul_sum] at hbd
    rw [Finset.sum_eq_zero (fun c _ ↦ htermL0 x y b c (i - 1) (hL c (mem_allTags c))), zero_add,
      Finset.sum_eq_single a] at hbd
    · rcases (by simpa [termR] using hta) with ⟨⟨⟨⟨hx, hy⟩, hc⟩, _⟩, _⟩
      have h1 : (spin1Comm a x.adj).1 ≠ 0 := by rw [spin1Comm_fst_eq]; exact_mod_cast hc
      have h2 : (spin1Comm a x.adj).2 = y := by rw [spin1Comm_snd_eq]; exact hy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, sub_add_cancel] at hbd
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hbd).resolve_left
        (coeff_ne_zero_of_nonzeroTag_true he0 hep1 hp hx))).resolve_left h1
    · exact fun c _ hca ↦
        (hR c (mem_allTags c)).elim (fun h ↦ absurd h hca) (htermR0 x y b c (i - 1))
    · simp

private def isP4Allowed (a b : Spin1Tag) : Bool :=
  (b == a.adj) ||
    ((a == .ep1 && b == .fm1) || (a == .e0 && b == .f0) || (a == .em1 && b == .fp1) ||
     (a == .fp1 && b == .em1) || (a == .f0 && b == .e0) || (a == .fm1 && b == .ep1))

private lemma killed1_non_p4 (p : VanishingPattern) (hp : p ≠ .p4) :
    allTags.all (fun a ↦ allTags.all fun b ↦ (b == a.adj) || killed1 p a b) = true := by
  have hall : ([.p1, .p2, .p3, .p5, .p6] : List VanishingPattern).all (fun q ↦
      allTags.all fun a ↦ allTags.all fun b ↦ (b == a.adj) || killed1 q a b) = true := by decide
  refine List.all_eq_true.mp hall p (by cases p <;> simp_all)

private lemma killed1_p4 :
    allTags.all (fun a ↦ allTags.all fun b ↦ isP4Allowed a b || killed1 .p4 a b) = true := by
  decide

private lemma p4_triple_eq {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2)
    (hallow : ∀ i : ZMod N, ∀ a b : Spin1Tag, isP4Allowed a b = false →
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0)
    (x y z bL bR : Spin1Tag) (cL cR : ℤ)
    (hchk : (allTags.all (fun b ↦ b == bL || !isP4Allowed x b ||
        (spin1CommZ b z.adj).2 != y || (spin1CommZ b z.adj).1 == 0) &&
      allTags.all (fun b ↦ b == bR || !isP4Allowed b z ||
        (spin1CommZ b x.adj).2 != y || (spin1CommZ b x.adj).1 == 0) &&
      (spin1CommZ bL z.adj == (cL, y)) && (spin1CommZ bR x.adj == (cR, y))) = true) (i : ZMod N) :
    (cL : ℂ) * J.coeff z.adj * (piKroneckerBasis spin1Basis).repr X (twoSiteStr i x bL) +
      (cR : ℂ) * J.coeff x *
        (piKroneckerBasis spin1Basis).repr X (twoSiteStr (i + 1) bR z) = 0 := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', bne_iff_ne, Prod.ext_iff] at hchk
  rcases hchk with ⟨⟨⟨hL, hR⟩, ⟨hcL, hzy⟩⟩, ⟨hcR, hxy⟩⟩
  have hbd := boundary_eq_coord hN hX hXH i x y z
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_single bL, Finset.sum_eq_single bR] at hbd
  · simp only [spin1Comm_fst_eq, spin1Comm_snd_eq, hzy, hxy, hcL, hcR, ↓reduceIte] at hbd
    linear_combination hbd
  · intro b _ hb; rcases hR b (mem_allTags b) with ((h | h) | h) | h
    · exact absurd h hb
    · simp [hallow (i + 1) b z h]
    · simp [spin1Comm_snd_eq, h]
    · simp [spin1Comm_fst_eq, h]
  · simp
  · intro b _ hb; rcases hL b (mem_allTags b) with ((h | h) | h) | h
    · exact absurd h hb
    · simp [hallow i x b h]
    · simp [spin1Comm_snd_eq, h]
    · simp [spin1Comm_fst_eq, h]
  · simp

private lemma p4_rem_eq_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (hep1 : J.ep1 ≠ 0) (hp : VanishingPattern.p4.Holds J)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2)
    (hallow : ∀ i : ZMod N, ∀ a b : Spin1Tag, isP4Allowed a b = false →
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0) :
    ∀ i : ZMod N, ∀ a b : Spin1Tag, b ≠ a.adj →
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0 := by
  rw [VanishingPattern.holds_p4] at hp; rcases hp with ⟨_, hf0, hfp1⟩
  let q (i : ZMod N) (a b : Spin1Tag) : ℂ := (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b)
  have hfp1c : J.coeff .fp1 ≠ 0 := by simpa using hfp1
  have hfm1 : J.coeff .fm1 ≠ 0 := by simp [hfp1]
  have hem1 : J.coeff .em1 ≠ 0 := by simp [hep1]
  have hf0c : (J.f0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf0
  have heq1 i := p4_triple_eq hN hX hXH hallow .fp1 .fm2 .fp1 .em1 .em1 2 2 (by decide) i
  have heq2 i := p4_triple_eq hN hX hXH hallow .fp1 .fm1 .f0 .em1 .e0 3 (-1) (by decide) i
  have heq3 i := p4_triple_eq hN hX hXH hallow .em1 .ep1 .f0 .fp1 .e0 (-3) 1 (by decide) i
  have heq4 i := p4_triple_eq hN hX hXH hallow .em1 .e0 .fp1 .fp1 .em1 1 (-1) (by decide) i
  have heq5 i := p4_triple_eq hN hX hXH hallow .fm1 .fp1 .f0 .ep1 .e0 (-3) 1 (by decide) i
  have heq6 i := p4_triple_eq hN hX hXH hallow .ep1 .em1 .f0 .fm1 .e0 3 (-1) (by decide) i
  have heq7 i := p4_triple_eq hN hX hXH hallow .f0 .em1 .ep1 .e0 .fm1 (-1) 3 (by decide) i
  simp only [Spin1Tag.adj_f0, Spin1Tag.adj_fp1, Spin1Tag.adj_ep1, U1Couplings.coeff_f0,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    at heq1 heq2 heq3 heq4 heq5 heq6 heq7
  have hfp1_em1 : ∀ i, q i .fp1 .em1 = 0 := fun i ↦ by
    have hcomb : 12 * (J.f0 : ℂ) * J.coeff .em1 * J.coeff .fm1 * q i .fp1 .em1 = 0 := by
      dsimp only [q]; linear_combination 2 * (J.coeff .em1 * J.coeff .fm1) * heq2 i +
        2 * (J.coeff .fp1 * J.coeff .fm1) * heq3 i +
        6 * (J.f0 : ℂ) * J.coeff .fp1 * heq4 i + 3 * (J.f0 : ℂ) * J.coeff .em1 * heq1 i
    exact (mul_eq_zero.mp hcomb).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hf0c) hem1) hfm1)
  have he0_f0 : ∀ i, q i .e0 .f0 = 0 := fun i ↦ by
    have h : -J.coeff .fp1 * q i .e0 .f0 = 0 := by
      have h' := heq2 (i - 1); rw [sub_add_cancel] at h'; dsimp only [q] at hfp1_em1 ⊢
      linear_combination h' - 3 * (J.f0 : ℂ) * hfp1_em1 (i - 1)
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hfp1c)
  have h3f0 : (3 * (J.f0 : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hf0c
  have hem1_fp1 : ∀ i, q i .em1 .fp1 = 0 := fun i ↦
    (mul_eq_zero.mp (by simpa [q, he0_f0 (i + 1)] using heq3 i)).resolve_left
      (neg_ne_zero.mpr h3f0)
  have hfm1_ep1 : ∀ i, q i .fm1 .ep1 = 0 := fun i ↦
    (mul_eq_zero.mp (by simpa [q, he0_f0 (i + 1)] using heq5 i)).resolve_left
      (neg_ne_zero.mpr h3f0)
  have hep1_fm1 : ∀ i, q i .ep1 .fm1 = 0 := fun i ↦
    (mul_eq_zero.mp (by simpa [q, he0_f0 (i + 1)] using heq6 i)).resolve_left h3f0
  have hf0_e0 : ∀ i, q i .f0 .e0 = 0 := fun i ↦
    (mul_eq_zero.mp (by simpa [q, hfm1_ep1 (i + 1)] using heq7 i)).resolve_left
      (neg_ne_zero.mpr hem1)
  intro i a b hbadj
  by_cases ha : isP4Allowed a b
  · simp only [isP4Allowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
    rcases ha with h | (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    exacts [absurd h hbadj, hep1_fm1 i, he0_f0 i, hem1_fp1 i, hfp1_em1 i, hf0_e0 i, hfm1_ep1 i]
  · exact hallow i a b (Bool.eq_false_iff.mpr ha)

/-- Elimination of every non-doubling length-`2` basis string across all vanishing patterns
(i)--(vi). -/
theorem non_doubling_eq_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2) :
    ∀ (i : ZMod N) (a b : Spin1Tag), b ≠ a.adj →
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0 := by
  by_cases hp4 : p = .p4
  · subst hp4; refine p4_rem_eq_zero hN hep1 hp hX hXH fun i a b ha ↦ ?_
    have hk := killed1_p4; simp only [List.all_eq_true, Bool.or_eq_true] at hk
    exact (hk a (mem_allTags a) b (mem_allTags b)).elim (fun h ↦ absurd h (by simp [ha]))
      (fun h ↦ q_eq_zero_of_killed1 hN he0 hep1 hp hX hXH h i)
  · intro i a b hbadj
    have hk := killed1_non_p4 p hp4
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
    exact (hk a (mem_allTags a) b (mem_allTags b)).elim (fun h ↦ absurd h hbadj)
      (fun h ↦ q_eq_zero_of_killed1 hN he0 hep1 hp hX hXH h i)

/-- Doubling-ratio equations (`\label{eq:k2-ratio}` & `\label{eq:k2-coef}`): once all non-doubling
strings vanish, the doubling coefficients equal `q2 * J.coeff a` for a site- and tag-independent
constant `q2 : ℂ`. -/
theorem doubling_coeff_ratio {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2)
    (hnondoub : ∀ (i : ZMod N) (a b : Spin1Tag), b ≠ a.adj →
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0) :
    ∃ q2 : ℂ, ∀ (i : ZMod N) (a : Spin1Tag),
      (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a a.adj) = q2 * J.coeff a := by
  let q (i : ZMod N) (a : Spin1Tag) : ℂ :=
    (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a a.adj)
  have hdec : ∀ u v : Spin1Tag, (spin1CommZ u v).1 ≠ 0 →
      (spin1CommZ v u).2 = (spin1CommZ u v).2 ∧ (spin1CommZ v u).1 = -(spin1CommZ u v).1 := by
    decide
  have hratio : ∀ (i : ZMod N) (a b : Spin1Tag), (spin1Comm a.adj b).1 ≠ 0 →
      J.coeff b * q i a = J.coeff a * q (i + 1) b := fun i a b hnz ↦ by
    obtain ⟨h2, h1⟩ := hdec a.adj b (by rwa [spin1Comm_fst_eq, Int.cast_ne_zero] at hnz)
    have hbd := boundary_eq_coord hN hX hXH i a (spin1Comm a.adj b).2 b.adj
    rw [Finset.sum_eq_single a.adj _ (by simp), Finset.sum_eq_single b _ (by simp)] at hbd
    · simp only [Spin1Tag.adj_adj, ↓reduceIte, spin1Comm_snd_eq, h2, spin1Comm_fst_eq, h1,
        Int.cast_neg] at hbd
      have hfac : (spin1Comm a.adj b).1 * (J.coeff b * q i a - J.coeff a * q (i + 1) b) = 0 := by
        dsimp only [q]; rw [spin1Comm_fst_eq]; linear_combination hbd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)
    · exact fun c _ hcb ↦ by
        rw [hnondoub (i + 1) c b.adj (fun h ↦ hcb (by simpa using (congrArg Spin1Tag.adj h).symm)),
          mul_zero]
    · exact fun c _ hca ↦ by rw [hnondoub i a c hca, mul_zero]
  have hconst_ep1 : ∀ i : ZMod N, q i .ep1 = q 0 .ep1 := fun i ↦ by
    have hs : ∀ j, q j .ep1 = q (j + 1) .ep1 := fun j ↦ mul_left_cancel₀ (by simpa using hep1)
      (hratio j .ep1 .ep1 (by rw [spin1Comm_fst_eq, Int.cast_ne_zero]; decide))
    have hn : ∀ n : ℕ, q (n : ZMod N) .ep1 = q 0 .ep1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← hs (n : ZMod N), ih]
    simpa [ZMod.natCast_zmod_val] using hn i.val
  let q2 : ℂ := q 0 .ep1 / J.ep1
  refine ⟨q2, fun i a ↦ ?_⟩
  have hep1_eq : ∀ j : ZMod N, q j .ep1 = q2 * J.coeff .ep1 := fun j ↦ by
    dsimp only [q2]; rw [hconst_ep1 j, U1Couplings.coeff_ep1, div_mul_cancel₀ _ hep1]
  have hlink : ∀ j c d, q (j + 1) d = q2 * J.coeff d → J.coeff d ≠ 0 →
      (spin1Comm c.adj d).1 ≠ 0 → q j c = q2 * J.coeff c := fun j c d hd hdnz hc ↦
    mul_left_cancel₀ hdnz (by linear_combination hratio j c d hc + J.coeff c * hd)
  have he0_eq : ∀ j : ZMod N, q j .e0 = q2 * J.coeff .e0 := fun j ↦
    hlink j .e0 .ep1 (hep1_eq (j + 1)) (by simpa using hep1)
      (by rw [spin1Comm_fst_eq, Int.cast_ne_zero]; decide)
  cases a <;> first
    | exact hep1_eq i | exact he0_eq i
    | exact hlink i _ .e0 (he0_eq (i + 1)) (by simpa using he0)
        (by rw [spin1Comm_fst_eq, Int.cast_ne_zero]; decide)
    | exact hlink i _ .ep1 (hep1_eq (i + 1)) (by simpa using hep1)
        (by rw [spin1Comm_fst_eq, Int.cast_ne_zero]; decide)

/-- For any strictly `2`-local operator `X`, `spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2` if and only
if the strictly `3`-local projection of `⁅X, u1Hamiltonian N J⁆` vanishes (`2 ≤ N`). -/
theorem spin1Len_commutator_le_two_iff_proj_three_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (J : U1Couplings) {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2) :
    spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2 ↔
      strictlyLocalProj spin1Basis 3 ⁅X, u1Hamiltonian N J⁆ = 0 := by
  rw [spin1Len_def]
  refine ⟨fun h ↦ strictlyLocalProj_eq_zero_of_opLen_lt spin1Basis (Nat.lt_succ_of_le h),
    fun h0 ↦ ?_⟩
  have hXle : opLen spin1Basis X ≤ 2 := (opLen_le_iff spin1Basis X 2).mpr fun α hnz ↦
    ((mem_strictlyLocalSubmodule_iff ..).mp hX α hnz).le
  have hle3 : opLen spin1Basis ⁅X, u1Hamiltonian N J⁆ ≤ 3 := by
    simpa [sum_u1H2_add_u1H1_eq] using opLen_commutator_le_succ spin1Basis spin1Basis_none
      (u1H2_mem_strictlyLocalAtSubmodule hN J) (u1H1_mem_supportSubmodule J) hXle
  simpa [h0] using opLen_sub_strictlyLocalProj_le spin1Basis hle3

/-- Coordinate form of Proposition 1: every
non-doubling string vanishes and every doubling string has coefficient `q2 * J.coeff a`. -/
theorem prop_doubling_coeff {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2) :
    ∃ q2 : ℂ,
      (∀ (i : ZMod N) (a b : Spin1Tag), b ≠ a.adj →
        (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a b) = 0) ∧
      (∀ (i : ZMod N) (a : Spin1Tag),
        (piKroneckerBasis spin1Basis).repr X (twoSiteStr i a a.adj) = q2 * J.coeff a) := by
  have hn := non_doubling_eq_zero hN he0 hep1 hp hX hXH
  obtain ⟨q2, hq2⟩ := doubling_coeff_ratio hN he0 hep1 hX hXH hn
  exact ⟨q2, hn, hq2⟩

/-- Proposition 1: for `4 ≤ N` and any pattern
(i)--(vi) with `(J.e0 : ℂ) ≠ 0` and `J.ep1 ≠ 0`, every strictly `2`-local `X` with
`spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2` is a scalar multiple `q2 • ∑ i, u1H2 N J i`. -/
theorem prop_doubling {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : spin1Len N ⁅X, u1Hamiltonian N J⁆ ≤ 2) :
    ∃ q2 : ℂ, X = q2 • ∑ i : ZMod N, u1H2 N J i := by
  obtain ⟨q2, hn, hq2⟩ := prop_doubling_coeff hN he0 hep1 hp hX hXH; refine ⟨q2, ?_⟩
  rw [← sum_localPartAt_eq_self spin1Basis (k := 2) (by omega) hN hX, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localPartAt_two_eq (by omega) i X, u1H2_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a.adj _ (by simp), hq2 i a, smul_smul]
  exact fun b _ hba ↦ by rw [hn i a b hba, zero_smul]

/-- Every conserved quantity `Q` with `spin1Len N Q ≤ 1` decomposes as `X1 + q0 • 1` with `X1`
strictly `1`-local and commuting with `u1Hamiltonian N J`. -/
theorem one_local_conserved_decomposition {N : ℕ} [NeZero N] (J : U1Couplings)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ : spin1Len N Q ≤ 1) (hcomm : ⁅Q, u1Hamiltonian N J⁆ = 0) :
    ∃ (q0 : ℂ) (X1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ),
      X1 ∈ strictlyLocalSubmodule spin1Basis 1 ∧ ⁅X1, u1Hamiltonian N J⁆ = 0 ∧
      Q = X1 + q0 • 1 := by
  let X1 := strictlyLocalProj spin1Basis 1 Q
  obtain ⟨q0, hq0⟩ := (opLen_eq_zero_iff spin1Basis spin1Basis_none (Q - X1)).mp
    (Nat.le_zero.mp (opLen_sub_strictlyLocalProj_le spin1Basis (by simpa [spin1Len_def] using hQ)))
  refine ⟨q0, X1, strictlyLocalProj_mem spin1Basis 1 Q, ?_, by rw [← hq0]; abel⟩
  rw [show X1 = Q - q0 • 1 by rw [← hq0]; abel, sub_lie, hcomm,
    show ⁅q0 • (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ), u1Hamiltonian N J⁆ = 0 by
      simp [Ring.lie_def], sub_zero]

private lemma opLen_commutator_strictlyLocalProj_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (J : U1Couplings) {k : ℕ} (hk : 1 ≤ k) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ : opLen spin1Basis Q ≤ k) (hQH : opLen spin1Basis ⁅Q, u1Hamiltonian N J⁆ ≤ k) :
    opLen spin1Basis ⁅strictlyLocalProj spin1Basis k Q, u1Hamiltonian N J⁆ ≤ k := by
  have hrem : opLen spin1Basis ⁅Q - strictlyLocalProj spin1Basis k Q, u1Hamiltonian N J⁆ ≤ k := by
    simpa [sum_u1H2_add_u1H1_eq, Nat.sub_add_cancel hk] using opLen_commutator_le_succ spin1Basis
      spin1Basis_none (u1H2_mem_strictlyLocalAtSubmodule hN J) (u1H1_mem_supportSubmodule J)
      (opLen_sub_strictlyLocalProj_le spin1Basis hQ)
  rw [show ⁅strictlyLocalProj spin1Basis k Q, u1Hamiltonian N J⁆ = ⁅Q, u1Hamiltonian N J⁆ +
      (-1 : ℂ) • ⁅Q - strictlyLocalProj spin1Basis k Q, u1Hamiltonian N J⁆ by
    rw [sub_lie, neg_one_smul]; abel]
  exact (opLen_add_le spin1Basis _ _).trans (max_le hQH ((opLen_smul_le spin1Basis _ _).trans hrem))

/-- Consequence of Proposition 1 (`lines 375--379`): for `4 ≤ N` and any pattern (i)--(vi),
every conserved quantity `Q` with `spin1Len N Q ≤ 2` decomposes as
`q2 • u1Hamiltonian N J + X1 + q0 • 1` with `X1` strictly `1`-local and `[X1, H] = 0`. -/
theorem two_local_conserved_decomposition {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ : spin1Len N Q ≤ 2) (hcomm : ⁅Q, u1Hamiltonian N J⁆ = 0) :
    ∃ (q2 q0 : ℂ) (X1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ),
      X1 ∈ strictlyLocalSubmodule spin1Basis 1 ∧ ⁅X1, u1Hamiltonian N J⁆ = 0 ∧
      Q = q2 • u1Hamiltonian N J + X1 + q0 • 1 := by
  have h2 : 2 ≤ N := by omega
  have hQle : opLen spin1Basis Q ≤ 2 := by simpa [spin1Len_def] using hQ
  have hX2_comm : spin1Len N ⁅strictlyLocalProj spin1Basis 2 Q, u1Hamiltonian N J⁆ ≤ 2 := by
    rw [spin1Len_def]
    exact opLen_commutator_strictlyLocalProj_le h2 J (by omega) hQle (by simp [hcomm, opLen_zero])
  obtain ⟨q2, hq2⟩ := prop_doubling hN he0 hep1 hp (strictlyLocalProj_mem spin1Basis 2 Q) hX2_comm
  let R := Q - q2 • u1Hamiltonian N J
  have hH2 : (∑ j : ZMod N, u1H2 N J j) ∈ strictlyLocalSubmodule spin1Basis 2 :=
    sum_mem_strictlyLocalSubmodule spin1Basis hN (u1H2_mem_strictlyLocalAtSubmodule h2 J)
  have hH1_le : opLen spin1Basis (∑ j : ZMod N, u1H1 N J j) ≤ 1 :=
    opLen_sum_le spin1Basis Finset.univ _ fun j _ ↦
      opLen_le_of_mem_supportSubmodule_periodicArc spin1Basis
        (supportSubmodule_mono spin1Basis (s₁ := {j}) (s₂ := periodicArc N j 1)
          (Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩))
          (u1H1_mem_supportSubmodule J j))
  have hH_le : opLen spin1Basis (u1Hamiltonian N J) ≤ 2 := by
    rw [u1Hamiltonian_def, Finset.sum_add_distrib]
    exact (opLen_add_le spin1Basis _ _).trans (max_le ((opLen_le_iff spin1Basis _ 2).mpr
      fun α hnz ↦ ((mem_strictlyLocalSubmodule_iff ..).mp hH2 α hnz).le) (hH1_le.trans (by omega)))
  have hR_le : opLen spin1Basis R ≤ 2 := by
    rw [show R = Q + (-q2) • u1Hamiltonian N J by simp [R, sub_eq_add_neg]]
    exact (opLen_add_le spin1Basis _ _).trans
      (max_le hQle ((opLen_smul_le spin1Basis _ _).trans hH_le))
  have hR_len1 : spin1Len N R ≤ 1 := by
    have hHp : strictlyLocalProj spin1Basis 2 (u1Hamiltonian N J) = ∑ j : ZMod N, u1H2 N J j := by
      rw [u1Hamiltonian_def, Finset.sum_add_distrib, map_add,
        strictlyLocalProj_eq_self_of_mem spin1Basis hH2,
        strictlyLocalProj_eq_zero_of_opLen_lt spin1Basis (by omega), add_zero]
    have hR0 : strictlyLocalProj spin1Basis 2 R = 0 := by
      dsimp only [R]; rw [map_sub, map_smul, hHp]; exact sub_eq_zero.mpr hq2
    rw [spin1Len_def]; simpa [hR0] using opLen_sub_strictlyLocalProj_le spin1Basis hR_le
  have hR_comm : ⁅R, u1Hamiltonian N J⁆ = 0 := by
    dsimp only [R]; rw [sub_lie, smul_lie, lie_self, smul_zero, sub_zero, hcomm]
  obtain ⟨q0, X1, hX1_mem, hX1_comm, hR_eq⟩ := one_local_conserved_decomposition J hR_len1 hR_comm
  exact ⟨q2, q0, X1, hX1_mem, hX1_comm, by rw [add_assoc, ← hR_eq]; dsimp only [R]; abel⟩

end BoundaryAndDoubling

section SectionIVReduction

/-- Verification of Hokkyo Assumption `(B)` (`line 603`): every element of
`commutatorBoundedSubmodule spin1Basis (u1Hamiltonian N J) 2` is a scalar multiple of
`∑ i, u1H2 N J i` when `4 ≤ N`, `(J.e0 : ℂ) ≠ 0`, `J.ep1 ≠ 0`, and `p.Holds J`. -/
theorem u1_commutatorBoundedSubmodule_two {N : ℕ} [NeZero N] (hN : 4 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ commutatorBoundedSubmodule spin1Basis (u1Hamiltonian N J) 2) :
    ∃ q2 : ℂ, X = q2 • ∑ i : ZMod N, u1H2 N J i := by
  obtain ⟨hmem, hle⟩ := (mem_commutatorBoundedSubmodule_iff spin1Basis _ 2 X).mp hX
  exact prop_doubling hN he0 hep1 hp hmem (by simpa [spin1Len_def] using hle)

/-- Explicit expansion of `iteratedDoublingAt (u1H2 N J) 3 i`
(`Eqs. \label{eq:3local-doubling}) when `3 ≤ N`. -/
theorem iteratedDoublingAt_u1H2_three_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (J : U1Couplings)
    (i : ZMod N) :
    iteratedDoublingAt (u1H2 N J) 3 i =
      ∑ c₁ : Spin1Tag, ∑ c₂ : Spin1Tag,
        (J.coeff c₁ * J.coeff c₂ * (spin1Comm c₁.adj c₂).1) •
          piKroneckerBasis spin1Basis (threeSiteStr i c₁ (spin1Comm c₁.adj c₂).2 c₂.adj) := by
  have h01 := site_ne_succ (by omega : 2 ≤ N) i
  have h12 := site_succ_ne_add_two hN i; have h02 := site_ne_add_two hN i
  rw [iteratedDoublingAt_succ (u1H2 N J) le_rfl i, iteratedDoublingAt_two]
  simp only [Nat.reduceSub, Nat.cast_one]
  rw [u1H2_def, u1H2_def, sum_lie_univ]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [lie_sum_univ]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [smul_lie, lie_smul, add_one_add_one, commutator_bondOp_right_overlap h01 h12 h02,
    commutator_spin1TagMatrix c₁.adj c₂, Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc,
    ← piKroneckerBasis_threeSiteStr hN, smul_smul, smul_smul]

/-- Theorem 2: for `6 ≤ N`, any `3`-local
operator `Q` with `spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2` has strictly `3`-local projection
equal to a nonzero scalar multiple of `iteratedDoublingSum (u1H2 N J) 3`. -/
theorem threeLocal_doubling_of_commutator_le {N : ℕ} [NeZero N] (hN : 6 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ : spin1Len N Q = 3) (hQH : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) :
    ∃ q3 : ℂ, q3 ≠ 0 ∧
      strictlyLocalProj spin1Basis 3 Q = q3 • iteratedDoublingSum (u1H2 N J) 3 := by
  have h2 : 2 ≤ N := by omega
  have h4 : 4 ≤ N := by omega
  rw [spin1Len_def] at hQ hQH
  obtain ⟨hQle, hproj_ne⟩ :=
    (opLen_eq_iff_le_and_strictlyLocalProj_ne_zero spin1Basis (by omega) Q).mp hQ
  have hproj_comm :=
    opLen_commutator_strictlyLocalProj_le h2 J (by omega) hQle (hQH.trans (by omega))
  have hmem' : strictlyLocalProj spin1Basis 3 Q ∈
      commutatorBoundedSubmodule spin1Basis (∑ j : ZMod N, (u1H2 N J j + u1H1 N J j)) 3 := by
    simpa [sum_u1H2_add_u1H1_eq] using
      (mem_commutatorBoundedSubmodule_iff spin1Basis (u1Hamiltonian N J) 3 _).mpr
        ⟨strictlyLocalProj_mem spin1Basis 3 Q, hproj_comm⟩
  obtain ⟨q3, hq3⟩ := eq_smul_iteratedDoublingSum_of_mem_commutatorBounded spin1Basis
    spin1Basis_none spin1Basis_trace_some (u1H2_mem_strictlyLocalAtSubmodule h2 J)
    (u1H1_mem_supportSubmodule J) (isLocallyCommutatorInjective_u1H2 h2 he0 hep1)
    (fun X hX ↦ u1_commutatorBoundedSubmodule_two h4 he0 hep1 hp
      (by simpa [sum_u1H2_add_u1H1_eq] using hX)) (m := 3) (by omega) hN hmem'
  exact ⟨q3, fun h0 ↦ hproj_ne (by simpa [h0] using hq3), hq3⟩

/-- Hokkyo's descent theorem: for `3 ≤ k` and `2 * k ≤ N`, any `k`-local
conserved quantity of `u1Hamiltonian N J` yields a `3`-local operator `R` satisfying
`spin1Len N ⁅R, u1Hamiltonian N J⁆ ≤ 2`. -/
theorem exists_three_local_of_kLocalConserved {N k : ℕ} [NeZero N] (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N)
    {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern}
    (hp : p.Holds J) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ : IsKLocalConserved N (u1Hamiltonian N J) k Q) :
    ∃ R : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      spin1Len N R = 3 ∧ spin1Len N ⁅R, u1Hamiltonian N J⁆ ≤ 2 := by
  have h2 : 2 ≤ N := by omega
  have h4 : 4 ≤ N := by omega
  rcases (isKLocalConserved_iff N _ k Q).mp hQ with ⟨hQlen, hQcomm⟩
  have hle : opLen spin1Basis ⁅Q, ∑ j : ZMod N, (u1H2 N J j + u1H1 N J j)⁆ ≤ k - 1 := by
    rw [sum_u1H2_add_u1H1_eq, hQcomm, opLen_zero]; exact Nat.zero_le _
  simpa [sum_u1H2_add_u1H1_eq, spin1Len_def] using exists_three_local_of_commutator_le spin1Basis
    spin1Basis_none spin1Basis_trace_some (u1H2_mem_strictlyLocalAtSubmodule h2 J)
    (u1H1_mem_supportSubmodule J) (isLocallyCommutatorInjective_u1H2 h2 he0 hep1)
    (fun X hX ↦ u1_commutatorBoundedSubmodule_two h4 he0 hep1 hp
      (by simpa [sum_u1H2_add_u1H1_eq] using hX))
    hk3 hkN (by simpa [spin1Len_def] using hQlen) hle

/-- Non-integrability reduction: if no `3`-local operator `R` satisfies
`spin1Len N ⁅R, u1Hamiltonian N J⁆ ≤ 2`, then no `k`-local conserved quantity exists for `3 ≤ k`
and `2 * k ≤ N`. -/
theorem no_kLocalConserved_of_no_three_local {N k : ℕ} [NeZero N] (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N)
    {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern}
    (hp : p.Holds J)
    (hno3 : ∀ R : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      spin1Len N R = 3 → ¬ spin1Len N ⁅R, u1Hamiltonian N J⁆ ≤ 2)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ¬ IsKLocalConserved N (u1Hamiltonian N J) k Q := fun hQ ↦ by
  obtain ⟨R, hR3, hRH⟩ := exists_three_local_of_kLocalConserved hk3 hkN he0 hep1 hp hQ
  exact hno3 R hR3 hRH

end SectionIVReduction

end Papers.arxiv_2608_17548

end
