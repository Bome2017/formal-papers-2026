module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04745.LieIdealClassification
public import PaperLib.Algebra.LeavittPathAlgebra.Grading
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous
import Mathlib.Tactic.Abel

/-!
# Graded Lie Ideals and Graded Two-Sided Ideals of the Toeplitz Algebra

Determines the homogeneous components of `ToeplitzAlgebra K`, `FSubmodule K`, and `sSubmodule K`
under the canonical `ℤ`-grading of the Leavitt path algebra, characterizes all graded Lie ideals
of `T_K^-`, and proves that the only graded two-sided associative ideals of `T_K` over a field
`K` are `⊥`, `FIdeal K`, and `⊤`. All results depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `FGrade`, `FGradeInF`, `isInternal_FGradeInF`: graded pieces `F_n` and `F = ⨁_{n : ℤ} F_n`.
* `grade_pos_eq`, `grade_zero_eq`, `grade_neg_eq`: homogeneous components `T_n`.
* `isHomogeneous_sSubmodule`, `sSubmodule_inf_grade_ne_zero`, `sSubmodule_inf_grade_zero`,
  `mem_sSubmodule_inf_grade_zero_iff`: homogeneity and graded pieces of `s = [F, F]`.
* `isHomogeneous_LLieIdeal_iff`, `isHomogeneous_JLieIdeal_iff`, `isHomogeneous_laurent_iff`,
  `graded_subspace_PKSubmodule_sup_wIdem_charPos_iff`, `graded_lieIdeal_iff`,
  `graded_lieIdeal_charZero_iff`, `graded_lieIdeal_charPos_iff`: graded Lie ideals
  (`cor:graded-lie-ideals`).
* `isHomogeneous_FIdeal`, `nonzero_twoSidedIdeal_ge_FIdeal`,
  `graded_twoSidedIdeal_eq_bot_or_FIdeal_or_top`, `graded_twoSidedIdeal_iff`: graded two-sided
  associative ideals of `T_K`.

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Section 4, L496-608 (`cor:graded-lie-ideals` and Remark on graded
associative ideals).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open TauCeti TauCeti.LeavittPathAlgebra LaurentPolynomial

universe u

/-! ### 1. General grading helpers and homogeneous components of `T_K`, `F`, and `s` -/

section GradingHelpers

private theorem decompose_grade_span_mem {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq ι] (ℳ : ι → Submodule K M) [DirectSum.Decomposition ℳ]
    (S : Set M) (hS : ∀ s ∈ S, ∃ i : ι, s ∈ ℳ i) (n : ι) {y : M}
    (hy : y ∈ Submodule.span K S) :
    (DirectSum.decompose ℳ y n : M) ∈ Submodule.span K (S ∩ ℳ n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · intro s hs
    obtain ⟨i, hi⟩ := hS s hs
    by_cases hin : i = n
    · subst hin
      rw [DirectSum.decompose_of_mem_same ℳ hi]
      exact Submodule.subset_span ⟨hs, hi⟩
    · rw [DirectSum.decompose_of_mem_ne ℳ hi hin]
      exact Submodule.zero_mem _
  · simp
  · intro a b _ _ ha hb
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    exact Submodule.smul_mem _ c ha

private theorem span_inf_piece_eq {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq ι] (ℳ : ι → Submodule K M) [DirectSum.Decomposition ℳ]
    (S : Set M) (hS : ∀ s ∈ S, ∃ i : ι, s ∈ ℳ i) (n : ι) :
    Submodule.span K S ⊓ ℳ n = Submodule.span K (S ∩ ℳ n) := by
  apply le_antisymm
  · rintro x ⟨hxS, hxn⟩
    have hx := decompose_grade_span_mem ℳ S hS n hxS
    rwa [DirectSum.decompose_of_mem_same ℳ hxn] at hx
  · exact le_inf (Submodule.span_mono Set.inter_subset_left)
      (Submodule.span_le.mpr Set.inter_subset_right)

private theorem isHomogeneous_span {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq ι] (ℳ : ι → Submodule K M) [DirectSum.Decomposition ℳ]
    (S : Set M) (hS : ∀ s ∈ S, ∃ i : ι, s ∈ ℳ i) :
    (Submodule.span K S).IsHomogeneous ℳ := fun n _ hx ↦
  Submodule.span_mono Set.inter_subset_left (decompose_grade_span_mem ℳ S hS n hx)

private theorem isHomogeneous_bot {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq ι] (ℳ : ι → Submodule K M) [DirectSum.Decomposition ℳ] :
    (⊥ : Submodule K M).IsHomogeneous ℳ := fun _ _ hx ↦ by
  rw [Submodule.mem_bot] at hx; subst hx; simp

private theorem isHomogeneous_sup {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq ι] {ℳ : ι → Submodule K M} [DirectSum.Decomposition ℳ]
    {P Q : Submodule K M} (hP : P.IsHomogeneous ℳ) (hQ : Q.IsHomogeneous ℳ) :
    (P ⊔ Q).IsHomogeneous ℳ := fun n _ hx ↦ by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  exact Submodule.add_mem_sup (hP n hp) (hQ n hq)

private theorem isHomogeneous_of_le_piece {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [DecidableEq ι] {ℳ : ι → Submodule K M} [DirectSum.Decomposition ℳ]
    {P : Submodule K M} {i : ι} (hP : P ≤ ℳ i) : P.IsHomogeneous ℳ := fun j _ hx ↦ by
  by_cases hij : i = j
  · subst hij; rwa [DirectSum.decompose_of_mem_same ℳ (hP hx)]
  · rw [DirectSum.decompose_of_mem_ne ℳ (hP hx) hij]; exact P.zero_mem

end GradingHelpers

section CommRingGrading

variable (K : Type u) [CommRing K]

/-- The `n`-th homogeneous component `F_n = span_K { F_{ij} | i - j = n }` inside `F`. -/
noncomputable def FGrade (n : ℤ) : Submodule K (ToeplitzAlgebra K) :=
  Submodule.span K { z | ∃ i j : ℕ, (i : ℤ) - (j : ℤ) = n ∧ z = FMat K i j }

theorem FGrade_def (n : ℤ) :
    FGrade K n = Submodule.span K { z | ∃ i j : ℕ, (i : ℤ) - (j : ℤ) = n ∧ z = FMat K i j } :=
  by rw [FGrade]

theorem FMat_mem_FGrade {i j : ℕ} {n : ℤ} (h : (i : ℤ) - (j : ℤ) = n) :
    FMat K i j ∈ FGrade K n := by
  rw [FGrade_def]; exact Submodule.subset_span ⟨i, j, h, rfl⟩

theorem FMat_mem_FGrade_self (i j : ℕ) : FMat K i j ∈ FGrade K ((i : ℤ) - (j : ℤ)) :=
  FMat_mem_FGrade K rfl

theorem FGrade_le_FSubmodule (n : ℤ) : FGrade K n ≤ FSubmodule K := by
  rw [FGrade_def, Submodule.span_le]; rintro _ ⟨i, j, _, rfl⟩; exact FMat_mem_FSubmodule K i j

theorem vIdem_mem_grade_zero : vIdem K ∈ grade K ToeplitzVertex 0 :=
  vIdem_def K ▸ vertex_mem_grade_zero K ToeplitzVertex.v
theorem wIdem_mem_grade_zero : wIdem K ∈ grade K ToeplitzVertex 0 :=
  wIdem_def K ▸ vertex_mem_grade_zero K ToeplitzVertex.w
theorem eGen_mem_grade_one : eGen K ∈ grade K ToeplitzVertex 1 :=
  eGen_def K ▸ ghostArrow_mem_grade_one K loopArrow
theorem eStar_mem_grade_neg_one : eStar K ∈ grade K ToeplitzVertex (-1) :=
  eStar_def K ▸ realArrow_mem_grade_neg_one K loopArrow
theorem fGen_mem_grade_one : fGen K ∈ grade K ToeplitzVertex 1 :=
  fGen_def K ▸ ghostArrow_mem_grade_one K sinkArrow
theorem fStar_mem_grade_neg_one : fStar K ∈ grade K ToeplitzVertex (-1) :=
  fStar_def K ▸ realArrow_mem_grade_neg_one K sinkArrow

theorem eGen_pow_mem_grade (r : ℕ) : eGen K ^ r ∈ grade K ToeplitzVertex (r : ℤ) := by
  induction r with
  | zero => simpa using one_mem_grade_zero K ToeplitzVertex
  | succ r ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact mul_mem_grade K ih (eGen_mem_grade_one K)

theorem eStar_pow_mem_grade (r : ℕ) : eStar K ^ r ∈ grade K ToeplitzVertex (-(r : ℤ)) := by
  induction r with
  | zero => simpa using one_mem_grade_zero K ToeplitzVertex
  | succ r ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, neg_add]
    exact mul_mem_grade K ih (eStar_mem_grade_neg_one K)

theorem αPath_mem_grade (i : ℕ) : αPath K i ∈ grade K ToeplitzVertex (i : ℤ) := by
  cases i with
  | zero => simpa [αPath_zero] using wIdem_mem_grade_zero K
  | succ k =>
    rw [αPath_succ, Nat.cast_add, Nat.cast_one]
    exact mul_mem_grade K (eGen_pow_mem_grade K k) (fGen_mem_grade_one K)

theorem αStarPath_mem_grade (j : ℕ) : αStarPath K j ∈ grade K ToeplitzVertex (-(j : ℤ)) := by
  cases j with
  | zero => simpa [αStarPath_zero] using wIdem_mem_grade_zero K
  | succ k =>
    rw [αStarPath_succ, Nat.cast_add, Nat.cast_one, neg_add, add_comm (-(k : ℤ)) (-1)]
    exact mul_mem_grade K (fStar_mem_grade_neg_one K) (eStar_pow_mem_grade K k)

theorem FMat_mem_grade (i j : ℕ) : FMat K i j ∈ grade K ToeplitzVertex ((i : ℤ) - (j : ℤ)) := by
  rw [FMat_def, sub_eq_add_neg]
  exact mul_mem_grade K (αPath_mem_grade K i) (αStarPath_mem_grade K j)

theorem FGrade_le_grade (n : ℤ) : FGrade K n ≤ grade K ToeplitzVertex n := by
  rw [FGrade_def, Submodule.span_le]; rintro _ ⟨i, j, rfl, rfl⟩; exact FMat_mem_grade K i j

private def unitalDeg : ℤ ⊕ ℕ × ℕ → ℤ
  | .inl k => k
  | .inr (i, j) => (i : ℤ) - (j : ℤ)

private theorem unitalPathBasisElem_mem_grade (p : ℤ ⊕ ℕ × ℕ) :
    unitalPathBasisElem K p ∈ grade K ToeplitzVertex (unitalDeg p) := by
  rcases p with ((_ | m) | n) | ⟨i, j⟩
  · simpa [unitalDeg] using one_mem_grade_zero K ToeplitzVertex
  · rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ]; exact eGen_pow_mem_grade K (m + 1)
  · rw [unitalPathBasisElem_inl_negSucc]
    simpa [unitalDeg, Int.negSucc_eq] using eStar_pow_mem_grade K (n + 1)
  · rw [unitalPathBasisElem_inr]; exact FMat_mem_grade K i j

private theorem unitalPathBasisElem_inl_mem_grade (k : ℤ) :
    unitalPathBasisElem K (.inl k) ∈ grade K ToeplitzVertex k :=
  unitalPathBasisElem_mem_grade K (.inl k)

private theorem disjoint_span_unitalPathBasisElem_inl_FSubmodule (k : ℤ) :
    Disjoint (Submodule.span K {unitalPathBasisElem K (.inl k)}) (FSubmodule K) := by
  rw [Submodule.disjoint_def]; intro x hxk hxF
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxk
  have h0 : (laurentHom K (a • unitalPathBasisElem K (.inl k))).coeff k = 0 := by
    rw [laurentHom_eq_zero_of_mem_FSubmodule K hxF]; simp
  rw [map_smul, laurentHom_unitalPathBasisElem_inl, smul_eq_C_mul, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  rw [h0, zero_smul]

theorem disjoint_span_eGen_pow_FGrade (r : ℕ) (n : ℤ) :
    Disjoint (Submodule.span K {eGen K ^ r}) (FGrade K n) := by
  refine (disjoint_span_unitalPathBasisElem_inl_FSubmodule K (r : ℤ)).mono ?_
    (FGrade_le_FSubmodule K n)
  cases r with
  | zero => simp
  | succ m => rw [unitalPathBasisElem_inl_succ]

theorem disjoint_span_one_FGrade (n : ℤ) :
    Disjoint (Submodule.span K {(1 : ToeplitzAlgebra K)}) (FGrade K n) := by
  simpa using disjoint_span_eGen_pow_FGrade K 0 n

theorem disjoint_span_eStar_pow_FGrade (r : ℕ) (n : ℤ) :
    Disjoint (Submodule.span K {eStar K ^ r}) (FGrade K n) := by
  refine (disjoint_span_unitalPathBasisElem_inl_FSubmodule K (-(r : ℤ))).mono ?_
    (FGrade_le_FSubmodule K n)
  cases r with
  | zero => simp
  | succ m =>
    rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m from by rw [Int.negSucc_eq]; push_cast; rfl,
      unitalPathBasisElem_inl_negSucc]

private theorem grade_eq_span_deg (n : ℤ) :
    grade K ToeplitzVertex n =
      Submodule.span K {unitalPathBasisElem K (.inl n)} ⊔ FGrade K n := by
  have hinf := span_inf_piece_eq (grade K ToeplitzVertex) (Set.range (unitalPathBasisElem K))
    (by rintro _ ⟨p, rfl⟩; exact ⟨unitalDeg p, unitalPathBasisElem_mem_grade K p⟩) n
  rw [span_unitalPathBasisElem_eq_top K, top_inf_eq] at hinf
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (unitalPathBasisElem_inl_mem_grade K n))) (FGrade_le_grade K n))
  rw [hinf, Submodule.span_le]; rintro _ ⟨⟨p, rfl⟩, hdeg⟩
  by_cases hp : unitalDeg p = n
  · rcases p with k | ⟨i, j⟩
    · change k = n at hp; subst hp; exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · rw [unitalPathBasisElem_inr]; exact Submodule.mem_sup_right (FMat_mem_FGrade K hp)
  · rw [← DirectSum.decompose_of_mem_same (grade K ToeplitzVertex) hdeg,
      DirectSum.decompose_of_mem_ne (grade K ToeplitzVertex)
        (unitalPathBasisElem_mem_grade K p) hp]
    exact Submodule.zero_mem _

/-- For `n > 0`, the `n`-th homogeneous component of `T_K` is `K e^n ⊕ F_n`
(`cor:graded-lie-ideals`). -/
theorem grade_pos_eq {n : ℤ} (hn : 0 < n) :
    grade K ToeplitzVertex n = Submodule.span K {eGen K ^ n.toNat} ⊔ FGrade K n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) :=
    ⟨n.toNat - 1, by omega⟩
  subst hm
  rw [grade_eq_span_deg, Int.toNat_natCast, unitalPathBasisElem_inl_succ]

/-- The degree-`0` homogeneous component of `T_K` is `K1 ⊕ F_0` (`cor:graded-lie-ideals`). -/
theorem grade_zero_eq :
    grade K ToeplitzVertex 0 = Submodule.span K {(1 : ToeplitzAlgebra K)} ⊔ FGrade K 0 := by
  rw [grade_eq_span_deg, unitalPathBasisElem_inl_zero]

/-- For `n < 0`, the `n`-th homogeneous component of `T_K` is `K (e^*)^{-n} ⊕ F_n`
(`cor:graded-lie-ideals`). -/
theorem grade_neg_eq {n : ℤ} (hn : n < 0) :
    grade K ToeplitzVertex n = Submodule.span K {eStar K ^ (-n).toNat} ⊔ FGrade K n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = Int.negSucc m :=
    ⟨(-n).toNat - 1, by rw [Int.negSucc_eq]; omega⟩
  subst hm
  have hneg : (-Int.negSucc m).toNat = m + 1 := by
    rw [Int.negSucc_eq, neg_neg]; exact Int.toNat_natCast _
  rw [grade_eq_span_deg, hneg, unitalPathBasisElem_inl_negSucc]

theorem FSubmodule_inf_grade_eq_FGrade (n : ℤ) :
    FSubmodule K ⊓ grade K ToeplitzVertex n = FGrade K n := by
  refine le_antisymm ?_ (le_inf (FGrade_le_FSubmodule K n) (FGrade_le_grade K n))
  intro x ⟨hxF, hxn⟩
  rw [grade_eq_span_deg] at hxn
  obtain ⟨u, hu, f, hf, rfl⟩ := Submodule.mem_sup.mp hxn
  have huF : u ∈ FSubmodule K := by
    simpa using Submodule.sub_mem (FSubmodule K) hxF (FGrade_le_FSubmodule K n hf)
  have hu0 : u = 0 :=
    (Submodule.disjoint_def.mp (disjoint_span_unitalPathBasisElem_inl_FSubmodule K n)) u hu huF
  simpa [hu0] using hf

theorem isHomogeneous_FSubmodule :
    (FSubmodule K).IsHomogeneous (grade K ToeplitzVertex) := by
  rw [FSubmodule_def]
  exact isHomogeneous_span (grade K ToeplitzVertex) _ fun _ ⟨p, h⟩ ↦
    ⟨(p.1 : ℤ) - (p.2 : ℤ), h ▸ FMat_mem_grade K p.1 p.2⟩

/-- The `n`-th homogeneous component `F_n` viewed inside `FSubmodule K`. -/
noncomputable def FGradeInF (n : ℤ) : Submodule K (FSubmodule K) :=
  (FGrade K n).comap (FSubmodule K).subtype

theorem FGradeInF_def (n : ℤ) :
    FGradeInF K n = (FGrade K n).comap (FSubmodule K).subtype := by rw [FGradeInF]

@[simp] theorem mem_FGradeInF_iff {n : ℤ} {x : FSubmodule K} :
    x ∈ FGradeInF K n ↔ (x : ToeplitzAlgebra K) ∈ FGrade K n := Iff.rfl

theorem iSupIndep_FGrade : iSupIndep (FGrade K) :=
  (isInternal_grade K ToeplitzVertex).submodule_iSupIndep.mono (FGrade_le_grade K)

theorem FSubmodule_eq_iSup_FGrade : FSubmodule K = ⨆ n : ℤ, FGrade K n := by
  refine le_antisymm ?_ (iSup_le (FGrade_le_FSubmodule K))
  rw [FSubmodule_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
  exact Submodule.mem_iSup_of_mem ((p.1 : ℤ) - (p.2 : ℤ)) (FMat_mem_FGrade_self K p.1 p.2)

/-- Internal `ℤ`-grading `F = ⨁_{n : ℤ} F_n` (`cor:graded-lie-ideals`). -/
theorem isInternal_FGradeInF : DirectSum.IsInternal (FGradeInF K) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro n; rw [Submodule.disjoint_def]; intro x hxn hxm
    have hmap : (⨆ m, ⨆ (_ : m ≠ n), FGradeInF K m).map (FSubmodule K).subtype ≤
        ⨆ m, ⨆ (_ : m ≠ n), FGrade K m := by
      rw [Submodule.map_iSup]; refine iSup_le fun m ↦ ?_
      rw [Submodule.map_iSup, FGradeInF_def]
      exact iSup_le fun hm ↦ (Submodule.map_comap_le _ _).trans
        (le_iSup₂ (f := fun m (_ : m ≠ n) ↦ FGrade K m) m hm)
    exact (FSubmodule K).injective_subtype ((Submodule.disjoint_def.mp
      (iSupIndep_def.mp (iSupIndep_FGrade K) n)) (x : ToeplitzAlgebra K)
      ((mem_FGradeInF_iff K).mp hxn) (hmap (Submodule.mem_map_of_mem hxm)))
  · rw [eq_top_iff, ← (FBasis K).span_eq, Submodule.span_le]; rintro _ ⟨p, rfl⟩
    refine Submodule.mem_iSup_of_mem ((p.1 : ℤ) - (p.2 : ℤ)) ?_
    rw [mem_FGradeInF_iff, FBasis_apply]; exact FMat_mem_FGrade_self K p.1 p.2

theorem FGrade_le_sSubmodule_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    FGrade K n ≤ sSubmodule K := by
  rw [FGrade_def, Submodule.span_le]; rintro _ ⟨i, j, hij, rfl⟩
  exact FMat_of_ne_mem_sSubmodule K (by omega)

/-- `s = [F, F]` is a graded subspace of `T_K` (`cor:graded-lie-ideals`). -/
theorem isHomogeneous_sSubmodule :
    (sSubmodule K).IsHomogeneous (grade K ToeplitzVertex) := by
  classical
  intro n x hx
  have hcomp : ∀ m : ℤ,
      (DirectSum.decompose (grade K ToeplitzVertex) x m : ToeplitzAlgebra K) ∈ FGrade K m :=
    fun m ↦ (FSubmodule_inf_grade_eq_FGrade K m) ▸
      ⟨isHomogeneous_FSubmodule K m (sSubmodule_le_FSubmodule K hx),
        (DirectSum.decompose _ x m).2⟩
  by_cases hn : n = 0
  · subst hn
    let rest := ∑ m ∈ (DirectSum.decompose (grade K ToeplitzVertex) x).support.erase 0,
      (DirectSum.decompose (grade K ToeplitzVertex) x m : ToeplitzAlgebra K)
    have hrest : rest ∈ sSubmodule K := Submodule.sum_mem _ fun m hm ↦
      FGrade_le_sSubmodule_of_ne_zero K (Finset.ne_of_mem_erase hm) (hcomp m)
    have hsum := DirectSum.sum_support_decompose (grade K ToeplitzVertex) x
    by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose (grade K ToeplitzVertex) x).support
    · rw [← Finset.add_sum_erase _ _ h0] at hsum
      rw [show (DirectSum.decompose (grade K ToeplitzVertex) x 0 : ToeplitzAlgebra K) =
          x - rest from eq_sub_of_add_eq hsum]
      exact (sSubmodule K).sub_mem hx hrest
    · rw [DFinsupp.notMem_support_iff.mp h0, Submodule.coe_zero]; exact (sSubmodule K).zero_mem
  · exact FGrade_le_sSubmodule_of_ne_zero K hn (hcomp n)

/-- For `n ≠ 0`, `s ∩ T_n = F_n` (`cor:graded-lie-ideals`). -/
theorem sSubmodule_inf_grade_ne_zero {n : ℤ} (hn : n ≠ 0) :
    sSubmodule K ⊓ grade K ToeplitzVertex n = FGrade K n :=
  le_antisymm (fun _ ⟨hxs, hxn⟩ ↦ (FSubmodule_inf_grade_eq_FGrade K n) ▸
      ⟨sSubmodule_le_FSubmodule K hxs, hxn⟩)
    (le_inf (FGrade_le_sSubmodule_of_ne_zero K hn) (FGrade_le_grade K n))

/-- For `n = 0`, `s ∩ T_0 = s ∩ F_0` (`cor:graded-lie-ideals`). -/
theorem sSubmodule_inf_grade_zero :
    sSubmodule K ⊓ grade K ToeplitzVertex 0 = sSubmodule K ⊓ FGrade K 0 :=
  le_antisymm (fun _ ⟨hxs, hx0⟩ ↦ ⟨hxs, (FSubmodule_inf_grade_eq_FGrade K 0) ▸
      ⟨sSubmodule_le_FSubmodule K hxs, hx0⟩⟩)
    (inf_le_inf_left _ (FGrade_le_grade K 0))

theorem FGrade_zero_eq_span_diag :
    FGrade K 0 = Submodule.span K (Set.range fun i : ℕ ↦ FMat K i i) := by
  rw [FGrade_def]; congr 1; ext z; constructor
  · rintro ⟨i, j, hij, rfl⟩; obtain rfl : i = j := (by omega); exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, i, sub_self _, rfl⟩

private theorem traceF_diag_sum (c : ℕ →₀ K)
    (hxF : c.sum (fun i a ↦ a • FMat K i i) ∈ FSubmodule K) :
    traceF K ⟨c.sum (fun i a ↦ a • FMat K i i), hxF⟩ = c.sum (fun _ a ↦ a) := by
  have hsub : (⟨c.sum (fun i a ↦ a • FMat K i i), hxF⟩ : FSubmodule K) =
      c.sum fun i a ↦ a • FBasis K (i, i) := by
    ext; dsimp only [Finsupp.sum]; rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul, FBasis_apply]
  rw [hsub]; dsimp only [Finsupp.sum]; rw [map_sum]; simp [traceF_FBasis]

/-- Explicit characterization `s_0 = { ∑ a_i F_{ii} | ∑ a_i = 0 }` (`cor:graded-lie-ideals`). -/
theorem mem_sSubmodule_inf_grade_zero_iff {x : ToeplitzAlgebra K} :
    x ∈ sSubmodule K ⊓ grade K ToeplitzVertex 0 ↔
      ∃ c : ℕ →₀ K, x = c.sum (fun i a ↦ a • FMat K i i) ∧ c.sum (fun _ a ↦ a) = 0 := by
  rw [sSubmodule_inf_grade_zero, FGrade_zero_eq_span_diag]; constructor
  · rintro ⟨hxs, hx0⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx0
    refine ⟨c, hc.symm, ?_⟩
    have hxF : c.sum (fun i a ↦ a • FMat K i i) ∈ FSubmodule K := by
      rw [hc]; exact sSubmodule_le_FSubmodule K hxs
    have htr' : traceF K ⟨c.sum (fun i a ↦ a • FMat K i i), hxF⟩ = 0 := by
      convert traceF_eq_zero_of_mem_sSubmodule K hxs using 2; exact Subtype.ext hc
    rwa [traceF_diag_sum] at htr'
  · rintro ⟨c, rfl, hsum⟩
    have hxF0 : c.sum (fun i a ↦ a • FMat K i i) ∈
        Submodule.span K (Set.range fun i : ℕ ↦ FMat K i i) :=
      Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩
    have hxF : c.sum (fun i a ↦ a • FMat K i i) ∈ FSubmodule K :=
      FGrade_le_FSubmodule K 0 (FGrade_zero_eq_span_diag K ▸ hxF0)
    exact ⟨(mem_sSubmodule_iff_mem_FSubmodule_and_traceF_eq_zero K).mpr
      ⟨hxF, (traceF_diag_sum K c hxF).trans hsum⟩, hxF0⟩

end CommRingGrading

/-! ### 2. Graded Lie ideals of `T_K^-` (`cor:graded-lie-ideals`) -/

section CommRingGradedLie

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

theorem laurentHom_grade_mem {n : ℤ} {x : ToeplitzAlgebra K}
    (hx : x ∈ grade K ToeplitzVertex n) : laurentHom K x ∈ AddMonoidAlgebra.grade K n := by
  rw [grade_eq_span_deg] at hx; obtain ⟨u, hu, f, hf, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_add, laurentHom_eq_zero_of_mem_FSubmodule K (FGrade_le_FSubmodule K n hf), add_zero,
    map_smul, laurentHom_unitalPathBasisElem_inl]
  exact Submodule.smul_mem _ a (AddMonoidAlgebra.single_mem_grade n 1)

theorem decompose_laurentHom (x : ToeplitzAlgebra K) (n : ℤ) :
    laurentHom K (DirectSum.decompose (grade K ToeplitzVertex) x n : ToeplitzAlgebra K) =
      (DirectSum.decompose (AddMonoidAlgebra.grade K) (laurentHom K x) n : K[T;T⁻¹]) := by
  classical
  have hdec := congrArg (fun p : K[T;T⁻¹] ↦
    (DirectSum.decompose (AddMonoidAlgebra.grade K) p n : K[T;T⁻¹])) <| show laurentHom K x =
      ∑ m ∈ (DirectSum.decompose (grade K ToeplitzVertex) x).support,
        laurentHom K (DirectSum.decompose (grade K ToeplitzVertex) x m : ToeplitzAlgebra K) by
      conv_lhs => rw [← DirectSum.sum_support_decompose (grade K ToeplitzVertex) x, map_sum]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum] at hdec
  have hterm : ∀ m ∈ (DirectSum.decompose (grade K ToeplitzVertex) x).support,
      (DirectSum.decompose (AddMonoidAlgebra.grade K) (laurentHom K
        (DirectSum.decompose (grade K ToeplitzVertex) x m : ToeplitzAlgebra K)) n : K[T;T⁻¹]) =
      if m = n then
        laurentHom K (DirectSum.decompose (grade K ToeplitzVertex) x n : ToeplitzAlgebra K)
      else 0 := fun m _ ↦ by
    have hmem := laurentHom_grade_mem K (DirectSum.decompose (grade K ToeplitzVertex) x m).2
    by_cases hmn : m = n
    · subst hmn; rw [DirectSum.decompose_of_mem_same (AddMonoidAlgebra.grade K) hmem]; simp
    · rw [DirectSum.decompose_of_mem_ne (AddMonoidAlgebra.grade K) hmem hmn]; simp [hmn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hdec
  split_ifs at hdec with hn
  · exact hdec.symm
  · rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero, map_zero]; exact hdec.symm

theorem isHomogeneous_PKSubmodule :
    (PKSubmodule K).IsHomogeneous (grade K ToeplitzVertex) := by
  rw [PKSubmodule_def]; split_ifs
  · exact isHomogeneous_span (grade K ToeplitzVertex) _ fun _ h ↦
      ⟨0, (Set.mem_singleton_iff.mp h).symm ▸ one_mem_grade_zero K ToeplitzVertex⟩
  · refine isHomogeneous_span (grade K ToeplitzVertex) _ ?_
    rintro _ ((rfl | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    · exact ⟨0, one_mem_grade_zero K ToeplitzVertex⟩
    · exact ⟨_, eGen_pow_mem_grade K _⟩
    · exact ⟨_, eStar_pow_mem_grade K _⟩

theorem isHomogeneous_PKSubmodule_sup_wIdem :
    (PKSubmodule K ⊔ Submodule.span K {wIdem K}).IsHomogeneous (grade K ToeplitzVertex) :=
  isHomogeneous_sup (isHomogeneous_PKSubmodule K) (isHomogeneous_span (grade K ToeplitzVertex) _
    fun _ h ↦ ⟨0, (Set.mem_singleton_iff.mp h).symm ▸ wIdem_mem_grade_zero K⟩)

/-- `L(U) = s + U` is homogeneous iff `U` is homogeneous (`cor:graded-lie-ideals`). -/
theorem isHomogeneous_LLieIdeal_iff {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    (LLieIdeal K hU).toSubmodule.IsHomogeneous (grade K ToeplitzVertex) ↔
      U.IsHomogeneous (grade K ToeplitzVertex) := by
  rw [LLieIdeal_toSubmodule, LSubmodule_def]
  refine ⟨fun hL n u hu ↦ ?_, fun hUhom ↦ isHomogeneous_sup (isHomogeneous_sSubmodule K) hUhom⟩
  rw [← inter_PKSubmodule_sup_wIdem_LSubmodule K hU, LSubmodule_def]
  exact ⟨hL n (Submodule.mem_sup_right hu), isHomogeneous_PKSubmodule_sup_wIdem K n (hU hu)⟩

/-- `J(W) = ρ⁻¹(W)` is homogeneous iff `W` is homogeneous in `K[t, t⁻¹]`
(`cor:graded-lie-ideals`). -/
theorem isHomogeneous_JLieIdeal_iff (W : Submodule K K[T;T⁻¹]) :
    (JLieIdeal K W).toSubmodule.IsHomogeneous (grade K ToeplitzVertex) ↔
      W.IsHomogeneous (AddMonoidAlgebra.grade K) := by
  rw [JLieIdeal_toSubmodule, JSubmodule_def]; constructor
  · intro hJ n p hp; obtain ⟨x, rfl⟩ := laurentHom_surjective K p
    rw [← decompose_laurentHom]; exact hJ n hp
  · intro hW n x hx; change laurentHom K _ ∈ W; rw [decompose_laurentHom]; exact hW n hx

theorem isHomogeneous_span_T_image (S : Set ℤ) :
    (Submodule.span K ((fun n : ℤ ↦ (T n : K[T;T⁻¹])) '' S)).IsHomogeneous
      (AddMonoidAlgebra.grade K) :=
  isHomogeneous_span (AddMonoidAlgebra.grade K) _ fun _ ⟨n, _, h⟩ ↦
    ⟨n, h ▸ AddMonoidAlgebra.single_mem_grade n 1⟩

theorem isHomogeneous_bot_lieIdeal :
    (⊥ : LieIdeal K (ToeplitzAlgebra K)).toSubmodule.IsHomogeneous (grade K ToeplitzVertex) :=
  isHomogeneous_bot (grade K ToeplitzVertex)

theorem isHomogeneous_centerLieIdeal :
    (centerLieIdeal K).toSubmodule.IsHomogeneous (grade K ToeplitzVertex) := by
  rw [centerLieIdeal_toSubmodule]
  exact isHomogeneous_of_le_piece (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (one_mem_grade_zero K ToeplitzVertex)))

theorem isHomogeneous_sLieIdeal :
    (sLieIdeal K).toSubmodule.IsHomogeneous (grade K ToeplitzVertex) :=
  (sLieIdeal_toSubmodule K).symm ▸ isHomogeneous_sSubmodule K

theorem isHomogeneous_lambdaLieIdeal (lam : K) :
    (lambdaLieIdeal K lam).toSubmodule.IsHomogeneous (grade K ToeplitzVertex) := by
  rw [lambdaLieIdeal_toSubmodule]
  exact isHomogeneous_sup (isHomogeneous_sSubmodule K)
    (isHomogeneous_of_le_piece (i := (0 : ℤ)) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((grade K ToeplitzVertex 0).add_mem (one_mem_grade_zero K ToeplitzVertex)
        ((grade K ToeplitzVertex 0).smul_mem lam (wIdem_mem_grade_zero K))))))

theorem PKSubmodule_sup_wIdem_le_grade_zero_of_charZero [CharZero K] :
    PKSubmodule K ⊔ Submodule.span K {wIdem K} ≤ grade K ToeplitzVertex 0 := by
  rw [PKSubmodule_eq_of_charZero]
  exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (one_mem_grade_zero K ToeplitzVertex)))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (wIdem_mem_grade_zero K)))

end CommRingGradedLie

section FieldGradedLie

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K]

private theorem eq_of_mem_grade_ne_zero {M ι : Type*} [AddCommGroup M] [Module K M]
    [DecidableEq ι] {ℳ : ι → Submodule K M} [DirectSum.Decomposition ℳ]
    {z : M} {d n : ι} (hz0 : z ≠ 0) (hzd : z ∈ ℳ d) (hzn : z ∈ ℳ n) : d = n := by
  by_contra hne
  apply hz0
  rw [← DirectSum.decompose_of_mem_same ℳ hzd, DirectSum.decompose_of_mem_ne ℳ hzn (Ne.symm hne)]

private theorem wIdem_ne_zero' : wIdem K ≠ 0 := fun hw ↦ by
  have h00 := congrArg (fun z ↦ (shiftRep K z).entry 0 0) hw
  rw [shiftRep_wIdem, Matrix.RcfMatrix.entry_single_same, map_zero,
    Matrix.RcfMatrix.entry_zero] at h00
  exact one_ne_zero h00

private theorem eGen_pow_ne_zero (r : ℕ) : eGen K ^ r ≠ 0 := fun h ↦ by
  have hrho := congrArg (fun z ↦ (laurentHom K z).coeff (r : ℤ)) h
  rw [laurentHom_eGen_pow, T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
    map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hrho
  exact one_ne_zero hrho

private theorem one_ne_zero' : (1 : ToeplitzAlgebra K) ≠ 0 := by
  simpa using eGen_pow_ne_zero K 0

private theorem eStar_pow_ne_zero (r : ℕ) : eStar K ^ r ≠ 0 := fun h ↦ by
  have hrho := congrArg (fun z ↦ (laurentHom K z).coeff (-(r : ℤ))) h
  rw [laurentHom_eStar_pow, T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim),
    map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hrho
  exact one_ne_zero hrho

private theorem submodule_eq_iSup_inf_piece {M ι : Type*} [AddCommGroup M] [Module K M]
    [DecidableEq ι] {ℳ : ι → Submodule K M} [DirectSum.Decomposition ℳ]
    {P : Submodule K M} (hP : P.IsHomogeneous ℳ) : P = ⨆ n : ι, P ⊓ ℳ n := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  rw [← DirectSum.sum_support_decompose ℳ x]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.mem_iSup_of_mem n ⟨hP n hx, (DirectSum.decompose ℳ x n).2⟩

private theorem eq_span_of_le_span_ne_bot' {M : Type*} [AddCommMonoid M] [Module K M]
    {S : Submodule K M} {x : M} (hle : S ≤ Submodule.span K {x}) (hne : S ≠ ⊥) : x ∈ S := by
  obtain ⟨y, hyS, hy0⟩ : ∃ y ∈ S, y ≠ 0 := by
    by_contra h; exact hne (eq_bot_iff.mpr fun z hz ↦ by_contra fun hz0 ↦ h ⟨z, hz, hz0⟩)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle hyS)
  have hc : c ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
  simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hyS

private theorem span_singleton_mem_of_inter_ne_bot {M : Type*} [AddCommGroup M] [Module K M]
    {U P : Submodule K M} {y x : M} (hxU : x ∈ U) (hxy : x ∈ Submodule.span K {y})
    (hyP : y ∈ U → y ∈ P) : x ∈ P := by
  by_cases hbot : U ⊓ Submodule.span K {y} = ⊥
  · have hx0 : x = 0 := by rw [← Submodule.mem_bot K, ← hbot]; exact ⟨hxU, hxy⟩
    rw [hx0]; exact P.zero_mem
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hyP
      (eq_span_of_le_span_ne_bot' K (S := U ⊓ Submodule.span K {y}) inf_le_right hbot).1)) hxy

/-- A subspace of `K[t, t⁻¹]` is homogeneous iff it is spanned by a subset of `{t^n : n ∈ ℤ}`
(`cor:graded-lie-ideals`). -/
theorem isHomogeneous_laurent_iff (W : Submodule K K[T;T⁻¹]) :
    W.IsHomogeneous (AddMonoidAlgebra.grade K) ↔
      ∃ S : Set ℤ, W = Submodule.span K ((fun n : ℤ ↦ (T n : K[T;T⁻¹])) '' S) := by
  classical
  refine ⟨fun hW ↦ ⟨{n : ℤ | (T n : K[T;T⁻¹]) ∈ W}, le_antisymm ?_ ?_⟩,
    fun ⟨S, hS⟩ ↦ hS ▸ isHomogeneous_span_T_image K S⟩
  · intro p hp
    rw [← DirectSum.sum_support_decompose (AddMonoidAlgebra.grade K) p]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hpnW := hW n hp
    obtain ⟨a, ha⟩ := (AddMonoidAlgebra.mem_grade_iff' K n _).mp
      (DirectSum.decompose (AddMonoidAlgebra.grade K) p n).2
    have hpn_eq : a • (T n : K[T;T⁻¹]) =
        (DirectSum.decompose (AddMonoidAlgebra.grade K) p n : K[T;T⁻¹]) := by
      rw [Algebra.smul_def, ← C_eq_algebraMap, ← single_eq_C_mul_T]; exact ha
    rw [← hpn_eq] at hpnW ⊢
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hTn : (T n : K[T;T⁻¹]) ∈ W := by
        simpa [smul_smul, inv_mul_cancel₀ ha0] using W.smul_mem a⁻¹ hpnW
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, hTn, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨n, hn, rfl⟩; exact hn

private theorem decompose_zero_eq_zero_of_span {S : Set (ToeplitzAlgebra K)}
    (hS : ∀ z ∈ S, ∃ d : ℤ, d ≠ 0 ∧ z ∈ grade K ToeplitzVertex d)
    {x : ToeplitzAlgebra K} (hx : x ∈ Submodule.span K S) :
    (DirectSum.decompose (grade K ToeplitzVertex) x 0 : ToeplitzAlgebra K) = 0 := by
  have hm := decompose_grade_span_mem (grade K ToeplitzVertex) S
    (fun z hz ↦ let ⟨d, _, hzd⟩ := hS z hz; ⟨d, hzd⟩) 0 hx
  have hsub : S ∩ (grade K ToeplitzVertex 0 : Set (ToeplitzAlgebra K)) ⊆ {0} := by
    intro z ⟨hzS, hz0⟩; by_contra hz
    obtain ⟨d, hd0, hzd⟩ := hS z hzS; exact hd0 (eq_of_mem_grade_ne_zero K hz hzd hz0)
  rw [le_antisymm ((Submodule.span_mono hsub).trans (by simp)) bot_le, Submodule.mem_bot] at hm
  exact hm

private noncomputable def charPosBasis (p : ℕ) : Set (ToeplitzAlgebra K) :=
  {(1 : ToeplitzAlgebra K), wIdem K} ∪ Set.range (fun m : ℕ ↦ eGen K ^ ((m + 1) * p)) ∪
    Set.range (fun m : ℕ ↦ eStar K ^ ((m + 1) * p))

private theorem PK_sup_wIdem_eq_span_charPosBasis (p : ℕ) [CharP K p] (hp : 0 < p) :
    PKSubmodule K ⊔ Submodule.span K {wIdem K} = Submodule.span K (charPosBasis K p) := by
  rw [PKSubmodule_eq_of_charP K p hp, ← Submodule.span_union]
  congr 1; ext x; simp only [charPosBasis, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_range]; tauto

private theorem charPosBasis_deg (p : ℕ) (z : ToeplitzAlgebra K) (hz : z ∈ charPosBasis K p) :
    ∃ d : ℤ, z ∈ grade K ToeplitzVertex d := by
  rcases hz with ((hz1 | hzw) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · rw [hz1]; exact ⟨0, one_mem_grade_zero K ToeplitzVertex⟩
  · rw [hzw]; exact ⟨0, wIdem_mem_grade_zero K⟩
  · exact ⟨_, eGen_pow_mem_grade K _⟩
  · exact ⟨_, eStar_pow_mem_grade K _⟩

private theorem mem_charPosBasis_mem_grade {p : ℕ} {z : ToeplitzAlgebra K} {n : ℤ}
    (hzB : z ∈ charPosBasis K p) (hzn : z ∈ grade K ToeplitzVertex n) :
    (n = 0 ∧ (z = 1 ∨ z = wIdem K)) ∨
      (∃ m : ℕ, n = (((m + 1) * p : ℕ) : ℤ) ∧ z = eGen K ^ ((m + 1) * p)) ∨
      (∃ m : ℕ, n = -(((m + 1) * p : ℕ) : ℤ) ∧ z = eStar K ^ ((m + 1) * p)) := by
  rcases hzB with ((hz1 | hzw) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · rw [hz1] at hzn ⊢
    exact Or.inl ⟨(eq_of_mem_grade_ne_zero K (one_ne_zero' K)
      (one_mem_grade_zero K ToeplitzVertex) hzn).symm, Or.inl rfl⟩
  · rw [hzw] at hzn ⊢
    exact Or.inl ⟨(eq_of_mem_grade_ne_zero K (wIdem_ne_zero' K)
      (wIdem_mem_grade_zero K) hzn).symm, Or.inr rfl⟩
  · exact Or.inr (Or.inl ⟨m, (eq_of_mem_grade_ne_zero K (eGen_pow_ne_zero K _)
      (eGen_pow_mem_grade K _) hzn).symm, rfl⟩)
  · exact Or.inr (Or.inr ⟨m, (eq_of_mem_grade_ne_zero K (eStar_pow_ne_zero K _)
      (eStar_pow_mem_grade K _) hzn).symm, rfl⟩)

/-- Explicit description of graded subspaces `U ≤ P_K ⊕ Kw` with `w ∉ U` in positive
characteristic (`cor:graded-lie-ideals`). -/
theorem graded_subspace_PKSubmodule_sup_wIdem_charPos_iff (p : ℕ) [CharP K p] (hp : 0 < p)
    (U : Submodule K (ToeplitzAlgebra K)) :
    (U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K} ∧
      U.IsHomogeneous (grade K ToeplitzVertex) ∧ wIdem K ∉ U) ↔
      ∃ (U₀ : Submodule K (ToeplitzAlgebra K)) (S_pos S_neg : Set ℕ),
        U₀ ≤ Submodule.span K {(1 : ToeplitzAlgebra K)} ⊔ Submodule.span K {wIdem K} ∧
        wIdem K ∉ U₀ ∧
        U = U₀ ⊔
          Submodule.span K ((fun m : ℕ ↦ eGen K ^ ((m + 1) * p)) '' S_pos) ⊔
          Submodule.span K ((fun m : ℕ ↦ eStar K ^ ((m + 1) * p)) '' S_neg) := by
  constructor
  · rintro ⟨hU, hUhom, hwU⟩
    refine ⟨U ⊓ (Submodule.span K {(1 : ToeplitzAlgebra K)} ⊔ Submodule.span K {wIdem K}),
      {m : ℕ | eGen K ^ ((m + 1) * p) ∈ U}, {m : ℕ | eStar K ^ ((m + 1) * p) ∈ U},
      inf_le_right, fun hw ↦ hwU hw.1, le_antisymm ?_ ?_⟩
    · nth_rw 1 [submodule_eq_iSup_inf_piece K hUhom]
      refine iSup_le fun n x ⟨hxU, hxn⟩ ↦ ?_
      have hxB : x ∈ Submodule.span K (charPosBasis K p ∩ grade K ToeplitzVertex n) := by
        rw [← span_inf_piece_eq (grade K ToeplitzVertex) (charPosBasis K p)
            (charPosBasis_deg K p) n, ← PK_sup_wIdem_eq_span_charPosBasis K p hp]
        exact ⟨hU hxU, hxn⟩
      by_cases hn0 : n = 0
      · subst hn0
        have hsub : charPosBasis K p ∩ (grade K ToeplitzVertex 0 : Set _) ⊆
            {(1 : ToeplitzAlgebra K), wIdem K} := by
          rintro z ⟨hzB, hzn⟩
          rcases mem_charPosBasis_mem_grade K hzB hzn with ⟨_, h⟩ | ⟨k, hk, _⟩ | ⟨k, hk, _⟩
          · exact h
          · have hpos' : 0 < (k + 1) * p := Nat.mul_pos (Nat.succ_pos k) hp; omega
          · have hpos' : 0 < (k + 1) * p := Nat.mul_pos (Nat.succ_pos k) hp; omega
        have hx0 : x ∈ Submodule.span K {(1 : ToeplitzAlgebra K)} ⊔
            Submodule.span K {wIdem K} := by
          rw [← Submodule.span_union, Set.singleton_union]
          exact Submodule.span_mono hsub hxB
        exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨hxU, hx0⟩)
      · by_cases hpos : ∃ m : ℕ, n = (((m + 1) * p : ℕ) : ℤ)
        · obtain ⟨m, rfl⟩ := hpos
          have hpos' : 0 < (m + 1) * p := Nat.mul_pos (Nat.succ_pos m) hp
          have hsub : charPosBasis K p ∩
              (grade K ToeplitzVertex (((m + 1) * p : ℕ) : ℤ) : Set _) ⊆
              {eGen K ^ ((m + 1) * p)} := by
            rintro z ⟨hzB, hzn⟩
            rcases mem_charPosBasis_mem_grade K hzB hzn with
                ⟨h0, _⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, _⟩
            · omega
            · have hmul : (k + 1) * p = (m + 1) * p := by omega
              have hk : k = m := by nlinarith
              simp [hk]
            · have hpos1 : 0 < (k + 1) * p := Nat.mul_pos (Nat.succ_pos k) hp; omega
          exact span_singleton_mem_of_inter_ne_bot K hxU (Submodule.span_mono hsub hxB)
            fun hmU ↦ Submodule.mem_sup_left (Submodule.mem_sup_right
              (Submodule.subset_span ⟨m, hmU, rfl⟩))
        · by_cases hneg : ∃ m : ℕ, n = -(((m + 1) * p : ℕ) : ℤ)
          · obtain ⟨m, rfl⟩ := hneg
            have hpos' : 0 < (m + 1) * p := Nat.mul_pos (Nat.succ_pos m) hp
            have hsub : charPosBasis K p ∩
                (grade K ToeplitzVertex (-(((m + 1) * p : ℕ) : ℤ)) : Set _) ⊆
                {eStar K ^ ((m + 1) * p)} := by
              rintro z ⟨hzB, hzn⟩
              rcases mem_charPosBasis_mem_grade K hzB hzn with
                  ⟨h0, _⟩ | ⟨k, hk, _⟩ | ⟨k, hk, rfl⟩
              · omega
              · have hpos1 : 0 < (k + 1) * p := Nat.mul_pos (Nat.succ_pos k) hp; omega
              · have hmul : (k + 1) * p = (m + 1) * p := by omega
                have hk : k = m := by nlinarith
                simp [hk]
            exact span_singleton_mem_of_inter_ne_bot K hxU (Submodule.span_mono hsub hxB)
              fun hmU ↦ Submodule.mem_sup_right (Submodule.subset_span ⟨m, hmU, rfl⟩)
          · have hsub : charPosBasis K p ∩ (grade K ToeplitzVertex n : Set _) = ∅ := by
              ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false,
                iff_false, not_and]
              intro hzB hzn
              rcases mem_charPosBasis_mem_grade K hzB hzn with
                  ⟨h0, _⟩ | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
              · exact hn0 h0
              · exact hpos ⟨m, hm⟩
              · exact hneg ⟨m, hm⟩
            rw [hsub, Submodule.span_empty, Submodule.mem_bot] at hxB
            rw [hxB]; exact Submodule.zero_mem _
    · refine sup_le (sup_le inf_le_left ?_) ?_
      · rw [Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩; exact hm
      · rw [Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩; exact hm
  · rintro ⟨U₀, S_pos, S_neg, hU₀, hwU₀, rfl⟩
    have hEpos_le : Submodule.span K ((fun m : ℕ ↦ eGen K ^ ((m + 1) * p)) '' S_pos) ≤
        PKSubmodule K := by
      rw [PKSubmodule_eq_of_charP K p hp, Submodule.span_le]
      rintro _ ⟨m, _, rfl⟩; exact Submodule.subset_span (Or.inl (Or.inr ⟨m, rfl⟩))
    have hEneg_le : Submodule.span K ((fun m : ℕ ↦ eStar K ^ ((m + 1) * p)) '' S_neg) ≤
        PKSubmodule K := by
      rw [PKSubmodule_eq_of_charP K p hp, Submodule.span_le]
      rintro _ ⟨m, _, rfl⟩; exact Submodule.subset_span (Or.inr ⟨m, rfl⟩)
    have hU₀_le0 : U₀ ≤ grade K ToeplitzVertex 0 := hU₀.trans (sup_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem_grade_zero K ToeplitzVertex)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (wIdem_mem_grade_zero K))))
    refine ⟨sup_le (sup_le (hU₀.trans (sup_le (le_trans (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (one_mem_PKSubmodule K))) le_sup_left) le_sup_right))
      (hEpos_le.trans le_sup_left)) (hEneg_le.trans le_sup_left),
      isHomogeneous_sup (isHomogeneous_sup (isHomogeneous_of_le_piece hU₀_le0)
        (isHomogeneous_span (grade K ToeplitzVertex) _ fun _ ⟨m, _, h⟩ ↦
          ⟨(((m + 1) * p : ℕ) : ℤ), by rw [← h]; exact eGen_pow_mem_grade K ((m + 1) * p)⟩))
        (isHomogeneous_span (grade K ToeplitzVertex) _ fun _ ⟨m, _, h⟩ ↦
          ⟨-(((m + 1) * p : ℕ) : ℤ), by rw [← h]; exact eStar_pow_mem_grade K ((m + 1) * p)⟩),
        fun hw ↦ ?_⟩
    obtain ⟨y, hy, xneg, hxneg, hyx⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u₀, hu₀, xpos, hxpos, rfl⟩ := Submodule.mem_sup.mp hy
    have hdec := congrArg (fun z : ToeplitzAlgebra K ↦
      (DirectSum.decompose (grade K ToeplitzVertex) z 0 : ToeplitzAlgebra K)) hyx
    rw [DirectSum.decompose_of_mem_same (grade K ToeplitzVertex) (wIdem_mem_grade_zero K),
      DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      Submodule.coe_add, Submodule.coe_add,
      DirectSum.decompose_of_mem_same (grade K ToeplitzVertex) (hU₀_le0 hu₀)] at hdec
    have hpos0 : (DirectSum.decompose (grade K ToeplitzVertex) xpos 0 : ToeplitzAlgebra K) =
        0 := decompose_zero_eq_zero_of_span K (by
      rintro _ ⟨m, _, rfl⟩
      have hpos' : 0 < (m + 1) * p := Nat.mul_pos (Nat.succ_pos m) hp
      exact ⟨_, by omega, eGen_pow_mem_grade K ((m + 1) * p)⟩) hxpos
    have hneg0 : (DirectSum.decompose (grade K ToeplitzVertex) xneg 0 : ToeplitzAlgebra K) =
        0 := decompose_zero_eq_zero_of_span K (by
      rintro _ ⟨m, _, rfl⟩
      have hpos' : 0 < (m + 1) * p := Nat.mul_pos (Nat.succ_pos m) hp
      exact ⟨_, by omega, eStar_pow_mem_grade K ((m + 1) * p)⟩) hxneg
    rw [hpos0, hneg0, add_zero, add_zero] at hdec
    exact hwU₀ (hdec ▸ hu₀)

/-- General classification of the graded Lie ideals of `T_K^-` over any field `K`
(`cor:graded-lie-ideals`). -/
theorem graded_lieIdeal_iff (L : LieIdeal K (ToeplitzAlgebra K)) :
    L.toSubmodule.IsHomogeneous (grade K ToeplitzVertex) ↔
      L = ⊥ ∨ L = centerLieIdeal K ∨
        (∃ (U : Submodule K (ToeplitzAlgebra K))
          (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}),
          wIdem K ∉ U ∧ U.IsHomogeneous (grade K ToeplitzVertex) ∧ L = LLieIdeal K hU) ∨
        (∃ S : Set ℤ,
          L = JLieIdeal K (Submodule.span K ((fun n : ℤ ↦ (T n : K[T;T⁻¹])) '' S))) := by
  constructor
  · intro hL
    rcases classification_lieIdeals K L with rfl | rfl | ⟨U, hU, hwU, rfl⟩ | ⟨W, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨U, hU, hwU, (isHomogeneous_LLieIdeal_iff K hU).mp hL, rfl⟩))
    · obtain ⟨S, rfl⟩ := (isHomogeneous_laurent_iff K W).mp
        ((isHomogeneous_JLieIdeal_iff K W).mp hL)
      exact Or.inr (Or.inr (Or.inr ⟨S, rfl⟩))
  · rintro (rfl | rfl | ⟨U, hU, _, hUhom, rfl⟩ | ⟨S, rfl⟩)
    · exact isHomogeneous_bot_lieIdeal K
    · exact isHomogeneous_centerLieIdeal K
    · exact (isHomogeneous_LLieIdeal_iff K hU).mpr hUhom
    · exact (isHomogeneous_JLieIdeal_iff K _).mpr (isHomogeneous_span_T_image K S)

/-- Over characteristic `0`, every Lie ideal not containing `F` is graded, so the graded Lie
ideals are `0`, `K1`, `s`, `s + K(1 + λw)`, and `ρ⁻¹(span {t^n : n ∈ S})`
(`cor:graded-lie-ideals`). -/
theorem graded_lieIdeal_charZero_iff [CharZero K] (L : LieIdeal K (ToeplitzAlgebra K)) :
    L.toSubmodule.IsHomogeneous (grade K ToeplitzVertex) ↔
      L = ⊥ ∨ L = centerLieIdeal K ∨ L = sLieIdeal K ∨ (∃ lam : K, L = lambdaLieIdeal K lam) ∨
        (∃ S : Set ℤ,
          L = JLieIdeal K (Submodule.span K ((fun n : ℤ ↦ (T n : K[T;T⁻¹])) '' S))) := by
  constructor
  · intro hL
    by_cases hFL : FLieIdeal K ≤ L
    · obtain ⟨W, rfl⟩ := (lieIdeals_containing_F K L).mp hFL
      obtain ⟨S, rfl⟩ := (isHomogeneous_laurent_iff K W).mp
        ((isHomogeneous_JLieIdeal_iff K W).mp hL)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨S, rfl⟩)))
    · rcases (lieIdeals_not_containing_F_charZero K L).mp hFL with
          rfl | rfl | rfl | ⟨lam, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lam, rfl⟩)))
  · rintro (rfl | rfl | rfl | ⟨lam, rfl⟩ | ⟨S, rfl⟩)
    · exact isHomogeneous_bot_lieIdeal K
    · exact isHomogeneous_centerLieIdeal K
    · exact isHomogeneous_sLieIdeal K
    · exact isHomogeneous_lambdaLieIdeal K lam
    · exact (isHomogeneous_JLieIdeal_iff K _).mpr (isHomogeneous_span_T_image K S)

/-- Over characteristic `p > 0`, explicit classification of all graded Lie ideals of `T_K^-`
(`cor:graded-lie-ideals`). -/
theorem graded_lieIdeal_charPos_iff (p : ℕ) [CharP K p] (hp : 0 < p)
    (L : LieIdeal K (ToeplitzAlgebra K)) :
    L.toSubmodule.IsHomogeneous (grade K ToeplitzVertex) ↔
      L = ⊥ ∨ L = centerLieIdeal K ∨
        (∃ (U₀ : Submodule K (ToeplitzAlgebra K)) (S_pos S_neg : Set ℕ),
          U₀ ≤ Submodule.span K {(1 : ToeplitzAlgebra K)} ⊔ Submodule.span K {wIdem K} ∧
          wIdem K ∉ U₀ ∧
          L.toSubmodule = LSubmodule K (U₀ ⊔
            Submodule.span K ((fun m : ℕ ↦ eGen K ^ ((m + 1) * p)) '' S_pos) ⊔
            Submodule.span K ((fun m : ℕ ↦ eStar K ^ ((m + 1) * p)) '' S_neg))) ∨
        (∃ S : Set ℤ,
          L = JLieIdeal K (Submodule.span K ((fun n : ℤ ↦ (T n : K[T;T⁻¹])) '' S))) := by
  constructor
  · intro hL
    rcases (graded_lieIdeal_iff K L).mp hL with rfl | rfl | ⟨U, hU, hwU, hUhom, rfl⟩ | ⟨S, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨U₀, S_pos, S_neg, hU₀, hwU₀, hUeq⟩ :=
        (graded_subspace_PKSubmodule_sup_wIdem_charPos_iff K p hp U).mp ⟨hU, hUhom, hwU⟩
      exact Or.inr (Or.inr (Or.inl ⟨U₀, S_pos, S_neg, hU₀, hwU₀,
        by rw [LLieIdeal_toSubmodule, hUeq]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨S, rfl⟩))
  · rintro (rfl | rfl | ⟨U₀, S_pos, S_neg, hU₀, hwU₀, hL⟩ | ⟨S, rfl⟩)
    · exact isHomogeneous_bot_lieIdeal K
    · exact isHomogeneous_centerLieIdeal K
    · obtain ⟨_, hUhom, _⟩ := (graded_subspace_PKSubmodule_sup_wIdem_charPos_iff K p hp _).mpr
        ⟨U₀, S_pos, S_neg, hU₀, hwU₀, rfl⟩
      rw [hL, LSubmodule_def]; exact isHomogeneous_sup (isHomogeneous_sSubmodule K) hUhom
    · exact (isHomogeneous_JLieIdeal_iff K _).mpr (isHomogeneous_span_T_image K S)

end FieldGradedLie

/-! ### 3. Graded two-sided associative ideals of `T_K` -/

section CommRingGradedTwoSided

variable (K : Type u) [CommRing K]

theorem isHomogeneous_bot_twoSidedIdeal :
    (⊥ : TwoSidedIdeal (ToeplitzAlgebra K)).asIdeal.IsHomogeneous (grade K ToeplitzVertex) := by
  rw [TwoSidedIdeal.bot_asIdeal]; exact Ideal.IsHomogeneous.bot _

theorem isHomogeneous_FIdeal :
    (FIdeal K).asIdeal.IsHomogeneous (grade K ToeplitzVertex) :=
  FIdeal_def K ▸ TwoSidedIdeal.homogeneous_span _ fun _ hy ↦
    ⟨0, (Set.mem_singleton_iff.mp hy).symm ▸ wIdem_mem_grade_zero K⟩

theorem isHomogeneous_top_twoSidedIdeal :
    (⊤ : TwoSidedIdeal (ToeplitzAlgebra K)).asIdeal.IsHomogeneous (grade K ToeplitzVertex) := by
  rw [TwoSidedIdeal.top_asIdeal]; exact Ideal.IsHomogeneous.top _

end CommRingGradedTwoSided

section FieldGradedTwoSided

variable (K : Type u) [Field K]

/-- Every nonzero two-sided ideal of `T_K` over a field `K` contains `FIdeal K`. -/
theorem nonzero_twoSidedIdeal_ge_FIdeal (I : TwoSidedIdeal (ToeplitzAlgebra K)) (hI : I ≠ ⊥) :
    FIdeal K ≤ I := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; exact hI (eq_bot_iff.mpr fun z hz ↦ by_contra fun hz0 ↦ h ⟨z, hz, hz0⟩)
  obtain ⟨i, j, hij⟩ : ∃ i j : ℕ, (shiftRep K x).entry i j ≠ 0 := by
    by_contra h; apply hx0; apply shiftRep_injective K; rw [map_zero]; ext i j
    rw [Matrix.RcfMatrix.entry_zero]; exact by_contra fun hne ↦ h ⟨i, j, hne⟩
  let a : K := (shiftRep K x).entry i j
  have hmul_eq : FMat K 0 i * x * FMat K j 0 = a • wIdem K := by
    apply shiftRep_injective K
    rw [map_mul, map_mul, shiftRep_FMat, shiftRep_FMat, Matrix.RcfMatrix.single_mul_mul_single,
      one_mul, mul_one, map_smul, shiftRep_wIdem, ← Matrix.RcfMatrix.single_smul, smul_eq_mul,
      mul_one]
  have hmul_mem : a • wIdem K ∈ I := by
    rw [← hmul_eq]; exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)
  have hw_mem : wIdem K ∈ I := by
    have hsm : algebraMap K (ToeplitzAlgebra K) a⁻¹ * (a • wIdem K) = wIdem K := by
      rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hij, one_smul]
    rw [← hsm]; exact I.mul_mem_left _ _ hmul_mem
  rw [FIdeal_def, TwoSidedIdeal.span_le, Set.singleton_subset_iff]; exact hw_mem

/-- The only graded two-sided ideals of `T_K` over a field `K` are `⊥`, `FIdeal K`, and `⊤`. -/
theorem graded_twoSidedIdeal_eq_bot_or_FIdeal_or_top (I : TwoSidedIdeal (ToeplitzAlgebra K))
    (hI : I.asIdeal.IsHomogeneous (grade K ToeplitzVertex)) :
    I = ⊥ ∨ I = FIdeal K ∨ I = ⊤ := by
  classical
  by_cases hI0 : I = ⊥; · exact Or.inl hI0
  have hFI : FIdeal K ≤ I := nonzero_twoSidedIdeal_ge_FIdeal K I hI0
  by_cases hIF : I ≤ FIdeal K; · exact Or.inr (Or.inl (le_antisymm hIF hFI))
  right; right
  obtain ⟨x, hxI, hxF⟩ : ∃ x ∈ I, x ∉ FIdeal K := by
    by_contra h; exact hIF fun z hz ↦ by_contra fun hzF ↦ h ⟨z, hz, hzF⟩
  have hxFsub : x ∉ FSubmodule K := fun h ↦ hxF ((mem_FIdeal_iff_mem_FSubmodule K).mpr h)
  obtain ⟨n, _, hnF⟩ : ∃ n ∈ (DirectSum.decompose (grade K ToeplitzVertex) x).support,
      (DirectSum.decompose (grade K ToeplitzVertex) x n : ToeplitzAlgebra K) ∉ FSubmodule K := by
    by_contra h; apply hxFsub
    rw [← DirectSum.sum_support_decompose (grade K ToeplitzVertex) x]
    exact Submodule.sum_mem _ fun m hm ↦ by_contra fun hmF ↦ h ⟨m, hm, hmF⟩
  let xn : ToeplitzAlgebra K :=
    (DirectSum.decompose (grade K ToeplitzVertex) x n : ToeplitzAlgebra K)
  have hxnI : xn ∈ I := TwoSidedIdeal.mem_asIdeal.mp (hI n (TwoSidedIdeal.mem_asIdeal.mpr hxI))
  have hxn_g : xn ∈ grade K ToeplitzVertex n :=
    (DirectSum.decompose (grade K ToeplitzVertex) x n).2
  rw [grade_eq_span_deg] at hxn_g
  obtain ⟨u, hu, f, hf, huf⟩ := Submodule.mem_sup.mp hxn_g
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  have hc0 : c ≠ 0 := fun h ↦ hnF <| by
    change xn ∈ FSubmodule K
    rw [← huf, ← hc, h, zero_smul, zero_add]; exact FGrade_le_FSubmodule K n hf
  have hcuI : c • unitalPathBasisElem K (.inl n) ∈ I := by
    rw [show c • unitalPathBasisElem K (.inl n) = xn - f by rw [hc, ← huf, add_sub_cancel_right]]
    exact I.sub_mem hxnI
      (hFI ((mem_FIdeal_iff_mem_FSubmodule K).mpr (FGrade_le_FSubmodule K n hf)))
  have huI : unitalPathBasisElem K (.inl n) ∈ I := by
    rw [show unitalPathBasisElem K (.inl n) =
        algebraMap K (ToeplitzAlgebra K) c⁻¹ * (c • unitalPathBasisElem K (.inl n)) by
      rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc0, one_smul]]
    exact I.mul_mem_left _ _ hcuI
  refine (TwoSidedIdeal.one_mem_iff I).mp ?_
  have hwI : wIdem K ∈ I := hFI ((mem_FIdeal_iff_mem_FSubmodule K).mpr (wIdem_mem_FSubmodule K))
  rcases n with (_ | m) | m
  · rwa [Int.ofNat_eq_natCast, Nat.cast_zero, unitalPathBasisElem_inl_zero] at huI
  · rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ] at huI
    have hvI : vIdem K ∈ I := by
      rw [← eStar_pow_succ_mul_eGen_pow_succ K m]; exact I.mul_mem_left _ _ huI
    exact (vIdem_add_wIdem K) ▸ I.add_mem hvI hwI
  · rw [unitalPathBasisElem_inl_negSucc] at huI
    have hvI : vIdem K ∈ I := by
      rw [← eStar_pow_succ_mul_eGen_pow_succ K m]; exact I.mul_mem_right _ _ huI
    exact (vIdem_add_wIdem K) ▸ I.add_mem hvI hwI

/-- Characterization of graded two-sided associative ideals of `T_K` over a field `K`. -/
theorem graded_twoSidedIdeal_iff (I : TwoSidedIdeal (ToeplitzAlgebra K)) :
    I.asIdeal.IsHomogeneous (grade K ToeplitzVertex) ↔ I = ⊥ ∨ I = FIdeal K ∨ I = ⊤ :=
  ⟨graded_twoSidedIdeal_eq_bot_or_FIdeal_or_top K I, by
    rintro (rfl | rfl | rfl)
    · exact isHomogeneous_bot_twoSidedIdeal K
    · exact isHomogeneous_FIdeal K
    · exact isHomogeneous_top_twoSidedIdeal K⟩

end FieldGradedTwoSided

end Papers.arxiv_2609_04745
