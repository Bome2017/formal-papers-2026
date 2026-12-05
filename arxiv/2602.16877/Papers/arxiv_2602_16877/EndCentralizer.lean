module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearForm.Reflexive
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2602_16877.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
public import TauCeti.LinearAlgebra.End.NilpotentCentralizer
import PaperLib.Algebra.CharP.Two
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endomorphism Centralizer Dimensions and Bilinear Skew-Adjoint Submodules

This module establishes the general centralizer dimension formula for complex linear endomorphisms
in terms of dual Jordan partitions, the partition alternating-sum identity relating conjugate
partitions to odd parts, and the basic definitions of $B$-skew-adjoint endomorphism submodules
and centralizers for an $\varepsilon$-symmetric bilinear form $B$.

## Main declarations

* `Papers.arxiv_2602_16877.eigFinset`, `Papers.arxiv_2602_16877.dualJordanPartsOn`,
  `Papers.arxiv_2602_16877.endDualJordanPartition`: eigenvalue finset and total dual Jordan
  partition of a complex endomorphism.
* `Papers.arxiv_2602_16877.finrank_centralizer_eq_sumSqParts_endDualJordanPartition`,
  `Papers.arxiv_2602_16877.dualJordanPartsOn_conj`,
  `Papers.arxiv_2602_16877.endDualJordanPartition_conj`,
  `Papers.arxiv_2602_16877.sumSqParts_endDualJordanPartition_le_sum_sq_genEigenspace`, and
  `sumSqParts_endDualJordanPartition_eq_sum_sq_genEigenspace_of_semisimple`: centralizer
  dimension, conjugacy invariance, and semisimple upper bound for general linear endomorphisms.
* `Papers.arxiv_2602_16877.multisetAltSum_conjugate_parts`: alternating sum of conjugate
  partition parts equals the count of odd parts.
* `Papers.arxiv_2602_16877.mem_skewAdjointSubmodule_iff`,
  `Papers.arxiv_2602_16877.bilinSkewCentralizer`,
  `Papers.arxiv_2602_16877.bilin_isSymm_or_isSkewSymm_of_epsSymm`,
  `Papers.arxiv_2602_16877.bilin_isRefl_of_epsSymm`: skew-adjoint membership characterization,
  centralizer, and reflexivity for $\varepsilon$-symmetric bilinear forms on Mathlib's canonical
  `B.skewAdjointSubmodule`.

## Source correspondence

* `sec/2_minchar.tex` (general linear centralizer dimension and non-semisimple remark;
  alternating-sum identity and classical Lie algebra centralizer definitions)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Part 1: General `End ℂ V` centralizer dimension -/

section GeneralEndBasic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Restriction of `f` to its generalized `μ`-eigenspace. -/
def restrictOnMaxGen (f : Module.End ℂ V) (μ : ℂ) : Module.End ℂ (f.maxGenEigenspace μ) :=
  f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ)

/-- Pointwise evaluation of `restrictOnMaxGen f μ`. -/
@[simp]
theorem coe_restrictOnMaxGen_apply (f : Module.End ℂ V) (μ : ℂ) (x : f.maxGenEigenspace μ) :
    (restrictOnMaxGen f μ x : V) = f x := (rfl)

/-- Nilpotent shifted part `(f - μ • 1)|_{V_μ}` on the generalized `μ`-eigenspace. -/
def nilpotentPartOnMaxGen (f : Module.End ℂ V) (μ : ℂ) : Module.End ℂ (f.maxGenEigenspace μ) :=
  (f - algebraMap ℂ (Module.End ℂ V) μ).restrict
    (f.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ)

/-- `nilpotentPartOnMaxGen f μ` equals `restrictOnMaxGen f μ - μ • 1`. -/
theorem nilpotentPartOnMaxGen_eq_sub (f : Module.End ℂ V) (μ : ℂ) :
    nilpotentPartOnMaxGen f μ = restrictOnMaxGen f μ - μ • (1 : Module.End ℂ _) := by
  ext x
  simp [nilpotentPartOnMaxGen, restrictOnMaxGen, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The centralizers of `restrictOnMaxGen f μ` and `nilpotentPartOnMaxGen f μ` coincide. -/
theorem centralizer_restrictOnMaxGen_eq (f : Module.End ℂ V) (μ : ℂ) :
    Subalgebra.centralizer ℂ {restrictOnMaxGen f μ} =
      Subalgebra.centralizer ℂ {nilpotentPartOnMaxGen f μ} := by
  ext g
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
    nilpotentPartOnMaxGen_eq_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, sub_left_inj]

end GeneralEndBasic

section GeneralEnd

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The finite set of eigenvalues of a complex linear endomorphism `f`. -/
noncomputable def eigFinset (f : Module.End ℂ V) : Finset ℂ :=
  (Module.End.finite_hasEigenvalue f).toFinset

/-- Membership in `eigFinset f` is equivalent to `f.HasEigenvalue μ`. -/
@[simp]
theorem mem_eigFinset_iff (f : Module.End ℂ V) (μ : ℂ) :
    μ ∈ eigFinset f ↔ f.HasEigenvalue μ :=
  Set.Finite.mem_toFinset _

/-- Membership in `eigFinset f` is equivalent to nontriviality of `f.maxGenEigenspace μ`. -/
theorem mem_eigFinset_iff_maxGenEigenspace_ne_bot (f : Module.End ℂ V) (μ : ℂ) :
    μ ∈ eigFinset f ↔ f.maxGenEigenspace μ ≠ ⊥ := by
  rw [mem_eigFinset_iff]
  constructor
  · intro hμ hbot
    exact hμ (le_bot_iff.mp (f.eigenspace_le_maxGenEigenspace.trans hbot.le))
  · intro hne
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne
    by_cases h0 : Module.finrank ℂ V = 0
    · exfalso
      have : Subsingleton V := Module.finrank_zero_iff.mp h0
      exact hne (Subsingleton.elim _ _)
    · exact Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ V) hne

/-- The generalized eigenspaces over `eigFinset f` form an internal direct sum decomposition of
`V`. -/
theorem isInternal_maxGenEigenspace (f : Module.End ℂ V) :
    DirectSum.IsInternal (fun μ : eigFinset f => f.maxGenEigenspace μ.1) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨f.independent_maxGenEigenspace.comp Subtype.coe_injective, ?_⟩
  rw [← f.iSup_maxGenEigenspace_eq_top]
  refine le_antisymm (iSup_le fun μ => le_iSup f.maxGenEigenspace μ.1) (iSup_le fun μ => ?_)
  by_cases hμ : μ ∈ eigFinset f
  · exact le_iSup (fun ν : eigFinset f => f.maxGenEigenspace ν.1) ⟨μ, hμ⟩
  · have hbot : f.maxGenEigenspace μ = ⊥ :=
      not_not.mp ((mem_eigFinset_iff_maxGenEigenspace_ne_bot f μ).not.mp hμ)
    rw [hbot]
    exact bot_le

/-- The finite-dimensional decomposition `(∀ μ : eigFinset f, f.maxGenEigenspace μ) ≃ₗ[ℂ] V`. -/
noncomputable def maxGenEigenspacePiEquiv (f : Module.End ℂ V) :
    (∀ μ : eigFinset f, f.maxGenEigenspace μ.1) ≃ₗ[ℂ] V :=
  (DirectSum.linearEquivFunOnFintype ℂ (eigFinset f)
    (fun μ : eigFinset f => f.maxGenEigenspace μ.1)).symm.trans
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (fun μ : eigFinset f => f.maxGenEigenspace μ.1))
      (isInternal_maxGenEigenspace f))

/-- Applying `maxGenEigenspacePiEquiv f` sums the components in `V`. -/
theorem maxGenEigenspacePiEquiv_apply (f : Module.End ℂ V)
    (v : ∀ μ : eigFinset f, f.maxGenEigenspace μ.1) :
    maxGenEigenspacePiEquiv f v = ∑ μ : eigFinset f, (v μ : V) := by
  classical
  let φ := DirectSum.linearEquivFunOnFintype ℂ (eigFinset f)
    (fun μ : eigFinset f => f.maxGenEigenspace μ.1)
  change DirectSum.coeLinearMap (fun μ : eigFinset f => f.maxGenEigenspace μ.1) (φ.symm v) = _
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  have hsub : (φ.symm v).support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    have hμ : (φ.symm v) μ = v μ := congrFun (φ.apply_symm_apply v) μ
    rw [hμ]
  · intro μ _ hμ
    rw [DFinsupp.notMem_support_iff.mp hμ]
    rfl

/-- Applying `(maxGenEigenspacePiEquiv f).symm` to an element of `f.maxGenEigenspace μ` concentrates
it in the `μ` coordinate. -/
theorem maxGenEigenspacePiEquiv_symm_apply_of_mem (f : Module.End ℂ V)
    {μ ν : eigFinset f} {x : V} (hx : x ∈ f.maxGenEigenspace μ.1) :
    ((maxGenEigenspacePiEquiv f).symm x ν : V) = if ν = μ then x else 0 := by
  have hmem : maxGenEigenspacePiEquiv f
      (fun τ : eigFinset f => if h : τ = μ then ⟨x, h ▸ hx⟩ else 0) = x := by
    rw [maxGenEigenspacePiEquiv_apply, Finset.sum_eq_single μ]
    · simp
    · intro τ _ hτ; simp [hτ]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  have hsymm := congrArg (fun g => ((maxGenEigenspacePiEquiv f).symm g ν : V)) hmem
  rw [LinearEquiv.symm_apply_apply] at hsymm
  split_ifs with h <;> simp [← hsymm, h]

/-- The sum of dimensions of the generalized eigenspaces over `eigFinset f` equals `finrank ℂ V`. -/
theorem sum_finrank_maxGenEigenspace (f : Module.End ℂ V) :
    ∑ μ ∈ eigFinset f, Module.finrank ℂ (f.maxGenEigenspace μ) = Module.finrank ℂ V := by
  have h := (maxGenEigenspacePiEquiv f).finrank_eq
  rw [Module.finrank_pi_fintype] at h
  rw [← h, Finset.sum_coe_sort (eigFinset f) (fun μ => Module.finrank ℂ (f.maxGenEigenspace μ))]

/-- `nilpotentPartOnMaxGen f μ` is nilpotent. -/
theorem isNilpotent_nilpotentPartOnMaxGen (f : Module.End ℂ V) (μ : ℂ) :
    IsNilpotent (nilpotentPartOnMaxGen f μ) :=
  f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ

/-- The parts of the dual (conjugate) Jordan partition of `f` on its generalized `μ`-eigenspace. -/
noncomputable def dualJordanPartsOn (f : Module.End ℂ V) (μ : ℂ) : Multiset ℕ :=
  ((nilpotentPartOnMaxGen f μ).jordanPartition
    (isNilpotent_nilpotentPartOnMaxGen f μ)).conjugate.parts

/-- Definitional expansion of `dualJordanPartsOn`. -/
theorem dualJordanPartsOn_def (f : Module.End ℂ V) (μ : ℂ) :
    dualJordanPartsOn f μ =
      ((nilpotentPartOnMaxGen f μ).jordanPartition
        (isNilpotent_nilpotentPartOnMaxGen f μ)).conjugate.parts := (rfl)

/-- Sum of `dualJordanPartsOn f μ` equals `finrank ℂ (f.maxGenEigenspace μ)`. -/
theorem sum_dualJordanPartsOn (f : Module.End ℂ V) (μ : ℂ) :
    (dualJordanPartsOn f μ).sum = Module.finrank ℂ (f.maxGenEigenspace μ) :=
  Nat.Partition.parts_sum _

/-- Every entry of `dualJordanPartsOn f μ` is positive. -/
theorem dualJordanPartsOn_pos (f : Module.End ℂ V) (μ : ℂ) {x : ℕ}
    (hx : x ∈ dualJordanPartsOn f μ) : 0 < x :=
  Nat.Partition.parts_pos _ hx

/-- Outside `eigFinset f`, `dualJordanPartsOn f μ` is empty. -/
theorem dualJordanPartsOn_eq_zero_of_not_mem_eigFinset (f : Module.End ℂ V) {μ : ℂ}
    (hμ : μ ∉ eigFinset f) : dualJordanPartsOn f μ = 0 := by
  have hbot : f.maxGenEigenspace μ = ⊥ :=
    not_not.mp ((mem_eigFinset_iff_maxGenEigenspace_ne_bot f μ).not.mp hμ)
  have hsum : (dualJordanPartsOn f μ).sum = 0 := by
    rw [sum_dualJordanPartsOn, hbot, finrank_bot]
  exact Multiset.eq_zero_of_forall_notMem fun x hx =>
    (dualJordanPartsOn_pos f μ hx).ne' (Nat.eq_zero_of_le_zero (hsum ▸ Multiset.le_sum_of_mem hx))

/-- Centralizer dimension of `restrictOnMaxGen f μ` equals the sum of squares of
`dualJordanPartsOn f μ`. -/
theorem finrank_centralizer_restrictOnMaxGen (f : Module.End ℂ V) (μ : ℂ) :
    Module.finrank ℂ (Subalgebra.centralizer ℂ {restrictOnMaxGen f μ}) =
      ((dualJordanPartsOn f μ).map (· ^ 2)).sum := by
  rw [centralizer_restrictOnMaxGen_eq,
    Module.End.finrank_centralizer_eq_sum_sq_conjugate_jordanPartition]
  rfl

/-- Helper: mapping a function over a `Finset.sum` of multisets distributes over the sum. -/
theorem multiset_map_finset_sum {α β γ : Type*} (s : Finset α)
    (F : α → Multiset β) (g : β → γ) :
    (∑ a ∈ s, F a).map g = ∑ a ∈ s, (F a).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Helper: `Multiset.sum` distributes over `Finset.sum` of multisets of natural numbers. -/
theorem multiset_sum_finset_sum {α : Type*} (s : Finset α)
    (F : α → Multiset ℕ) :
    (∑ a ∈ s, F a).sum = ∑ a ∈ s, (F a).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Helper: membership in a `Finset.sum` of multisets. -/
theorem mem_finset_sum_multiset {α β : Type*} {s : Finset α} {F : α → Multiset β} {x : β} :
    x ∈ ∑ a ∈ s, F a ↔ ∃ a ∈ s, x ∈ F a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    simp [or_and_right, exists_or]

/-- Total dual Jordan partition of a complex endomorphism `f`, obtained by combining the conjugate
Jordan partitions on all generalized eigenspaces. -/
noncomputable def endDualJordanPartition (f : Module.End ℂ V) :
    Nat.Partition (Module.finrank ℂ V) where
  parts := ∑ μ ∈ eigFinset f, dualJordanPartsOn f μ
  parts_pos := fun {x} hx => by
    obtain ⟨μ, _, hμ⟩ := mem_finset_sum_multiset.mp hx
    exact dualJordanPartsOn_pos f μ hμ
  parts_sum := by
    rw [← sum_finrank_maxGenEigenspace f, multiset_sum_finset_sum]
    exact Finset.sum_congr rfl fun μ _ => sum_dualJordanPartsOn f μ

/-- Definitional expansion of `(endDualJordanPartition f).parts`. -/
theorem endDualJordanPartition_parts (f : Module.End ℂ V) :
    (endDualJordanPartition f).parts = ∑ μ ∈ eigFinset f, dualJordanPartsOn f μ := (rfl)

/-- Helper: assemble a family of generalized-eigenspace endomorphisms into an endomorphism of
`V`. -/
private noncomputable def assembleMaxGenEnd (f : Module.End ℂ V)
    (gs : ∀ μ : eigFinset f, Module.End ℂ (f.maxGenEigenspace μ.1)) : Module.End ℂ V :=
  (maxGenEigenspacePiEquiv f).toLinearMap ∘ₗ
    (LinearMap.pi fun μ => gs μ ∘ₗ LinearMap.proj μ) ∘ₗ
    (maxGenEigenspacePiEquiv f).symm.toLinearMap

private theorem assembleMaxGenEnd_apply_of_mem (f : Module.End ℂ V)
    (gs : ∀ μ : eigFinset f, Module.End ℂ (f.maxGenEigenspace μ.1))
    (μ : eigFinset f) (y : f.maxGenEigenspace μ.1) :
    assembleMaxGenEnd f gs (y : V) = (gs μ y : V) := by
  simp only [assembleMaxGenEnd, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [maxGenEigenspacePiEquiv_apply, Finset.sum_eq_single μ]
  · simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hmem : (maxGenEigenspacePiEquiv f).symm (y : V) μ = y := Subtype.ext <| by
      simpa using maxGenEigenspacePiEquiv_symm_apply_of_mem f (μ := μ) (ν := μ) y.2
    rw [hmem]
  · intro ν _ hν
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have h0 : (maxGenEigenspacePiEquiv f).symm (y : V) ν = 0 := Subtype.ext <| by
      simpa [hν] using maxGenEigenspacePiEquiv_symm_apply_of_mem f (μ := μ) (ν := ν) y.2
    rw [h0, map_zero, Submodule.coe_zero]
  · intro h; exact (h (Finset.mem_univ μ)).elim

private theorem eq_sum_maxGenEigenspace (f : Module.End ℂ V) (x : V) :
    x = ∑ μ : eigFinset f,
      (((maxGenEigenspacePiEquiv f).symm x μ : f.maxGenEigenspace μ.1) : V) := by
  have h := (maxGenEigenspacePiEquiv f).apply_symm_apply x
  rw [maxGenEigenspacePiEquiv_apply] at h
  exact h.symm

/-- Linear equivalence decomposing the centralizer of `f` into the product of centralizers on its
generalized eigenspaces. -/
noncomputable def centralizerPiEquiv (f : Module.End ℂ V) :
    Subalgebra.centralizer ℂ {f} ≃ₗ[ℂ]
      ∀ μ : eigFinset f, Subalgebra.centralizer ℂ {restrictOnMaxGen f μ.1} where
  toFun g μ :=
    ⟨g.1.restrict (f.mapsTo_maxGenEigenspace_of_comm (g.2 f rfl) μ.1), by
      intro h hh
      rw [Set.mem_singleton_iff] at hh; subst hh
      ext ⟨x, hx⟩
      exact congrArg (fun k : Module.End ℂ V => k x) (g.2 f rfl)⟩
  map_add' _ _ := by ext μ x; rfl
  map_smul' _ _ := by ext μ x; rfl
  invFun gs :=
    ⟨assembleMaxGenEnd f (fun μ => (gs μ).1), fun h hh => by
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      ext x
      have hx := eq_sum_maxGenEigenspace f x
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [mul_apply_eq_comp, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      set y := (maxGenEigenspacePiEquiv f).symm x μ
      have hfy : f (y : V) = (restrictOnMaxGen f μ.1 y : V) := rfl
      have hcomm := congrArg (fun k : Module.End ℂ (f.maxGenEigenspace μ.1) => (k y : V))
        ((gs μ).2 (restrictOnMaxGen f μ.1) rfl)
      rw [assembleMaxGenEnd_apply_of_mem f _ μ y, hfy,
        assembleMaxGenEnd_apply_of_mem f _ μ (restrictOnMaxGen f μ.1 y)]
      exact hcomm⟩
  left_inv g := by
    ext x
    change assembleMaxGenEnd f
      (fun μ => g.1.restrict (f.mapsTo_maxGenEigenspace_of_comm (g.2 f rfl) μ.1)) x = g.1 x
    have hx := eq_sum_maxGenEigenspace f x
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [assembleMaxGenEnd_apply_of_mem]
    rfl
  right_inv gs := by
    ext μ ⟨y, hy⟩
    exact assembleMaxGenEnd_apply_of_mem f (fun ν => (gs ν).1) μ ⟨y, hy⟩

/-- Pointwise evaluation of `centralizerPiEquiv f g μ`. -/
@[simp]
theorem coe_centralizerPiEquiv_apply (f : Module.End ℂ V) (g : Subalgebra.centralizer ℂ {f})
    (μ : eigFinset f) (x : f.maxGenEigenspace μ.1) :
    ((centralizerPiEquiv f g μ).1 x : V) = g.1 x := (rfl)

/-- **General complex endomorphism centralizer dimension**: the dimension of the centralizer of
any endomorphism `f` of a finite-dimensional complex vector space equals the sum of squares of the
parts of `endDualJordanPartition f`. -/
theorem finrank_centralizer_eq_sumSqParts_endDualJordanPartition (f : Module.End ℂ V) :
    Module.finrank ℂ (Subalgebra.centralizer ℂ {f}) = sumSqParts (endDualJordanPartition f) := by
  rw [(centralizerPiEquiv f).finrank_eq, Module.finrank_pi_fintype, sumSqParts_def,
    endDualJordanPartition_parts, multiset_map_finset_sum, multiset_sum_finset_sum,
    Finset.sum_coe_sort (eigFinset f)
      (fun μ => Module.finrank ℂ (Subalgebra.centralizer ℂ {restrictOnMaxGen f μ}))]
  exact Finset.sum_congr rfl fun μ _ => finrank_centralizer_restrictOnMaxGen f μ

omit [FiniteDimensional ℂ V] in
/-- Conjugating a complex endomorphism by a linear equivalence maps generalized eigenspaces
accordingly. -/
theorem maxGenEigenspace_conj (f : Module.End ℂ V) (e : V ≃ₗ[ℂ] V) (μ : ℂ) :
    (e.conj f).maxGenEigenspace μ = (f.maxGenEigenspace μ).map e.toLinearMap := by
  have hpow (k : ℕ) :
      (e.conj f - μ • (1 : Module.End ℂ V)) ^ k = e.conj ((f - μ • (1 : Module.End ℂ V)) ^ k) := by
    have h1 : e.conj f - μ • (1 : Module.End ℂ V) = e.conj (f - μ • 1) := by
      ext z; simp [LinearEquiv.conj_apply]
    rw [h1]
    exact (map_pow (e.conjAlgEquiv ℂ) (f - μ • 1) k).symm
  ext y
  simp only [Module.End.mem_maxGenEigenspace, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro ⟨k, hk⟩
    refine ⟨e.symm y, ⟨k, ?_⟩, e.apply_symm_apply y⟩
    rw [hpow k, LinearEquiv.conj_apply] at hk
    exact e.map_eq_zero_iff.mp (by simpa using hk)
  · rintro ⟨x, ⟨k, hk⟩, rfl⟩
    refine ⟨k, ?_⟩
    rw [hpow k, LinearEquiv.conj_apply]
    simp [hk]

/-- Conjugating a complex endomorphism by a linear equivalence preserves `eigFinset`. -/
theorem eigFinset_conj (f : Module.End ℂ V) (e : V ≃ₗ[ℂ] V) :
    eigFinset (e.conj f) = eigFinset f := by
  ext μ
  rw [mem_eigFinset_iff_maxGenEigenspace_ne_bot, mem_eigFinset_iff_maxGenEigenspace_ne_bot,
    maxGenEigenspace_conj]
  refine ⟨fun h hbot => h (by rw [hbot, Submodule.map_bot]), fun h hbot => h ?_⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : e x ∈ (⊥ : Submodule ℂ V) := hbot ▸ Submodule.mem_map_of_mem hx
  exact e.map_eq_zero_iff.mp hmem

/-- Conjugating a complex endomorphism by a linear equivalence preserves `dualJordanPartsOn`. -/
theorem dualJordanPartsOn_conj (f : Module.End ℂ V) (e : V ≃ₗ[ℂ] V) (μ : ℂ) :
    dualJordanPartsOn (e.conj f) μ = dualJordanPartsOn f μ := by
  let eμ : f.maxGenEigenspace μ ≃ₗ[ℂ] (e.conj f).maxGenEigenspace μ :=
    (e.submoduleMap (f.maxGenEigenspace μ)).trans
      (LinearEquiv.ofEq _ _ (maxGenEigenspace_conj f e μ).symm)
  have hconj : eμ.conj (nilpotentPartOnMaxGen f μ) = nilpotentPartOnMaxGen (e.conj f) μ := by
    ext ⟨y, hy⟩
    change e (f (e.symm y) - μ • e.symm y) = e (f (e.symm y)) - μ • y
    rw [map_sub, map_smul, e.apply_symm_apply]
  have hparts := (Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq
    (nilpotentPartOnMaxGen f μ) (nilpotentPartOnMaxGen (e.conj f) μ)
    (isNilpotent_nilpotentPartOnMaxGen f μ)
    (isNilpotent_nilpotentPartOnMaxGen (e.conj f) μ)).mp ⟨eμ, hconj⟩
  have hcongr : ∀ {a b : ℕ} (p : Nat.Partition a) (q : Nat.Partition b),
      p.parts = q.parts → p.conjugate.parts = q.conjugate.parts := by
    intro a b p q hpq
    have hab : a = b := by rw [← p.parts_sum, ← q.parts_sum, hpq]
    subst hab; rw [Nat.Partition.ext hpq]
  exact hcongr _ _ hparts.symm

/-- Conjugating a complex endomorphism by a linear equivalence preserves
`endDualJordanPartition`. -/
theorem endDualJordanPartition_conj (f : Module.End ℂ V) (e : V ≃ₗ[ℂ] V) :
    endDualJordanPartition (e.conj f) = endDualJordanPartition f := by
  apply Nat.Partition.ext
  rw [endDualJordanPartition_parts, endDualJordanPartition_parts, eigFinset_conj]
  exact Finset.sum_congr rfl fun μ _ => dualJordanPartsOn_conj f e μ

/-- **Semisimple upper bound for centralizer dimension**: for any complex endomorphism `f`, the
centralizer dimension is bounded above by the sum of squares of the generalized eigenspace
dimensions. -/
theorem sumSqParts_endDualJordanPartition_le_sum_sq_genEigenspace (f : Module.End ℂ V) :
    sumSqParts (endDualJordanPartition f) ≤
      ∑ μ ∈ eigFinset f, (Module.finrank ℂ (f.maxGenEigenspace μ)) ^ 2 := by
  rw [sumSqParts_def, endDualJordanPartition_parts, multiset_map_finset_sum,
    multiset_sum_finset_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  let p := ((nilpotentPartOnMaxGen f μ).jordanPartition
    (isNilpotent_nilpotentPartOnMaxGen f μ)).conjugate
  have hle : sumSqParts p ≤ Module.finrank ℂ (f.maxGenEigenspace μ) *
      Module.finrank ℂ (f.maxGenEigenspace μ) :=
    sumSqParts_le_mul p fun x hx => p.parts_sum ▸ Multiset.le_sum_of_mem hx
  rw [sumSqParts_def] at hle
  rw [sq]
  exact hle

/-- Equality holds in `sumSqParts_endDualJordanPartition_le_sum_sq_genEigenspace` when `f` is
semisimple (every nilpotent part on its generalized eigenspaces vanishes). -/
theorem sumSqParts_endDualJordanPartition_eq_sum_sq_genEigenspace_of_semisimple
    (f : Module.End ℂ V) (hss : ∀ μ ∈ eigFinset f, nilpotentPartOnMaxGen f μ = 0) :
    sumSqParts (endDualJordanPartition f) =
      ∑ μ ∈ eigFinset f, (Module.finrank ℂ (f.maxGenEigenspace μ)) ^ 2 := by
  rw [← finrank_centralizer_eq_sumSqParts_endDualJordanPartition,
    (centralizerPiEquiv f).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_coe_sort (eigFinset f)
      (fun μ => Module.finrank ℂ (Subalgebra.centralizer ℂ {restrictOnMaxGen f μ}))]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [centralizer_restrictOnMaxGen_eq, hss μ hμ]
  have htop : Subalgebra.centralizer ℂ {(0 : Module.End ℂ (f.maxGenEigenspace μ))} = ⊤ := by
    ext g; simp [Subalgebra.mem_centralizer_iff]
  rw [htop, (Subalgebra.topEquiv.toLinearEquiv).finrank_eq, Module.finrank_linearMap, sq]

end GeneralEnd

/-! ### Part 2: Partition alternating-sum identity and bilinear skew-adjoint basics -/

/-- Helper: alternating sum of `(-1)^k` for `k < d` equals `d % 2`. -/
theorem sum_range_neg_one_pow_int (d : ℕ) :
    ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k = ((d % 2 : ℕ) : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(show Even (m + m) from ⟨m, rfl⟩).neg_one_pow]; omega
    · rw [(show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]; omega

/-- **Partition alternating-sum identity**: the alternating sum of the conjugate partition parts
of `p` equals the number of odd parts of `p`. -/
theorem multisetAltSum_conjugate_parts {n : ℕ} (p : Nat.Partition n) :
    multisetAltSum p.conjugate.parts = ((p.parts.filter (· % 2 = 1)).card : ℤ) := by
  set D := YoungDiagram.ofPartition p
  have hsort : p.conjugate.parts.sort (· ≥ ·) = D.transpose.rowLens :=
    Nat.Partition.conjugate_parts_sort p
  rw [multisetAltSum_def, hsort, listAltSum_eq_sum_fin]
  have hlen : D.transpose.rowLens.length = D.rowLen 0 := by
    simp [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
  have hget (j : Fin D.transpose.rowLens.length) :
      D.transpose.rowLens[j] = (p.parts.filter ((j : ℕ) < ·)).card := by
    rw [Fin.getElem_fin]
    simp only [YoungDiagram.rowLens, List.getElem_map, List.getElem_range,
      YoungDiagram.rowLen_transpose]
    exact YoungDiagram.colLen_ofPartition p j.1
  have hsum_range :
      ∑ j : Fin D.transpose.rowLens.length, (-1 : ℤ) ^ (j : ℕ) * (D.transpose.rowLens[j] : ℤ) =
        ∑ k ∈ Finset.range (D.rowLen 0),
          (-1 : ℤ) ^ k * ((p.parts.filter (k < ·)).card : ℤ) := by
    rw [Finset.sum_range (fun k => (-1 : ℤ) ^ k * ((p.parts.filter (k < ·)).card : ℤ))]
    refine Finset.sum_bij
      (fun (j : Fin D.transpose.rowLens.length) _ => (⟨j.1, hlen ▸ j.2⟩ : Fin (D.rowLen 0)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg (fun x : Fin (D.rowLen 0) => x.1) h))
      (fun k _ => ⟨⟨k.1, hlen.symm ▸ k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ => by simp [hget j]
  rw [hsum_range]
  have hbound : ∀ d ∈ p.parts, d ≤ D.rowLen 0 := by
    intro d hd
    by_contra! hlt
    have hmem : (0, D.rowLen 0) ∈ D := by
      rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_ofPartition,
        Multiset.card_pos_iff_exists_mem]
      exact ⟨d, Multiset.mem_filter.mpr ⟨hd, hlt⟩⟩
    exact (lt_irrefl _) ((YoungDiagram.mem_iff_lt_rowLen).mp hmem)
  have hswap : ∀ s : Multiset ℕ, (∀ d ∈ s, d ≤ D.rowLen 0) →
      ∑ k ∈ Finset.range (D.rowLen 0), (-1 : ℤ) ^ k * ((s.filter (k < ·)).card : ℤ) =
        ((s.filter (· % 2 = 1)).card : ℤ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons d s ih =>
      intro hds
      have hd : d ≤ D.rowLen 0 := hds d (Multiset.mem_cons_self d s)
      have hs : ∀ x ∈ s, x ≤ D.rowLen 0 := fun x hx => hds x (Multiset.mem_cons_of_mem hx)
      have hfilt (k : ℕ) :
          (((d ::ₘ s).filter (k < ·)).card : ℤ) =
            (if k < d then (1 : ℤ) else 0) + ((s.filter (k < ·)).card : ℤ) := by
        rw [Multiset.filter_cons]
        split_ifs
        · simp; ring
        · simp
      simp_rw [hfilt, mul_add, Finset.sum_add_distrib, ih hs]
      have hterm : ∑ k ∈ Finset.range (D.rowLen 0),
          (-1 : ℤ) ^ k * (if k < d then (1 : ℤ) else 0) = ((d % 2 : ℕ) : ℤ) := by
        rw [← sum_range_neg_one_pow_int d]
        symm
        rw [← Finset.sum_subset (Finset.range_subset_range.mpr hd)]
        · refine Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; simp [hk]
        · intro k _ hk; rw [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr hk]
      rw [hterm, Multiset.filter_cons]
      split_ifs with hodd
      · simp [hodd]; ring
      · have hev : d % 2 = 0 := by omega
        simp [hev]
  exact hswap p.parts hbound

section BilinSkewBasic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Additive membership characterization for Mathlib's canonical `B.skewAdjointSubmodule`. -/
theorem mem_skewAdjointSubmodule_iff (B : LinearMap.BilinForm ℂ V) (X : Module.End ℂ V) :
    X ∈ B.skewAdjointSubmodule ↔ ∀ x y, B (X x) y + B x (X y) = 0 := by
  rw [LinearMap.mem_skewAdjointSubmodule]
  constructor
  · intro h x y
    have hxy : B (X x) y = B x ((-X) y) := h x y
    simp only [LinearMap.neg_apply, map_neg] at hxy
    linear_combination hxy
  · intro h x y
    change B (X x) y = B x ((-X) y)
    simp only [LinearMap.neg_apply, map_neg]
    exact eq_neg_of_add_eq_zero_left (h x y)

/-- The centralizer of `f` inside Mathlib's $B$-skew-adjoint Lie algebra
`B.skewAdjointSubmodule`. -/
def bilinSkewCentralizer (B : LinearMap.BilinForm ℂ V) (f : Module.End ℂ V) :
    Submodule ℂ (Module.End ℂ V) :=
  B.skewAdjointSubmodule ⊓ Subalgebra.toSubmodule (Subalgebra.centralizer ℂ {f})

/-- Membership characterization for `bilinSkewCentralizer`. -/
@[simp]
theorem mem_bilinSkewCentralizer_iff (B : LinearMap.BilinForm ℂ V) (f X : Module.End ℂ V) :
    X ∈ bilinSkewCentralizer B f ↔
      (∀ x y, B (X x) y + B x (X y) = 0) ∧ f * X = X * f := by
  rw [bilinSkewCentralizer, Submodule.mem_inf, mem_skewAdjointSubmodule_iff,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
  simp

/-- Every $\varepsilon$-symmetric bilinear form is either symmetric or skew-symmetric. -/
theorem bilin_isSymm_or_isSkewSymm_of_epsSymm {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) : B.IsSymm ∨ B.IsSkewSymm := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left
    exact LinearMap.BilinForm.isSymm_def.mpr fun x y => by simpa using (hsym x y).symm
  · right
    rw [LinearMap.BilinForm.isSkewSymm_iff]
    intro x y
    simpa using hsym y x

/-- Every $\varepsilon$-symmetric bilinear form is reflexive. -/
theorem bilin_isRefl_of_epsSymm {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V}
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) : B.IsRefl :=
  (bilin_isSymm_or_isSkewSymm_of_epsSymm hsym).elim
    LinearMap.BilinForm.IsSymm.isRefl LinearMap.BilinForm.IsSkewSymm.isRefl

/-- Moving powers of a $B$-skew-adjoint operator `N` across `B` introduces `(-1)^k`. -/
theorem bilin_pow_left_eq_right {B : LinearMap.BilinForm ℂ V} {N : Module.End ℂ V}
    (hN : N ∈ B.skewAdjointSubmodule) (k : ℕ) (x y : V) :
    B ((N ^ k) x) y = (-1 : ℂ) ^ k * B x ((N ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have hstep : B (N ((N ^ k) x)) y = -B ((N ^ k) x) (N y) :=
      eq_neg_of_add_eq_zero_left ((mem_skewAdjointSubmodule_iff B N).mp hN ((N ^ k) x) y)
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    conv_rhs => rw [pow_succ, pow_succ, mul_apply_eq_comp]
    rw [hstep, ih x (N y)]
    ring

/-- The form `B_m(x, y) := B x ((N ^ m) y)` satisfies `B_m y x = ε * (-1)^m * B_m x y`. -/
theorem bilin_pow_symm {ε : ℤˣ} {B : LinearMap.BilinForm ℂ V} {N : Module.End ℂ V}
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) (hN : N ∈ B.skewAdjointSubmodule) (m : ℕ) (x y : V) :
    B y ((N ^ m) x) = (ε : ℂ) * (-1 : ℂ) ^ m * B x ((N ^ m) y) := by
  rw [hsym, bilin_pow_left_eq_right hN m x y]
  ring

/-- Restricting a $B$-skew-adjoint endomorphism to an invariant submodule stays skew-adjoint
for `B.restrict U`. -/
theorem restrict_mem_skewAdjointSubmodule {B : LinearMap.BilinForm ℂ V} {N : Module.End ℂ V}
    (hN : N ∈ B.skewAdjointSubmodule) {U : Submodule ℂ V} (hU : ∀ x ∈ U, N x ∈ U) :
    N.restrict hU ∈ (B.restrict U).skewAdjointSubmodule :=
  (mem_skewAdjointSubmodule_iff (B.restrict U) (N.restrict hU)).mpr fun x y =>
    (mem_skewAdjointSubmodule_iff B N).mp hN x.1 y.1

/-- Trace identity for an involution `σ` (`σ ^ 2 = 1`) on a finite-dimensional complex vector
space: `2 * finrank (ker (σ - 1)) = finrank W + trace σ`. -/
theorem two_mul_finrank_ker_sub_one_eq_trace {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Module.End ℂ W) (hσ : σ ^ 2 = 1) :
    2 * (Module.finrank ℂ (LinearMap.ker (σ - 1)) : ℂ) =
      (Module.finrank ℂ W : ℂ) + LinearMap.trace ℂ W σ := by
  let e := Module.End.evenProj σ
  have hid : IsIdempotentElem e := Module.End.isIdempotentElem_evenProj hσ
  have hproj : LinearMap.IsProj (LinearMap.range e) e :=
    ⟨LinearMap.mem_range_self e, fun _ ⟨y, hy⟩ =>
      hy ▸ congrArg (fun f : Module.End ℂ W => f y) hid.eq⟩
  have h2e : (2 : ℂ) • e = 1 + σ := by ext x; simp [e, Module.End.evenProj_apply, ← smul_assoc]
  have h2tr := congrArg (LinearMap.trace ℂ W) h2e
  rw [map_smul, map_add, LinearMap.trace_one, smul_eq_mul, hproj.trace,
    Module.End.range_evenProj hσ] at h2tr
  exact h2tr

/-- Trace of a block-off-diagonal endomorphism on a product space vanishes. -/
theorem trace_offDiag_prod {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [FiniteDimensional ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (f : W₂ →ₗ[ℂ] W₁) (g : W₁ →ₗ[ℂ] W₂) :
    LinearMap.trace ℂ (W₁ × W₂)
      ((LinearMap.inl ℂ W₁ W₂ ∘ₗ (f ∘ₗ LinearMap.snd ℂ W₁ W₂)) +
        (LinearMap.inr ℂ W₁ W₂ ∘ₗ (g ∘ₗ LinearMap.fst ℂ W₁ W₂))) = 0 := by
  rw [map_add,
    LinearMap.trace_comp_comm' (f ∘ₗ LinearMap.snd ℂ W₁ W₂) (LinearMap.inl ℂ W₁ W₂),
    LinearMap.trace_comp_comm' (g ∘ₗ LinearMap.fst ℂ W₁ W₂) (LinearMap.inr ℂ W₁ W₂),
    show (f ∘ₗ LinearMap.snd ℂ W₁ W₂) ∘ₗ LinearMap.inl ℂ W₁ W₂ = 0 by ext; simp,
    show (g ∘ₗ LinearMap.fst ℂ W₁ W₂) ∘ₗ LinearMap.inr ℂ W₁ W₂ = 0 by ext; simp,
    map_zero, map_zero, add_zero]

/-- Powers of a restricted endomorphism agree with powers of the ambient endomorphism. -/
theorem pow_restrict_coe {N : Module.End ℂ V} {U : Submodule ℂ V} (hU : ∀ x ∈ U, N x ∈ U)
    (k : ℕ) (x : U) : ((N.restrict hU ^ k) x : V) = (N ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg N ihk

/-- Restriction of a nilpotent endomorphism to an invariant submodule is nilpotent. -/
theorem isNilpotent_restrict {N : Module.End ℂ V} (hN : IsNilpotent N)
    {U : Submodule ℂ V} (hU : ∀ x ∈ U, N x ∈ U) : IsNilpotent (N.restrict hU) := by
  obtain ⟨m, hm⟩ := hN
  refine ⟨m, LinearMap.ext fun x => Subtype.ext ?_⟩
  rw [pow_restrict_coe, hm, LinearMap.zero_apply]; rfl

/-- Jordan partition parts are additive over an `N`-invariant complementary splitting
`IsCompl U W`. -/
theorem jordanPartition_parts_add_of_isCompl [FiniteDimensional ℂ V]
    {N : Module.End ℂ V} (hN : IsNilpotent N) {U W : Submodule ℂ V}
    (hcompl : IsCompl U W) (hU : ∀ x ∈ U, N x ∈ U) (hW : ∀ x ∈ W, N x ∈ W) :
    (N.jordanPartition hN).parts =
      (Module.End.jordanPartition (N.restrict hU) (isNilpotent_restrict hN hU)).parts +
        (Module.End.jordanPartition (N.restrict hW) (isNilpotent_restrict hN hW)).parts := by
  set NU : Module.End ℂ U := N.restrict hU
  set NW : Module.End ℂ W := N.restrict hW
  have hNU : IsNilpotent NU := isNilpotent_restrict hN hU
  have hNW : IsNilpotent NW := isNilpotent_restrict hN hW
  let e : (U × W) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl U W hcompl
  have hker (k : ℕ) :
      Module.finrank ℂ (LinearMap.ker (N ^ k)) =
        Module.finrank ℂ (LinearMap.ker (NU ^ k)) + Module.finrank ℂ (LinearMap.ker (NW ^ k)) := by
    have hpow : e.symm.conj (N ^ k) = LinearMap.prodMap (NU ^ k) (NW ^ k) := by
      refine LinearMap.ext fun ⟨u, w⟩ => ?_
      change e.symm ((N ^ k) ((u : V) + (w : V))) = ((NU ^ k) u, (NW ^ k) w)
      rw [map_add, ← pow_restrict_coe hU k u, ← pow_restrict_coe hW k w]
      exact e.symm_apply_apply ((NU ^ k) u, (NW ^ k) w)
    let heq : LinearMap.ker (N ^ k) ≃ₗ[ℂ]
        LinearMap.ker (LinearMap.prodMap (NU ^ k) (NW ^ k)) :=
      { toFun := fun ⟨x, hx⟩ => ⟨e.symm x, by
          rw [LinearMap.mem_ker, ← hpow]
          change e.symm ((N ^ k) (e (e.symm x))) = 0
          rw [e.apply_symm_apply, LinearMap.mem_ker.mp hx, map_zero]⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        invFun := fun ⟨p, hp⟩ => ⟨e p, by
          rw [LinearMap.mem_ker]
          have h0 := LinearMap.mem_ker.mp hp
          rw [← hpow] at h0
          exact e.symm.map_eq_zero_iff.mp h0⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.apply_symm_apply x)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (e.symm_apply_apply p) }
    let hker_prod : LinearMap.ker (LinearMap.prodMap (NU ^ k) (NW ^ k)) ≃ₗ[ℂ]
        LinearMap.ker (NU ^ k) × LinearMap.ker (NW ^ k) :=
      { toFun := fun ⟨⟨u, w⟩, h⟩ =>
          (⟨u, (Prod.ext_iff.mp (LinearMap.mem_ker.mp h)).1⟩,
           ⟨w, (Prod.ext_iff.mp (LinearMap.mem_ker.mp h)).2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
          ⟨(u, w), LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp hu)
            (LinearMap.mem_ker.mp hw))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [(heq.trans hker_prod).finrank_eq, Module.finrank_prod]
  have hcard_eq (k : ℕ) :
      ((N.jordanPartition hN).parts.filter (k < ·)).card =
        ((NU.jordanPartition hNU).parts.filter (k < ·)).card +
          ((NW.jordanPartition hNW).parts.filter (k < ·)).card := by
    rw [N.card_filter_jordanPartition_parts hN k, NU.card_filter_jordanPartition_parts hNU k,
      NW.card_filter_jordanPartition_parts hNW k, hker k, hker (k + 1)]
    have hU_le : Module.finrank ℂ (LinearMap.ker (NU ^ k)) ≤
        Module.finrank ℂ (LinearMap.ker (NU ^ (k + 1))) :=
      Submodule.finrank_mono fun x hx => by
        simp only [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp] at hx ⊢; rw [hx, map_zero]
    have hW_le : Module.finrank ℂ (LinearMap.ker (NW ^ k)) ≤
        Module.finrank ℂ (LinearMap.ker (NW ^ (k + 1))) :=
      Submodule.finrank_mono fun x hx => by
        simp only [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp] at hx ⊢; rw [hx, map_zero]
    omega
  refine Multiset.ext.mpr fun m => ?_
  cases m with
  | zero =>
    have h0 {r : ℕ} (p : Nat.Partition r) : p.parts.count 0 = 0 :=
      Multiset.count_eq_zero.mpr fun h => (Nat.lt_irrefl 0) (p.parts_pos h)
    simp [h0]
  | succ k =>
    change (N.jordanPartition hN).parts.count (k + 1) =
      ((NU.jordanPartition hNU).parts + (NW.jordanPartition hNW).parts).count (k + 1)
    have hfilt_count {s : Multiset ℕ} (a : ℕ) :
        (s.filter (a < ·)).card = (s.filter (a + 1 < ·)).card + s.count (a + 1) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        simp only [Multiset.filter_cons, Multiset.count_cons]
        split_ifs <;> simp <;> omega
    have hN' := hfilt_count (s := (N.jordanPartition hN).parts) k
    have hU' := hfilt_count (s := (NU.jordanPartition hNU).parts) k
    have hW' := hfilt_count (s := (NW.jordanPartition hNW).parts) k
    have hc0 := hcard_eq k; have hc1 := hcard_eq (k + 1)
    rw [Multiset.count_add]; omega

/-- Jordan partition of a single cyclic nilpotent block of size `d > 0` is `{d}`. -/
theorem jordanPartition_single_block [FiniteDimensional ℂ V]
    {N : Module.End ℂ V} {d : ℕ} (hd : 0 < d) (hNd : N ^ d = 0) (hN : IsNilpotent N)
    (b : Module.Basis (Fin d) ℂ V) (hb : ∀ k : Fin d, b k = (N ^ (k : ℕ)) (b ⟨0, hd⟩)) :
    (N.jordanPartition hN).parts = {d} := by
  have hNpow_b (m : ℕ) (k : Fin d) :
      (N ^ m) (b k) = if h : k.1 + m < d then b ⟨k.1 + m, h⟩ else 0 := by
    rw [hb k, ← mul_apply_eq_comp, ← pow_add, add_comm]
    split_ifs with h
    · exact (hb ⟨k.1 + m, h⟩).symm
    · have hzero : N ^ (k.1 + m) = 0 := by
        rw [← Nat.add_sub_of_le (Nat.le_of_not_lt h), pow_add, hNd, zero_mul]
      rw [hzero, LinearMap.zero_apply]
  have hker (m : ℕ) : Module.finrank ℂ (LinearMap.ker (N ^ m)) = min m d := by
    let Sfin : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => d ≤ k.1 + m)
    have hmem (x : V) : x ∈ LinearMap.ker (N ^ m) ↔ ∀ k : Fin d, k.1 + m < d → b.repr x k = 0 := by
      rw [LinearMap.mem_ker]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp_rw [map_smul, hNpow_b]
      constructor
      · intro h0 k hk
        have hcoord := congrArg (fun v => b.repr v ⟨k.1 + m, hk⟩) h0
        rw [map_zero, map_sum, Finset.sum_apply', Finsupp.zero_apply,
          Finset.sum_eq_single k] at hcoord
        · simpa [hk] using hcoord
        · intro j _ hjk
          split_ifs with hj
          · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
            have hne : (⟨k.1 + m, hk⟩ : Fin d) ≠ ⟨j.1 + m, hj⟩ := fun heq =>
              hjk (Fin.ext (by simpa using congrArg Fin.val heq)).symm
            rw [Finsupp.single_eq_of_ne hne, mul_zero]
          · simp
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro h0
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with hk
        · rw [h0 k hk, zero_smul]
        · rw [smul_zero]
    let e : LinearMap.ker (N ^ m) ≃ₗ[ℂ] (Sfin → ℂ) :=
      { toFun := fun ⟨x, _⟩ s => b.repr x s.1
        map_add' := fun _ _ => by ext s; simp
        map_smul' := fun _ _ => by ext s; simp
        invFun := fun f => ⟨∑ s : Sfin, f s • b s.1, (hmem _).mpr fun k hk => by
          rw [map_sum, Finset.sum_apply']
          refine Finset.sum_eq_zero fun s _ => ?_
          have hs : d ≤ s.1.1 + m := (Finset.mem_filter.mp s.2).2
          have hne : k ≠ s.1 := fun heq => by omega
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hne, mul_zero]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
          change ∑ s : Sfin, b.repr x s.1 • b s.1 = x
          conv_rhs => rw [← b.sum_repr x]
          rw [Finset.sum_coe_sort Sfin (fun k => b.repr x k • b k)]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
          rw [(hmem x).mp hx k hk, zero_smul]
        right_inv := fun f => by
          ext s
          change b.repr (∑ t : Sfin, f t • b t.1) s.1 = f s
          rw [map_sum, Finset.sum_apply', Finset.sum_eq_single s]
          · simp
          · intro t _ hts
            have hne : s.1 ≠ t.1 := fun h => hts (Subtype.ext h.symm)
            rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_of_ne hne, mul_zero]
          · intro h; exact (h (Finset.mem_univ s)).elim }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    let g : Fin (min m d) ≃ Sfin :=
      { toFun := fun i => ⟨⟨d - min m d + i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
        invFun := fun s => ⟨s.1.1 - (d - min m d), by
          have hs := (Finset.mem_filter.mp s.2).2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp only; omega)
        right_inv := fun s => Subtype.ext (Fin.ext (by
          have hs := (Finset.mem_filter.mp s.2).2; dsimp only; omega)) }
    exact (Fintype.card_congr g).symm.trans (Fintype.card_fin _)
  refine Multiset.ext.mpr fun m => ?_
  cases m with
  | zero =>
    have h0 : (N.jordanPartition hN).parts.count 0 = 0 :=
      Multiset.count_eq_zero.mpr fun h => (Nat.lt_irrefl 0) ((N.jordanPartition hN).parts_pos h)
    have h1 : ({d} : Multiset ℕ).count 0 = 0 := by simp [hd.ne]
    rw [h0, h1]
  | succ k =>
    rw [Module.End.count_jordanPartition_parts_succ, hker, hker, hker, Multiset.count_singleton]
    split_ifs with h <;> omega

/-- Given a finite family `vec : ι → V` whose `B`-pairing detects linear combinations,
`span (range vec)` acquires a basis `bU` and nondegenerate restriction `B.restrict U`. -/
theorem span_basis_and_nondegenerate {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℂ V} (hrefl : B.IsRefl) (vec : ι → V)
    (hcoeff : ∀ a : ι → ℂ, (∀ p : ι, B (∑ q : ι, a q • vec q) (vec p) = 0) → ∀ q, a q = 0) :
    let U := Submodule.span ℂ (Set.range vec)
    ∃ bU : Module.Basis ι ℂ U, (∀ p, (bU p : V) = vec p) ∧ (B.restrict U).Nondegenerate := by
  let U := Submodule.span ℂ (Set.range vec)
  let vU : ι → U := fun p => ⟨vec p, Submodule.subset_span ⟨p, rfl⟩⟩
  have hlin : LinearIndependent ℂ vU := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine hcoeff a fun p => ?_
    have hval : ∑ q : ι, a q • vec q = 0 := by simpa [vU] using congrArg Subtype.val ha
    rw [hval, LinearMap.BilinForm.zero_left]
  have hspan : Submodule.span ℂ (Set.range vU) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hmap : (Submodule.span ℂ (Set.range vU)).map U.subtype = U := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    obtain ⟨⟨y, hy⟩, hy_mem, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
    exact (Subtype.ext hyx : (⟨y, hy⟩ : U) = ⟨x, hx⟩) ▸ hy_mem
  let bU : Module.Basis ι ℂ U := Module.Basis.mk hlin hspan.ge
  have hbU (p : ι) : (bU p : V) = vec p := by simp [bU, vU]
  have hBU : (B.restrict U).Nondegenerate := by
    have hsepL : (B.restrict U).SeparatingLeft := fun u hu => by
      have hzero := hcoeff (fun p => bU.repr u p) fun q => by
        have hrepr : ∑ p : ι, bU.repr u p • vec p = (u : V) := by
          have h1 := congrArg U.subtype (bU.sum_repr u)
          rw [map_sum] at h1; simpa [hbU] using h1
        rw [hrepr, ← hbU q]; exact hu (bU q)
      rw [← bU.sum_repr u]; exact Finset.sum_eq_zero fun p _ => by rw [hzero p, zero_smul]
    exact ⟨hsepL, fun u hu => hsepL u fun w' => hrefl w' u (hu w')⟩
  exact ⟨bU, hbU, hBU⟩

end BilinSkewBasic
end Papers.arxiv_2602_16877
