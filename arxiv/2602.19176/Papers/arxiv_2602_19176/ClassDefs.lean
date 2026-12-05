module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Papers.arxiv_2602_19176.Defs

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Hyperbolic Classes, Word Length, Inert and Ambiguous Stratifications, and Asymptotics

Hyperbolic and primitive hyperbolic elements and conjugacy classes in `PSL(2, ℤ)`, word length in
the symmetric generating set `{A, B, B⁻¹}`, minimal conjugacy-class word length `‖[γ]‖`, the
length-stratified inert (`ℐ`) and ambiguous (`𝒜`) conjugacy class sets (primitive and
non-primitive), and the asymptotic relations `~` and `≃` from Section 1 of `arXiv:2602.19176v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.IsHyperbolicPSL`, `Papers.arxiv_2602_19176.IsPrimitiveHyperbolic`,
  `Papers.arxiv_2602_19176.IsHyperbolicClass`,
  `Papers.arxiv_2602_19176.IsPrimitiveHyperbolicClass`,
  `Papers.arxiv_2602_19176.primHyperbolicClasses`, `Papers.arxiv_2602_19176.symmPrimClasses`,
  `Papers.arxiv_2602_19176.symmHyperbolicClasses`: hyperbolic (`|tr| > 2`) and primitive
  hyperbolic elements and conjugacy classes in `PSL(2, ℤ)`, together with `Π_H` and `Π'_H`.
* `Papers.arxiv_2602_19176.modGenSet`, `Papers.arxiv_2602_19176.modWordLength`,
  `Papers.arxiv_2602_19176.conjWordLength`: geodesic word length in `{A, B, B⁻¹}` and minimal
  word length on `ConjClasses PSL(2, ℤ)`.
* `Papers.arxiv_2602_19176.inertClasses`, `Papers.arxiv_2602_19176.inertClassesExact`,
  `Papers.arxiv_2602_19176.inertClassesLe`, `Papers.arxiv_2602_19176.primInertClassesExact`,
  `Papers.arxiv_2602_19176.nonPrimInertClassesExact`,
  `Papers.arxiv_2602_19176.primInertClassesLe`,
  `Papers.arxiv_2602_19176.nonPrimInertClassesLe`: inert conjugacy class sets `ℐ`, `ℐ_k`,
  `ℐ_{≤k}`, `ℐ^p_k`, `ℐ^{np}_k`, `ℐ^p_{≤k}`, `ℐ^{np}_{≤k}`.
* `Papers.arxiv_2602_19176.ambiguousClasses`, `Papers.arxiv_2602_19176.ambiguousClassesExact`,
  `Papers.arxiv_2602_19176.ambiguousClassesLe`,
  `Papers.arxiv_2602_19176.primAmbiguousClassesExact`,
  `Papers.arxiv_2602_19176.nonPrimAmbiguousClassesExact`,
  `Papers.arxiv_2602_19176.primAmbiguousClassesLe`,
  `Papers.arxiv_2602_19176.nonPrimAmbiguousClassesLe`: ambiguous conjugacy class sets `𝒜`, `𝒜_k`,
  `𝒜_{≤k}`, `𝒜^p_k`, `𝒜^{np}_k`, `𝒜^p_{≤k}`, `𝒜^{np}_{≤k}`.
* `Papers.arxiv_2602_19176.AsymptoticSim`, `Papers.arxiv_2602_19176.AsymptoticTheta`: the
  asymptotic equivalence `f(t) / g(t) → 1` (`~`) and two-sided affine growth relation (`≃`).

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`, Section 1, lines 118–175):
  - Hyperbolic and primitive hyperbolic classes and symmetry-fixed subsets `Π_H`, `Π'_H`
    (lines 118–155).
  - Inert classes `ℐ := Π'_{⟨φ_w⟩}` and ambiguous classes `𝒜 := Π'_{⟨φ_Amb⟩}` (lines 145–155,
    646, 723–792, 1048–1075).
  - Symmetric generating set `{A, B, B⁻¹}`, word length `‖γ‖`, and conjugacy-class minimal word
    length `‖[γ]‖` (lines 158–165).
  - Asymptotic relations `f ~ g` and `f ≃ g` (lines 166–174).

## Formalization notes

The subgroup-generation note for `\langle P \rangle` on line 142 is proved in
`Papers/arxiv_2602_19176/HyperbolicRoots.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_19176

open Filter Topology
open scoped Asymptotics MatrixGroups Pointwise

/-! ### Hyperbolic and primitive hyperbolic elements and conjugacy classes -/

/-- An element `γ : PSL(2, ℤ)` is *hyperbolic* if it lifts to a hyperbolic matrix in `SL(2, ℤ)`
(equivalently `|tr(M)| > 2`). -/
def IsHyperbolicPSL (γ : PSL(2, ℤ)) : Prop :=
  ∃ M : SL(2, ℤ), (M : PSL(2, ℤ)) = γ ∧ (M : GL (Fin 2) ℤ).IsHyperbolic

/-- Explicit definition of `IsHyperbolicPSL`. -/
theorem isHyperbolicPSL_def (γ : PSL(2, ℤ)) :
    IsHyperbolicPSL γ =
      (∃ M : SL(2, ℤ), (M : PSL(2, ℤ)) = γ ∧ (M : GL (Fin 2) ℤ).IsHyperbolic) := by rfl

/-- The projective class of `M : SL(2, ℤ)` is hyperbolic if and only if `M` is hyperbolic. -/
@[simp, grind =]
theorem isHyperbolicPSL_mk_iff (M : SL(2, ℤ)) :
    IsHyperbolicPSL (M : PSL(2, ℤ)) ↔ (M : GL (Fin 2) ℤ).IsHyperbolic := by
  refine ⟨fun ⟨N, hNM, hN⟩ ↦ ?_, fun hM ↦ ⟨M, rfl, hM⟩⟩
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hNM
  rcases hNM with rfl | rfl
  · exact hN
  · simpa [Matrix.GeneralLinearGroup.IsHyperbolic,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using hN

/-- Trace characterization of hyperbolicity for `M : SL(2, ℤ)`: `IsHyperbolicPSL (M : PSL(2, ℤ))`
holds if and only if `2 < |tr(M)|`. -/
theorem isHyperbolicPSL_mk_iff_two_lt_abs_trace (M : SL(2, ℤ)) :
    IsHyperbolicPSL (M : PSL(2, ℤ)) ↔ 2 < |(M : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  rw [isHyperbolicPSL_mk_iff, Matrix.GeneralLinearGroup.IsHyperbolic,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.IsHyperbolic, Matrix.discr_fin_two, M.prop]
  set t : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ).trace
  constructor <;> intro h
  · have hsq : 2 ^ 2 < |t| ^ 2 := by rw [sq_abs]; omega
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg t) hsq
  · have hge : 3 ≤ |t| := h
    have hsq : 9 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    omega

/-- Hyperbolicity in `PSL(2, ℤ)` is invariant under conjugation. -/
theorem isHyperbolicPSL_of_isConj {x y : PSL(2, ℤ)} (hxy : IsConj x y) :
    IsHyperbolicPSL x ↔ IsHyperbolicPSL y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hxy
  subst hc
  induction c using QuotientGroup.induction_on with | H C =>
  induction x using QuotientGroup.induction_on with | H X =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    isHyperbolicPSL_mk_iff_two_lt_abs_trace, isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  have htr : ((C * X * C⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (X : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [htr]

/-- Hyperbolicity in `PSL(2, ℤ)` is invariant under inversion (`φ_R`). -/
@[simp, grind =]
theorem isHyperbolicPSL_inv_iff (γ : PSL(2, ℤ)) :
    IsHyperbolicPSL γ⁻¹ ↔ IsHyperbolicPSL γ := by
  induction γ using QuotientGroup.induction_on with | H M =>
  rw [← QuotientGroup.mk_inv, isHyperbolicPSL_mk_iff_two_lt_abs_trace,
    isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  have htr : ((M⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      add_comm]
  rw [htr]

/-- Hyperbolicity in `PSL(2, ℤ)` is invariant under `φ_w`. -/
@[simp, grind =]
theorem isHyperbolicPSL_phiW_iff (γ : PSL(2, ℤ)) :
    IsHyperbolicPSL (phiW γ) ↔ IsHyperbolicPSL γ := by
  induction γ using QuotientGroup.induction_on with | H M =>
  rw [phiW_mk, isHyperbolicPSL_mk_iff_two_lt_abs_trace, isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  have htr : (conjReflSL M : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    simp [conjReflSL_entries, Matrix.trace_fin_two]
  rw [htr]

/-- Hyperbolicity in `PSL(2, ℤ)` is invariant under `φ_Amb`. -/
@[simp, grind =]
theorem isHyperbolicPSL_phiAmb_iff (γ : PSL(2, ℤ)) :
    IsHyperbolicPSL (phiAmb γ) ↔ IsHyperbolicPSL γ := by
  rw [phiAmb_apply, isHyperbolicPSL_inv_iff, isHyperbolicPSL_phiW_iff]

/-- `1 : PSL(2, ℤ)` is not hyperbolic. -/
@[simp]
theorem not_isHyperbolicPSL_one : ¬ IsHyperbolicPSL (1 : PSL(2, ℤ)) := by
  rw [← QuotientGroup.mk_one, isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  simp

/-- `modA = S` is not hyperbolic (`tr = 0`). -/
@[simp]
theorem not_isHyperbolicPSL_modA : ¬ IsHyperbolicPSL modA := by
  rw [modA_def, isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  simp [ModularGroup.coe_S, Matrix.trace_fin_two]

/-- `modB = S T` is not hyperbolic (`|tr| = 1`). -/
@[simp]
theorem not_isHyperbolicPSL_modB : ¬ IsHyperbolicPSL modB := by
  rw [modB_def, isHyperbolicPSL_mk_iff_two_lt_abs_trace]
  simp [TauCeti.ModularGroup.coe_R, Matrix.trace_fin_two]

/-- An element `p : PSL(2, ℤ)` is *primitive hyperbolic* (`p ∈ P`) if it is hyperbolic and is not
a proper power `h ^ k` for any `h : PSL(2, ℤ)` and `k ≥ 2`. -/
def IsPrimitiveHyperbolic (p : PSL(2, ℤ)) : Prop :=
  IsHyperbolicPSL p ∧ ∀ (h : PSL(2, ℤ)) (k : ℕ), 2 ≤ k → h ^ k ≠ p

/-- Characterization of `IsPrimitiveHyperbolic`. -/
@[grind =]
theorem isPrimitiveHyperbolic_iff {p : PSL(2, ℤ)} :
    IsPrimitiveHyperbolic p ↔
      IsHyperbolicPSL p ∧ ∀ (h : PSL(2, ℤ)) (k : ℕ), 2 ≤ k → h ^ k ≠ p := by rfl

/-- Primitive hyperbolicity is invariant under conjugation. -/
theorem isPrimitiveHyperbolic_of_isConj {p q : PSL(2, ℤ)} (hpq : IsConj p q) :
    IsPrimitiveHyperbolic p ↔ IsPrimitiveHyperbolic q := by
  have aux : ∀ {x y : PSL(2, ℤ)}, IsConj x y → IsPrimitiveHyperbolic x → IsPrimitiveHyperbolic y :=
    fun {x y} hxy ⟨hx, hprim⟩ ↦ by
      refine ⟨(isHyperbolicPSL_of_isConj hxy).mp hx, fun h k hk hpow ↦ ?_⟩
      obtain ⟨c, hc⟩ := isConj_iff.mp hxy.symm
      refine hprim (c * h * c⁻¹) k hk ?_
      rw [conj_pow, hpow, hc]
  exact ⟨aux hpq, aux hpq.symm⟩

/-- Primitive hyperbolicity is invariant under `φ_R` (inversion). -/
@[simp]
theorem isPrimitiveHyperbolic_inv_iff (p : PSL(2, ℤ)) :
    IsPrimitiveHyperbolic p⁻¹ ↔ IsPrimitiveHyperbolic p := by
  refine ⟨fun ⟨hp, hprim⟩ ↦ ⟨isHyperbolicPSL_inv_iff p |>.mp hp, fun h k hk hpow ↦
    hprim h⁻¹ k hk (by rw [inv_pow, hpow])⟩,
    fun ⟨hp, hprim⟩ ↦ ⟨isHyperbolicPSL_inv_iff p |>.mpr hp, fun h k hk hpow ↦
      hprim h⁻¹ k hk (by rw [inv_pow, hpow, inv_inv])⟩⟩

/-- Primitive hyperbolicity is invariant under `φ_w`. -/
@[simp]
theorem isPrimitiveHyperbolic_phiW_iff (p : PSL(2, ℤ)) :
    IsPrimitiveHyperbolic (phiW p) ↔ IsPrimitiveHyperbolic p := by
  refine ⟨fun ⟨hp, hprim⟩ ↦ ⟨(isHyperbolicPSL_phiW_iff p).mp hp, fun h k hk hpow ↦
    hprim (phiW h) k hk (by rw [← map_pow, hpow])⟩,
    fun ⟨hp, hprim⟩ ↦ ⟨(isHyperbolicPSL_phiW_iff p).mpr hp, fun h k hk hpow ↦
      hprim (phiW h) k hk (by rw [← map_pow, hpow, phiW_phiW])⟩⟩

/-- Primitive hyperbolicity is invariant under `φ_Amb`. -/
@[simp]
theorem isPrimitiveHyperbolic_phiAmb_iff (p : PSL(2, ℤ)) :
    IsPrimitiveHyperbolic (phiAmb p) ↔ IsPrimitiveHyperbolic p := by
  rw [phiAmb_apply, isPrimitiveHyperbolic_inv_iff, isPrimitiveHyperbolic_phiW_iff]

/-- A conjugacy class in `PSL(2, ℤ)` is *hyperbolic* if its elements satisfy `IsHyperbolicPSL`. -/
def IsHyperbolicClass (c : ConjClasses PSL(2, ℤ)) : Prop :=
  Quotient.liftOn' c IsHyperbolicPSL fun _ _ h ↦ propext (isHyperbolicPSL_of_isConj h)

/-- Evaluation of `IsHyperbolicClass` on `ConjClasses.mk γ`. -/
@[simp, grind =]
theorem isHyperbolicClass_mk (γ : PSL(2, ℤ)) :
    IsHyperbolicClass (ConjClasses.mk γ) ↔ IsHyperbolicPSL γ := by rfl

/-- A conjugacy class in `PSL(2, ℤ)` is *primitive hyperbolic* (`c ∈ Π`) if its elements satisfy
`IsPrimitiveHyperbolic`. -/
def IsPrimitiveHyperbolicClass (c : ConjClasses PSL(2, ℤ)) : Prop :=
  Quotient.liftOn' c IsPrimitiveHyperbolic fun _ _ h ↦ propext (isPrimitiveHyperbolic_of_isConj h)

/-- Evaluation of `IsPrimitiveHyperbolicClass` on `ConjClasses.mk γ`. -/
@[simp, grind =]
theorem isPrimitiveHyperbolicClass_mk (γ : PSL(2, ℤ)) :
    IsPrimitiveHyperbolicClass (ConjClasses.mk γ) ↔ IsPrimitiveHyperbolic γ := by rfl

/-- Every primitive hyperbolic class is a hyperbolic class. -/
theorem IsPrimitiveHyperbolicClass.isHyperbolicClass {c : ConjClasses PSL(2, ℤ)}
    (hc : IsPrimitiveHyperbolicClass c) : IsHyperbolicClass c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  exact (isPrimitiveHyperbolicClass_mk γ |>.mp hc).1

/-- The set `Π` of all primitive hyperbolic conjugacy classes in `PSL(2, ℤ)`. -/
def primHyperbolicClasses : Set (ConjClasses PSL(2, ℤ)) :=
  {c | IsPrimitiveHyperbolicClass c}

/-- Membership in `primHyperbolicClasses`. -/
@[simp, grind =]
theorem mem_primHyperbolicClasses_iff {c : ConjClasses PSL(2, ℤ)} :
    c ∈ primHyperbolicClasses ↔ IsPrimitiveHyperbolicClass c := by rfl

/-- Sarnak's symmetry-fixed primitive hyperbolic class subset
`Π_H = {c ∈ Π | ∀ φ ∈ H, φ c = c}` for a subgroup `H ≤ Equiv.Perm (ConjClasses PSL(2, ℤ))`. -/
def symmPrimClasses (H : Subgroup (Equiv.Perm (ConjClasses PSL(2, ℤ)))) :
    Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ primHyperbolicClasses | ∀ φ ∈ H, φ c = c}

/-- Membership in `symmPrimClasses H`. -/
@[simp, grind =]
theorem mem_symmPrimClasses_iff {H : Subgroup (Equiv.Perm (ConjClasses PSL(2, ℤ)))}
    {c : ConjClasses PSL(2, ℤ)} :
    c ∈ symmPrimClasses H ↔ IsPrimitiveHyperbolicClass c ∧ ∀ φ ∈ H, φ c = c := by rfl

/-- Symmetry-fixed hyperbolic class subset `Π'_H = {c | IsHyperbolicClass c ∧ ∀ φ ∈ H, φ c = c}`. -/
def symmHyperbolicClasses (H : Subgroup (Equiv.Perm (ConjClasses PSL(2, ℤ)))) :
    Set (ConjClasses PSL(2, ℤ)) :=
  {c | IsHyperbolicClass c ∧ ∀ φ ∈ H, φ c = c}

/-- Membership in `symmHyperbolicClasses H`. -/
@[simp, grind =]
theorem mem_symmHyperbolicClasses_iff {H : Subgroup (Equiv.Perm (ConjClasses PSL(2, ℤ)))}
    {c : ConjClasses PSL(2, ℤ)} :
    c ∈ symmHyperbolicClasses H ↔ IsHyperbolicClass c ∧ ∀ φ ∈ H, φ c = c := by rfl

/-! ### Word length `‖γ‖` in `{A, B, B⁻¹}` and conjugacy-class minimal word length `‖[γ]‖` -/

/-- The symmetric generating set `{A, B, B⁻¹}` of `PSL(2, ℤ)`. -/
def modGenSet : Set PSL(2, ℤ) := {modA, modB, modB⁻¹}

/-- Explicit definition of `modGenSet`. -/
theorem modGenSet_def : modGenSet = {modA, modB, modB⁻¹} := by rfl

/-- Membership in `modGenSet`. -/
@[simp, grind =]
theorem mem_modGenSet_iff {g : PSL(2, ℤ)} :
    g ∈ modGenSet ↔ g = modA ∨ g = modB ∨ g = modB⁻¹ := by
  simp [modGenSet]

/-- `modGenSet` is closed under inversion and generates `PSL(2, ℤ)`. -/
theorem isSymmetricGeneratingSet_modGenSet : Group.IsSymmetricGeneratingSet modGenSet := by
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨?_, ?_⟩
  · ext g
    simp only [Set.mem_inv, mem_modGenSet_iff]
    constructor <;> rintro (h | h | h)
    · left; rw [← inv_inv g, h, modA_inv]
    · right; right; exact inv_eq_iff_eq_inv.mp h
    · right; left; exact inv_inj.mp h
    · left; rw [h, modA_inv]
    · right; right; rw [h]
    · right; left; rw [h, inv_inv]
  · rw [eq_top_iff, ← TauCeti.ModularGroup.closure_coe_S_coe_T, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (by simp [modA_def])
    · have hT : (ModularGroup.T : PSL(2, ℤ)) = modA * modB := by
        rw [modB_eq_modA_mul_T, ← mul_assoc, modA_mul_self, one_mul]
      rw [hT]
      exact mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))

/-- Geodesic word length `‖γ‖` of `γ : PSL(2, ℤ)` with respect to `{A, B, B⁻¹}`, defined via
`Group.wordLength modGenSet`. -/
noncomputable def modWordLength (γ : PSL(2, ℤ)) : ℕ :=
  Group.wordLength modGenSet γ

/-- Explicit definition of `modWordLength`. -/
theorem modWordLength_def (γ : PSL(2, ℤ)) :
    modWordLength γ = Group.wordLength modGenSet γ := by rfl

/-- `‖1‖ = 0`. -/
@[simp, grind =]
theorem modWordLength_one : modWordLength 1 = 0 := Group.wordLength_one modGenSet

/-- `‖γ⁻¹‖ = ‖γ‖`. -/
@[simp, grind =]
theorem modWordLength_inv (γ : PSL(2, ℤ)) : modWordLength γ⁻¹ = modWordLength γ :=
  Group.wordLength_inv modGenSet γ

/-- `‖γ‖ = 0` if and only if `γ = 1`. -/
@[simp, grind =]
theorem modWordLength_eq_zero_iff (γ : PSL(2, ℤ)) : modWordLength γ = 0 ↔ γ = 1 :=
  Group.wordLength_eq_zero_iff (by rw [isSymmetricGeneratingSet_modGenSet.closure_eq_top]; trivial)

/-- Minimal word length `‖[γ]‖ = min { ‖h‖ : h ∈ [γ] }` of a conjugacy class in `PSL(2, ℤ)`. -/
noncomputable def conjWordLength (c : ConjClasses PSL(2, ℤ)) : ℕ :=
  sInf (modWordLength '' c.carrier)

/-- Explicit definition of `conjWordLength`. -/
theorem conjWordLength_def (c : ConjClasses PSL(2, ℤ)) :
    conjWordLength c = sInf (modWordLength '' c.carrier) := by rfl

/-- The minimal conjugacy-class word length bounds the word length of every representative below. -/
theorem conjWordLength_le_of_mem {c : ConjClasses PSL(2, ℤ)} {h : PSL(2, ℤ)}
    (hh : h ∈ c.carrier) : conjWordLength c ≤ modWordLength h :=
  Nat.sInf_le ⟨h, hh, rfl⟩

/-- `‖[γ]‖ ≤ ‖γ‖` for every `γ : PSL(2, ℤ)`. -/
theorem conjWordLength_mk_le (γ : PSL(2, ℤ)) :
    conjWordLength (ConjClasses.mk γ) ≤ modWordLength γ :=
  conjWordLength_le_of_mem (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)

/-- Every conjugacy class contains a minimal-length representative realizing `conjWordLength c`. -/
theorem exists_mem_carrier_modWordLength_eq (c : ConjClasses PSL(2, ℤ)) :
    ∃ h ∈ c.carrier, modWordLength h = conjWordLength c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  have hne : (modWordLength '' (ConjClasses.mk γ).carrier).Nonempty :=
    ⟨modWordLength γ, γ, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, rfl⟩
  exact Nat.sInf_mem hne

/-- `‖[1]‖ = 0`. -/
@[simp, grind =]
theorem conjWordLength_one : conjWordLength 1 = 0 := by
  change conjWordLength (ConjClasses.mk 1) = 0
  exact Nat.eq_zero_of_le_zero (by simpa using conjWordLength_mk_le (1 : PSL(2, ℤ)))

/-- `‖[γ]‖ = 0` if and only if `[γ] = 1`. -/
@[simp, grind =]
theorem conjWordLength_eq_zero_iff {c : ConjClasses PSL(2, ℤ)} :
    conjWordLength c = 0 ↔ c = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ hc ▸ conjWordLength_one⟩
  obtain ⟨h, hh, hlen⟩ := exists_mem_carrier_modWordLength_eq c
  rw [h0, modWordLength_eq_zero_iff] at hlen
  subst hlen
  exact (ConjClasses.mem_carrier_iff_mk_eq.mp hh).symm

/-! ### Inert (`ℐ`) and ambiguous (`𝒜`) conjugacy class families -/

/-- The set `ℐ = Π'_{⟨φ_w⟩}` of all inert hyperbolic conjugacy classes in `PSL(2, ℤ)`. -/
def inertClasses : Set (ConjClasses PSL(2, ℤ)) :=
  {c | IsHyperbolicClass c ∧ conjPhiW c = c}

/-- Membership in `inertClasses`. -/
@[simp, grind =]
theorem mem_inertClasses_iff {c : ConjClasses PSL(2, ℤ)} :
    c ∈ inertClasses ↔ IsHyperbolicClass c ∧ conjPhiW c = c := by rfl

/-- Agreement of `inertClasses` with `symmHyperbolicClasses (Subgroup.zpowers conjPhiW)`. -/
theorem inertClasses_eq_symmHyperbolicClasses :
    inertClasses = symmHyperbolicClasses (Subgroup.zpowers conjPhiW) := by
  ext c
  simp only [mem_inertClasses_iff, mem_symmHyperbolicClasses_iff, Subgroup.mem_zpowers_iff,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun ⟨hc, hfix⟩ ↦ ⟨hc, fun k ↦ ?_⟩, fun ⟨hc, hall⟩ ↦ ⟨hc, by simpa using hall 1⟩⟩
  have hnat : ∀ n : ℕ, (conjPhiW ^ n) c = c := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hinv : conjPhiW⁻¹ = conjPhiW := inv_eq_of_mul_eq_one_right (by rw [← sq, conjPhiW_sq])
    rw [zpow_negSucc, ← inv_pow, hinv]
    exact hnat (n + 1)

/-- Inert conjugacy classes `ℐ_k` of exact minimal word length `k`. -/
def inertClassesExact (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ inertClasses | conjWordLength c = k}

/-- Membership in `inertClassesExact k`. -/
@[simp, grind =]
theorem mem_inertClassesExact_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ inertClassesExact k ↔ c ∈ inertClasses ∧ conjWordLength c = k := by rfl

/-- Inert conjugacy classes `ℐ_{≤k}` of minimal word length at most `k`. -/
def inertClassesLe (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ inertClasses | conjWordLength c ≤ k}

/-- Membership in `inertClassesLe k`. -/
@[simp, grind =]
theorem mem_inertClassesLe_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ inertClassesLe k ↔ c ∈ inertClasses ∧ conjWordLength c ≤ k := by rfl

/-- Primitive inert conjugacy classes `ℐ^p_k` of exact minimal word length `k`. -/
def primInertClassesExact (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ inertClassesExact k | IsPrimitiveHyperbolicClass c}

/-- Membership in `primInertClassesExact k`. -/
@[simp, grind =]
theorem mem_primInertClassesExact_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ primInertClassesExact k ↔ c ∈ inertClassesExact k ∧ IsPrimitiveHyperbolicClass c := by rfl

/-- Non-primitive inert conjugacy classes `ℐ^{np}_k` of exact minimal word length `k`. -/
def nonPrimInertClassesExact (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ inertClassesExact k | ¬ IsPrimitiveHyperbolicClass c}

/-- Membership in `nonPrimInertClassesExact k`. -/
@[simp, grind =]
theorem mem_nonPrimInertClassesExact_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ nonPrimInertClassesExact k ↔
      c ∈ inertClassesExact k ∧ ¬ IsPrimitiveHyperbolicClass c := by rfl

/-- Primitive inert conjugacy classes `ℐ^p_{≤k}` of minimal word length at most `k`. -/
def primInertClassesLe (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ inertClassesLe k | IsPrimitiveHyperbolicClass c}

/-- Membership in `primInertClassesLe k`. -/
@[simp, grind =]
theorem mem_primInertClassesLe_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ primInertClassesLe k ↔ c ∈ inertClassesLe k ∧ IsPrimitiveHyperbolicClass c := by rfl

/-- Non-primitive inert conjugacy classes `ℐ^{np}_{≤k}` of minimal word length at most `k`. -/
def nonPrimInertClassesLe (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ inertClassesLe k | ¬ IsPrimitiveHyperbolicClass c}

/-- Membership in `nonPrimInertClassesLe k`. -/
@[simp, grind =]
theorem mem_nonPrimInertClassesLe_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ nonPrimInertClassesLe k ↔ c ∈ inertClassesLe k ∧ ¬ IsPrimitiveHyperbolicClass c := by rfl

/-- Disjoint decomposition `ℐ_k = ℐ^p_k ∪ ℐ^{np}_k`. -/
theorem inertClassesExact_eq_union (k : ℕ) :
    inertClassesExact k = primInertClassesExact k ∪ nonPrimInertClassesExact k := by
  ext c
  simp only [Set.mem_union, mem_primInertClassesExact_iff, mem_nonPrimInertClassesExact_iff]
  tauto

/-- Disjointness of `ℐ^p_k` and `ℐ^{np}_k`. -/
theorem disjoint_prim_nonPrimInertClassesExact (k : ℕ) :
    Disjoint (primInertClassesExact k) (nonPrimInertClassesExact k) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2

/-- Disjoint decomposition `ℐ_{≤k} = ℐ^p_{≤k} ∪ ℐ^{np}_{≤k}`. -/
theorem inertClassesLe_eq_union (k : ℕ) :
    inertClassesLe k = primInertClassesLe k ∪ nonPrimInertClassesLe k := by
  ext c
  simp only [Set.mem_union, mem_primInertClassesLe_iff, mem_nonPrimInertClassesLe_iff]
  tauto

/-- Disjointness of `ℐ^p_{≤k}` and `ℐ^{np}_{≤k}`. -/
theorem disjoint_prim_nonPrimInertClassesLe (k : ℕ) :
    Disjoint (primInertClassesLe k) (nonPrimInertClassesLe k) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2

/-- The set `𝒜 = Π'_{⟨φ_Amb⟩}` of all ambiguous hyperbolic conjugacy classes in `PSL(2, ℤ)`. -/
def ambiguousClasses : Set (ConjClasses PSL(2, ℤ)) :=
  {c | IsHyperbolicClass c ∧ conjPhiAmb c = c}

/-- Membership in `ambiguousClasses`. -/
@[simp, grind =]
theorem mem_ambiguousClasses_iff {c : ConjClasses PSL(2, ℤ)} :
    c ∈ ambiguousClasses ↔ IsHyperbolicClass c ∧ conjPhiAmb c = c := by rfl

/-- Agreement of `ambiguousClasses` with `symmHyperbolicClasses (Subgroup.zpowers conjPhiAmb)`. -/
theorem ambiguousClasses_eq_symmHyperbolicClasses :
    ambiguousClasses = symmHyperbolicClasses (Subgroup.zpowers conjPhiAmb) := by
  ext c
  simp only [mem_ambiguousClasses_iff, mem_symmHyperbolicClasses_iff, Subgroup.mem_zpowers_iff,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun ⟨hc, hfix⟩ ↦ ⟨hc, fun k ↦ ?_⟩, fun ⟨hc, hall⟩ ↦ ⟨hc, by simpa using hall 1⟩⟩
  have hnat : ∀ n : ℕ, (conjPhiAmb ^ n) c = c := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hinv : conjPhiAmb⁻¹ = conjPhiAmb :=
      inv_eq_of_mul_eq_one_right (by rw [← sq, conjPhiAmb_sq])
    rw [zpow_negSucc, ← inv_pow, hinv]
    exact hnat (n + 1)

/-- Ambiguous conjugacy classes `𝒜_k` of exact minimal word length `k`. -/
def ambiguousClassesExact (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ ambiguousClasses | conjWordLength c = k}

/-- Membership in `ambiguousClassesExact k`. -/
@[simp, grind =]
theorem mem_ambiguousClassesExact_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ ambiguousClassesExact k ↔ c ∈ ambiguousClasses ∧ conjWordLength c = k := by rfl

/-- Ambiguous conjugacy classes `𝒜_{≤k}` of minimal word length at most `k`. -/
def ambiguousClassesLe (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ ambiguousClasses | conjWordLength c ≤ k}

/-- Membership in `ambiguousClassesLe k`. -/
@[simp, grind =]
theorem mem_ambiguousClassesLe_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ ambiguousClassesLe k ↔ c ∈ ambiguousClasses ∧ conjWordLength c ≤ k := by rfl

/-- Primitive ambiguous conjugacy classes `𝒜^p_k` of exact minimal word length `k`. -/
def primAmbiguousClassesExact (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ ambiguousClassesExact k | IsPrimitiveHyperbolicClass c}

/-- Membership in `primAmbiguousClassesExact k`. -/
@[simp, grind =]
theorem mem_primAmbiguousClassesExact_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ primAmbiguousClassesExact k ↔
      c ∈ ambiguousClassesExact k ∧ IsPrimitiveHyperbolicClass c := by rfl

/-- Non-primitive ambiguous conjugacy classes `𝒜^{np}_k` of exact minimal word length `k`. -/
def nonPrimAmbiguousClassesExact (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ ambiguousClassesExact k | ¬ IsPrimitiveHyperbolicClass c}

/-- Membership in `nonPrimAmbiguousClassesExact k`. -/
@[simp, grind =]
theorem mem_nonPrimAmbiguousClassesExact_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ nonPrimAmbiguousClassesExact k ↔
      c ∈ ambiguousClassesExact k ∧ ¬ IsPrimitiveHyperbolicClass c := by rfl

/-- Primitive ambiguous conjugacy classes `𝒜^p_{≤k}` of minimal word length at most `k`. -/
def primAmbiguousClassesLe (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ ambiguousClassesLe k | IsPrimitiveHyperbolicClass c}

/-- Membership in `primAmbiguousClassesLe k`. -/
@[simp, grind =]
theorem mem_primAmbiguousClassesLe_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ primAmbiguousClassesLe k ↔
      c ∈ ambiguousClassesLe k ∧ IsPrimitiveHyperbolicClass c := by rfl

/-- Non-primitive ambiguous conjugacy classes `𝒜^{np}_{≤k}` of minimal word length at most `k`. -/
def nonPrimAmbiguousClassesLe (k : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c ∈ ambiguousClassesLe k | ¬ IsPrimitiveHyperbolicClass c}

/-- Membership in `nonPrimAmbiguousClassesLe k`. -/
@[simp, grind =]
theorem mem_nonPrimAmbiguousClassesLe_iff {k : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ nonPrimAmbiguousClassesLe k ↔
      c ∈ ambiguousClassesLe k ∧ ¬ IsPrimitiveHyperbolicClass c := by rfl

/-- Disjoint decomposition `𝒜_k = 𝒜^p_k ∪ 𝒜^{np}_k`. -/
theorem ambiguousClassesExact_eq_union (k : ℕ) :
    ambiguousClassesExact k = primAmbiguousClassesExact k ∪ nonPrimAmbiguousClassesExact k := by
  ext c
  simp only [Set.mem_union, mem_primAmbiguousClassesExact_iff, mem_nonPrimAmbiguousClassesExact_iff]
  tauto

/-- Disjointness of `𝒜^p_k` and `𝒜^{np}_k`. -/
theorem disjoint_prim_nonPrimAmbiguousClassesExact (k : ℕ) :
    Disjoint (primAmbiguousClassesExact k) (nonPrimAmbiguousClassesExact k) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2

/-- Disjoint decomposition `𝒜_{≤k} = 𝒜^p_{≤k} ∪ 𝒜^{np}_{≤k}`. -/
theorem ambiguousClassesLe_eq_union (k : ℕ) :
    ambiguousClassesLe k = primAmbiguousClassesLe k ∪ nonPrimAmbiguousClassesLe k := by
  ext c
  simp only [Set.mem_union, mem_primAmbiguousClassesLe_iff, mem_nonPrimAmbiguousClassesLe_iff]
  tauto

/-- Disjointness of `𝒜^p_{≤k}` and `𝒜^{np}_{≤k}`. -/
theorem disjoint_prim_nonPrimAmbiguousClassesLe (k : ℕ) :
    Disjoint (primAmbiguousClassesLe k) (nonPrimAmbiguousClassesLe k) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2

/-! ### Asymptotic relations `f ~ g` and `f ≃ g` -/

/-- The asymptotic equivalence relation `f ~ g` (`f(t) / g(t) → 1` as `t → ∞`) from Section 1.1. -/
def AsymptoticSim (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun t ↦ f t / g t) atTop (𝓝 1)

/-- Simp characterization of `AsymptoticSim`. -/
@[simp, grind =]
theorem asymptoticSim_iff {f g : ℕ → ℝ} :
    AsymptoticSim f g ↔ Tendsto (fun t ↦ f t / g t) atTop (𝓝 1) := by rfl

/-- If `g` is eventually nonzero and `AsymptoticSim f g`, then `f ~[atTop] g` in Mathlib's
`Asymptotics.IsEquivalent`. -/
theorem AsymptoticSim.isEquivalent {f g : ℕ → ℝ} (h : AsymptoticSim f g)
    (hg : ∀ᶠ t in atTop, g t ≠ 0) : f ~[atTop] g :=
  (Asymptotics.isEquivalent_iff_tendsto_one hg).mpr h

/-- Conversely, if `g` is eventually nonzero and `f ~[atTop] g`, then `AsymptoticSim f g`. -/
theorem isEquivalent_imp_asymptoticSim {f g : ℕ → ℝ} (h : f ~[atTop] g)
    (hg : ∀ᶠ t in atTop, g t ≠ 0) : AsymptoticSim f g :=
  (Asymptotics.isEquivalent_iff_tendsto_one hg).mp h

/-- Symmetry of `AsymptoticSim`. -/
theorem AsymptoticSim.symm {f g : ℕ → ℝ} (h : AsymptoticSim f g) : AsymptoticSim g f := by
  have hinv := h.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun t ↦ inv_div (f t) (g t)

/-- Transitivity of `AsymptoticSim` when the middle sequence `g` is eventually nonzero. -/
theorem AsymptoticSim.trans {f g h : ℕ → ℝ} (hfg : AsymptoticSim f g)
    (hgh : AsymptoticSim g h) (hg : ∀ᶠ t in atTop, g t ≠ 0) : AsymptoticSim f h := by
  have hmul := hfg.mul hgh
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hg] with t hgt
  rw [div_mul_div_cancel₀ hgt]

/-- Two-sided affine growth relation `f ≃ g` from Section 1.1: there exist `C₁, C₂, C₃, C₄ > 0`
and `t₀ : ℕ` such that `C₁ g(t) + C₃ ≤ f(t) ≤ C₂ g(t) + C₄` for all `t ≥ t₀`. -/
def AsymptoticTheta (f g : ℕ → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0, ∃ t₀ : ℕ,
    ∀ t ≥ t₀, C₁ * g t + C₃ ≤ f t ∧ f t ≤ C₂ * g t + C₄

/-- Simp characterization of `AsymptoticTheta`. -/
@[simp, grind =]
theorem asymptoticTheta_iff {f g : ℕ → ℝ} :
    AsymptoticTheta f g ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0, ∃ t₀ : ℕ,
        ∀ t ≥ t₀, C₁ * g t + C₃ ≤ f t ∧ f t ≤ C₂ * g t + C₄ := by rfl

/-- If `AsymptoticTheta f g` holds and `g` is eventually bounded below by `1`, then
`f =Θ[atTop] g` in Mathlib's `Asymptotics.IsTheta`. -/
theorem AsymptoticTheta.isTheta {f g : ℕ → ℝ} (h : AsymptoticTheta f g)
    (hg : ∀ᶠ t in atTop, 1 ≤ g t) : f =Θ[atTop] g := by
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, C₄, hC₄, t₀, ht₀⟩ := h
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (C₂ + C₄) ?_
    filter_upwards [eventually_ge_atTop t₀, hg] with t ht hgt
    have hgb := ht₀ t ht
    have hpos_g : 0 ≤ g t := by linarith
    have hpos_f : 0 ≤ f t := by nlinarith
    rw [Real.norm_of_nonneg hpos_f, Real.norm_of_nonneg hpos_g]
    nlinarith
  · refine Asymptotics.IsBigO.of_bound (1 / C₁) ?_
    filter_upwards [eventually_ge_atTop t₀, hg] with t ht hgt
    have hgb := ht₀ t ht
    have hpos_g : 0 ≤ g t := by linarith
    have hpos_f : 0 ≤ f t := by nlinarith
    rw [Real.norm_of_nonneg hpos_g, Real.norm_of_nonneg hpos_f, one_div_mul_eq_div,
      le_div_iff₀ hC₁, mul_comm]
    linarith

end Papers.arxiv_2602_19176
