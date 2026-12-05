module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.QuditCode
public import Papers.arxiv_2609_09943.Defs

import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Papers.arxiv_2609_09943.TraceVanishing
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Weyl–Heisenberg Stabilizer Projector and the Hermitian Quantum MDS Construction

This module formalizes the opening of Section 4 (*Quantum MDS codes and parameter comparisons*),
together with the Quantum Singleton Bound (Equation (1)) and the pure quantum MDS propagation rule,
of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of finite-field subsets"*
(`arXiv:2609.09943v1`), verified under standard Lean axioms.

Given a quadratic finite field `K` of odd base parameter `q` (`Fintype.card K = q ^ 2`) with base
subfield `fqSubfield hK` (`|fqSubfield hK| = q`), we construct multi-qudit Weyl–Heisenberg error
operators and stabilizer projectors directly on the complex Hilbert space
`QuantumInformation.QuditSpace (fqSubfield hK) ι` (`EuclideanSpace ℂ (ι → fqSubfield hK)`):
* **Quantum Singleton bound**: every pure `[[n, k, d]]_q` qudit quantum code over `fqSubfield hK`
  satisfies `2 * d ≤ n - k + 2` (`quantum_singleton_bound_fqSubfield`).
* **Hermitian stabilizer construction**: from any Hermitian self-orthogonal
  `[n, k, n - k + 1]_{q^2}` MDS code `C : TauCeti.LinearCode K ι`, we build the stabilizer
  projector `P_C` in the Weyl–Heisenberg algebra over `fqSubfield hK` and prove its range is a
  pure `[[n, n - 2k, k + 1]]_q` quantum MDS code
  (`exists_isPureQuditQuantumMDS_of_hermitianSelfOrthogonal_isMDS`,
  `existsPureQuantumMDS_of_hermitianSelfOrthogonal_isMDS`).
* **Pure quantum MDS propagation**: shortening a pure `[[n₀, n₀ + 2 - 2d₀, d₀]]_q` quantum MDS
  code `ℓ ≤ d₀ - 2` times yields a pure `[[n₀ - ℓ, n₀ + ℓ + 2 - 2d₀, d₀ - ℓ]]_q` quantum MDS code
  (`existsPureQuantumMDS_propagation`).

## Main declarations

* `Papers.arxiv_2609_09943.quantum_singleton_bound_fqSubfield`: Quantum Singleton Bound
  `2 * d ≤ |ι| - k + 2` for pure `q`-ary quantum codes over `fqSubfield hK`.
* `Papers.arxiv_2609_09943.exists_isPureQuditQuantumMDS_of_hermitianSelfOrthogonal_isMDS`,
  `Papers.arxiv_2609_09943.ExistsPureQuantumMDS`,
  `Papers.arxiv_2609_09943.existsPureQuantumMDS_def`,
  `Papers.arxiv_2609_09943.existsPureQuantumMDS_of_hermitianSelfOrthogonal_isMDS`,
  `Papers.arxiv_2609_09943.existsPureQuantumMDS_propagation`: Hermitian stabilizer construction
  and pure `q`-ary quantum MDS propagation rule.

## Source correspondence

* `hu-ji-2026.tex`: Equation (1) ↔
  `quantum_singleton_bound_fqSubfield`; Theorem 4.1 (`\label{thm:hermitian}`, lines 748–753) ↔
  `exists_isPureQuditQuantumMDS_of_hermitianSelfOrthogonal_isMDS`,
  `existsPureQuantumMDS_of_hermitianSelfOrthogonal_isMDS`; propagation rule (lines 792–795) ↔
  `existsPureQuantumMDS_propagation`.

## Formalization notes
None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_09943

/-! ### 1. Multi-site Weyl–Heisenberg operators and discrete quantum Fourier expansion -/

section WeylHeisenberg

private lemma prime_ringChar_of_finite {F : Type*} [Field F] [Finite F] :
    Nat.Prime (ringChar F) :=
  CharP.char_is_prime F (ringChar F)

private lemma neZero_ringChar {F : Type*} [Field F] [Finite F] : NeZero (ringChar F) :=
  ⟨(prime_ringChar_of_finite (F := F)).ne_zero⟩

private def zmodTrace (F : Type*) [Field F] : F →+ ZMod (ringChar F) := by
  have : CharP F (ringChar F) := ringChar.of_eq rfl
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  exact (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

private lemma exists_zmodTrace_mul_ne_zero {F : Type*} [Field F] [Finite F] {a : F} (ha : a ≠ 0) :
    ∃ b : F, zmodTrace F (a * b) ≠ 0 := by
  have : CharP F (ringChar F) := ringChar.of_eq rfl
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  exact FiniteField.trace_to_zmod_nondegenerate F ha

private def addCharF {F : Type*} [Field F] (x : F) : ℂ :=
  WeylHeisenberg.rootOfUnity (zmodTrace F x)

private lemma addCharF_zero {F : Type*} [Field F] : addCharF (0 : F) = 1 := by simp [addCharF]

private lemma addCharF_add {F : Type*} [Field F] [Finite F] (x y : F) :
    addCharF (x + y) = addCharF x * addCharF y := by
  have := neZero_ringChar (F := F)
  rw [addCharF, map_add, WeylHeisenberg.rootOfUnity_add]; rfl

private lemma sum_addCharF_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (∑ y : F, addCharF (a * y)) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  have := neZero_ringChar (F := F)
  split_ifs with ha
  · subst ha; simp [addCharF_zero]
  · obtain ⟨b, hb⟩ := exists_zmodTrace_mul_ne_zero ha
    have hne1 : addCharF (a * b) ≠ 1 := by
      rw [addCharF, ne_eq, WeylHeisenberg.rootOfUnity_eq_one_iff]; exact hb
    have hshift : (∑ y : F, addCharF (a * y)) =
        addCharF (a * b) * ∑ y : F, addCharF (a * y) := by
      have heq : (∑ y : F, addCharF (a * (y + b))) = ∑ y : F, addCharF (a * y) :=
        Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ ↦ rfl
      conv_lhs => rw [← heq]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [mul_add, addCharF_add, mul_comm (addCharF (a * y))]
    have hzero : (1 - addCharF (a * b)) * ∑ y : F, addCharF (a * y) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1.symm)

private def dotTr {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u v : ι → F) :
    ZMod (ringChar F) :=
  ∑ i : ι, zmodTrace F (u i * v i)
private lemma dotTr_comm {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u v : ι → F) :
    dotTr u v = dotTr v u := Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
private lemma dotTr_zero_left {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) :
    dotTr 0 v = 0 := by simp [dotTr]
private lemma dotTr_zero_right {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u : ι → F) :
    dotTr u 0 = 0 := by simp [dotTr]
private lemma dotTr_add_left {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → F) :
    dotTr (u₁ + u₂) v = dotTr u₁ v + dotTr u₂ v := by
  simp only [dotTr, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
private lemma dotTr_add_right {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → F) :
    dotTr u (v₁ + v₂) = dotTr u v₁ + dotTr u v₂ := by
  simp only [dotTr, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
private lemma dotTr_neg_left {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u v : ι → F) :
    dotTr (-u) v = -dotTr u v := by
  simp only [dotTr, Pi.neg_apply, neg_mul, map_neg, Finset.sum_neg_distrib]
private lemma dotTr_neg_right {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u v : ι → F) :
    dotTr u (-v) = -dotTr u v := by
  simp only [dotTr, Pi.neg_apply, mul_neg, map_neg, Finset.sum_neg_distrib]

private lemma sum_rootOfUnity_dotTr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → F) :
    (∑ y : ι → F, WeylHeisenberg.rootOfUnity (dotTr b y)) =
      if b = 0 then (Fintype.card F ^ Fintype.card ι : ℂ) else 0 := by
  have := neZero_ringChar (F := F)
  have hprod : (∑ y : ι → F, WeylHeisenberg.rootOfUnity (dotTr b y)) =
      ∏ i : ι, ∑ yi : F, addCharF (b i * yi) := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [dotTr, ← WeylHeisenberg.rootOfUnity_prod]; rfl
  rw [hprod]
  split_ifs with hb
  · subst hb; simp [addCharF_zero]
  · have ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by by_contra! hall; exact hb (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [sum_addCharF_mul]; simp [hi₀])

private def weylOp {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (a b : ι → F) : Matrix (ι → F) (ι → F) ℂ :=
  Matrix.of fun x y ↦ if x = y + a then WeylHeisenberg.rootOfUnity (dotTr b y) else 0

private lemma weylOp_apply {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (a b x y : ι → F) :
    weylOp a b x y = if x = y + a then WeylHeisenberg.rootOfUnity (dotTr b y) else 0 := rfl

private lemma weylOp_zero {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] :
    weylOp (0 : ι → F) 0 = 1 := by
  ext x y
  rw [weylOp_apply, Matrix.one_apply, add_zero, dotTr_zero_left, WeylHeisenberg.rootOfUnity_zero]

private lemma weylOp_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a b a' b' : ι → F) :
    weylOp a b * weylOp a' b' =
      WeylHeisenberg.rootOfUnity (dotTr b a') • weylOp (a + a') (b + b') := by
  have := neZero_ringChar (F := F)
  ext x z
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single (z + a')]
  · rw [weylOp_apply, weylOp_apply, weylOp_apply, show z + a' + a = z + (a + a') by abel]
    by_cases hxz : x = z + (a + a')
    · simp only [hxz, ↓reduceIte]
      rw [dotTr_add_right, dotTr_add_left, ← WeylHeisenberg.rootOfUnity_add,
        ← WeylHeisenberg.rootOfUnity_add]
      congr 1; ring
    · simp [hxz]
  · intro y _ hy; rw [weylOp_apply a' b' y z]; simp [hy]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma weylOp_conjTranspose {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (a b : ι → F) :
    (weylOp a b)ᴴ = WeylHeisenberg.rootOfUnity (dotTr b a) • weylOp (-a) (-b) := by
  have := neZero_ringChar (F := F)
  ext x y
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, weylOp_apply, weylOp_apply]
  by_cases hxy : x = y + -a
  · have hyx : y = x + a := by subst hxy; abel
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hyx h, ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
      WeylHeisenberg.rootOfUnity_star, hxy, dotTr_add_right, dotTr_neg_right, dotTr_neg_left,
      ← WeylHeisenberg.rootOfUnity_add]
    congr 1; ring
  · have hyx : y ≠ x + a := fun h ↦ hxy (by subst h; abel)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx, ite_eq_right_iff.mpr fun h ↦ absurd h hxy,
      star_zero, mul_zero]

private lemma trace_weylOp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → F) :
    (weylOp a b).trace =
      if a = 0 ∧ b = 0 then (Fintype.card F ^ Fintype.card ι : ℂ) else 0 := by
  rw [Matrix.trace]
  by_cases ha : a = 0
  · subst ha
    have hdiag : ∀ x : ι → F, Matrix.diag (weylOp 0 b) x =
        WeylHeisenberg.rootOfUnity (dotTr b x) := fun x ↦ by
      rw [Matrix.diag_apply, weylOp_apply]; simp
    simp_rw [hdiag, sum_rootOfUnity_dotTr]
    split_ifs <;> simp_all
  · have hnot : ¬ (a = 0 ∧ b = 0) := fun h ↦ ha h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : x ≠ x + a := fun h ↦ ha (by simpa using congr_arg (-x + ·) h.symm)
    rw [Matrix.diag_apply, weylOp_apply]; simp [hne]

private def extZero {F : Type*} [Zero F] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : S → F) : ι → F :=
  fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0

private lemma extZero_eq_zero_iff {F : Type*} [Zero F] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : S → F) : extZero S u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun ⟨i, hi⟩ ↦ ?_, fun h ↦ by subst h; ext i; simp [extZero]⟩
  simpa [extZero, hi] using congr_fun h i

private lemma quditLocalOp_weylOp {F : Type*} [Field F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (aS bS : S → F) :
    QuantumInformation.quditLocalOp S (weylOp aS bS) = weylOp (extZero S aS) (extZero S bS) := by
  ext x y
  rw [QuantumInformation.quditLocalOp_apply, weylOp_apply, weylOp_apply]
  have hcond : (x = y + extZero S aS) ↔
      (∀ i, i ∉ S → x i = y i) ∧ ((fun i : S ↦ x i) = (fun i : S ↦ y i) + aS) := by
    constructor
    · intro h; subst h
      exact ⟨fun i hi ↦ by simp [extZero, hi], funext fun ⟨i, hi⟩ ↦ by simp [extZero, hi]⟩
    · rintro ⟨hout, hin⟩
      ext i; by_cases hi : i ∈ S
      · simpa [extZero, hi] using congr_fun hin ⟨i, hi⟩
      · simpa [extZero, hi] using hout i hi
  by_cases hxy : x = y + extZero S aS
  · obtain ⟨h1, h2⟩ := hcond.mp hxy
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
    congr 1; rw [dotTr, dotTr]
    have hsum : (∑ i : ι, zmodTrace F (extZero S bS i * y i)) =
        ∑ i ∈ S, zmodTrace F (extZero S bS i * y i) :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [extZero, hi]).symm
    rw [hsum, ← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [extZero, z.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    by_cases h1 : ∀ i, i ∉ S → x i = y i
    · have h2 : (fun i : S ↦ x i) ≠ (fun i : S ↦ y i) + aS := fun h2 ↦ hxy (hcond.mpr ⟨h1, h2⟩)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]

private lemma quditLocalOp_sum {α : Type*} {F : Type*} {ι : Type*}
    (S : Finset ι) (s : Finset α) (g : α → Matrix (S → F) (S → F) ℂ) :
    QuantumInformation.quditLocalOp S (∑ x ∈ s, g x) =
      ∑ x ∈ s, QuantumInformation.quditLocalOp S (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (0 : Matrix (S → F) (S → F) ℂ) = (0 : ℂ) • 1 := by simp
      rw [Finset.sum_empty, Finset.sum_empty, h0, QuantumInformation.quditLocalOp_smul, zero_smul]
  | insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs, QuantumInformation.quditLocalOp_add, ih]

private def fourierCoeff {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → F) (ι → F) ℂ) (a b : ι → F) : ℂ :=
  (Fintype.card F ^ Fintype.card ι : ℂ)⁻¹ *
    ∑ z : ι → F, M (z + a) z * WeylHeisenberg.rootOfUnity (-dotTr b z)

private lemma fourierCoeff_zero {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix (ι → F) (ι → F) ℂ) :
    fourierCoeff M 0 0 = (Fintype.card F ^ Fintype.card ι : ℂ)⁻¹ * M.trace := by
  rw [fourierCoeff, Matrix.trace]; congr 1
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [add_zero, dotTr_zero_left, neg_zero, WeylHeisenberg.rootOfUnity_zero, mul_one,
      Matrix.diag_apply]

private lemma fourier_expand_matrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 1 < Fintype.card F)
    (M : Matrix (ι → F) (ι → F) ℂ) :
    M = ∑ a : ι → F, ∑ b : ι → F, fourierCoeff M a b • weylOp a b := by
  have := neZero_ringChar (F := F)
  have hD : (Fintype.card F ^ Fintype.card ι : ℂ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  ext x y; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; symm
  rw [Finset.sum_eq_single (x - y)]
  · have hxy : x = y + (x - y) := by abel
    have hstep : (∑ b : ι → F, fourierCoeff M (x - y) b * weylOp (x - y) b x y) =
        (Fintype.card F ^ Fintype.card ι : ℂ)⁻¹ * ∑ z : ι → F, M (z + (x - y)) z *
          ∑ b : ι → F, WeylHeisenberg.rootOfUnity (dotTr (y - z) b) := by
      have hterm : ∀ b : ι → F, fourierCoeff M (x - y) b * weylOp (x - y) b x y =
          (Fintype.card F ^ Fintype.card ι : ℂ)⁻¹ * ∑ z : ι → F, M (z + (x - y)) z *
            WeylHeisenberg.rootOfUnity (dotTr (y - z) b) := fun b ↦ by
        rw [weylOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxy h, fourierCoeff,
          mul_assoc, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hexp : -dotTr b z + dotTr b y = dotTr (y - z) b := by
          rw [sub_eq_add_neg, dotTr_add_left, dotTr_neg_left, dotTr_comm b z, dotTr_comm b y]; abel
        rw [mul_assoc, ← WeylHeisenberg.rootOfUnity_add, hexp]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep, Finset.sum_eq_single y]
    · rw [sub_self, sum_rootOfUnity_dotTr]; simp only [↓reduceIte]
      rw [show y + (x - y) = x by abel, mul_comm (_ : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hD, mul_one]
    · intro z _ hzy; rw [sum_rootOfUnity_dotTr]; simp [sub_ne_zero.mpr hzy.symm]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : x ≠ y + a := fun h ↦ ha (by subst h; abel)
    rw [weylOp_apply]; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma isPureQuditQuantumCode_of_weylOp_ortho {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 1 < Fintype.card F)
    {Q : Submodule ℂ (QuantumInformation.QuditSpace F ι)} {k d : ℕ}
    (hdim : Module.finrank ℂ Q = Fintype.card F ^ k) (hd1 : 1 ≤ d) (hd2 : d ≤ Fintype.card ι + 1)
    (hortho : ∀ a b : ι → F, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun i : ι ↦ a i ≠ 0 ∨ b i ≠ 0).card < d →
      ∀ ψ ∈ Q, ∀ φ ∈ Q, inner ℂ ψ (Matrix.toEuclideanLin (weylOp a b) φ) = 0) :
    QuantumInformation.IsPureQuditQuantumCode Q k d := by
  rw [QuantumInformation.isPureQuditQuantumCode_def]
  refine ⟨hdim, hd1, hd2, fun S hS M ψ hψ φ hφ ↦ ?_⟩
  have hM_loc : QuantumInformation.quditLocalOp S M =
      ∑ aS : S → F, ∑ bS : S → F, fourierCoeff M aS bS • weylOp (extZero S aS) (extZero S bS) := by
    conv_lhs => rw [fourier_expand_matrix hcard M]
    rw [quditLocalOp_sum]; refine Finset.sum_congr rfl fun aS _ ↦ ?_
    rw [quditLocalOp_sum]; refine Finset.sum_congr rfl fun bS _ ↦ ?_
    rw [QuantumInformation.quditLocalOp_smul, quditLocalOp_weylOp]
  have hsupp_lt : ∀ aS bS : S → F,
      (Finset.univ.filter fun i : ι ↦ extZero S aS i ≠ 0 ∨ extZero S bS i ≠ 0).card < d :=
    fun aS bS ↦ lt_of_le_of_lt (Finset.card_le_card fun i hi ↦ by
      by_contra hiS; simp [extZero, hiS] at hi) hS
  rw [hM_loc, map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single 0]
  · rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single 0]
    · have hex0 : extZero S (0 : S → F) = 0 := (extZero_eq_zero_iff S 0).mpr rfl
      have hone : Matrix.toEuclideanLin (1 : Matrix (ι → F) (ι → F) ℂ) φ = φ := by ext x; simp
      rw [hex0, weylOp_zero, map_smul, LinearMap.smul_apply, hone, inner_smul_right,
        fourierCoeff_zero, Fintype.card_coe]
    · intro bS _ hbS
      have hne := Or.inr (a := extZero S (0 : S → F) ≠ 0)
        ((not_congr (extZero_eq_zero_iff S bS)).mpr hbS)
      rw [map_smul, LinearMap.smul_apply, inner_smul_right,
        hortho _ _ hne (hsupp_lt 0 bS) ψ hψ φ hφ, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro aS _ haS; rw [map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun bS _ ↦ ?_
    have hne := Or.inl (b := extZero S bS ≠ 0) ((not_congr (extZero_eq_zero_iff S aS)).mpr haS)
    rw [map_smul, LinearMap.smul_apply, inner_smul_right,
      hortho _ _ hne (hsupp_lt aS bS) ψ hψ φ hφ, mul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

end WeylHeisenberg

/-! ### 2. Stabilizer projector from a Hermitian self-orthogonal linear code -/

section StabilizerConstruction

/-- **Quantum Singleton bound over `fqSubfield hK`**: every pure `[[|ι|, k, d]]_q` qudit quantum
code over `fqSubfield hK` (`|K| = q ^ 2`) satisfies `2 * d ≤ Fintype.card ι - k + 2`. -/
theorem quantum_singleton_bound_fqSubfield
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) {ι : Type*} [Fintype ι]
    {Q : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) ι)} {k d : ℕ}
    (hQ : QuantumInformation.IsPureQuditQuantumCode Q k d) :
    2 * d ≤ Fintype.card ι - k + 2 :=
  hQ.quantum_singleton_bound (by rw [card_fqSubfield hK]; exact one_lt_q_of_card_eq_sq hK)

private lemma odd_ringChar_fqSubfield {K : Type*} [Field K] [Fintype K]
    {q : ℕ} (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    Odd (ringChar (fqSubfield hK)) := by
  classical
  let F := fqSubfield hK
  have : CharP F (ringChar F) := ringChar.of_eq rfl
  have hp : Nat.Prime (ringChar F) := prime_ringChar_of_finite (F := F)
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  rw [card_fqSubfield hK] at hcard
  rcases hp.eq_two_or_odd' with h2 | hodd
  · exfalso; rw [h2] at hcard
    exact (Nat.not_even_iff_odd.mpr hq) (hcard ▸ Even.pow_of_ne_zero even_two n.ne_zero)
  · exact hodd

private lemma two_ne_zero_zmod_ringChar {K : Type*} [Field K] [Fintype K]
    {q : ℕ} (hq : Odd q) (hK : Fintype.card K = q ^ 2) :
    (2 : ZMod (ringChar (fqSubfield hK))) ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := odd_ringChar_fqSubfield hq hK
  have hp : Nat.Prime (ringChar (fqSubfield hK)) := prime_ringChar_of_finite (F := fqSubfield hK)
  intro h0
  have hdvd : ringChar (fqSubfield hK) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using h0)
  have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega

private def coordFst {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} (z : ι → K) : ι → fqSubfield hK :=
  fun i ↦ (fqSubfieldEquivFqSet hK).symm (antiFrobeniusEquiv hq hK hω (z i)).1

private def coordSnd {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} (z : ι → K) : ι → fqSubfield hK :=
  fun i ↦ (fqSubfieldEquivFqSet hK).symm (antiFrobeniusEquiv hq hK hω (z i)).2

private lemma coord_mem_fqSet {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) (x : fqSubfield hK) : (x : K) ∈ fqSet K q :=
  mem_fqSet.mpr ((mem_fqSubfield hK).mp x.2)

private lemma coord_decomp {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} (z : ι → K) (i : ι) :
    z i = (coordFst hq hK hω z i : K) + ω * (coordSnd hq hK hω z i : K) := by
  have h := ((antiFrobeniusEquiv hq hK hω).symm_apply_apply (z i)).symm
  rwa [antiFrobeniusEquiv_symm_apply, ← fqSubfieldEquivFqSet_symm_coe hK,
    ← fqSubfieldEquivFqSet_symm_coe hK] at h

private lemma coord_unique {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} (a b : ι → fqSubfield hK) :
    coordFst hq hK hω (fun i ↦ (a i : K) + ω * (b i : K)) = a ∧
      coordSnd hq hK hω (fun i ↦ (a i : K) + ω * (b i : K)) = b := by
  have hsym : ∀ i : ι, (antiFrobeniusEquiv hq hK hω).symm
      (fqSubfieldEquivFqSet hK (a i), fqSubfieldEquivFqSet hK (b i)) =
      (a i : K) + ω * (b i : K) := fun i ↦ by
    rw [antiFrobeniusEquiv_symm_apply, fqSubfieldEquivFqSet_coe, fqSubfieldEquivFqSet_coe]
  constructor <;> ext i <;> dsimp only [coordFst, coordSnd] <;>
    rw [← hsym i, (antiFrobeniusEquiv hq hK hω).apply_symm_apply,
      (fqSubfieldEquivFqSet hK).symm_apply_apply]

private lemma coord_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {ι : Type*} :
    coordFst hq hK hω (0 : ι → K) = 0 ∧ coordSnd hq hK hω (0 : ι → K) = 0 := by
  have heq : (0 : ι → K) = fun i ↦ (((0 : ι → fqSubfield hK) i : fqSubfield hK) : K) +
      ω * (((0 : ι → fqSubfield hK) i : fqSubfield hK) : K) := by ext i; simp
  rw [heq]; exact coord_unique hq hK hω 0 0

private lemma coord_add {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} (z₁ z₂ : ι → K) :
    coordFst hq hK hω (z₁ + z₂) = coordFst hq hK hω z₁ + coordFst hq hK hω z₂ ∧
      coordSnd hq hK hω (z₁ + z₂) = coordSnd hq hK hω z₁ + coordSnd hq hK hω z₂ := by
  have heq : z₁ + z₂ = fun i ↦
      (((coordFst hq hK hω z₁ + coordFst hq hK hω z₂) i : fqSubfield hK) : K) +
        ω * (((coordSnd hq hK hω z₁ + coordSnd hq hK hω z₂) i : fqSubfield hK) : K) := by
    ext i; simp only [Pi.add_apply, Subfield.coe_add]
    rw [coord_decomp hq hK hω z₁ i, coord_decomp hq hK hω z₂ i]; ring
  rw [heq]; exact coord_unique hq hK hω _ _

private lemma coord_neg {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} (z : ι → K) :
    coordFst hq hK hω (-z) = -coordFst hq hK hω z ∧
      coordSnd hq hK hω (-z) = -coordSnd hq hK hω z := by
  have heq : -z = fun i ↦ (((-coordFst hq hK hω z) i : fqSubfield hK) : K) +
      ω * (((-coordSnd hq hK hω z) i : fqSubfield hK) : K) := by
    ext i; simp only [Pi.neg_apply, NegMemClass.coe_neg]; rw [coord_decomp hq hK hω z i]; ring
  rw [heq]; exact coord_unique hq hK hω _ _

private lemma hermitianInner_decomp {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} [Fintype ι] (z w : ι → K) :
    let a := coordFst hq hK hω z; let b := coordSnd hq hK hω z
    let a' := coordFst hq hK hω w; let b' := coordSnd hq hK hω w
    let ωsq : fqSubfield hK := ⟨ω ^ 2, (mem_fqSubfield hK).mpr (mem_fqSet.mp hω.sq_mem_fqSet)⟩
    CodingTheory.hermitianInner q z w =
      ((∑ i : ι, (a' i * a i - ωsq * b' i * b i) : fqSubfield hK) : K) +
        ω * ((-(∑ i : ι, (b i * a' i - a i * b' i)) : fqSubfield hK) : K) := by
  intro a b a' b' ωsq; rw [CodingTheory.hermitianInner_def]
  have hrhs : ((∑ i : ι, (a' i * a i - ωsq * b' i * b i) : fqSubfield hK) : K) +
        ω * ((-(∑ i : ι, (b i * a' i - a i * b' i)) : fqSubfield hK) : K) =
      ∑ i : ι, (((a' i : K) * (a i : K) - ω ^ 2 * (b' i : K) * (b i : K)) +
        ω * (-((b i : K) * (a' i : K) - (a i : K) * (b' i : K)))) := by
    rw [show (-(∑ i : ι, (b i * a' i - a i * b' i)) : fqSubfield hK) =
        ∑ i : ι, -(b i * a' i - a i * b' i) by rw [Finset.sum_neg_distrib]]
    change (fqSubfield hK).subtype (∑ i, _) + ω * (fqSubfield hK).subtype (∑ i, _) = _
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
  rw [hrhs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (z i) ^ q = (a i : K) - ω * (b i : K) := by
    rw [coord_decomp hq hK hω z i]
    exact add_mul_pow_q_of_isAntiFrobenius hK hω (coord_mem_fqSet hK (a i))
      (coord_mem_fqSet hK (b i))
  rw [coord_decomp hq hK hω w i, hpow]; ring

private lemma mem_hermitianDual_iff_dotTr {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode K ι) (w : ι → K) :
    w ∈ Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C ↔ ∀ z ∈ C,
      dotTr (coordSnd hq hK hω z) (coordFst hq hK hω w) =
        dotTr (coordFst hq hK hω z) (coordSnd hq hK hω w) := by
  rw [Submodule.mem_hermitianDual']
  constructor
  · intro hw z hz
    have h0 := (hw z hz).symm.trans (hermitianInner_decomp hq hK hω z w)
    have hzero := (add_mul_eq_zero_iff_of_isAntiFrobenius hq hK hω
      (coord_mem_fqSet hK _) (coord_mem_fqSet hK _)).mp h0.symm
    have hsumF : (∑ i : ι, (coordSnd hq hK hω z i * coordFst hq hK hω w i -
        coordFst hq hK hω z i * coordSnd hq hK hω w i)) = 0 :=
      neg_eq_zero.mp (Subtype.ext hzero.2)
    have htr := congr_arg (zmodTrace (fqSubfield hK)) hsumF
    simp only [map_sum, map_sub, map_zero, Finset.sum_sub_distrib, sub_eq_zero] at htr; exact htr
  · intro hsymp z hz; by_contra hne0
    obtain ⟨y, hy⟩ := exists_zmodTrace_mul_ne_zero (F := fqSubfield hK) one_ne_zero
    rw [one_mul] at hy
    let ξ : K := (FiniteField.qFrobeniusEquiv K q (Nat.card_eq_fintype_card.trans hK)).symm
      (-ω * (y : K) * (CodingTheory.hermitianInner q z w)⁻¹)
    have hξq : ξ ^ q = -ω * (y : K) * (CodingTheory.hermitianInner q z w)⁻¹ := by
      rw [← FiniteField.qFrobeniusEquiv_apply (Nat.card_eq_fintype_card.trans hK)]
      exact (FiniteField.qFrobeniusEquiv K q
        (Nat.card_eq_fintype_card.trans hK)).apply_symm_apply _
    have hz' : ξ • z ∈ C := C.smul_mem ξ hz
    have hip_smul : CodingTheory.hermitianInner q (ξ • z) w = 0 + ω * (-(y : K)) := by
      rw [CodingTheory.hermitianInner_smul_left, hξq, mul_assoc, inv_mul_cancel₀ hne0, mul_one]
      ring
    have hdecomp := hermitianInner_decomp hq hK hω (ξ • z) w; rw [hip_smul] at hdecomp
    have hinj := (add_mul_inj_of_isAntiFrobenius hq hK hω
      (zero_mem_fqSet hK) (neg_mem_fqSet hK (coord_mem_fqSet hK y))
      (coord_mem_fqSet hK _) (coord_mem_fqSet hK _)).mp hdecomp
    have hy_eq : y = ∑ i : ι, (coordSnd hq hK hω (ξ • z) i * coordFst hq hK hω w i -
        coordFst hq hK hω (ξ • z) i * coordSnd hq hK hω w i) := by
      apply Subtype.ext; have hneg := hinj.2
      change -(y : K) = -(((∑ i : ι, _) : fqSubfield hK) : K) at hneg; exact neg_inj.mp hneg
    have htr := congr_arg (zmodTrace (fqSubfield hK)) hy_eq
    simp only [map_sum, map_sub, Finset.sum_sub_distrib] at htr
    rw [show (∑ x : ι, zmodTrace ↥(fqSubfield hK)
          (coordSnd hq hK hω (ξ • z) x * coordFst hq hK hω w x)) -
        ∑ x : ι, zmodTrace ↥(fqSubfield hK)
          (coordFst hq hK hω (ξ • z) x * coordSnd hq hK hω w x) =
        dotTr (coordSnd hq hK hω (ξ • z)) (coordFst hq hK hω w) -
          dotTr (coordFst hq hK hω (ξ • z)) (coordSnd hq hK hω w) from rfl,
      hsymp (ξ • z) hz', sub_self] at htr
    exact hy htr

private lemma inner_toEuclideanLin_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (x y : EuclideanSpace ℂ α) :
    inner ℂ (Matrix.toEuclideanLin A x) y = inner ℂ x (Matrix.toEuclideanLin Aᴴ y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.conjTranspose_apply, RCLike.star_def, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toEuclideanLin_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (x : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply, ← Matrix.toLin_mul]

private lemma sandwich_eq_zero_of_comm {α : Type*} [Fintype α]
    {P S W : Matrix α α ℂ} {c : ℂ}
    (hLP : S * P = P) (hRP : P * S = P) (hcomm : S * W = c • (W * S)) (hc : c ≠ 1) :
    P * W * P = 0 := by
  have hsand : P * W * P = c • (P * W * P) := by
    calc P * W * P = (P * S) * W * P := by rw [hRP]
      _ = P * (S * W) * P := by rw [Matrix.mul_assoc P S W]
      _ = c • (P * W * (S * P)) := by
          rw [hcomm, mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc P W S,
            Matrix.mul_assoc (P * W) S P]
      _ = c • (P * W * P) := by rw [hLP]
  have hsub : (1 - c) • (P * W * P) = 0 := by rw [sub_smul, one_smul, ← hsand, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc.symm)

/-- **Hermitian stabilizer construction (general index set)**: if `K` has cardinality `q ^ 2` with
`q` odd and `C : TauCeti.LinearCode K ι` (`k = Module.finrank K C`) is a Hermitian self-orthogonal
MDS code, there exists a pure `[[|ι|, |ι| - 2k, k + 1]]_q` qudit quantum MDS code in
`QuantumInformation.QuditSpace (fqSubfield hK) ι`. -/
theorem exists_isPureQuditQuantumMDS_of_hermitianSelfOrthogonal_isMDS
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode K ι}
    (hC : Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK) C)
    (hmds : TauCeti.IsMDS C) :
    ∃ Q : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) ι),
      QuantumInformation.IsPureQuditQuantumMDS Q
        (Fintype.card ι - 2 * Module.finrank K C) (Module.finrank K C + 1) := by
  classical
  let k := Module.finrank K C; let n := Fintype.card ι
  by_cases hbot : C = ⊥
  · subst hbot
    have hk0 : Module.finrank K (⊥ : TauCeti.LinearCode K ι) = 0 := finrank_bot K (ι → K)
    simpa [hk0] using ⟨(⊤ : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) ι)),
      QuantumInformation.isPureQuditQuantumMDS_top⟩
  · have hlt : k < n := finrank_lt_card_of_isHermitianSelfOrthogonal_of_ne_bot hK hC hbot
    have h2k : 2 * k ≤ n := hC.two_mul_finrank_le_card
    have htop : C ≠ ⊤ := fun ht ↦ by
      have : k = n := by dsimp [k, n]; rw [ht, finrank_top, Module.finrank_pi]
      omega
    have hd_dual :
        (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C :
          Set (ι → K)).hammingMinDist = k + 1 :=
      hammingMinDist_hermitianDual_of_isMDS hK hbot htop hmds
    obtain ⟨ω, hω⟩ := exists_isAntiFrobenius hq hK
    have : Fact (Nat.Prime (ringChar (fqSubfield hK))) :=
      ⟨prime_ringChar_of_finite (F := fqSubfield hK)⟩
    have := neZero_ringChar (F := fqSubfield hK)
    let inv2 : ZMod (ringChar (fqSubfield hK)) := (2 : ZMod (ringChar (fqSubfield hK)))⁻¹
    have h2_inv : 2 * inv2 = 1 := mul_inv_cancel₀ (two_ne_zero_zmod_ringChar hq hK)
    let stabOp : (ι → K) → Matrix (ι → fqSubfield hK) (ι → fqSubfield hK) ℂ := fun z ↦
      WeylHeisenberg.rootOfUnity (inv2 * dotTr (coordFst hq hK hω z) (coordSnd hq hK hω z)) •
        weylOp (coordFst hq hK hω z) (coordSnd hq hK hω z)
    have hstab_zero : stabOp 0 = 1 := by
      simp [stabOp, (coord_zero hq hK hω).1, (coord_zero hq hK hω).2, dotTr_zero_left, weylOp_zero]
    have hstab_mul : ∀ z₁ ∈ C, ∀ z₂ ∈ C, stabOp (z₁ + z₂) = stabOp z₁ * stabOp z₂ := by
      intro z₁ hz₁ z₂ hz₂
      have hortho : dotTr (coordSnd hq hK hω z₁) (coordFst hq hK hω z₂) =
          dotTr (coordFst hq hK hω z₁) (coordSnd hq hK hω z₂) :=
        (mem_hermitianDual_iff_dotTr hq hK hω C z₂).mp (hC.le_hermitianDual hz₂) z₁ hz₁
      have hadd := coord_add hq hK hω z₁ z₂; dsimp only [stabOp]
      rw [hadd.1, hadd.2, smul_mul_smul_comm, weylOp_mul, smul_smul,
        ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
      congr 2
      rw [dotTr_add_left, dotTr_add_right, dotTr_add_right,
        dotTr_comm (coordFst hq hK hω z₂) (coordSnd hq hK hω z₁), ← hortho]
      calc inv2 * (dotTr (coordFst hq hK hω z₁) (coordSnd hq hK hω z₁) +
              dotTr (coordSnd hq hK hω z₁) (coordFst hq hK hω z₂) +
              (dotTr (coordSnd hq hK hω z₁) (coordFst hq hK hω z₂) +
                dotTr (coordFst hq hK hω z₂) (coordSnd hq hK hω z₂)))
          = inv2 * dotTr (coordFst hq hK hω z₁) (coordSnd hq hK hω z₁) +
              inv2 * dotTr (coordFst hq hK hω z₂) (coordSnd hq hK hω z₂) +
              (2 * inv2) * dotTr (coordSnd hq hK hω z₁) (coordFst hq hK hω z₂) := by ring
        _ = inv2 * dotTr (coordFst hq hK hω z₁) (coordSnd hq hK hω z₁) +
              inv2 * dotTr (coordFst hq hK hω z₂) (coordSnd hq hK hω z₂) +
              dotTr (coordSnd hq hK hω z₁) (coordFst hq hK hω z₂) := by rw [h2_inv, one_mul]
    have hstab_conj : ∀ z : ι → K, (stabOp z)ᴴ = stabOp (-z) := fun z ↦ by
      have hneg := coord_neg hq hK hω z; dsimp only [stabOp]
      rw [Matrix.conjTranspose_smul, WeylHeisenberg.rootOfUnity_star, weylOp_conjTranspose,
        smul_smul, ← WeylHeisenberg.rootOfUnity_add, hneg.1, hneg.2, dotTr_neg_left,
        dotTr_neg_right, neg_neg, dotTr_comm (coordSnd hq hK hω z)]
      congr 2
      calc -(inv2 * dotTr (coordFst hq hK hω z) (coordSnd hq hK hω z)) +
            dotTr (coordFst hq hK hω z) (coordSnd hq hK hω z)
          = (1 - inv2) * dotTr (coordFst hq hK hω z) (coordSnd hq hK hω z) := by ring
        _ = inv2 * dotTr (coordFst hq hK hω z) (coordSnd hq hK hω z) := by
            congr 1; linear_combination -h2_inv
    let Cfin : Finset (ι → K) := Finset.univ.filter (· ∈ C)
    have hmem_Cfin : ∀ z : ι → K, z ∈ Cfin ↔ z ∈ C := fun z ↦ by simp [Cfin]
    have hcard_Cfin : Cfin.card = q ^ (2 * k) := by
      rw [(Fintype.card_of_subtype Cfin hmem_Cfin).symm, Module.card_eq_pow_finrank (K := K), hK,
        ← pow_mul]
    have hq_gt1 : 1 < q := one_lt_q_of_card_eq_sq hK
    have hcard_pos : 0 < q ^ (2 * k) := Nat.pow_pos (by omega)
    have hcard_ne : (Cfin.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [hcard_Cfin]; exact hcard_pos.ne')
    let projC : Matrix (ι → fqSubfield hK) (ι → fqSubfield hK) ℂ :=
      (Cfin.card : ℂ)⁻¹ • ∑ z ∈ Cfin, stabOp z
    have hstab_mul_sum : ∀ z₀ ∈ C, stabOp z₀ * (∑ z ∈ Cfin, stabOp z) = ∑ z ∈ Cfin, stabOp z := by
      intro z₀ hz₀; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun z _ ↦ z₀ + z)
        (fun z hz ↦ (hmem_Cfin _).mpr (C.add_mem hz₀ ((hmem_Cfin z).mp hz)))
        (fun _ _ _ _ h ↦ add_left_cancel h)
        (fun w hw ↦ ⟨-z₀ + w,
          (hmem_Cfin _).mpr (C.add_mem (C.neg_mem hz₀) ((hmem_Cfin w).mp hw)), by abel⟩)
        (fun z hz ↦ (hstab_mul z₀ hz₀ z ((hmem_Cfin z).mp hz)).symm)
    have hsum_mul_stab : ∀ z₀ ∈ C, (∑ z ∈ Cfin, stabOp z) * stabOp z₀ = ∑ z ∈ Cfin, stabOp z := by
      intro z₀ hz₀; rw [Finset.sum_mul]
      refine Finset.sum_bij (fun z _ ↦ z + z₀)
        (fun z hz ↦ (hmem_Cfin _).mpr (C.add_mem ((hmem_Cfin z).mp hz) hz₀))
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun w hw ↦ ⟨w - z₀, (hmem_Cfin _).mpr (C.sub_mem ((hmem_Cfin w).mp hw) hz₀), by abel⟩)
        (fun z hz ↦ (hstab_mul z ((hmem_Cfin z).mp hz) z₀ hz₀).symm)
    have hstab_proj_left : ∀ z₀ ∈ C, stabOp z₀ * projC = projC := fun z₀ hz₀ ↦ by
      dsimp only [projC]; rw [mul_smul_comm, hstab_mul_sum z₀ hz₀]
    have hstab_proj_right : ∀ z₀ ∈ C, projC * stabOp z₀ = projC := fun z₀ hz₀ ↦ by
      dsimp only [projC]; rw [smul_mul_assoc, hsum_mul_stab z₀ hz₀]
    have hproj_idem : projC * projC = projC := by
      calc projC * projC = (Cfin.card : ℂ)⁻¹ • ∑ z ∈ Cfin, projC * stabOp z := by
            dsimp only [projC]; rw [mul_smul_comm, Finset.mul_sum]
        _ = (Cfin.card : ℂ)⁻¹ • ∑ _z ∈ Cfin, projC :=
            congr_arg _ (Finset.sum_congr rfl fun z hz ↦ hstab_proj_right z ((hmem_Cfin z).mp hz))
        _ = projC := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
              inv_mul_cancel₀ hcard_ne, one_smul]
    have hproj_herm : projCᴴ = projC := by
      dsimp only [projC]; rw [Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀, map_natCast]
      congr 1; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_bij (fun z _ ↦ -z)
        (fun z hz ↦ (hmem_Cfin _).mpr (C.neg_mem ((hmem_Cfin z).mp hz)))
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun w hw ↦ ⟨-w, (hmem_Cfin _).mpr (C.neg_mem ((hmem_Cfin w).mp hw)), neg_neg w⟩)
        (fun z _ ↦ hstab_conj z)
    have hproj_trace : projC.trace = (q ^ (n - 2 * k) : ℂ) := by
      dsimp only [projC]; rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single 0]
      · rw [hstab_zero, Matrix.trace_one, Fintype.card_fun, card_fqSubfield hK, hcard_Cfin,
          smul_eq_mul]
        have hpow : (q : ℂ) ^ n = (q : ℂ) ^ (2 * k) * (q : ℂ) ^ (n - 2 * k) := by
          rw [← pow_add, Nat.add_sub_cancel' h2k]
        have h2k_ne : ((q : ℂ) ^ (2 * k)) ≠ 0 := by exact_mod_cast hcard_pos.ne'
        push_cast; rw [hpow, ← mul_assoc, inv_mul_cancel₀ h2k_ne, one_mul]
      · intro z _ hz0; dsimp only [stabOp]; rw [Matrix.trace_smul, trace_weylOp]
        have hnot : ¬ (coordFst hq hK hω z = 0 ∧ coordSnd hq hK hω z = 0) := by
          rintro ⟨ha0, hb0⟩; apply hz0; ext i; rw [coord_decomp hq hK hω z i, ha0, hb0]; simp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, smul_zero]
      · intro h0; exact absurd ((hmem_Cfin 0).mpr C.zero_mem) h0
    let f := Matrix.toEuclideanLin projC
    let Q : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) ι) := LinearMap.range f
    have hf_proj : LinearMap.IsProj Q f :=
      ⟨LinearMap.mem_range_self f, fun x hx ↦ by
        obtain ⟨y, rfl⟩ := hx; dsimp only [f]; rw [toEuclideanLin_mul, hproj_idem]⟩
    have hfinrank_Q : Module.finrank ℂ Q = Fintype.card (fqSubfield hK) ^ (n - 2 * k) := by
      have htr1 : LinearMap.trace ℂ _ f = (Module.finrank ℂ Q : ℂ) := hf_proj.trace
      have htr2 : LinearMap.trace ℂ _ f = projC.trace := by
        dsimp only [f]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      rw [htr2, hproj_trace] at htr1; rw [card_fqSubfield hK]
      exact Nat.cast_injective (R := ℂ) (by simpa using htr1.symm)
    refine ⟨Q, ?_⟩; rw [QuantumInformation.isPureQuditQuantumMDS_def]
    refine ⟨isPureQuditQuantumCode_of_weylOp_ortho (by rw [card_fqSubfield hK]; exact hq_gt1)
      hfinrank_Q (by omega) (by omega) ?_, by omega⟩
    intro a b hab hsupp ψ hψ φ hφ
    let w : ι → K := fun i ↦ (a i : K) + ω * (b i : K)
    have hw_coords := coord_unique hq hK hω a b
    have hw_ne0 : w ≠ 0 := fun hw0 ↦ by
      have hc0 := coord_zero hq hK hω (ι := ι); rw [← hw0, hw_coords.1, hw_coords.2] at hc0
      exact hab.elim (· hc0.1) (· hc0.2)
    have hnorm_w : hammingNorm w = (Finset.univ.filter fun i : ι ↦ a i ≠ 0 ∨ b i ≠ 0).card := by
      rw [hammingNorm]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      rw [ne_eq, add_mul_eq_zero_iff_of_isAntiFrobenius hq hK hω
        (coord_mem_fqSet hK (a i)) (coord_mem_fqSet hK (b i)),
        ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero, not_and_or]
    have hw_not_dual :
        w ∉ Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C := fun hw_dual ↦ by
      have hle := Set.hammingMinDist_le_hammingNorm
        (Submodule.hermitianDual q (Nat.card_eq_fintype_card.trans hK) C).zero_mem hw_dual hw_ne0
      rw [hd_dual, hnorm_w] at hle; omega
    rw [mem_hermitianDual_iff_dotTr hq hK hω C w, hw_coords.1, hw_coords.2] at hw_not_dual
    push Not at hw_not_dual; obtain ⟨z₀, hz₀, hsymp_ne⟩ := hw_not_dual
    let phase : ℂ := WeylHeisenberg.rootOfUnity
      (dotTr (coordSnd hq hK hω z₀) a - dotTr (coordFst hq hK hω z₀) b)
    have hphase_ne1 : phase ≠ 1 := by
      rw [ne_eq, WeylHeisenberg.rootOfUnity_eq_one_iff, sub_eq_zero]; exact hsymp_ne
    have hcomm : stabOp z₀ * weylOp a b = phase • (weylOp a b * stabOp z₀) := by
      dsimp only [stabOp, phase]
      rw [smul_mul_assoc, mul_smul_comm, weylOp_mul, weylOp_mul,
        add_comm a, add_comm b, smul_smul, smul_smul, smul_smul,
        ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add,
        ← WeylHeisenberg.rootOfUnity_add, dotTr_comm b (coordFst hq hK hω z₀)]
      congr 2; ring
    have hsandwich_zero : projC * weylOp a b * projC = 0 :=
      sandwich_eq_zero_of_comm (hstab_proj_left z₀ hz₀) (hstab_proj_right z₀ hz₀) hcomm hphase_ne1
    rw [← hf_proj.2 ψ hψ, ← hf_proj.2 φ hφ]; dsimp only [f]
    rw [inner_toEuclideanLin_conjTranspose projC ψ, hproj_herm,
      toEuclideanLin_mul (weylOp a b) projC φ, toEuclideanLin_mul projC (weylOp a b * projC) φ,
      ← Matrix.mul_assoc projC (weylOp a b) projC, hsandwich_zero, map_zero,
      LinearMap.zero_apply, inner_zero_right]

/-- Existence of a pure `[[n, k, d]]_q` quantum MDS code over `fqSubfield hK` inside the canonical
`n`-qudit state space `QuantumInformation.QuditSpace (fqSubfield hK) (Fin n)`. -/
def ExistsPureQuantumMDS (K : Type*) [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) (n k d : ℕ) : Prop :=
  ∃ Q : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) (Fin n)),
    QuantumInformation.IsPureQuditQuantumMDS Q k d

/-- Defining characterization of `ExistsPureQuantumMDS`. -/
theorem existsPureQuantumMDS_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) (n k d : ℕ) :
    ExistsPureQuantumMDS K hK n k d ↔
      ∃ Q : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) (Fin n)),
        QuantumInformation.IsPureQuditQuantumMDS Q k d := Iff.rfl

/-- **Hermitian stabilizer construction (`Fin n` coordinates)**: if `C : TauCeti.LinearCode K ι`
(`|ι| = n`, `dim_K C = k`) is a Hermitian self-orthogonal MDS code over `K` (`|K| = q ^ 2`, `q`
odd), then `ExistsPureQuantumMDS K hK n (n - 2 * k) (k + 1)` holds. -/
theorem existsPureQuantumMDS_of_hermitianSelfOrthogonal_isMDS
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ι : Type*} [Fintype ι] {n k : ℕ}
    {C : TauCeti.LinearCode K ι}
    (hC : Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK) C)
    (hmds : TauCeti.IsMDS C)
    (hn : Fintype.card ι = n) (hk : Module.finrank K C = k) :
    ExistsPureQuantumMDS K hK n (n - 2 * k) (k + 1) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_isPureQuditQuantumMDS_of_hermitianSelfOrthogonal_isMDS hq hK hC hmds
  rw [hn, hk] at hQ
  exact ⟨_, hQ.map_quditReindexEquiv (Fintype.equivOfCardEq (by simp [hn])) (Equiv.refl _)⟩

/-- Every `ExistsPureQuantumMDS K hK n k d` witness also yields a `QuantumInformation.IsQuantumMDS`
code in the canonical `ConstacyclicQMDS` sense. -/
theorem existsQuantumMDS_of_existsPureQuantumMDS
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) {n k d : ℕ}
    (h : ExistsPureQuantumMDS K hK n k d) :
    ∃ Q : Submodule ℂ (QuantumInformation.QuditSpace (fqSubfield hK) (Fin n)),
      QuantumInformation.IsQuantumMDS Q k d := by
  classical
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, hQ.isQuantumMDS (Or.inr ⟨0⟩)⟩

/-- **Propagation rule for pure `q`-ary quantum MDS codes**: for `2 ≤ d₀` and `ℓ ≤ d₀ - 2`,
`ExistsPureQuantumMDS K hK n₀ (n₀ + 2 - 2 * d₀) d₀` implies
`ExistsPureQuantumMDS K hK (n₀ - ℓ) (n₀ + ℓ + 2 - 2 * d₀) (d₀ - ℓ)`. -/
theorem existsPureQuantumMDS_propagation
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) {n₀ d₀ ℓ : ℕ} (hd₀ : 2 ≤ d₀) (hℓ : ℓ ≤ d₀ - 2)
    (h₀ : ExistsPureQuantumMDS K hK n₀ (n₀ + 2 - 2 * d₀) d₀) :
    ExistsPureQuantumMDS K hK (n₀ - ℓ) (n₀ + ℓ + 2 - 2 * d₀) (d₀ - ℓ) :=
  QuantumInformation.exists_isPureQuditQuantumMDS_propagation
    (by rw [card_fqSubfield hK]; exact one_lt_q_of_card_eq_sq hK) hd₀ hℓ h₀

end StabilizerConstruction

end Papers.arxiv_2609_09943
