module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PiRegular
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2601_02120.Defs
import Mathlib.Data.List.Pairwise
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Basic Results on Subtractive, Strongly Subtractive, VNR, and Arithmetic Semirings

This module formalizes the von Neumann regular finite-intersection claim of Remark 2.6 and
Section 3 (`Basic results`) of Sengupta, Goswami, Biswas, and Sardar, *On the Subtractive Ideal
Structure of
Commutative Semirings* (`arXiv:2601.02120` (v2)), building on `Semiring.IsLeftSubtractive` and
`Semiring.IsVonNeumannRegular` from `PaperLib.RingTheory.Artinian.PiRegular` and
`Submodule.IsStrong` from `PaperLib.Algebra.Semimodule.Subtractive`.

## Main declarations

* `Papers.arxiv_2601_02120.IsKSimpleSemiring`: `k`-ideal simple commutative semirings, together
  with the `1 + x * a = y * a` criterion, the absorbing-element criterion, semifields, genuine
  `CInfty X` (`C^∞(X)`) over any `[TopologicalSpace X]`, and non-simplicity of `ℕ`.
* `Papers.arxiv_2601_02120.IsStronglyKSemiring`,
  `Papers.arxiv_2601_02120.BoundedDistribLatticeSemiring`: strongly subtractive semirings
  (every ideal is `Submodule.IsStrong`), bridged to `Semiring.IsLeftSubtractive` via scoped
  instances, bounded distributive lattices viewed as commutative semirings, products of rings and
  subtractive semirings, and distributivity of the ideal lattice of a strongly subtractive
  semiring.
* `Papers.arxiv_2601_02120.IsKMaximal.isKPrime`,
  `Papers.arxiv_2601_02120.one_mem_subtractiveClosure_span_iff_forall_isKMaximal`,
  `Papers.arxiv_2601_02120.krull_isKPrime_of_maximal_disjoint`,
  `Papers.arxiv_2601_02120.exists_isKPrime_disjoint`: `k`-primeness of `k`-maximal ideals,
  characterization of elements outside all `k`-maximal ideals, and Krull's theorem for `k`-ideals.
* `Papers.arxiv_2601_02120.subtractiveClosure_inf_eq_of_isVonNeumannRegular`,
  `Papers.arxiv_2601_02120.subtractiveClosure_finsetInf_eq_of_isVonNeumannRegular`,
  `Papers.arxiv_2601_02120.isKPrime_iff_isKPrimary_of_isVonNeumannRegular`: distributivity
  of `k`-closure over binary and finite intersections and coincidence of `k`-prime and `k`-primary
  ideals in `Semiring.IsVonNeumannRegular` commutative semirings.
* `Papers.arxiv_2601_02120.IsIKSystem`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_iff_isIKSystem_compl`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_tfae`: `i_k`-systems and their correspondence
  with `k`-strongly irreducible ideals.
* `Papers.arxiv_2601_02120.IsArithmeticSemiring`,
  `Papers.arxiv_2601_02120.isArithmeticSemiring_iff_span_singleton`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_iff_isKIrreducible_of_isLeftSubtractive`,
  `Papers.arxiv_2601_02120.exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_iff_isKIrreducible_of_kClosure_dist`:
  arithmetic semirings, principal-ideal criterion, coincidence of `k`-strong irreducibility and
  `k`-irreducibility in arithmetic `k`-semirings (`v2` Theorem 3.14), sharpness of the
  `k`-semiring hypothesis, and general `k`-closure-distributivity criteria.

## Source correspondence

* `paper.tex:199-201` (Remark 2.6):
  `subtractiveClosure_inf_eq_of_isVonNeumannRegular`,
  `subtractiveClosure_finsetInf_eq_of_isVonNeumannRegular` (in von Neumann regular
  semirings, `k`-closure distributes over finite intersections).
* `paper.tex:306-316` (Example 3.1): `IsKSimpleSemiring`, `isKSimpleSemiring_of_add_mul_eq`,
  `isKSimpleSemiring_of_semifield`, `isKSimpleSemiring_of_one_add_absorbing`,
  `isKSimpleSemiring_of_absorbing_top`, `CInfty`, `isKSimpleSemiring_cInfty`,
  `exists_isKSimpleSemiring_with_nontrivial_ideal`, `not_isKSimpleSemiring_nat`.
* `paper.tex:318-336` (Definition 3.2, Example 3.3, Remark 3.4): `Semiring.IsLeftSubtractive`,
  `IsStronglyKSemiring`, `BoundedDistribLatticeSemiring`,
  `instIsStronglyKSemiringBoundedDistribLatticeSemiring`, `Ring.instIsLeftSubtractive`,
  `instIsLeftSubtractiveProd`, `isLeftSubtractive_prod_ring_boundedDistribLattice`,
  `not_isStronglyKSemiring_int`, `not_isLeftSubtractive_nat`,
  `exists_isCancelAdd_not_isLeftSubtractive`.
* `paper.tex:340-348` (Theorem 3.5 & Corollary):
  `ideal_inf_sup_eq_of_isStronglyKSemiring`, `distribLatticeIdealOfIsStronglyKSemiring`,
  `ideal_inf_sup_eq_boundedDistribLatticeSemiring`.
* `paper.tex:350-352` (Lemma 3.6): `IsKMaximal.isKPrime`.
* `paper.tex:358-364` (Proposition 3.7): `one_mem_subtractiveClosure_span_iff_forall_isKMaximal`.
* `paper.tex:372-374` (Proposition 3.8):
  `krull_isKPrime_of_maximal_disjoint`, `exists_isKPrime_disjoint`.
* `paper.tex:381-383` (Theorem 3.9): `Semiring.IsVonNeumannRegular`,
  `isKPrime_iff_isKPrimary_of_isVonNeumannRegular`.
* `paper.tex:392-403` (Definition 3.10 & Theorem 3.11): `IsIKSystem`,
  `isKStronglyIrreducible_iff_isIKSystem_compl`, `isKStronglyIrreducible_tfae`,
  `isKStronglyIrreducible_tfae_of_ne_top`, `not_isIKSystem_compl_top`,
  `top_satisfies_principal_cond_not_isKStronglyIrreducible_and_not_isIKSystem`.
* `paper.tex:418-431` (Definition 3.12 & Proposition 3.13): `IsArithmeticSemiring`,
  `isArithmeticSemiring_iff_sup_inf_left`, `isArithmeticSemiring_iff_span_singleton`,
  `IsStronglyKSemiring.isArithmeticSemiring`.
* `paper.tex:442-444` (Theorem 3.14; `v2` fixed Theorem 3.14 to require an arithmetic
  `k`-semiring): `isKStronglyIrreducible_iff_isKIrreducible_of_isLeftSubtractive`,
  `isKStronglyIrreducible_iff_isKIrreducible_of_isStronglyKSemiring`,
  `isKStronglyIrreducible_iff_isKIrreducible_of_kClosure_dist`,
  `isKStronglyIrreducible_iff_isKIrreducible_of_isArithmeticSemiring`, and sharpness of the
  `k`-semiring hypothesis via
  `exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible` and
  `exists_isArithmeticSemiring_chain_above_not_isKStronglyIrreducible`.
-/

public section

namespace Papers.arxiv_2601_02120

/-! ### Section 3.1: `k`-Ideal Simple Semirings -/

section KSimpleSemirings

/-- A commutative semiring `S` is `k`-ideal simple if its only subtractive ideals are `⊥` and
`⊤`. -/
def IsKSimpleSemiring (S : Type*) [CommSemiring S] : Prop :=
  ∀ I : Ideal S, I.IsSubtractive → I = ⊥ ∨ I = ⊤

theorem isKSimpleSemiring_def (S : Type*) [CommSemiring S] :
    IsKSimpleSemiring S = ∀ I : Ideal S, I.IsSubtractive → I = ⊥ ∨ I = ⊤ :=
  (rfl)

section

variable {S : Type*} [CommSemiring S]

@[simp, grind =]
theorem isKSimpleSemiring_iff :
    IsKSimpleSemiring S ↔ ∀ I : Ideal S, I.IsSubtractive → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- Sen–Adhikari criterion: if every nonzero element `a : S` satisfies `1 + x * a = y * a` for
some `x, y : S`, then `S` is `k`-ideal simple. -/
theorem isKSimpleSemiring_of_add_mul_eq
    (h : ∀ a : S, a ≠ 0 → ∃ x y : S, 1 + x * a = y * a) :
    IsKSimpleSemiring S := by
  rw [isKSimpleSemiring_iff]
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ a ∈ I, a ≠ 0 := by
      by_contra! hall
      exact hbot (le_antisymm (fun a ha ↦ (Submodule.mem_bot S).mpr (hall a ha)) bot_le)
    obtain ⟨a, haI, ha0⟩ := hex
    obtain ⟨x, y, hxy⟩ := h a ha0
    have hya : y * a ∈ I := I.mul_mem_left y haI
    have hxa : x * a ∈ I := I.mul_mem_left x haI
    have h1 : (1 : S) ∈ I :=
      hI.mem_of_add_mem (hxy.symm ▸ hya) hxa
    exact (Ideal.eq_top_iff_one I).mpr h1

/-- Every semifield is `k`-ideal simple. -/
theorem isKSimpleSemiring_of_semifield (K : Type*) [Semifield K] :
    IsKSimpleSemiring K := by
  refine isKSimpleSemiring_of_add_mul_eq fun a ha ↦ ⟨0, a⁻¹, ?_⟩
  rw [zero_mul, add_zero, inv_mul_cancel₀ ha]

/-- Absorbing-ideal criterion for `k`-ideal simplicity: if `S` possesses an element `infEl` such
that `1 + infEl = infEl` and `infEl` belongs to every nonzero ideal of `S`, then `S` is `k`-ideal
simple. -/
theorem isKSimpleSemiring_of_one_add_absorbing
    (h : ∃ infEl : S, 1 + infEl = infEl ∧ ∀ I : Ideal S, I ≠ ⊥ → infEl ∈ I) :
    IsKSimpleSemiring S := by
  obtain ⟨infEl, hadd, hmem⟩ := h
  rw [isKSimpleSemiring_iff]
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hinf : infEl ∈ I := hmem I hbot
    have h1 : (1 : S) ∈ I := hI.mem_of_add_mem (hadd.symm ▸ hinf) hinf
    exact (Ideal.eq_top_iff_one I).mpr h1

/-- If `infEl : S` absorbs every nonzero element multiplicatively (`a * infEl = infEl` for all
`a ≠ 0`), then `infEl` belongs to every nonzero ideal of `S`. -/
theorem mem_ideal_of_ne_bot_of_mul_absorbing {infEl : S}
    (hmul : ∀ a : S, a ≠ 0 → a * infEl = infEl) {I : Ideal S} (hI : I ≠ ⊥) :
    infEl ∈ I := by
  have hex : ∃ a ∈ I, a ≠ 0 := by
    by_contra! hall
    exact hI (le_antisymm (fun a ha ↦ (Submodule.mem_bot S).mpr (hall a ha)) bot_le)
  obtain ⟨a, haI, ha0⟩ := hex
  rw [← hmul a ha0, mul_comm]
  exact I.mul_mem_left infEl haI

/-- Multiplicatively absorbing top criterion: if `1 + infEl = infEl` and `a * infEl = infEl` for
every nonzero `a : S`, then `S` is `k`-ideal simple. -/
theorem isKSimpleSemiring_of_absorbing_top
    (h : ∃ infEl : S, 1 + infEl = infEl ∧ ∀ a : S, a ≠ 0 → a * infEl = infEl) :
    IsKSimpleSemiring S := by
  obtain ⟨infEl, hadd, hmul⟩ := h
  exact isKSimpleSemiring_of_one_add_absorbing
    ⟨infEl, hadd, fun _ hI ↦ mem_ideal_of_ne_bot_of_mul_absorbing hmul hI⟩

section CInftySection

open scoped ENNReal

/-- Carrier for Example 3.1(2) (`paper.tex:314`): the semiring
`C^∞(X) = {f : X → (0, ∞] | f is continuous} ∪ {0}` of continuous `(0, ∞]`-valued functions on a
topological space `X` together with the constant zero function, under pointwise addition and
pointwise multiplication. -/
@[ext]
structure CInfty (X : Type*) [TopologicalSpace X] where
  /-- Underlying continuous `ℝ≥0∞`-valued function on `X`. -/
  toFun : C(X, ℝ≥0∞)
  /-- Dichotomy: either everywhere zero or strictly positive everywhere. -/
  zero_or_pos : (∀ x : X, toFun x = 0) ∨ ∀ x : X, 0 < toFun x

section CInftyInstances

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise zero element `0` of `CInfty X`. -/
instance instZeroCInfty : Zero (CInfty X) :=
  ⟨⟨ContinuousMap.const X 0, Or.inl fun _ ↦ rfl⟩⟩

/-- Pointwise multiplicative identity `1` of `CInfty X`. -/
instance instOneCInfty : One (CInfty X) :=
  ⟨⟨ContinuousMap.const X 1, Or.inr fun _ ↦ zero_lt_one⟩⟩

/-- Constant `∞` element of `CInfty X`. -/
@[expose]
def cInftyTop : CInfty X :=
  ⟨ContinuousMap.const X ∞, Or.inr fun _ ↦ ENNReal.zero_lt_top⟩

@[simp]
theorem CInfty.toFun_zero (x : X) : (0 : CInfty X).toFun x = 0 :=
  rfl

@[simp]
theorem CInfty.toFun_one (x : X) : (1 : CInfty X).toFun x = 1 :=
  rfl

@[simp]
theorem CInfty.toFun_cInftyTop (x : X) : (cInftyTop : CInfty X).toFun x = ∞ :=
  rfl

theorem CInfty.toFun_add_dichotomy (f g : CInfty X) :
    (∀ x : X, f.toFun x + g.toFun x = 0) ∨ ∀ x : X, 0 < f.toFun x + g.toFun x := by
  rcases f.zero_or_pos with hf0 | hfpos
  · rcases g.zero_or_pos with hg0 | hgpos
    · exact Or.inl fun x ↦ by rw [hf0 x, hg0 x, zero_add]
    · exact Or.inr fun x ↦ by simpa [hf0 x] using hgpos x
  · exact Or.inr fun x ↦ add_pos_of_pos_of_nonneg (hfpos x) bot_le

/-- Pointwise addition on `CInfty X`. -/
instance instAddCInfty : Add (CInfty X) where
  add f g :=
    ⟨⟨fun x ↦ f.toFun x + g.toFun x, f.toFun.continuous.add g.toFun.continuous⟩,
      CInfty.toFun_add_dichotomy f g⟩

@[simp]
theorem CInfty.toFun_add (f g : CInfty X) (x : X) :
    (f + g).toFun x = f.toFun x + g.toFun x :=
  rfl

theorem CInfty.toFun_mul_continuous (f g : CInfty X) :
    Continuous fun x : X ↦ f.toFun x * g.toFun x := by
  rcases f.zero_or_pos with hf0 | hfpos
  · convert continuous_const (y := (0 : ℝ≥0∞)) using 1
    ext x
    simp [hf0 x]
  · rcases g.zero_or_pos with hg0 | hgpos
    · convert continuous_const (y := (0 : ℝ≥0∞)) using 1
      ext x
      simp [hg0 x]
    · exact f.toFun.continuous.ennreal_mul g.toFun.continuous
        (fun x ↦ Or.inl (hfpos x).ne') (fun x ↦ Or.inl (hgpos x).ne')

theorem CInfty.toFun_mul_dichotomy (f g : CInfty X) :
    (∀ x : X, f.toFun x * g.toFun x = 0) ∨ ∀ x : X, 0 < f.toFun x * g.toFun x := by
  rcases f.zero_or_pos with hf0 | hfpos
  · exact Or.inl fun x ↦ by simp [hf0 x]
  · rcases g.zero_or_pos with hg0 | hgpos
    · exact Or.inl fun x ↦ by simp [hg0 x]
    · exact Or.inr fun x ↦ ENNReal.mul_pos (hfpos x).ne' (hgpos x).ne'

/-- Pointwise multiplication on `CInfty X`. -/
noncomputable instance instMulCInfty : Mul (CInfty X) where
  mul f g :=
    ⟨⟨fun x ↦ f.toFun x * g.toFun x, CInfty.toFun_mul_continuous f g⟩,
      CInfty.toFun_mul_dichotomy f g⟩

@[simp]
theorem CInfty.toFun_mul (f g : CInfty X) (x : X) :
    (f * g).toFun x = f.toFun x * g.toFun x :=
  rfl

theorem CInfty.eq_iff (f g : CInfty X) : f = g ↔ ∀ x : X, f.toFun x = g.toFun x :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ CInfty.ext (ContinuousMap.ext h)⟩

/-- Commutative semiring structure on `CInfty X` under pointwise addition and multiplication. -/
noncomputable instance instCommSemiringCInfty : CommSemiring (CInfty X) where
  add := (· + ·)
  add_assoc _ _ _ := (CInfty.eq_iff _ _).mpr fun _ ↦ add_assoc _ _ _
  zero := 0
  zero_add _ := (CInfty.eq_iff _ _).mpr fun _ ↦ zero_add _
  add_zero _ := (CInfty.eq_iff _ _).mpr fun _ ↦ add_zero _
  nsmul := nsmulRec
  add_comm _ _ := (CInfty.eq_iff _ _).mpr fun _ ↦ add_comm _ _
  mul := (· * ·)
  left_distrib _ _ _ := (CInfty.eq_iff _ _).mpr fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := (CInfty.eq_iff _ _).mpr fun _ ↦ right_distrib _ _ _
  zero_mul _ := (CInfty.eq_iff _ _).mpr fun _ ↦ zero_mul _
  mul_zero _ := (CInfty.eq_iff _ _).mpr fun _ ↦ mul_zero _
  mul_assoc _ _ _ := (CInfty.eq_iff _ _).mpr fun _ ↦ mul_assoc _ _ _
  one := 1
  one_mul _ := (CInfty.eq_iff _ _).mpr fun _ ↦ one_mul _
  mul_one _ := (CInfty.eq_iff _ _).mpr fun _ ↦ mul_one _
  npow := npowRec
  mul_comm _ _ := (CInfty.eq_iff _ _).mpr fun _ ↦ mul_comm _ _

end CInftyInstances

/-- Example 3.1(2) (`paper.tex:314`): for every topological space `X`, `CInfty X` is `k`-ideal
simple. -/
theorem isKSimpleSemiring_cInfty (X : Type*) [TopologicalSpace X] :
    IsKSimpleSemiring (CInfty X) := by
  refine isKSimpleSemiring_of_absorbing_top ⟨cInftyTop, ?_, fun a ha ↦ ?_⟩
  · exact (CInfty.eq_iff _ _).mpr fun x ↦ by simp
  · rcases a.zero_or_pos with ha0 | hapos
    · exact False.elim (ha ((CInfty.eq_iff a 0).mpr fun x ↦ by simp [ha0 x]))
    · exact (CInfty.eq_iff _ _).mpr fun x ↦ by simp [ENNReal.mul_top (hapos x).ne']

/-- For any nonempty topological space `X`, `Ideal.span {cInftyTop}` is a proper nonzero
(non-subtractive) ideal of `CInfty X`. -/
theorem span_cInftyTop_ne_bot_and_ne_top (X : Type*) [TopologicalSpace X] [Nonempty X] :
    Ideal.span ({(cInftyTop : CInfty X)} : Set (CInfty X)) ≠ ⊥ ∧
      Ideal.span ({(cInftyTop : CInfty X)} : Set (CInfty X)) ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  constructor
  · intro hbot
    have hmem : (cInftyTop : CInfty X) ∈ Ideal.span ({(cInftyTop : CInfty X)} : Set (CInfty X)) :=
      Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have hval := congrArg (fun f : CInfty X ↦ f.toFun x₀) hmem
    simp at hval
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hval := congrArg (fun f : CInfty X ↦ f.toFun x₀) hc
    simp only [CInfty.toFun_one, CInfty.toFun_mul, CInfty.toFun_cInftyTop] at hval
    rcases c.zero_or_pos with hc0 | hcpos
    · have hc0' := hc0 x₀
      simp [hc0'] at hval
    · have htop : ∞ * c.toFun x₀ = ∞ := ENNReal.top_mul (hcpos x₀).ne'
      rw [htop] at hval
      exact absurd hval.symm (by simp)

end CInftySection

/-- Non-vacuity witness: `CInfty ℝ` is a `k`-ideal simple commutative semiring admitting a proper
nonzero (non-subtractive) ideal `Ideal.span {cInftyTop}`. -/
theorem exists_isKSimpleSemiring_with_nontrivial_ideal :
    ∃ (S : Type) (_ : CommSemiring S),
      IsKSimpleSemiring S ∧ ∃ I : Ideal S, I ≠ ⊥ ∧ I ≠ ⊤ :=
  ⟨CInfty ℝ, instCommSemiringCInfty, isKSimpleSemiring_cInfty ℝ,
    Ideal.span ({(cInftyTop : CInfty ℝ)} : Set (CInfty ℝ)),
    span_cInftyTop_ne_bot_and_ne_top ℝ⟩

/-- Negative witness: `ℕ` is not `k`-ideal simple since `2ℕ` is a proper nonzero subtractive
ideal. -/
theorem not_isKSimpleSemiring_nat : ¬ IsKSimpleSemiring ℕ := by
  rw [isKSimpleSemiring_iff]
  intro h
  rcases h (Ideal.span ({2} : Set ℕ)) inferInstance with hbot | htop
  · have h2 : (2 : ℕ) ∈ Ideal.span ({2} : Set ℕ) := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at h2
    omega
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    omega

end

end KSimpleSemirings

/-! ### Section 3.2: Subtractive and Strongly Subtractive Semirings -/

section SubtractiveSemirings

/-- In a left subtractive commutative semiring, every ideal is subtractive. -/
scoped instance instIsSubtractiveOfIsLeftSubtractive {S : Type*} [CommSemiring S]
    [Semiring.IsLeftSubtractive S] (I : Ideal S) : I.IsSubtractive :=
  Semiring.IsLeftSubtractive.isSubtractive I

/-- A commutative semiring `S` is a strongly `k`-semiring (strongly subtractive semiring) if every
ideal of `S` is strong (`Submodule.IsStrong`). -/
class IsStronglyKSemiring (S : Type*) [CommSemiring S] : Prop where
  /-- Every ideal of `S` is strong. -/
  isStrong : ∀ I : Ideal S, I.IsStrong

@[simp, grind =]
theorem isStronglyKSemiring_iff {S : Type*} [CommSemiring S] :
    IsStronglyKSemiring S ↔ ∀ I : Ideal S, I.IsStrong :=
  ⟨fun h ↦ h.isStrong, fun h ↦ ⟨h⟩⟩

/-- Every strongly `k`-semiring is left subtractive (`Semiring.IsLeftSubtractive`). -/
scoped instance instIsLeftSubtractiveOfIsStronglyKSemiring (S : Type*) [CommSemiring S]
    [IsStronglyKSemiring S] : Semiring.IsLeftSubtractive S :=
  ⟨fun I ↦ Submodule.isSubtractive_ideal_iff.mp (IsStronglyKSemiring.isStrong I).isSubtractive⟩

theorem IsStronglyKSemiring.toIsLeftSubtractive {S : Type*} [CommSemiring S]
    (h : IsStronglyKSemiring S) : Semiring.IsLeftSubtractive S :=
  @instIsLeftSubtractiveOfIsStronglyKSemiring S _ h

/-- Any commutative semiring satisfying the absorption identity `a * (a + b) = a` is a strongly
`k`-semiring. -/
theorem isStronglyKSemiring_of_mul_add_self {S : Type*} [CommSemiring S]
    (habs : ∀ a b : S, a * (a + b) = a) :
    IsStronglyKSemiring S where
  isStrong I := Submodule.isStrong_iff.mpr fun a b hab ↦
    ⟨habs a b ▸ I.mul_mem_left a hab,
      habs b a ▸ I.mul_mem_left b (add_comm a b ▸ hab)⟩

/-- A bounded distributive lattice `(L, ⊔, ⊓, ⊥, ⊤)` viewed as a commutative semiring with
addition `⊔`, multiplication `⊓`, zero `⊥`, and one `⊤`. Kept local because upstream
`PaperLib.Algebra.Semiring.Provenance` currently fails to build via
`PaperLib.Algebra.Tropical.Semiring`. -/
@[ext]
structure BoundedDistribLatticeSemiring (L : Type*) where
  /-- Wrap an element of `L` in `BoundedDistribLatticeSemiring L`. -/
  ofLattice ::
  /-- Underlying element of `L`. -/
  toLattice : L
  deriving DecidableEq

section LatticeSemiringInstances

section ZeroOneOps

variable {L : Type*} [LE L] [Bot L] [Top L]

instance instZeroBoundedDistribLatticeSemiring : Zero (BoundedDistribLatticeSemiring L) :=
  ⟨⟨⊥⟩⟩

instance instOneBoundedDistribLatticeSemiring : One (BoundedDistribLatticeSemiring L) :=
  ⟨⟨⊤⟩⟩

omit [LE L] [Top L] in
@[simp]
theorem BoundedDistribLatticeSemiring.toLattice_zero :
    (0 : BoundedDistribLatticeSemiring L).toLattice = ⊥ :=
  (rfl)

omit [LE L] [Bot L] in
@[simp]
theorem BoundedDistribLatticeSemiring.toLattice_one :
    (1 : BoundedDistribLatticeSemiring L).toLattice = ⊤ :=
  (rfl)

end ZeroOneOps

section LatticeOps

variable {L : Type*} [DistribLattice L]

instance instAddBoundedDistribLatticeSemiring : Add (BoundedDistribLatticeSemiring L) :=
  ⟨fun a b ↦ ⟨a.toLattice ⊔ b.toLattice⟩⟩

instance instMulBoundedDistribLatticeSemiring : Mul (BoundedDistribLatticeSemiring L) :=
  ⟨fun a b ↦ ⟨a.toLattice ⊓ b.toLattice⟩⟩

@[simp]
theorem BoundedDistribLatticeSemiring.toLattice_add (a b : BoundedDistribLatticeSemiring L) :
    (a + b).toLattice = a.toLattice ⊔ b.toLattice :=
  (rfl)

@[simp]
theorem BoundedDistribLatticeSemiring.toLattice_mul (a b : BoundedDistribLatticeSemiring L) :
    (a * b).toLattice = a.toLattice ⊓ b.toLattice :=
  (rfl)

end LatticeOps

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

instance instCommSemiringBoundedDistribLatticeSemiring :
    CommSemiring (BoundedDistribLatticeSemiring L) where
  add := (· + ·)
  add_assoc a b c :=
    BoundedDistribLatticeSemiring.ext (sup_assoc a.toLattice b.toLattice c.toLattice)
  zero := 0
  zero_add a := BoundedDistribLatticeSemiring.ext (bot_sup_eq a.toLattice)
  add_zero a := BoundedDistribLatticeSemiring.ext (sup_bot_eq a.toLattice)
  nsmul := nsmulRec
  add_comm a b := BoundedDistribLatticeSemiring.ext (sup_comm a.toLattice b.toLattice)
  mul := (· * ·)
  left_distrib a b c := BoundedDistribLatticeSemiring.ext
    (inf_sup_left a.toLattice b.toLattice c.toLattice)
  right_distrib a b c := BoundedDistribLatticeSemiring.ext
    (inf_sup_right a.toLattice b.toLattice c.toLattice)
  zero_mul a := BoundedDistribLatticeSemiring.ext (bot_inf_eq a.toLattice)
  mul_zero a := BoundedDistribLatticeSemiring.ext (inf_bot_eq a.toLattice)
  mul_assoc a b c :=
    BoundedDistribLatticeSemiring.ext (inf_assoc a.toLattice b.toLattice c.toLattice)
  one := 1
  one_mul a := BoundedDistribLatticeSemiring.ext (top_inf_eq a.toLattice)
  mul_one a := BoundedDistribLatticeSemiring.ext (inf_top_eq a.toLattice)
  npow := npowRec
  mul_comm a b := BoundedDistribLatticeSemiring.ext (inf_comm a.toLattice b.toLattice)

instance instIdemCommSemiringBoundedDistribLatticeSemiring :
    IdemCommSemiring (BoundedDistribLatticeSemiring L) where
  toSemiring := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).toSemiring
  mul_comm := instCommSemiringBoundedDistribLatticeSemiring.mul_comm
  le := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).le
  le_refl := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).le_refl
  le_trans := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).le_trans
  le_antisymm := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).le_antisymm
  sup := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).sup
  le_sup_left := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).le_sup_left
  le_sup_right := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).le_sup_right
  sup_le := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).sup_le
  bot := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).bot
  bot_le := (IdemSemiring.ofSemiring fun a ↦
    BoundedDistribLatticeSemiring.ext (sup_idem (a := a.toLattice))).bot_le

/-- Every bounded distributive lattice viewed as a semiring is a strongly `k`-semiring. -/
instance instIsStronglyKSemiringBoundedDistribLatticeSemiring :
    IsStronglyKSemiring (BoundedDistribLatticeSemiring L) :=
  isStronglyKSemiring_of_mul_add_self fun a b ↦
    BoundedDistribLatticeSemiring.ext (inf_sup_self (a := a.toLattice) (b := b.toLattice))

end LatticeSemiringInstances

/-- The product of two left subtractive commutative semirings is left subtractive. -/
scoped instance instIsLeftSubtractiveProd (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Semiring.IsLeftSubtractive R] [Semiring.IsLeftSubtractive S] :
    Semiring.IsLeftSubtractive (R × S) where
  isSubtractive I := by
    rw [Ideal.ideal_prod_eq I]
    change ((Ideal.map (RingHom.fst R S) I).comap (RingHom.fst R S) ⊓
      (Ideal.map (RingHom.snd R S) I).comap (RingHom.snd R S)).IsSubtractive
    infer_instance

/-- The product of any commutative ring and any bounded distributive lattice (viewed as a
semiring) is left subtractive (`k`-semiring). -/
theorem isLeftSubtractive_prod_ring_boundedDistribLattice (R L : Type*) [CommRing R]
    [DistribLattice L] [BoundedOrder L] :
    Semiring.IsLeftSubtractive (R × BoundedDistribLatticeSemiring L) :=
  inferInstance

/-- `ℤ` is left subtractive (`k`-semiring) but not a strongly `k`-semiring since
`1 + (-1) ∈ ⊥` while `1 ∉ ⊥`. -/
theorem not_isStronglyKSemiring_int : ¬ IsStronglyKSemiring ℤ := by
  rw [isStronglyKSemiring_iff]
  intro h
  have h0 : (1 : ℤ) + (-1) ∈ (⊥ : Ideal ℤ) := by simp
  have h1 : (1 : ℤ) ∈ (⊥ : Ideal ℤ) := (Submodule.isStrong_iff.mp (h ⊥) h0).1
  simp at h1

/-- `ℕ` is not left subtractive (`k`-semiring) since `Ideal.span {2, 3}` is not subtractive. -/
theorem not_isLeftSubtractive_nat : ¬ Semiring.IsLeftSubtractive ℕ :=
  Semiring.not_isLeftSubtractive_nat

/-- There exists an additively cancellative commutative semiring that is not left subtractive. -/
theorem exists_isCancelAdd_not_isLeftSubtractive :
    ∃ (S : Type) (_ : CommSemiring S), IsCancelAdd S ∧ ¬ Semiring.IsLeftSubtractive S :=
  ⟨ℕ, inferInstance, inferInstance, not_isLeftSubtractive_nat⟩

/-- In a strongly subtractive semiring, the lattice of all ideals satisfies the distributive law
`I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)`. -/
theorem ideal_inf_sup_eq_of_isStronglyKSemiring {S : Type*} [CommSemiring S]
    [IsStronglyKSemiring S] (I J K : Ideal S) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  refine le_antisymm ?_ (sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
    (le_inf inf_le_left (inf_le_right.trans le_sup_right)))
  rintro a ⟨haI, haJK⟩
  rw [SetLike.mem_coe, Submodule.mem_sup] at haJK
  obtain ⟨x, hxJ, y, hyK, rfl⟩ := haJK
  have hxy : x ∈ I ∧ y ∈ I :=
    Submodule.isStrong_iff.mp (IsStronglyKSemiring.isStrong I) haI
  exact Submodule.add_mem_sup ⟨hxy.1, hxJ⟩ ⟨hxy.2, hyK⟩

/-- Bundled distributive lattice structure on `Ideal S` for any strongly subtractive commutative
semiring `S`. -/
abbrev distribLatticeIdealOfIsStronglyKSemiring (S : Type*) [CommSemiring S]
    [IsStronglyKSemiring S] : DistribLattice (Ideal S) :=
  DistribLattice.ofInfSupLe fun I J K ↦ (ideal_inf_sup_eq_of_isStronglyKSemiring I J K).le

/-- Corollary: the ideal lattice of any bounded distributive lattice (viewed as a commutative
semiring) is distributive. -/
theorem ideal_inf_sup_eq_boundedDistribLatticeSemiring {L : Type*} [DistribLattice L]
    [BoundedOrder L] (I J K : Ideal (BoundedDistribLatticeSemiring L)) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  ideal_inf_sup_eq_of_isStronglyKSemiring I J K

end SubtractiveSemirings

/-! ### Section 3.3: `k`-Maximal Ideals and Subtractive Krull Theorem -/

section MaximalAndKrull

variable {S : Type*} [CommSemiring S]

/-- Every `k`-maximal ideal of a commutative semiring is `k`-prime. -/
theorem IsKMaximal.isKPrime {M : Ideal S} (hM : IsKMaximal M) : IsKPrime M := by
  obtain ⟨hsub, hne, hmax⟩ := isKMaximal_iff.mp hM
  rw [isKPrime_iff]
  refine ⟨hsub, hne, fun {a b} hab ↦ ?_⟩
  by_cases ha : a ∈ M
  · exact Or.inl ha
  · right
    let J := (M ⊔ Ideal.span ({a} : Set S)).subtractiveClosure
    have hMJ : M ≤ J := le_sup_left.trans Ideal.le_subtractiveClosure
    rcases hmax inferInstance hMJ with hJM | hJtop
    · exfalso
      have haJ : a ∈ J :=
        Ideal.le_subtractiveClosure (le_sup_right (a := M) (Ideal.subset_span rfl))
      exact ha (hJM ▸ haJ)
    · have h1 : (1 : S) ∈ J := hJtop ▸ Submodule.mem_top
      obtain ⟨u, hu, h1u⟩ := Ideal.mem_subtractiveClosure_iff.mp h1
      rw [Submodule.mem_sup] at hu h1u
      obtain ⟨m₁, hm₁, r₁, hr₁, rfl⟩ := hu
      obtain ⟨m₂, hm₂, r₂, hr₂, heq⟩ := h1u
      rw [Ideal.mem_span_singleton] at hr₁ hr₂
      obtain ⟨x₁, rfl⟩ := hr₁
      obtain ⟨x₂, rfl⟩ := hr₂
      have hmul : b + (b * m₁ + x₁ * (a * b)) ∈ M := by
        have hcalc : b + (b * m₁ + x₁ * (a * b)) = (1 + (m₁ + a * x₁)) * b := by ring
        rw [hcalc, ← heq]
        have hcalc2 : (m₂ + a * x₂) * b = b * m₂ + x₂ * (a * b) := by ring
        rw [hcalc2]
        exact M.add_mem (M.mul_mem_left b hm₂) (M.mul_mem_left x₂ hab)
      exact Ideal.mem_of_add_mem_right hmul
        (M.add_mem (M.mul_mem_left b hm₁) (M.mul_mem_left x₁ hab))

/-- For any element `x : S`, `1` lies in the subtractive closure of `Ideal.span {x}` if and only
if `x` belongs to no `k`-maximal ideal of `S`. -/
theorem one_mem_subtractiveClosure_span_iff_forall_isKMaximal {x : S} :
    (1 : S) ∈ (Ideal.span ({x} : Set S)).subtractiveClosure ↔
      ∀ M : Ideal S, IsKMaximal M → x ∉ M := by
  constructor
  · intro h1 M hM hxM
    obtain ⟨hsub, hne, _⟩ := isKMaximal_iff.mp hM
    have hle : (Ideal.span ({x} : Set S)).subtractiveClosure ≤ M :=
      Ideal.subtractiveClosure_minimal ((Ideal.span_singleton_le_iff_mem M).mpr hxM) hsub
    exact hne ((Ideal.eq_top_iff_one M).mpr (hle h1))
  · intro hall
    by_contra h1
    have hne : (Ideal.span ({x} : Set S)).subtractiveClosure ≠ ⊤ :=
      fun htop ↦ h1 (htop ▸ Submodule.mem_top)
    obtain ⟨M, hle, hM⟩ := exists_le_isKMaximal hne
    exact hall M hM (hle (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))

/-- Subtractive analogue of Krull's theorem: any subtractive ideal maximal among subtractive
ideals disjoint from a multiplicatively closed submonoid `T` is `k`-prime. -/
theorem krull_isKPrime_of_maximal_disjoint {T : Submonoid S} {I : Ideal S}
    (hI : Maximal (fun J : Ideal S ↦ J.IsSubtractive ∧ Disjoint (J : Set S) (T : Set S)) I) :
    IsKPrime I :=
  isKPrime_of_maximal_disjoint hI

/-- Subtractive Krull existence theorem: every subtractive ideal `I` disjoint from a
multiplicatively closed submonoid `T` is contained in a `k`-prime ideal disjoint from `T`. -/
theorem exists_isKPrime_disjoint {T : Submonoid S} {I : Ideal S} [I.IsSubtractive]
    (hIT : Disjoint (I : Set S) (T : Set S)) :
    ∃ P : Ideal S, I ≤ P ∧ IsKPrime P ∧ Disjoint (P : Set S) (T : Set S) := by
  obtain ⟨P, hIP, hmax⟩ := exists_maximal_isSubtractive_disjoint hIT
  exact ⟨P, hIP, krull_isKPrime_of_maximal_disjoint hmax, hmax.prop.2⟩

end MaximalAndKrull

/-! ### Section 3.4: Von Neumann Regular Semirings -/

section VonNeumannRegular

section

variable {S : Type*} [CommSemiring S]

/-- Every bounded distributive lattice viewed as a commutative semiring is von Neumann regular. -/
theorem isVonNeumannRegular_boundedDistribLatticeSemiring (L : Type*)
    [DistribLattice L] [BoundedOrder L] :
    Semiring.IsVonNeumannRegular (BoundedDistribLatticeSemiring L) := by
  rw [Semiring.isVonNeumannRegular_iff]
  intro a
  refine ⟨1, BoundedDistribLatticeSemiring.ext ?_⟩
  rw [mul_one, BoundedDistribLatticeSemiring.toLattice_mul, inf_idem]

/-- `ℕ` is not von Neumann regular since `2 * x * 2 ≠ 2` for every `x : ℕ`. -/
theorem not_isVonNeumannRegular_nat : ¬ Semiring.IsVonNeumannRegular ℕ := by
  rw [Semiring.isVonNeumannRegular_iff]
  intro h
  obtain ⟨x, hx⟩ := h 2
  have h4 : 4 * x = 2 := by
    calc 4 * x = 2 * x * 2 := by ring
      _ = 2 := hx
  omega

/-- In a von Neumann regular commutative semiring, if `b ^ n` lies in a proper ideal `I`, then
`b ∈ I`. -/
theorem mem_of_pow_mem_of_isVonNeumannRegular (hS : Semiring.IsVonNeumannRegular S)
    {I : Ideal S} (hne : I ≠ ⊤) {b : S} :
    ∀ {n : ℕ}, b ^ n ∈ I → b ∈ I := by
  obtain ⟨x, hx⟩ := Semiring.isVonNeumannRegular_iff.mp hS b
  have hx' : b = b ^ 2 * x := by
    calc b = b * x * b := hx.symm
      _ = b ^ 2 * x := by ring
  have hsucc : ∀ k : ℕ, b ^ (k + 1) ∈ I → b ∈ I := by
    intro k
    induction k with
    | zero =>
      intro hb
      simpa using hb
    | succ k ih =>
      intro hb
      apply ih
      have hpow : b ^ (k + 1) = b ^ (k + 2) * x := by
        calc b ^ (k + 1)
            = b ^ k * b := pow_succ b k
          _ = b ^ k * (b ^ 2 * x) := by rw [← hx']
          _ = b ^ (k + 2) * x := by ring
      rw [hpow]
      exact I.mul_mem_right x hb
  rintro (_ | k) hb
  · exfalso
    rw [pow_zero] at hb
    exact hne ((Ideal.eq_top_iff_one I).mpr hb)
  · exact hsucc k hb

/-- In a von Neumann regular commutative semiring, an ideal is `k`-prime if and only if it is
`k`-primary. -/
theorem isKPrime_iff_isKPrimary_of_isVonNeumannRegular
    (hS : Semiring.IsVonNeumannRegular S) (I : Ideal S) :
    IsKPrime I ↔ IsKPrimary I := by
  refine ⟨IsKPrime.isKPrimary, fun hI ↦ ?_⟩
  obtain ⟨hsub, hprim⟩ := isKPrimary_iff.mp hI
  rw [Ideal.isPrimary_iff] at hprim
  obtain ⟨hne, hmul⟩ := hprim
  rw [isKPrime_iff]
  refine ⟨hsub, hne, fun {a b} hab ↦ ?_⟩
  rcases hmul hab with ha | ⟨n, hbn⟩
  · exact Or.inl ha
  · exact Or.inr (mem_of_pow_mem_of_isVonNeumannRegular hS hne hbn)

/-- Remark 2.6 (`paper.tex:199-201`): in a von Neumann regular commutative
semiring, `k`-closure distributes over binary intersections of ideals:
`C_k(I ⊓ J) = C_k(I) ⊓ C_k(J)`. -/
theorem subtractiveClosure_inf_eq_of_isVonNeumannRegular
    (hS : Semiring.IsVonNeumannRegular S) (I J : Ideal S) :
    (I ⊓ J).subtractiveClosure = I.subtractiveClosure ⊓ J.subtractiveClosure := by
  refine le_antisymm
    (le_inf (Ideal.subtractiveClosure_mono inf_le_left)
      (Ideal.subtractiveClosure_mono inf_le_right))
    fun c hc ↦ ?_
  rw [Submodule.mem_inf, Ideal.mem_subtractiveClosure_iff, Ideal.mem_subtractiveClosure_iff] at hc
  obtain ⟨⟨i₁, hi₁, hci₁⟩, ⟨j₁, hj₁, hcj₁⟩⟩ := hc
  have hij : i₁ * j₁ ∈ I ⊓ J :=
    ⟨I.mul_mem_right j₁ hi₁, J.mul_mem_left i₁ hj₁⟩
  have hcj₁_sum : c * j₁ + i₁ * j₁ ∈ I ⊓ J := by
    rw [← add_mul]
    exact ⟨I.mul_mem_right j₁ hci₁, J.mul_mem_left (c + i₁) hj₁⟩
  have hci₁_sum : c * i₁ + i₁ * j₁ ∈ I ⊓ J := by
    have hcalc : c * i₁ + i₁ * j₁ = i₁ * (c + j₁) := by ring
    rw [hcalc]
    exact ⟨I.mul_mem_right (c + j₁) hi₁, J.mul_mem_left i₁ hcj₁⟩
  have hprod : (c + i₁) * (c + j₁) ∈ I ⊓ J :=
    ⟨I.mul_mem_right (c + j₁) hci₁, J.mul_mem_left (c + i₁) hcj₁⟩
  have hcj₁_cl : c * j₁ ∈ (I ⊓ J).subtractiveClosure :=
    Ideal.mem_subtractiveClosure_iff.mpr ⟨i₁ * j₁, hij, hcj₁_sum⟩
  have hci₁_cl : c * i₁ ∈ (I ⊓ J).subtractiveClosure :=
    Ideal.mem_subtractiveClosure_iff.mpr ⟨i₁ * j₁, hij, hci₁_sum⟩
  have hij_cl : i₁ * j₁ ∈ (I ⊓ J).subtractiveClosure :=
    Ideal.le_subtractiveClosure hij
  have hc2_sum : c ^ 2 + (c * j₁ + c * i₁ + i₁ * j₁) ∈ (I ⊓ J).subtractiveClosure := by
    have hcalc : c ^ 2 + (c * j₁ + c * i₁ + i₁ * j₁) = (c + i₁) * (c + j₁) := by ring
    rw [hcalc]
    exact Ideal.le_subtractiveClosure hprod
  have hc2 : c ^ 2 ∈ (I ⊓ J).subtractiveClosure :=
    Ideal.mem_of_add_mem_right hc2_sum
      (Submodule.add_mem _ (Submodule.add_mem _ hcj₁_cl hci₁_cl) hij_cl)
  obtain ⟨r, hr⟩ := Semiring.isVonNeumannRegular_iff.mp hS c
  have hcr : c = c ^ 2 * r := by
    calc c = c * r * c := hr.symm
      _ = c ^ 2 * r := by ring
  exact hcr ▸ (I ⊓ J).subtractiveClosure.mul_mem_right r hc2

/-- Remark 2.6 (`paper.tex:199-201`): in a von Neumann regular commutative
semiring, `k`-closure distributes over finite intersections of ideals:
`(s.inf I).subtractiveClosure = s.inf (fun i ↦ (I i).subtractiveClosure)`. -/
theorem subtractiveClosure_finsetInf_eq_of_isVonNeumannRegular
    (hS : Semiring.IsVonNeumannRegular S) {ι : Type*} (s : Finset ι) (I : ι → Ideal S) :
    (s.inf I).subtractiveClosure = s.inf (fun i ↦ (I i).subtractiveClosure) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, Ideal.subtractiveClosure_eq_self]
  | insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert,
      subtractiveClosure_inf_eq_of_isVonNeumannRegular hS, ih]

end

end VonNeumannRegular

/-! ### Section 3.5: `i_k`-Systems and `k`-Strongly Irreducible Ideals -/

section IKSystems

variable {S : Type*} [CommSemiring S]

/-- A subset `A` of a commutative semiring `S` is an `i_k`-system if `A` is nonempty and for all
`a, b ∈ A`, `C_k(⟨a⟩) ⊓ C_k(⟨b⟩)` meets `A`. -/
def IsIKSystem (A : Set S) : Prop :=
  A.Nonempty ∧ ∀ ⦃a b : S⦄, a ∈ A → b ∈ A →
    ((((Ideal.span ({a} : Set S)).subtractiveClosure ⊓
      (Ideal.span ({b} : Set S)).subtractiveClosure : Ideal S) : Set S) ∩ A).Nonempty

theorem isIKSystem_def (A : Set S) :
    IsIKSystem A = (A.Nonempty ∧ ∀ ⦃a b : S⦄, a ∈ A → b ∈ A →
      ((((Ideal.span ({a} : Set S)).subtractiveClosure ⊓
        (Ideal.span ({b} : Set S)).subtractiveClosure : Ideal S) : Set S) ∩ A).Nonempty) :=
  (rfl)

@[simp, grind =]
theorem isIKSystem_iff {A : Set S} :
    IsIKSystem A ↔ A.Nonempty ∧ ∀ ⦃a b : S⦄, a ∈ A → b ∈ A →
      ((((Ideal.span ({a} : Set S)).subtractiveClosure ⊓
        (Ideal.span ({b} : Set S)).subtractiveClosure : Ideal S) : Set S) ∩ A).Nonempty :=
  Iff.rfl

/-- Unconditional equivalence between `k`-strong irreducibility of a subtractive ideal `I` and its
complement `S \ I` being an `i_k`-system. -/
theorem isKStronglyIrreducible_iff_isIKSystem_compl {I : Ideal S} [I.IsSubtractive] :
    IsKStronglyIrreducible I ↔ IsIKSystem ((I : Set S)ᶜ) := by
  rw [isKStronglyIrreducible_iff, isIKSystem_iff]
  constructor
  · rintro ⟨_, hne, hsi⟩
    refine ⟨?_, fun a b ha hb ↦ ?_⟩
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      apply hne
      ext x
      simp only [Submodule.mem_top, iff_true]
      exact Set.eq_univ_iff_forall.mp hempty x
    · by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hle : (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
          (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I := by
        intro z hz
        by_contra hzI
        have hmem : z ∈ ((((Ideal.span ({a} : Set S)).subtractiveClosure ⊓
            (Ideal.span ({b} : Set S)).subtractiveClosure : Ideal S) : Set S) ∩ (I : Set S)ᶜ) :=
          ⟨hz, hzI⟩
        rw [hdisj] at hmem
        exact hmem
      rcases hsi inferInstance inferInstance hle with haI | hbI
      · exact ha (haI (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))
      · exact hb (hbI (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))
  · rintro ⟨⟨w, hw⟩, hik⟩
    refine ⟨inferInstance, fun htop ↦ hw (htop ▸ Submodule.mem_top), fun A B hA hB hAB ↦ ?_⟩
    by_contra! hnot
    obtain ⟨a, haA, haI⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b, hbB, hbI⟩ := Set.not_subset.mp hnot.2
    obtain ⟨z, ⟨hzA, hzB⟩, hzI⟩ := hik haI hbI
    have hza : z ∈ A :=
      Ideal.subtractiveClosure_minimal ((Ideal.span_singleton_le_iff_mem A).mpr haA) hA hzA
    have hzb : z ∈ B :=
      Ideal.subtractiveClosure_minimal ((Ideal.span_singleton_le_iff_mem B).mpr hbB) hB hzB
    exact hzI (hAB ⟨hza, hzb⟩)

/-- Three-way characterization of `k`-strongly irreducible ideals among subtractive ideals `I`. -/
theorem isKStronglyIrreducible_tfae (I : Ideal S) [I.IsSubtractive] :
    List.TFAE
      [IsKStronglyIrreducible I,
       I ≠ ⊤ ∧ ∀ a b : S,
         (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
           (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I → a ∈ I ∨ b ∈ I,
       IsIKSystem ((I : Set S)ᶜ)] := by
  have h12 : IsKStronglyIrreducible I ↔
      (I ≠ ⊤ ∧ ∀ a b : S,
        (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
          (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I → a ∈ I ∨ b ∈ I) := by
    rw [isKStronglyIrreducible_iff]
    refine ⟨fun ⟨_, hne, hsi⟩ ↦ ⟨hne, fun a b hab ↦ ?_⟩,
      fun ⟨hne, hprin⟩ ↦ ⟨inferInstance, hne, ?_⟩⟩
    · rcases hsi inferInstance inferInstance hab with ha | hb
      · exact Or.inl (ha (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))
      · exact Or.inr (hb (Ideal.le_subtractiveClosure (Ideal.subset_span rfl)))
    · intro A B hA hB hAB
      by_contra! hnot
      obtain ⟨a, haA, haI⟩ := Set.not_subset.mp hnot.1
      obtain ⟨b, hbB, hbI⟩ := Set.not_subset.mp hnot.2
      have hle : (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
          (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I :=
        (inf_le_inf
          (Ideal.subtractiveClosure_minimal ((Ideal.span_singleton_le_iff_mem A).mpr haA) hA)
          (Ideal.subtractiveClosure_minimal ((Ideal.span_singleton_le_iff_mem B).mpr hbB) hB)).trans
          hAB
      rcases hprin a b hle with ha | hb
      · exact haI ha
      · exact hbI hb
  have h13 : IsKStronglyIrreducible I ↔ IsIKSystem ((I : Set S)ᶜ) :=
    isKStronglyIrreducible_iff_isIKSystem_compl
  apply List.tfae_of_forall (b := IsKStronglyIrreducible I)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact h13.symm

/-- Three-way characterization of `k`-strong irreducibility for any proper subtractive ideal
`I ≠ ⊤`. -/
theorem isKStronglyIrreducible_tfae_of_ne_top {I : Ideal S} [I.IsSubtractive] (hIne : I ≠ ⊤) :
    List.TFAE
      [IsKStronglyIrreducible I,
       ∀ a b : S,
         (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
           (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I → a ∈ I ∨ b ∈ I,
       IsIKSystem ((I : Set S)ᶜ)] := by
  have htfae := isKStronglyIrreducible_tfae I
  have h12_conj : IsKStronglyIrreducible I ↔
      (I ≠ ⊤ ∧ ∀ a b : S,
        (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
          (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I → a ∈ I ∨ b ∈ I) :=
    htfae.out 1 2
  have h12 : IsKStronglyIrreducible I ↔
      ∀ a b : S,
        (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
          (Ideal.span ({b} : Set S)).subtractiveClosure ≤ I → a ∈ I ∨ b ∈ I :=
    h12_conj.trans (and_iff_right hIne)
  have h13 : IsKStronglyIrreducible I ↔ IsIKSystem ((I : Set S)ᶜ) :=
    isKStronglyIrreducible_iff_isIKSystem_compl
  apply List.tfae_of_forall (b := IsKStronglyIrreducible I)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact h13.symm

variable (S) in
/-- For `I = ⊤`, the complement `((⊤ : Ideal S) : Set S)ᶜ` is empty and therefore never an
`i_k`-system, showing `I ≠ ⊤` cannot be dropped from condition (2) at `I = ⊤`. -/
theorem not_isIKSystem_compl_top :
    ¬ IsIKSystem (((⊤ : Ideal S) : Set S)ᶜ) := by
  rw [isIKSystem_iff]
  rintro ⟨⟨x, hx⟩, _⟩
  exact hx Submodule.mem_top

variable (S) in
/-- Counterexample to the literal statement of Theorem 3.11 (`paper.tex:396-403`)
without assuming `I ≠ ⊤`: for any commutative semiring `S`, the improper subtractive ideal `I = ⊤`
satisfies condition (2) vacuously, while both (1) `k`-strong irreducibility and (3)
`IsIKSystem (↑⊤)ᶜ` fail. -/
theorem top_satisfies_principal_cond_not_isKStronglyIrreducible_and_not_isIKSystem :
    ((⊤ : Ideal S).IsSubtractive) ∧
    (∀ a b : S,
      (Ideal.span ({a} : Set S)).subtractiveClosure ⊓
        (Ideal.span ({b} : Set S)).subtractiveClosure ≤ (⊤ : Ideal S) →
        a ∈ (⊤ : Ideal S) ∨ b ∈ (⊤ : Ideal S)) ∧
    ¬ IsKStronglyIrreducible (⊤ : Ideal S) ∧
    ¬ IsIKSystem (((⊤ : Ideal S) : Set S)ᶜ) := by
  refine ⟨inferInstance, fun _ _ _ ↦ Or.inl Submodule.mem_top, ?_, not_isIKSystem_compl_top S⟩
  intro h
  exact (isKStronglyIrreducible_iff.mp h).2.1 rfl

end IKSystems

/-! ### Section 3.6: Arithmetic Semirings and `k`-Irreducible vs. `k`-Strongly Irreducible Ideals -/

section ArithmeticSemirings

/-- A commutative semiring `S` is arithmetic if its ideal lattice satisfies
`A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)` for all ideals `A, B, C` of `S`. -/
def IsArithmeticSemiring (S : Type*) [CommSemiring S] : Prop :=
  ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)

theorem isArithmeticSemiring_def (S : Type*) [CommSemiring S] :
    IsArithmeticSemiring S = ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
  (rfl)

section

variable {S : Type*} [CommSemiring S]

@[simp, grind =]
theorem isArithmeticSemiring_iff :
    IsArithmeticSemiring S ↔ ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
  Iff.rfl

/-- Dual lattice characterization of arithmetic semirings: `A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)` holds
for all ideals if and only if `A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)` holds for all ideals. -/
theorem isArithmeticSemiring_iff_sup_inf_left :
    IsArithmeticSemiring S ↔ ∀ A B C : Ideal S, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := by
  rw [isArithmeticSemiring_iff]
  constructor
  · intro h A B C
    let _ : DistribLattice (Ideal S) := DistribLattice.ofInfSupLe fun X Y Z ↦ (h X Y Z).le
    exact sup_inf_left A B C
  · intro h A B C
    calc A ⊓ (B ⊔ C)
        = (A ⊓ (A ⊔ C)) ⊓ (B ⊔ C) := by rw [inf_sup_self]
      _ = A ⊓ ((A ⊔ C) ⊓ (B ⊔ C)) := inf_assoc A (A ⊔ C) (B ⊔ C)
      _ = A ⊓ ((C ⊔ A) ⊓ (C ⊔ B)) := by rw [sup_comm A C, sup_comm B C]
      _ = A ⊓ (C ⊔ (A ⊓ B)) := by rw [← h C A B]
      _ = ((A ⊓ B) ⊔ A) ⊓ ((A ⊓ B) ⊔ C) := by rw [sup_comm (A ⊓ B) A, sup_inf_self, sup_comm C]
      _ = (A ⊓ B) ⊔ (A ⊓ C) := (h (A ⊓ B) A C).symm

/-- Principal-ideal characterization of arithmetic semirings: `S` is arithmetic if and only if
`⟨a⟩ ⊓ (⟨b⟩ ⊔ ⟨c⟩) = (⟨a⟩ ⊓ ⟨b⟩) ⊔ (⟨a⟩ ⊓ ⟨c⟩)` holds for all elements `a, b, c : S`. -/
theorem isArithmeticSemiring_iff_span_singleton :
    IsArithmeticSemiring S ↔ ∀ a b c : S,
      Ideal.span ({a} : Set S) ⊓ (Ideal.span ({b} : Set S) ⊔ Ideal.span ({c} : Set S)) =
        (Ideal.span ({a} : Set S) ⊓ Ideal.span ({b} : Set S)) ⊔
          (Ideal.span ({a} : Set S) ⊓ Ideal.span ({c} : Set S)) := by
  rw [isArithmeticSemiring_iff]
  refine ⟨fun h a b c ↦ h _ _ _, fun h I J K ↦ ?_⟩
  refine le_antisymm ?_ (sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
    (le_inf inf_le_left (inf_le_right.trans le_sup_right)))
  rintro x ⟨hxI, hxJK⟩
  rw [SetLike.mem_coe, Submodule.mem_sup] at hxJK
  obtain ⟨j, hjJ, k, hkK, hjk⟩ := hxJK
  have hx_span : x ∈ Ideal.span ({x} : Set S) ⊓
      (Ideal.span ({j} : Set S) ⊔ Ideal.span ({k} : Set S)) :=
    ⟨Ideal.subset_span rfl,
      hjk ▸ Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)⟩
  rw [h x j k] at hx_span
  have hle : (Ideal.span ({x} : Set S) ⊓ Ideal.span ({j} : Set S)) ⊔
      (Ideal.span ({x} : Set S) ⊓ Ideal.span ({k} : Set S)) ≤ (I ⊓ J) ⊔ (I ⊓ K) :=
    sup_le
      ((inf_le_inf ((Ideal.span_singleton_le_iff_mem I).mpr hxI)
        ((Ideal.span_singleton_le_iff_mem J).mpr hjJ)).trans le_sup_left)
      ((inf_le_inf ((Ideal.span_singleton_le_iff_mem I).mpr hxI)
        ((Ideal.span_singleton_le_iff_mem K).mpr hkK)).trans le_sup_right)
  exact hle hx_span

/-- Every strongly subtractive commutative semiring is arithmetic. -/
theorem IsStronglyKSemiring.isArithmeticSemiring [IsStronglyKSemiring S] :
    IsArithmeticSemiring S :=
  isArithmeticSemiring_iff.mpr ideal_inf_sup_eq_of_isStronglyKSemiring

/-- Every bounded distributive lattice viewed as a commutative semiring is arithmetic. -/
theorem isArithmeticSemiring_boundedDistribLatticeSemiring (L : Type*) [DistribLattice L]
    [BoundedOrder L] :
    IsArithmeticSemiring (BoundedDistribLatticeSemiring L) :=
  IsStronglyKSemiring.isArithmeticSemiring

/-! ### Sharpness of the `k`-Semiring Hypothesis in `v2` Theorem 3.14 -/

section CounterexampleTheorem314

/-- Carrier for the 6-element additively idempotent arithmetic commutative semiring `{0..5}` whose
natural additive order is the pentagon `{0 < 2 < 3 < 5, 0 < 4 < 5}` topped by `1`, with orthogonal
idempotents `2` and `4`, `3 ^ 2 = 2`, and `5 = 2 + 4`. -/
private structure Cex6 where
  val : Fin 6
  deriving DecidableEq

private theorem cex6_ext : ∀ {a b : Cex6}, a.val = b.val → a = b
  | ⟨_⟩, ⟨_⟩, rfl => rfl

private def cex6AddTable : Fin 6 → Fin 6 → Fin 6
  | 0, b => b
  | a, 0 => a
  | 1, _ => 1
  | _, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 3
  | 3, 2 => 3
  | 3, 3 => 3
  | 4, 4 => 4
  | _, _ => 5

private def cex6MulTable : Fin 6 → Fin 6 → Fin 6
  | 0, _ => 0
  | _, 0 => 0
  | 1, b => b
  | a, 1 => a
  | 2, 4 => 0
  | 3, 4 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 4
  | 4, 5 => 4
  | 5, 4 => 4
  | 5, 5 => 5
  | _, _ => 2

private instance instZeroCex6 : Zero Cex6 := ⟨⟨0⟩⟩
private instance instOneCex6 : One Cex6 := ⟨⟨1⟩⟩
private instance instAddCex6 : Add Cex6 := ⟨fun a b ↦ ⟨cex6AddTable a.val b.val⟩⟩
private instance instMulCex6 : Mul Cex6 := ⟨fun a b ↦ ⟨cex6MulTable a.val b.val⟩⟩

private instance instCommSemiringCex6 : CommSemiring Cex6 where
  add := (· + ·)
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  zero := 0
  zero_add := by rintro ⟨a⟩; revert a; decide
  add_zero := by rintro ⟨a⟩; revert a; decide
  nsmul := nsmulRec
  add_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide
  mul := (· * ·)
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  zero_mul := by rintro ⟨a⟩; revert a; decide
  mul_zero := by rintro ⟨a⟩; revert a; decide
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  one := 1
  one_mul := by rintro ⟨a⟩; revert a; decide
  mul_one := by rintro ⟨a⟩; revert a; decide
  npow := npowRec
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide

private instance instIdemCommSemiringCex6 : IdemCommSemiring Cex6 where
  toSemiring := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).toSemiring
  mul_comm := instCommSemiringCex6.mul_comm
  le := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).le
  le_refl := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).le_refl
  le_trans := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).le_trans
  le_antisymm := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).le_antisymm
  sup := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).sup
  le_sup_left := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).le_sup_left
  le_sup_right := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).le_sup_right
  sup_le := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).sup_le
  bot := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).bot
  bot_le := (IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)).bot_le

private def cex6DvdBool (a x : Fin 6) : Bool :=
  (List.finRange 6).any fun r ↦ cex6MulTable a r == x

private theorem cex6_mem_span_iff (a x : Fin 6) :
    (⟨x⟩ : Cex6) ∈ Ideal.span ({(⟨a⟩ : Cex6)} : Set Cex6) ↔ cex6DvdBool a x = true := by
  rw [Ideal.mem_span_singleton]
  simp only [Dvd.dvd, cex6DvdBool, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨fun ⟨⟨r⟩, hr⟩ ↦ ⟨r, congrArg Cex6.val hr.symm⟩,
    fun ⟨r, hr⟩ ↦ ⟨⟨r⟩, cex6_ext hr.symm⟩⟩

private def cex6SupSpanBool (b c x : Fin 6) : Bool :=
  (List.finRange 6).any fun u ↦
    cex6DvdBool b u && (List.finRange 6).any fun v ↦
      cex6DvdBool c v && (cex6AddTable u v == x)

private def cex6SupInfBool (a b c x : Fin 6) : Bool :=
  (List.finRange 6).any fun u ↦
    (cex6DvdBool a u && cex6DvdBool b u) && (List.finRange 6).any fun v ↦
      (cex6DvdBool a v && cex6DvdBool c v) && (cex6AddTable u v == x)

private theorem cex6_arith_bool (a b c x : Fin 6) :
    (cex6DvdBool a x && cex6SupSpanBool b c x) = cex6SupInfBool a b c x := by
  revert a b c x
  decide

private theorem isArithmeticSemiring_cex6 : IsArithmeticSemiring Cex6 := by
  rw [isArithmeticSemiring_iff_span_singleton]
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
  ext ⟨x⟩
  change (⟨x⟩ : Cex6) ∈ Ideal.span ({(⟨a⟩ : Cex6)} : Set Cex6) ∧
      (⟨x⟩ : Cex6) ∈ Ideal.span ({(⟨b⟩ : Cex6)} : Set Cex6) ⊔
        Ideal.span ({(⟨c⟩ : Cex6)} : Set Cex6) ↔
    (⟨x⟩ : Cex6) ∈ (Ideal.span ({(⟨a⟩ : Cex6)} : Set Cex6) ⊓
        Ideal.span ({(⟨b⟩ : Cex6)} : Set Cex6)) ⊔
      (Ideal.span ({(⟨a⟩ : Cex6)} : Set Cex6) ⊓
        Ideal.span ({(⟨c⟩ : Cex6)} : Set Cex6))
  rw [Submodule.mem_sup, Submodule.mem_sup]
  have h1 : ((∃ y ∈ Ideal.span ({(⟨b⟩ : Cex6)} : Set Cex6),
      ∃ z ∈ Ideal.span ({(⟨c⟩ : Cex6)} : Set Cex6), y + z = ⟨x⟩) ↔
      cex6SupSpanBool b c x = true) := by
    simp only [cex6SupSpanBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq]
    refine ⟨fun ⟨⟨u⟩, hu, ⟨v⟩, hv, huv⟩ ↦ ⟨u, (cex6_mem_span_iff b u).mp hu,
        v, (cex6_mem_span_iff c v).mp hv, congrArg Cex6.val huv⟩,
      fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨⟨u⟩, (cex6_mem_span_iff b u).mpr hu,
        ⟨v⟩, (cex6_mem_span_iff c v).mpr hv, cex6_ext huv⟩⟩
  have h2 : ((∃ y ∈ Ideal.span ({(⟨a⟩ : Cex6)} : Set Cex6) ⊓
        Ideal.span ({(⟨b⟩ : Cex6)} : Set Cex6),
      ∃ z ∈ Ideal.span ({(⟨a⟩ : Cex6)} : Set Cex6) ⊓
        Ideal.span ({(⟨c⟩ : Cex6)} : Set Cex6), y + z = ⟨x⟩) ↔
      cex6SupInfBool a b c x = true) := by
    simp only [Submodule.mem_inf, cex6SupInfBool, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, beq_iff_eq]
    refine ⟨fun ⟨⟨u⟩, ⟨hua, hub⟩, ⟨v⟩, ⟨hva, hvc⟩, huv⟩ ↦
        ⟨u, ⟨(cex6_mem_span_iff a u).mp hua, (cex6_mem_span_iff b u).mp hub⟩,
          v, ⟨(cex6_mem_span_iff a v).mp hva, (cex6_mem_span_iff c v).mp hvc⟩,
          congrArg Cex6.val huv⟩,
      fun ⟨u, ⟨hua, hub⟩, v, ⟨hva, hvc⟩, huv⟩ ↦
        ⟨⟨u⟩, ⟨(cex6_mem_span_iff a u).mpr hua, (cex6_mem_span_iff b u).mpr hub⟩,
          ⟨v⟩, ⟨(cex6_mem_span_iff a v).mpr hva, (cex6_mem_span_iff c v).mpr hvc⟩,
          cex6_ext huv⟩⟩
  rw [cex6_mem_span_iff, h1, h2, ← Bool.and_eq_true, cex6_arith_bool]

private def cex6I : Ideal Cex6 := Ideal.span ({(⟨2⟩ : Cex6)} : Set Cex6)
private def cex6A : Ideal Cex6 := Ideal.span ({(⟨3⟩ : Cex6)} : Set Cex6)
private def cex6B : Ideal Cex6 := Ideal.span ({(⟨4⟩ : Cex6)} : Set Cex6)

private theorem isSubtractive_cex6I : cex6I.IsSubtractive := by
  rw [Ideal.isSubtractive_iff]
  rintro ⟨x⟩ ⟨y⟩ hxy hy
  rw [cex6I, cex6_mem_span_iff] at hxy hy ⊢
  revert x y hxy hy; decide

private theorem isSubtractive_cex6A : cex6A.IsSubtractive := by
  rw [Ideal.isSubtractive_iff]
  rintro ⟨x⟩ ⟨y⟩ hxy hy
  rw [cex6A, cex6_mem_span_iff] at hxy hy ⊢
  revert x y hxy hy; decide

private theorem isSubtractive_cex6B : cex6B.IsSubtractive := by
  rw [Ideal.isSubtractive_iff]
  rintro ⟨x⟩ ⟨y⟩ hxy hy
  rw [cex6B, cex6_mem_span_iff] at hxy hy ⊢
  revert x y hxy hy; decide

private theorem cex6_chain_above {K₁ K₂ : Ideal Cex6} (hK₁ : K₁.IsSubtractive)
    (hK₂ : K₂.IsSubtractive) (hIK₁ : cex6I ≤ K₁) (hIK₂ : cex6I ≤ K₂) :
    K₁ ≤ K₂ ∨ K₂ ≤ K₁ := by
  have h0_1 : (⟨0⟩ : Cex6) ∈ K₁ := K₁.zero_mem
  have h0_2 : (⟨0⟩ : Cex6) ∈ K₂ := K₂.zero_mem
  have h2_1 : (⟨2⟩ : Cex6) ∈ K₁ := hIK₁ (Ideal.subset_span rfl)
  have h2_2 : (⟨2⟩ : Cex6) ∈ K₂ := hIK₂ (Ideal.subset_span rfl)
  have h45_imp : ∀ {K : Ideal Cex6}, K.IsSubtractive → (⟨2⟩ : Cex6) ∈ K →
      ((⟨4⟩ : Cex6) ∈ K ∨ (⟨5⟩ : Cex6) ∈ K) →
      (⟨3⟩ : Cex6) ∈ K ∧ (⟨4⟩ : Cex6) ∈ K ∧ (⟨5⟩ : Cex6) ∈ K := by
    intro K hK h2K h45
    have h5K : (⟨5⟩ : Cex6) ∈ K := by
      rcases h45 with h4K | h5K
      · have hadd : (⟨2⟩ : Cex6) + ⟨4⟩ = ⟨5⟩ := by decide
        exact hadd ▸ K.add_mem h2K h4K
      · exact h5K
    have h4K : (⟨4⟩ : Cex6) ∈ K := by
      have hmul : (⟨4⟩ : Cex6) * ⟨5⟩ = ⟨4⟩ := by decide
      exact hmul ▸ K.mul_mem_left ⟨4⟩ h5K
    have h3K : (⟨3⟩ : Cex6) ∈ K := by
      have hadd : (⟨3⟩ : Cex6) + ⟨5⟩ = ⟨5⟩ := by decide
      exact hK.mem_of_add_mem (hadd.symm ▸ h5K) h5K
    exact ⟨h3K, h4K, h5K⟩
  by_cases h1_2 : (⟨1⟩ : Cex6) ∈ K₂
  · exact Or.inl ((Ideal.eq_top_iff_one K₂).mpr h1_2 ▸ le_top)
  · by_cases h1_1 : (⟨1⟩ : Cex6) ∈ K₁
    · exact Or.inr ((Ideal.eq_top_iff_one K₁).mpr h1_1 ▸ le_top)
    · by_cases h45_2 : (⟨4⟩ : Cex6) ∈ K₂ ∨ (⟨5⟩ : Cex6) ∈ K₂
      · obtain ⟨h3_2, h4_2, h5_2⟩ := h45_imp hK₂ h2_2 h45_2
        left
        rintro ⟨x⟩ hx
        fin_cases x
        · exact h0_2
        · exact (h1_1 hx).elim
        · exact h2_2
        · exact h3_2
        · exact h4_2
        · exact h5_2
      · by_cases h45_1 : (⟨4⟩ : Cex6) ∈ K₁ ∨ (⟨5⟩ : Cex6) ∈ K₁
        · obtain ⟨h3_1, h4_1, h5_1⟩ := h45_imp hK₁ h2_1 h45_1
          right
          rintro ⟨x⟩ hx
          fin_cases x
          · exact h0_1
          · exact (h1_2 hx).elim
          · exact h2_1
          · exact h3_1
          · exact h4_1
          · exact h5_1
        · push Not at h45_1 h45_2
          by_cases h3_2 : (⟨3⟩ : Cex6) ∈ K₂
          · left
            rintro ⟨x⟩ hx
            fin_cases x
            · exact h0_2
            · exact (h1_1 hx).elim
            · exact h2_2
            · exact h3_2
            · exact (h45_1.1 hx).elim
            · exact (h45_1.2 hx).elim
          · right
            rintro ⟨x⟩ hx
            fin_cases x
            · exact h0_1
            · exact (h1_2 hx).elim
            · exact h2_1
            · exact (h3_2 hx).elim
            · exact (h45_2.1 hx).elim
            · exact (h45_2.2 hx).elim

private theorem not_isKStronglyIrreducible_cex6I : ¬ IsKStronglyIrreducible cex6I := by
  rw [isKStronglyIrreducible_iff]
  rintro ⟨_, _, hsi⟩
  have hle : cex6A ⊓ cex6B ≤ cex6I := by
    rintro ⟨x⟩ ⟨hxA, hxB⟩
    change (⟨x⟩ : Cex6) ∈ cex6A at hxA
    change (⟨x⟩ : Cex6) ∈ cex6B at hxB
    rw [cex6A, cex6_mem_span_iff] at hxA
    rw [cex6B, cex6_mem_span_iff] at hxB
    rw [cex6I, cex6_mem_span_iff]
    revert x hxA hxB; decide
  rcases hsi isSubtractive_cex6A isSubtractive_cex6B hle with hA | hB
  · have h3 : (⟨3⟩ : Cex6) ∈ cex6I := hA (Ideal.subset_span rfl)
    rw [cex6I, cex6_mem_span_iff] at h3
    revert h3; decide
  · have h4 : (⟨4⟩ : Cex6) ∈ cex6I := hB (Ideal.subset_span rfl)
    rw [cex6I, cex6_mem_span_iff] at h4
    revert h4; decide

private theorem cex6I_ne_top : cex6I ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one]
  intro h1
  change (⟨1⟩ : Cex6) ∈ cex6I at h1
  rw [cex6I, cex6_mem_span_iff] at h1
  revert h1; decide

/-- Sharpness of the `k`-semiring hypothesis in `v2` Theorem 3.14 (`paper.tex:442-444`):
there exist a finite additively idempotent arithmetic commutative semiring `S` and a proper
subtractive ideal `I` such that all subtractive ideals containing `I` are totally ordered by
inclusion, yet `I` is not `k`-strongly irreducible. -/
theorem exists_isArithmeticSemiring_chain_above_not_isKStronglyIrreducible :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I : Ideal S),
      IsArithmeticSemiring S ∧ I.IsSubtractive ∧ I ≠ ⊤ ∧
      (∀ ⦃K₁ K₂ : Ideal S⦄, K₁.IsSubtractive → K₂.IsSubtractive →
        I ≤ K₁ → I ≤ K₂ → K₁ ≤ K₂ ∨ K₂ ≤ K₁) ∧
      ¬ IsKStronglyIrreducible I :=
  ⟨Cex6, instIdemCommSemiringCex6, cex6I, isArithmeticSemiring_cex6, isSubtractive_cex6I,
    cex6I_ne_top, fun _ _ h₁ h₂ hle₁ hle₂ ↦ cex6_chain_above h₁ h₂ hle₁ hle₂,
    not_isKStronglyIrreducible_cex6I⟩

/-- Sharpness of the `k`-semiring hypothesis in `v2` Theorem 3.14 (`paper.tex:442-444`): in a
general arithmetic commutative semiring without the `k`-semiring hypothesis, a `k`-irreducible
ideal need not be `k`-strongly irreducible. -/
theorem exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I : Ideal S),
      IsArithmeticSemiring S ∧ IsKIrreducible I ∧ ¬ IsKStronglyIrreducible I := by
  obtain ⟨S, hS, I, harith, hsub, hne, hchain, hnot⟩ :=
    exists_isArithmeticSemiring_chain_above_not_isKStronglyIrreducible
  refine ⟨S, hS, I, harith, isKIrreducible_iff.mpr ⟨hsub, hne, fun A B hA hB hAB ↦ ?_⟩, hnot⟩
  have hIA : I ≤ A := hAB ▸ inf_le_left
  have hIB : I ≤ B := hAB ▸ inf_le_right
  rcases hchain hA hB hIA hIB with hAB_le | hBA_le
  · exact Or.inl (inf_eq_left.mpr hAB_le ▸ hAB)
  · exact Or.inr (inf_eq_right.mpr hBA_le ▸ hAB)

end CounterexampleTheorem314

/-! ### `v2` Theorem 3.14 and General Coincidence Theorems for `k`-Irreducible Ideals -/

/-- Whenever subtractive closure of sums above `I` distributes over intersections of subtractive
ideals (`C_k(I ⊔ A) ⊓ C_k(I ⊔ B) = C_k(I ⊔ (A ⊓ B))`), `I` is `k`-strongly irreducible if and
only if `I` is `k`-irreducible. -/
theorem isKStronglyIrreducible_iff_isKIrreducible_of_kClosure_dist {I : Ideal S}
    (hdist : ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive →
      (I ⊔ A).subtractiveClosure ⊓ (I ⊔ B).subtractiveClosure =
        (I ⊔ (A ⊓ B)).subtractiveClosure) :
    IsKStronglyIrreducible I ↔ IsKIrreducible I := by
  refine ⟨IsKStronglyIrreducible.isKIrreducible, fun hI ↦ ?_⟩
  obtain ⟨hsub, hne, hirr⟩ := isKIrreducible_iff.mp hI
  rw [isKStronglyIrreducible_iff]
  refine ⟨hsub, hne, fun A B hA hB hAB ↦ ?_⟩
  have hEq : (I ⊔ A).subtractiveClosure ⊓ (I ⊔ B).subtractiveClosure = I := by
    rw [hdist hA hB, sup_eq_left.mpr hAB]
    exact @Ideal.subtractiveClosure_eq_self _ _ I hsub
  rcases hirr inferInstance inferInstance hEq with hIA | hIB
  · exact Or.inl (le_sup_right.trans (Ideal.le_subtractiveClosure.trans hIA.le))
  · exact Or.inr (le_sup_right.trans (Ideal.le_subtractiveClosure.trans hIB.le))

/-- General arithmetic coincidence: in an arithmetic commutative semiring `S`, if subtractive
closure commutes with binary intersections of sums `(I ⊔ A)` and `(I ⊔ B)` for subtractive ideals
`A, B`, then `I` is `k`-strongly irreducible if and only if `I` is `k`-irreducible. -/
theorem isKStronglyIrreducible_iff_isKIrreducible_of_isArithmeticSemiring
    (harith : IsArithmeticSemiring S) {I : Ideal S}
    (hinter : ∀ ⦃A B : Ideal S⦄, A.IsSubtractive → B.IsSubtractive →
      (I ⊔ A).subtractiveClosure ⊓ (I ⊔ B).subtractiveClosure =
        ((I ⊔ A) ⊓ (I ⊔ B)).subtractiveClosure) :
    IsKStronglyIrreducible I ↔ IsKIrreducible I := by
  refine isKStronglyIrreducible_iff_isKIrreducible_of_kClosure_dist fun A B hA hB ↦ ?_
  rw [hinter hA hB, ← isArithmeticSemiring_iff_sup_inf_left.mp harith I A B]

/-- `v2` Theorem 3.14 (`paper.tex:442-444`): in any arithmetic `k`-semiring (including every
arithmetic commutative ring and every strongly subtractive semiring), an ideal is `k`-strongly
irreducible if and only if it is `k`-irreducible. -/
theorem isKStronglyIrreducible_iff_isKIrreducible_of_isLeftSubtractive
    [Semiring.IsLeftSubtractive S] (harith : IsArithmeticSemiring S) (I : Ideal S) :
    IsKStronglyIrreducible I ↔ IsKIrreducible I :=
  isKStronglyIrreducible_iff_isKIrreducible_of_isArithmeticSemiring harith fun _ _ _ _ ↦ by
    simp

/-- Corollary to `v2` Theorem 3.14 (`paper.tex:441-444`): in any strongly subtractive
commutative semiring, an ideal is `k`-strongly irreducible if and only if it is
`k`-irreducible. -/
theorem isKStronglyIrreducible_iff_isKIrreducible_of_isStronglyKSemiring
    [IsStronglyKSemiring S] (I : Ideal S) :
    IsKStronglyIrreducible I ↔ IsKIrreducible I :=
  isKStronglyIrreducible_iff_isKIrreducible_of_isLeftSubtractive
    IsStronglyKSemiring.isArithmeticSemiring I

end

end ArithmeticSemirings

end Papers.arxiv_2601_02120
