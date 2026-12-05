module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii, "A necessary condition
   for solvability by radicals", arXiv:2604.08642, https://arxiv.org/abs/2604.08642. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08642.GaloisFoundations
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Perfect

/-!
# Chains of Radical Extensions and Their Normalizations

Formalization of chains of radical extensions, solvability of polynomial equations by radicals,
nested sets of normal radical extensions, and the inductive normalization theorem from Askold
Khovanskii's "A necessary condition for solvability by radicals" (`arXiv:2604.08642`).

## Main declarations
- `Papers.arxiv_2604_08642.RadicalChain`: finite chain of radical extensions
  `K = R_0 ⊂ R_1 ⊂ ... ⊂ R_n` inside an ambient extension `Ω / K`.
- `Papers.arxiv_2604_08642.IsSolvableByRadicalsIn` and
  `Papers.arxiv_2604_08642.IsSolvableByRadicals`: solvability of a polynomial equation `P(x) = 0`
  by radicals inside a given ambient extension or inside `AlgebraicClosure K`, together with
  `Papers.arxiv_2604_08642.isSolvableByRadicalsIn_iff_exists_splittingField` and
  `Papers.arxiv_2604_08642.isSolvableByRadicals_of_isSolvableByRadicalsIn`.
- `Papers.arxiv_2604_08642.IsRelSplittingField` and
  `Papers.arxiv_2604_08642.NestedNormalRadicalExt`: nested set of normal radical extensions
  `K = E_0 ⊂ E_1 ⊂ ... ⊂ E_{n+1}` starting with a cyclotomic splitting field `E_1` followed by
  normal multi-radical splitting extensions.
- `Papers.arxiv_2604_08642.IsNormalization`: normalization relation between a radical chain
  and a nested set of normal radical extensions along a `K`-embedding.
- `Papers.arxiv_2604_08642.exists_normalization_in`,
  `Papers.arxiv_2604_08642.exists_normalization`,
  `Papers.arxiv_2604_08642.exists_normalization_self`, and
  `Papers.arxiv_2604_08642.RadicalChain.topToNormalizationTop`: existence of normalizations
  over fields of characteristic zero and the induced embedding of top fields.

## Source correspondence
Formalizes the sections of `Some_results_of_Galois_theory.tex` (`arXiv:2604.08642`) on:
- Chains of radical extensions and solvability of polynomial equations by radicals;
- Nested sets of normal radical extensions;
- Normalizations of chains of radical extensions and their inductive construction over fields
  of characteristic zero.

## Formalization Notes
None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2604_08642

/-! ### Chains of radical extensions -/

/-- A chain of radical extensions `K = R_0 ⊂ R_1 ⊂ ... ⊂ R_n` inside an ambient extension
`Ω / K`, where each step adjoins a root `gen i` of degree `deg i > 0` whose `(deg i)`-th power
lies in the previous field. -/
@[ext]
structure RadicalChain (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (n : ℕ) where
  /-- The intermediate fields `R_0, R_1, ..., R_n` in the radical chain. -/
  field : Fin (n + 1) → IntermediateField K Ω
  /-- The characteristic degrees `k_1, ..., k_n` of the radical steps. -/
  deg : Fin n → ℕ
  /-- The adjoined radical generators `a_1, ..., a_n`. -/
  gen : Fin n → Ω
  /-- The base field `R_0` is the bottom intermediate field `⊥`. -/
  base_eq : field 0 = ⊥
  /-- Each characteristic degree is strictly positive. -/
  deg_pos : ∀ i : Fin n, 0 < deg i
  /-- Each `(deg i)`-th power `(gen i) ^ (deg i)` lies in `field i.castSucc`. -/
  pow_mem : ∀ i : Fin n, gen i ^ deg i ∈ field i.castSucc
  /-- Each field `field i.succ` is generated over `field i.castSucc` by `gen i`. -/
  step_eq : ∀ i : Fin n, field i.succ = field i.castSucc ⊔ IntermediateField.adjoin K {gen i}

/-- The top intermediate field `R_n` of a radical chain `R : RadicalChain K Ω n`. -/
def RadicalChain.top {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) : IntermediateField K Ω :=
  R.field ⟨n, Nat.lt_succ_self n⟩

/-- Defining characterization of `RadicalChain.top`. -/
theorem RadicalChain.top_def {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) :
    R.top = R.field ⟨n, Nat.lt_succ_self n⟩ :=
  rfl

/-- The initial field `R.field 0` of a radical chain is `⊥`. -/
@[simp]
theorem RadicalChain.field_zero {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) : R.field 0 = ⊥ :=
  R.base_eq

private lemma radicalChain_field_le_add {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) (i : Fin (n + 1)) (d : ℕ) (hd : i.1 + d < n + 1) :
    R.field i ≤ R.field ⟨i.1 + d, hd⟩ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hd' : i.1 + d < n + 1 := Nat.lt_of_succ_lt hd
    have hlt : i.1 + d < n := Nat.lt_of_succ_lt_succ hd
    let j : Fin n := ⟨i.1 + d, hlt⟩
    have hj_cast : j.castSucc = ⟨i.1 + d, hd'⟩ := rfl
    have hj_succ : j.succ = ⟨i.1 + (d + 1), hd⟩ := rfl
    refine le_trans (ih hd') ?_
    rw [← hj_cast, ← hj_succ, R.step_eq j]
    exact le_sup_left

/-- The sequence of intermediate fields `R.field` in a radical chain is monotone. -/
theorem RadicalChain.monotone {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) : Monotone R.field := by
  intro i j hij
  have hij_val : i.1 ≤ j.1 := hij
  have hj_lt : j.1 < n + 1 := j.isLt
  have hsum_lt : i.1 + (j.1 - i.1) < n + 1 := by omega
  have hj_eq : j = ⟨i.1 + (j.1 - i.1), hsum_lt⟩ :=
    Fin.ext (Nat.add_sub_of_le hij_val).symm
  rw [hj_eq]
  exact radicalChain_field_le_add R i (j.1 - i.1) hsum_lt

/-- Every radical generator `R.gen i` belongs to the top field `R.top`. -/
theorem RadicalChain.gen_mem_top {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) (i : Fin n) : R.gen i ∈ R.top := by
  have h1 : R.gen i ∈ R.field i.succ := by
    rw [R.step_eq i]
    exact (le_sup_right :
      IntermediateField.adjoin K {R.gen i} ≤
        R.field i.castSucc ⊔ IntermediateField.adjoin K {R.gen i})
      (IntermediateField.subset_adjoin K {R.gen i} rfl)
  exact R.monotone (Nat.succ_le_of_lt i.isLt) h1

/-! ### Solvability by radicals -/

/-- A polynomial `P : K[X]` is solvable by radicals inside an ambient extension `Ω / K` if there
exists a radical chain `R : RadicalChain K Ω n` together with a `K`-algebra homomorphism from
`P.SplittingField` into `R.top`. -/
def IsSolvableByRadicalsIn (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (P : K[X]) : Prop :=
  ∃ (n : ℕ) (R : RadicalChain K Ω n), Nonempty (P.SplittingField →ₐ[K] R.top)

/-- Defining characterization of `IsSolvableByRadicalsIn`. -/
theorem isSolvableByRadicalsIn_def (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (P : K[X]) :
    IsSolvableByRadicalsIn K Ω P ↔
      ∃ (n : ℕ) (R : RadicalChain K Ω n), Nonempty (P.SplittingField →ₐ[K] R.top) :=
  Iff.rfl

/-- A polynomial `P : K[X]` is solvable by radicals over `K` if it is solvable by radicals inside
`AlgebraicClosure K`. -/
def IsSolvableByRadicals (K : Type*) [Field K] (P : K[X]) : Prop :=
  IsSolvableByRadicalsIn K (AlgebraicClosure K) P

/-- Defining characterization of `IsSolvableByRadicals`. -/
theorem isSolvableByRadicals_def (K : Type*) [Field K] (P : K[X]) :
    IsSolvableByRadicals K P ↔ IsSolvableByRadicalsIn K (AlgebraicClosure K) P :=
  Iff.rfl

/-- Solvability of `P` by radicals in `Ω` is independent of the choice of splitting field `E`
of `P` over `K`. -/
theorem isSolvableByRadicalsIn_iff_exists_splittingField
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (P : K[X])
    (E : Type*) [Field E] [Algebra K E] [IsSplittingField K E P] :
    IsSolvableByRadicalsIn K Ω P ↔
      ∃ (n : ℕ) (R : RadicalChain K Ω n), Nonempty (E →ₐ[K] R.top) := by
  rw [isSolvableByRadicalsIn_def]
  let e : E ≃ₐ[K] P.SplittingField := IsSplittingField.algEquiv E P
  refine exists_congr fun n ↦ exists_congr fun R ↦ ⟨fun ⟨φ⟩ ↦ ⟨φ.comp e.toAlgHom⟩, ?_⟩
  rintro ⟨ψ⟩
  exact ⟨ψ.comp e.symm.toAlgHom⟩

private lemma radicalChain_finiteDimensional_aux {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {n : ℕ} (R : RadicalChain K Ω n) (k : ℕ) (hk : k < n + 1) :
    FiniteDimensional K (R.field ⟨k, hk⟩) := by
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, R.base_eq]
    infer_instance
  | succ k ih =>
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    have hlt : k < n := Nat.lt_of_succ_lt_succ hk
    let i : Fin n := ⟨k, hlt⟩
    have hi_cast : i.castSucc = ⟨k, hk'⟩ := rfl
    have hi_succ : i.succ = ⟨k + 1, hk⟩ := rfl
    have hfin_prev : FiniteDimensional K (R.field i.castSucc) := by
      rw [hi_cast]
      exact ih hk'
    have hint_prev : IsIntegral K (R.gen i ^ R.deg i) := by
      let b : R.field i.castSucc := ⟨R.gen i ^ R.deg i, R.pow_mem i⟩
      have hb : IsIntegral K b := IsIntegral.of_finite K b
      exact IntermediateField.coe_isIntegral_iff.mpr hb
    have hint_gen : IsIntegral K (R.gen i) := by
      have hpos : 0 < R.deg i := R.deg_pos i
      let Q : K[X] := (minpoly K (R.gen i ^ R.deg i)).comp (X ^ R.deg i)
      have hdeg_ne : (X ^ R.deg i : K[X]).natDegree ≠ 0 := by
        rw [natDegree_X_pow]
        exact Nat.ne_of_gt hpos
      have hmonic : Q.Monic :=
        (minpoly.monic hint_prev).comp (monic_X_pow (R.deg i)) hdeg_ne
      have haeval : aeval (R.gen i) Q = 0 := by
        simp only [Q, aeval_comp, aeval_X_pow]
        exact minpoly.aeval K (R.gen i ^ R.deg i)
      exact ⟨Q, hmonic, haeval⟩
    have hfin_adj : FiniteDimensional K (IntermediateField.adjoin K ({R.gen i} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hint_gen
    rw [← hi_succ, R.step_eq i]
    exact IntermediateField.finiteDimensional_sup (R.field i.castSucc)
      (IntermediateField.adjoin K {R.gen i})

/-- Every field in a radical chain `R : RadicalChain K Ω n` is finite-dimensional over `K`. -/
theorem RadicalChain.finiteDimensional {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (R : RadicalChain K Ω n) (j : Fin (n + 1)) : FiniteDimensional K (R.field j) :=
  radicalChain_finiteDimensional_aux R j.1 j.isLt

/-- If `P : K[X]` is solvable by radicals inside any ambient field extension `Ω / K`, then `P`
is solvable by radicals inside `AlgebraicClosure K`. -/
theorem isSolvableByRadicals_of_isSolvableByRadicalsIn
    (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (P : K[X])
    (hP : IsSolvableByRadicalsIn K Ω P) : IsSolvableByRadicals K P := by
  obtain ⟨n, R, ⟨φ⟩⟩ := hP
  have hfin_top : FiniteDimensional K R.top := R.finiteDimensional ⟨n, Nat.lt_succ_self n⟩
  have halg_top : Algebra.IsAlgebraic K R.top := Algebra.IsAlgebraic.of_finite K R.top
  let ψ : R.top →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let incl : ∀ j : Fin (n + 1), R.field j →ₐ[K] R.top :=
    fun j ↦ IntermediateField.inclusion (R.monotone (Fin.le_last j))
  let field' : Fin (n + 1) → IntermediateField K (AlgebraicClosure K) :=
    fun j ↦ (ψ.comp (incl j)).fieldRange
  have hbase' : field' 0 = ⊥ := by
    ext x
    rw [AlgHom.mem_fieldRange, IntermediateField.mem_bot]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      have ha0 : a.1 ∈ (⊥ : IntermediateField K Ω) := R.base_eq ▸ a.2
      rw [IntermediateField.mem_bot] at ha0
      obtain ⟨k, hk⟩ := ha0
      refine ⟨k, ?_⟩
      have ha_top : incl 0 a = algebraMap K R.top k := Subtype.ext hk.symm
      rw [AlgHom.comp_apply, ha_top, AlgHom.commutes]
    · rintro ⟨k, rfl⟩
      refine ⟨algebraMap K (R.field 0) k, ?_⟩
      have ha_top : incl 0 (algebraMap K (R.field 0) k) = algebraMap K R.top k :=
        AlgHom.commutes (incl 0) k
      rw [AlgHom.comp_apply, ha_top, AlgHom.commutes]
  let gen' : Fin n → AlgebraicClosure K := fun i ↦ ψ ⟨R.gen i, R.gen_mem_top i⟩
  have hpow' : ∀ i : Fin n, gen' i ^ R.deg i ∈ field' i.castSucc := by
    intro i
    rw [AlgHom.mem_fieldRange]
    refine ⟨⟨R.gen i ^ R.deg i, R.pow_mem i⟩, ?_⟩
    have hpow_top :
        incl i.castSucc ⟨R.gen i ^ R.deg i, R.pow_mem i⟩ =
          ⟨R.gen i, R.gen_mem_top i⟩ ^ R.deg i :=
      Subtype.ext rfl
    rw [AlgHom.comp_apply, hpow_top, map_pow]
  have hstep' : ∀ i : Fin n,
      field' i.succ = field' i.castSucc ⊔ IntermediateField.adjoin K {gen' i} := by
    intro i
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro x hx
      rw [AlgHom.mem_fieldRange] at hx
      obtain ⟨y, rfl⟩ := hx
      let target := field' i.castSucc ⊔ IntermediateField.adjoin K {gen' i}
      let T : IntermediateField K Ω := (target.comap ψ).map R.top.val
      have hle_T : R.field i.succ ≤ T := by
        rw [R.step_eq i]
        refine sup_le (fun u hu ↦ ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
        · have hu_top : u ∈ R.top := R.monotone (Fin.le_last i.castSucc) hu
          refine (IntermediateField.mem_map _).mpr ⟨⟨u, hu_top⟩, ?_, rfl⟩
          change ψ ⟨u, hu_top⟩ ∈ target
          exact (le_sup_left : field' i.castSucc ≤ target)
            (AlgHom.mem_fieldRange.mpr ⟨⟨u, hu⟩, rfl⟩)
        · intro u hu
          rw [Set.mem_singleton_iff] at hu
          subst hu
          refine (IntermediateField.mem_map _).mpr ⟨⟨R.gen i, R.gen_mem_top i⟩, ?_, rfl⟩
          change ψ ⟨R.gen i, R.gen_mem_top i⟩ ∈ target
          exact (le_sup_right : IntermediateField.adjoin K {gen' i} ≤ target)
            (IntermediateField.subset_adjoin K {gen' i} rfl)
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp (hle_T y.2)
      have hzeq : z = incl i.succ y := Subtype.ext hzy
      rw [AlgHom.comp_apply, ← hzeq]
      exact hz
    · intro x hx
      rw [AlgHom.mem_fieldRange] at hx ⊢
      obtain ⟨a, rfl⟩ := hx
      exact ⟨⟨a.1, R.monotone (Fin.castSucc_le_succ i) a.2⟩, rfl⟩
    · refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hgen_succ : R.gen i ∈ R.field i.succ := by
        rw [R.step_eq i]
        exact (le_sup_right :
          IntermediateField.adjoin K {R.gen i} ≤
            R.field i.castSucc ⊔ IntermediateField.adjoin K {R.gen i})
          (IntermediateField.subset_adjoin K {R.gen i} rfl)
      exact AlgHom.mem_fieldRange.mpr ⟨⟨R.gen i, hgen_succ⟩, rfl⟩
  let R' : RadicalChain K (AlgebraicClosure K) n :=
    { field := field'
      deg := R.deg
      gen := gen'
      base_eq := hbase'
      deg_pos := R.deg_pos
      pow_mem := hpow'
      step_eq := hstep' }
  have htop_eq : R'.top = ψ.fieldRange := by
    ext x
    rw [RadicalChain.top_def, AlgHom.mem_fieldRange, AlgHom.mem_fieldRange]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨incl ⟨n, Nat.lt_succ_self n⟩ a, ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨⟨a.1, a.2⟩, ha⟩⟩
  refine ⟨n, R', ⟨{
    toFun := fun w ↦ ⟨ψ (φ w), htop_eq ▸ AlgHom.mem_fieldRange.mpr ⟨φ w, rfl⟩⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun w₁ w₂ ↦ Subtype.ext (by simp)
    map_zero' := Subtype.ext (by simp)
    map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp)
    commutes' := fun k ↦ Subtype.ext (by simp) }⟩⟩

/-! ### Nested sets of normal radical extensions -/

/-- Proof-irrelevant predicate asserting that `A ≤ B` and `B` is a splitting field of `Q : A[X]`
over `A` with respect to the inclusion algebra structure. -/
def IsRelSplittingField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A B : IntermediateField K L) (Q : A[X]) : Prop :=
  ∃ hAB : A ≤ B,
    let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
    IsSplittingField A B Q

/-- Defining characterization of `IsRelSplittingField`. -/
theorem isRelSplittingField_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A B : IntermediateField K L) (Q : A[X]) :
    IsRelSplittingField A B Q ↔
      ∃ hAB : A ≤ B,
        let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
        IsSplittingField A B Q :=
  Iff.rfl

/-- A nested set of normal radical extensions `K = E_0 ⊂ E_1 ⊂ ... ⊂ E_{n+1}` inside an ambient
field extension `L / K`: `E_1` is the splitting field over `K` of `X ^ cyclotomicDeg - 1`, each
`E_i` (`1 ≤ i ≤ n + 1`) is finite normal over `K`, and each step `E_{i+1} ⊂ E_{i+2}` is a
relative splitting field of `∏ ω ∈ rootsBase i, (X ^ stepDeg i - C ω)` with
`stepDeg i ∣ cyclotomicDeg`. -/
structure NestedNormalRadicalExt (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) where
  /-- The intermediate fields `E_0, E_1, ..., E_{n+1}` in the nested tower. -/
  field : Fin (n + 2) → IntermediateField K L
  /-- The base field `E_0` is the bottom intermediate field `⊥`. -/
  base_eq : field 0 = ⊥
  /-- The sequence of intermediate fields `E_0 ≤ E_1 ≤ ... ≤ E_{n+1}` is monotone. -/
  monotone : Monotone field
  /-- The cyclotomic exponent `N > 0` for the initial cyclotomic step `E_1`. -/
  cyclotomicDeg : ℕ
  /-- Positivity of the cyclotomic exponent `cyclotomicDeg`. -/
  cyclotomicDeg_pos : 0 < cyclotomicDeg
  /-- The first extension `E_1` is a splitting field of `X ^ cyclotomicDeg - 1` over `K`. -/
  first_splitting : IsSplittingField K (field 1) (X ^ cyclotomicDeg - 1)
  /-- Each intermediate field `E_1, ..., E_{n+1}` is finite normal over `K`. -/
  normal_step : ∀ i : Fin (n + 1), IsNormalExt K (field i.succ)
  /-- The radical step exponents `k_1, ..., k_n`. -/
  stepDeg : Fin n → ℕ
  /-- Each radical step exponent `stepDeg i` divides `cyclotomicDeg`. -/
  stepDeg_dvd : ∀ i : Fin n, stepDeg i ∣ cyclotomicDeg
  /-- Finite sets of base elements `O_i ⊆ E_{i+1}` whose `(stepDeg i)`-th roots generate
  `E_{i+2}` over `E_{i+1}`. -/
  rootsBase : ∀ i : Fin n, Finset (field i.succ.castSucc)
  /-- Each step `E_{i+2} / E_{i+1}` is a splitting field of
  `∏ ω ∈ rootsBase i, (X ^ stepDeg i - C ω)`. -/
  step_splitting : ∀ i : Fin n,
    IsRelSplittingField (field i.succ.castSucc) (field i.succ.succ)
      (∏ ω ∈ rootsBase i, (X ^ stepDeg i - C ω))

/-- The top intermediate field `E_{n+1}` of a nested set of normal radical extensions
`E : NestedNormalRadicalExt K L n`. -/
def NestedNormalRadicalExt.top {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (E : NestedNormalRadicalExt K L n) : IntermediateField K L :=
  E.field ⟨n + 1, Nat.lt_succ_self (n + 1)⟩

/-- Defining characterization of `NestedNormalRadicalExt.top`. -/
theorem NestedNormalRadicalExt.top_def {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (E : NestedNormalRadicalExt K L n) :
    E.top = E.field ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
  rfl

/-- The initial field `E.field 0` of a nested set of normal radical extensions is `⊥`. -/
@[simp]
theorem NestedNormalRadicalExt.field_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (E : NestedNormalRadicalExt K L n) : E.field 0 = ⊥ :=
  E.base_eq

/-- The top field `E.top` of a nested set of normal radical extensions is finite normal over `K`. -/
theorem NestedNormalRadicalExt.isNormalExt_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (E : NestedNormalRadicalExt K L n) : IsNormalExt K E.top :=
  E.normal_step ⟨n, Nat.lt_succ_self n⟩

/-! ### Normalization of a chain of radical extensions -/

/-- A nested set of normal radical extensions `E : NestedNormalRadicalExt K L n` is a normalization
of a radical chain `R : RadicalChain K Ω n` along a `K`-embedding `ι : Ω →ₐ[K] L` if
`E.cyclotomicDeg = Finset.univ.lcm R.deg` and `(R.field i.succ).map ι ≤ E.field i.succ.succ` for
every `i : Fin n`. -/
structure IsNormalization {K Ω L : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Field L] [Algebra K L] (ι : Ω →ₐ[K] L) {n : ℕ} (R : RadicalChain K Ω n)
    (E : NestedNormalRadicalExt K L n) : Prop where
  /-- The cyclotomic exponent of `E` equals the least common multiple of the radical degrees. -/
  cyclotomicDeg_eq : E.cyclotomicDeg = Finset.univ.lcm R.deg
  /-- Each intermediate field `R_{i+1}` embeds into `E_{i+2}` via `ι`. -/
  incl_step : ∀ i : Fin n, (R.field i.succ).map ι ≤ E.field i.succ.succ

private structure NormStepResult (K Ω L : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [Field L] [Algebra K L] (ι : Ω →ₐ[K] L) (F : IntermediateField K L) (hF : IsNormalExt K F)
    (d : ℕ) (a : Ω) where
  nextField : IntermediateField K L
  baseElem : F
  le_next : F ≤ nextField
  normal_next : IsNormalExt K nextField
  relSplitting :
    IsRelSplittingField F nextField (∏ ω ∈ galoisOrbit K F hF baseElem, (X ^ d - C ω))
  gen_mem : ι a ∈ nextField

private noncomputable def buildNormalizationStep
    (K Ω L : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [Field L] [IsAlgClosed L] [Algebra K L] (ι : Ω →ₐ[K] L)
    (F : IntermediateField K L) (hF : IsNormalExt K F)
    (d : ℕ) (hd : 0 < d) (a : Ω) (ha : ι (a ^ d) ∈ F) :
    NormStepResult K Ω L ι F hF d a := by
  let b : F := ⟨ι (a ^ d), ha⟩
  let Q : K[X] := galoisOrbitMinpoly K F hF b
  have hQ_monic : Q.Monic := monic_galoisOrbitMinpoly K F hF b
  have hQ_map : Q.map (algebraMap K F) = galoisOrbitPoly K F hF b :=
    map_galoisOrbitMinpoly K F hF b
  let Fpoly : K[X] := Q.comp (X ^ d)
  have hdeg_ne : (X ^ d : K[X]).natDegree ≠ 0 := by
    rw [natDegree_X_pow]
    exact Nat.ne_of_gt hd
  have hFpoly_monic : Fpoly.Monic :=
    hQ_monic.comp (monic_X_pow d) hdeg_ne
  have hFpoly_ne : Fpoly ≠ 0 := hFpoly_monic.ne_zero
  let H : K[X] := ((isNormalExt_def K F).mp hF).2.choose
  have hH_spec : H.Separable ∧ IsSplittingField K F H :=
    ((isNormalExt_def K F).mp hF).2.choose_spec
  have hH_ne : H ≠ 0 := hH_spec.1.ne_zero
  have hF_adj : F = IntermediateField.adjoin K (H.rootSet L) :=
    (IntermediateField.isSplittingField_iff.mp hH_spec.2).2
  let F' : IntermediateField K L := IntermediateField.adjoin K ((H * Fpoly).rootSet L)
  have hHF_ne : H * Fpoly ≠ 0 := mul_ne_zero hH_ne hFpoly_ne
  have hrootSet : ((H * Fpoly).rootSet L : Set L) = H.rootSet L ∪ Fpoly.rootSet L := by
    ext x
    simp [mem_rootSet_of_ne hHF_ne, mem_rootSet_of_ne hH_ne, mem_rootSet_of_ne hFpoly_ne]
  have hF'_eq : F' = F ⊔ IntermediateField.adjoin K (Fpoly.rootSet L) := by
    rw [show F' = IntermediateField.adjoin K ((H * Fpoly).rootSet L) from rfl,
      hrootSet, IntermediateField.adjoin_union, ← hF_adj]
  have h_le : F ≤ F' := by
    rw [hF'_eq]
    exact le_sup_left
  have hHF_splits : ((H * Fpoly).map (algebraMap K L)).Splits :=
    IsAlgClosed.splits ((H * Fpoly).map (algebraMap K L))
  have hF'_split : IsSplittingField K F' (H * Fpoly) :=
    IntermediateField.adjoin_rootSet_isSplittingField hHF_splits
  have h_norm : IsNormalExt K F' := by
    have hF'_fin : FiniteDimensional K F' := IsSplittingField.finiteDimensional F' (H * Fpoly)
    let _ : Algebra.IsAlgebraic K F' := Algebra.IsAlgebraic.of_finite K F'
    have hF'_gal : IsGalois K F' :=
      isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField (H * Fpoly)⟩
    exact (isNormalExt_iff_finiteDimensional_and_isGalois K F').mpr ⟨hF'_fin, hF'_gal⟩
  have ha_mem : ι a ∈ F' := by
    have hb_mem : b ∈ galoisOrbit K F hF b :=
      (mem_galoisOrbit_iff K F hF b b).mpr ⟨1, rfl⟩
    have hb_root : aeval b Q = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hQ_map, galoisOrbitPoly_def, eval_prod]
      exact Finset.prod_eq_zero hb_mem (by simp)
    have ha_root : aeval (ι a) Fpoly = 0 := by
      rw [show Fpoly = Q.comp (X ^ d) from rfl, aeval_comp, aeval_X_pow, ← map_pow,
        show ι (a ^ d) = F.val b from rfl, aeval_algHom_apply F.val b Q, hb_root, map_zero]
    have ha_in : ι a ∈ Fpoly.rootSet L := (mem_rootSet_of_ne hFpoly_ne).mpr ha_root
    exact IntermediateField.subset_adjoin K _ (hrootSet ▸ Or.inr ha_in)
  have h_relSplit :
      IsRelSplittingField F F' (∏ ω ∈ galoisOrbit K F hF b, (X ^ d - C ω)) := by
    refine ⟨h_le, ?_⟩
    let _ : Algebra F F' := (IntermediateField.inclusion h_le).toRingHom.toAlgebra
    have htower_K : IsScalarTower K F F' :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    have htower_L : IsScalarTower F F' L :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let G : F[X] := ∏ ω ∈ galoisOrbit K F hF b, (X ^ d - C ω)
    have hG_eq : Fpoly.map (algebraMap K F) = G := by
      rw [show Fpoly = Q.comp (X ^ d) from rfl, Polynomial.map_comp, hQ_map, galoisOrbitPoly_def,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun ω _ ↦ ?_
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hG_splits : (G.map (algebraMap F F')).Splits := by
      rw [← hG_eq, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K F F']
      have hFpoly_L : (Fpoly.map (algebraMap K L)).Splits := by
        have hmul : (H.map (algebraMap K L) * Fpoly.map (algebraMap K L)).Splits := by
          simpa [Polynomial.map_mul] using hHF_splits
        exact Splits.of_dvd hmul
          (mul_ne_zero (Polynomial.map_ne_zero hH_ne) (Polynomial.map_ne_zero hFpoly_ne))
          (dvd_mul_left _ _)
      refine IntermediateField.splits_of_splits hFpoly_L fun x hx ↦ ?_
      exact IntermediateField.subset_adjoin K _ (hrootSet ▸ Or.inr hx)
    have hG_adj : Algebra.adjoin F (G.rootSet F' : Set F') = ⊤ := by
      let S : IntermediateField F F' := IntermediateField.adjoin F (G.rootSet F')
      have hG_ne : G ≠ 0 := hG_eq ▸ Polynomial.map_ne_zero hFpoly_ne
      have hx_alg : ∀ x ∈ (G.rootSet F' : Set F'), IsAlgebraic F x :=
        fun x hx ↦ ⟨G, hG_ne, (mem_rootSet_of_ne hG_ne).mp hx⟩
      have hS_sub : S.toSubalgebra = Algebra.adjoin F (G.rootSet F' : Set F') :=
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hx_alg
      rw [← hS_sub, ← IntermediateField.top_toSubalgebra,
        IntermediateField.toSubalgebra_injective.eq_iff, eq_top_iff]
      let T : IntermediateField K L := (S.restrictScalars K).map F'.val
      have hle_T : F' ≤ T := by
        rw [hF'_eq]
        refine sup_le (fun y hy ↦ ?_) (IntermediateField.adjoin_le_iff.mpr fun r hr ↦ ?_)
        · refine (IntermediateField.mem_map _).mpr ⟨algebraMap F F' ⟨y, hy⟩, ?_, rfl⟩
          exact S.algebraMap_mem ⟨y, hy⟩
        · have hrF' : r ∈ F' := IntermediateField.subset_adjoin K _ (hrootSet ▸ Or.inr hr)
          let r' : F' := ⟨r, hrF'⟩
          have hr'_root : r' ∈ G.rootSet F' := by
            rw [mem_rootSet_of_ne hG_ne, ← hG_eq, aeval_map_algebraMap]
            apply F'.val.injective
            rw [map_zero]
            change F'.val (aeval r' Fpoly) = 0
            rw [← aeval_algHom_apply F'.val r' Fpoly]
            exact (mem_rootSet_of_ne hFpoly_ne).mp hr
          refine (IntermediateField.mem_map _).mpr ⟨r', ?_, rfl⟩
          exact IntermediateField.subset_adjoin F (G.rootSet F') hr'_root
      intro z _
      obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).mp (hle_T z.2)
      have hweq : w = z := Subtype.ext hwz
      exact hweq ▸ hw
    exact ⟨hG_splits, hG_adj⟩
  exact ⟨F', b, h_le, h_norm, h_relSplit, ha_mem⟩

private structure NormTowerState (K Ω L : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [Field L] [Algebra K L] (ι : Ω →ₐ[K] L) {n : ℕ} (R : RadicalChain K Ω n) (k : ℕ) where
  field : IntermediateField K L
  normal : IsNormalExt K field
  incl : ∀ hk : k ≤ n, (R.field ⟨k, Nat.lt_succ_of_le hk⟩).map ι ≤ field

private noncomputable def buildNormalizationTower
    (K Ω L : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [Field L] [IsAlgClosed L] [Algebra K L] (ι : Ω →ₐ[K] L)
    {n : ℕ} (R : RadicalChain K Ω n) :
    (k : ℕ) → NormTowerState K Ω L ι R k
  | 0 =>
    let N : ℕ := Finset.univ.lcm R.deg
    let E1 : IntermediateField K L := IntermediateField.adjoin K ((X ^ N - 1 : K[X]).rootSet L)
    have hE1_split : IsSplittingField K E1 (X ^ N - 1) :=
      IntermediateField.adjoin_rootSet_isSplittingField
        (IsAlgClosed.splits ((X ^ N - 1 : K[X]).map (algebraMap K L)))
    have hE1_norm : IsNormalExt K E1 := by
      have hN_ne : N ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (R.deg_pos i).ne'
      have hsep : (X ^ N - 1 : K[X]).Separable := by
        simpa using Polynomial.separable_X_pow_sub_C (1 : K)
          (Nat.cast_ne_zero.mpr hN_ne) one_ne_zero
      exact (isNormalExt_def K E1).mpr
        ⟨IsSplittingField.finiteDimensional E1 (X ^ N - 1), X ^ N - 1, hsep, hE1_split⟩
    have hincl0 : ∀ hk : 0 ≤ n, (R.field ⟨0, Nat.lt_succ_of_le hk⟩).map ι ≤ E1 := by
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, R.base_eq, IntermediateField.map_bot]
      exact bot_le
    ⟨E1, hE1_norm, hincl0⟩
  | k + 1 =>
    let prev := buildNormalizationTower K Ω L ι R k
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      have hprev_incl : (R.field i.castSucc).map ι ≤ prev.field :=
        prev.incl hk.le
      have ha_mem : ι (R.gen i ^ R.deg i) ∈ prev.field :=
        hprev_incl ((IntermediateField.mem_map _).mpr ⟨R.gen i ^ R.deg i, R.pow_mem i, rfl⟩)
      let step := buildNormalizationStep K Ω L ι prev.field prev.normal
        (R.deg i) (R.deg_pos i) (R.gen i) ha_mem
      have hincl : ∀ hk1 : k + 1 ≤ n,
          (R.field ⟨k + 1, Nat.lt_succ_of_le hk1⟩).map ι ≤ step.nextField := by
        intro hk1
        have hi_succ : (⟨k + 1, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) = i.succ := rfl
        rw [hi_succ, R.step_eq i, IntermediateField.map_sup, IntermediateField.adjoin_map,
          Set.image_singleton]
        refine sup_le (le_trans hprev_incl step.le_next) ?_
        exact IntermediateField.adjoin_le_iff.mpr (by simpa using step.gen_mem)
      ⟨step.nextField, step.normal_next, hincl⟩
    else
      ⟨prev.field, prev.normal, fun hk1 ↦ False.elim (hk (Nat.lt_of_succ_le hk1))⟩

private lemma buildNormalizationTower_le
    (K Ω L : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [Field L] [IsAlgClosed L] [Algebra K L] (ι : Ω →ₐ[K] L)
    {n : ℕ} (R : RadicalChain K Ω n) (k : ℕ) :
    (buildNormalizationTower K Ω L ι R k).field ≤
      (buildNormalizationTower K Ω L ι R (k + 1)).field := by
  dsimp only [buildNormalizationTower]
  split_ifs with hk
  · exact (buildNormalizationStep K Ω L ι _ _ _ (R.deg_pos ⟨k, hk⟩) _ _).le_next
  · exact le_rfl

private lemma buildNormalizationTower_monotone
    (K Ω L : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [Field L] [IsAlgClosed L] [Algebra K L] (ι : Ω →ₐ[K] L)
    {n : ℕ} (R : RadicalChain K Ω n) :
    Monotone (fun k ↦ (buildNormalizationTower K Ω L ι R k).field) :=
  monotone_nat_of_le_succ (buildNormalizationTower_le K Ω L ι R)

/-- Every chain of radical extensions `R : RadicalChain K Ω n` over a field `K` of
characteristic zero admits a normalization inside any algebraically closed extension `L / K`
along any `K`-algebra homomorphism `ι : Ω →ₐ[K] L`. -/
theorem exists_normalization_in
    (K Ω L : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [Field L] [IsAlgClosed L] [Algebra K L] (ι : Ω →ₐ[K] L)
    {n : ℕ} (R : RadicalChain K Ω n) :
    ∃ E : NestedNormalRadicalExt K L n, IsNormalization ι R E := by
  let tower := buildNormalizationTower K Ω L ι R
  let fieldE : Fin (n + 2) → IntermediateField K L :=
    Fin.cases ⊥ (fun k : Fin (n + 1) ↦ (tower k.1).field)
  have hmono : Monotone fieldE := by
    intro j₁ j₂ hj
    induction j₁ using Fin.cases with
    | zero => exact bot_le
    | succ k₁ =>
      induction j₂ using Fin.cases with
      | zero => exact False.elim (Nat.not_lt_zero k₁.1 hj)
      | succ k₂ =>
        exact buildNormalizationTower_monotone K Ω L ι R (Nat.succ_le_succ_iff.mp hj)
  let N : ℕ := Finset.univ.lcm R.deg
  have hN_pos : 0 < N :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (R.deg_pos i).ne')
  have hfirst : IsSplittingField K (fieldE 1) (X ^ N - 1) := by
    have h1 : fieldE 1 = IntermediateField.adjoin K ((X ^ N - 1 : K[X]).rootSet L) := rfl
    rw [h1]
    exact IntermediateField.adjoin_rootSet_isSplittingField
      (IsAlgClosed.splits ((X ^ N - 1 : K[X]).map (algebraMap K L)))
  have hnorm : ∀ i : Fin (n + 1), IsNormalExt K (fieldE i.succ) :=
    fun i ↦ (tower i.1).normal
  let rootsBase : ∀ i : Fin n, Finset (fieldE i.succ.castSucc) := fun i ↦
    let hprev_incl : (R.field i.castSucc).map ι ≤ (tower i.1).field :=
      (tower i.1).incl i.isLt.le
    let ha_mem : ι (R.gen i ^ R.deg i) ∈ (tower i.1).field :=
      hprev_incl ((IntermediateField.mem_map _).mpr ⟨R.gen i ^ R.deg i, R.pow_mem i, rfl⟩)
    let step := buildNormalizationStep K Ω L ι (tower i.1).field (tower i.1).normal
      (R.deg i) (R.deg_pos i) (R.gen i) ha_mem
    galoisOrbit K (fieldE i.succ.castSucc) (hnorm i.castSucc) step.baseElem
  have hstep_split : ∀ i : Fin n,
      IsRelSplittingField (fieldE i.succ.castSucc) (fieldE i.succ.succ)
        (∏ ω ∈ rootsBase i, (X ^ R.deg i - C ω)) := by
    intro i
    let hprev_incl : (R.field i.castSucc).map ι ≤ (tower i.1).field :=
      (tower i.1).incl i.isLt.le
    let ha_mem : ι (R.gen i ^ R.deg i) ∈ (tower i.1).field :=
      hprev_incl ((IntermediateField.mem_map _).mpr ⟨R.gen i ^ R.deg i, R.pow_mem i, rfl⟩)
    let step := buildNormalizationStep K Ω L ι (tower i.1).field (tower i.1).normal
      (R.deg i) (R.deg_pos i) (R.gen i) ha_mem
    have hnext_eq : fieldE i.succ.succ = step.nextField := by
      change (tower (i.1 + 1)).field = step.nextField
      dsimp only [tower, buildNormalizationTower]
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt i.isLt)
    rw [hnext_eq]
    exact step.relSplitting
  let E : NestedNormalRadicalExt K L n :=
    { field := fieldE
      base_eq := rfl
      monotone := hmono
      cyclotomicDeg := N
      cyclotomicDeg_pos := hN_pos
      first_splitting := hfirst
      normal_step := hnorm
      stepDeg := R.deg
      stepDeg_dvd := fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)
      rootsBase := rootsBase
      step_splitting := hstep_split }
  have hincl_step : ∀ i : Fin n, (R.field i.succ).map ι ≤ E.field i.succ.succ :=
    fun i ↦ (tower (i.1 + 1)).incl i.isLt
  exact ⟨E, ⟨rfl, hincl_step⟩⟩

/-- Every chain of radical extensions `R : RadicalChain K Ω n` over a field `K` of
characteristic zero admits a normalization inside `AlgebraicClosure Ω` along the canonical
scalar-tower embedding `IsScalarTower.toAlgHom K Ω (AlgebraicClosure Ω)`. -/
theorem exists_normalization
    (K Ω : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {n : ℕ} (R : RadicalChain K Ω n) :
    ∃ E : NestedNormalRadicalExt K (AlgebraicClosure Ω) n,
      IsNormalization (IsScalarTower.toAlgHom K Ω (AlgebraicClosure Ω)) R E :=
  exists_normalization_in K Ω (AlgebraicClosure Ω)
    (IsScalarTower.toAlgHom K Ω (AlgebraicClosure Ω)) R

/-- Every chain of radical extensions `R : RadicalChain K Ω n` inside an algebraically closed
extension `Ω` over a field `K` of characteristic zero admits a normalization inside `Ω` along
`AlgHom.id K Ω`. -/
theorem exists_normalization_self
    (K Ω : Type*) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {n : ℕ} (R : RadicalChain K Ω n) :
    ∃ E : NestedNormalRadicalExt K Ω n, IsNormalization (AlgHom.id K Ω) R E :=
  exists_normalization_in K Ω Ω (AlgHom.id K Ω) R

/-- For any normalization `hN : IsNormalization ι R E`, the image of `R.top` under `ι` is
contained in `E.top`. -/
theorem RadicalChain.map_top_le_normalization_top
    {K Ω L : Type*} [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L]
    {ι : Ω →ₐ[K] L} {n : ℕ} {R : RadicalChain K Ω n} {E : NestedNormalRadicalExt K L n}
    (hN : IsNormalization ι R E) :
    R.top.map ι ≤ E.top := by
  cases n with
  | zero =>
    rw [RadicalChain.top_def]
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
    rw [h0, R.base_eq, IntermediateField.map_bot]
    exact bot_le
  | succ m =>
    let i : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hR : R.top = R.field i.succ := rfl
    have hE : E.top = E.field i.succ.succ := rfl
    rw [hR, hE]
    exact hN.incl_step i

/-- Given a normalization `hN : IsNormalization ι R E`, `ι` restricts to a `K`-algebra
homomorphism `R.top →ₐ[K] E.top`. -/
noncomputable def RadicalChain.topToNormalizationTop
    {K Ω L : Type*} [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L]
    {ι : Ω →ₐ[K] L} {n : ℕ} {R : RadicalChain K Ω n} {E : NestedNormalRadicalExt K L n}
    (hN : IsNormalization ι R E) : R.top →ₐ[K] E.top where
  toFun x :=
    ⟨ι x.1, R.map_top_le_normalization_top hN
      ((IntermediateField.mem_map _).mpr ⟨x.1, x.2, rfl⟩)⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι x.1 y.1)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι x.1 y.1)
  commutes' k := Subtype.ext (ι.commutes k)

/-- The underlying element in `L` of `R.topToNormalizationTop hN x` is `ι x`. -/
@[simp]
theorem RadicalChain.coe_topToNormalizationTop_apply
    {K Ω L : Type*} [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L]
    {ι : Ω →ₐ[K] L} {n : ℕ} {R : RadicalChain K Ω n} {E : NestedNormalRadicalExt K L n}
    (hN : IsNormalization ι R E) (x : R.top) :
    (R.topToNormalizationTop hN x : L) = ι x :=
  rfl

end Papers.arxiv_2604_08642
