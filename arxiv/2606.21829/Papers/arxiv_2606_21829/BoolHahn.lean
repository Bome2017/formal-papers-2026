module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristhian Garay-López, Johana
   Luviano-Flores, Carla Valencia-Negrete, "Elementary solutions of ordinary tropical
   differential equations, and vanishing orders of solutions of algebraic differential
   equations", arXiv:2606.21829v1 (https://arxiv.org/abs/2606.21829). Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.RingTheory.Derivation.Tropical
public import PaperLib.Topology.Order.WellOrderedSet
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Valuation

/-!
# Boolean Hahn Series and Tropical Differential Operators

This module formalizes Boolean Hahn series `HahnSeries Γ BoolSemifield` (`Γ = ℕ, ℤ, ℝ`),
support maps, embeddings between monoids `ℕ ↪ ℤ ↪ ℝ`, formal tropical differentiation
`tropDeriv`, differential monomials (`diffOrder`, `diffDeg`, `diffMonomialEval`), and bridges
to `PowerSeries.tropDerivVal` and `MvPolynomial.tropDiffMonomialEval`.

## Main declarations

- `support_hahnSeries_countable`, `boolSemifield_ne_zero_iff`, `boolHahnEquivWF`,
  `support_bool_add`, `support_bool_mul`
- `suppMap`, `orderTop_suppMap`, `natToIntBool`, `intToRealBool`, `natToRealBool`
- `tropDeriv`, `mem_support_iterate_tropDeriv`, `toPowerSeries_tropDeriv`,
  `orderTop_iterate_tropDeriv_nat_eq_tropDerivVal`
- `diffOrder`, `diffDeg`, `diffMonomialEval`, `orderTop_mul_bool`, `orderTop_diffMonomialEval`,
  `orderTop_diffMonomialEval_nat_eq_tropDiffMonomialEval`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Boolean Hahn series, well-ordered subsets, and support maps -/

section BoolHahnSeries

/-- Every Hahn series with exponents in `ℝ` has countable support, unconditionally from
well-foundedness of supports in `ℝ`. -/
theorem support_hahnSeries_countable {R : Type*} [Zero R] (x : HahnSeries ℝ R) :
    x.support.Countable :=
  x.isWF_support.countable

/-- Any element of `BoolSemifield` is nonzero if and only if it equals `1`. -/
theorem boolSemifield_ne_zero_iff {b : BoolSemifield} : b ≠ 0 ↔ b = 1 :=
  BoolSemifield.ne_zero_iff_eq_one

/-- Canonical equivalence identifying `HahnSeries Γ BoolSemifield` with well-founded
(`IsWF`) subsets of a linearly ordered exponent type `Γ` (`ex:BPS`). -/
noncomputable def boolHahnEquivWF (Γ : Type*) [LinearOrder Γ] :
    HahnSeries Γ BoolSemifield ≃ { A : Set Γ // A.IsWF } where
  toFun φ := ⟨φ.support, φ.isWF_support⟩
  invFun A :=
    { coeff := fun g ↦ by classical exact if g ∈ A.1 then 1 else 0
      isPWO_support' := by
        have hsupp : (Function.support fun g : Γ ↦
            (by classical exact if g ∈ A.1 then (1 : BoolSemifield) else 0)) = A.1 := by
          ext g; classical simp
        rw [hsupp]
        exact A.2.isPWO }
  left_inv φ := by
    ext g; classical simp only [mem_support, ne_eq]
    by_cases hg : φ.coeff g = 0
    · simp [hg]
    · simp [BoolSemifield.ne_zero_iff_eq_one.mp hg]
  right_inv A := by
    apply Subtype.ext; ext g; classical simp

/-- Definitional formula for `boolHahnEquivWF`. -/
theorem boolHahnEquivWF_def {Γ : Type*} [LinearOrder Γ] (φ : HahnSeries Γ BoolSemifield) :
    (boolHahnEquivWF Γ φ).1 = φ.support := by
  rfl

@[simp]
theorem boolHahnEquivWF_apply {Γ : Type*} [LinearOrder Γ]
    (φ : HahnSeries Γ BoolSemifield) : (boolHahnEquivWF Γ φ).1 = φ.support := by
  rfl

@[simp]
theorem support_boolHahnEquivWF_symm {Γ : Type*} [LinearOrder Γ]
    (A : { A : Set Γ // A.IsWF }) : ((boolHahnEquivWF Γ).symm A).support = A.1 := by
  ext g; classical simp [boolHahnEquivWF]

@[simp]
theorem coeff_boolHahnEquivWF_symm {Γ : Type*} [LinearOrder Γ]
    (A : { A : Set Γ // A.IsWF }) (g : Γ) [Decidable (g ∈ A.1)] :
    ((boolHahnEquivWF Γ).symm A).coeff g = if g ∈ A.1 then 1 else 0 := by
  by_cases h : g ∈ A.1 <;> simp [boolHahnEquivWF, h]

@[simp]
theorem support_bool_add {Γ : Type*} [LinearOrder Γ]
    (φ ψ : HahnSeries Γ BoolSemifield) : (φ + ψ).support = φ.support ∪ ψ.support := by
  ext g; simp only [mem_support, coeff_add, Set.mem_union, ne_eq]
  rcases BoolSemifield.eq_zero_or_eq_one (φ.coeff g) with h1 | h1 <;>
    rcases BoolSemifield.eq_zero_or_eq_one (ψ.coeff g) with h2 | h2 <;>
    simp [h1, h2]

@[simp]
theorem support_bool_mul {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] (φ ψ : HahnSeries Γ BoolSemifield) :
    (φ * ψ).support = { c : Γ | ∃ a ∈ φ.support, ∃ b ∈ ψ.support, a + b = c } := by
  classical
  ext c
  simp only [mem_support, coeff_mul, Set.mem_ofPred_eq, ne_eq]
  constructor
  · intro hc
    by_contra hnone
    have hsum : (∑ ij ∈ Finset.antidiagonal φ.isPWO_support ψ.isPWO_support c,
        φ.coeff ij.1 * ψ.coeff ij.2) = 0 := by
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      exact absurd ⟨ij.1, hij.1, ij.2, hij.2.1, hij.2.2⟩ hnone
    exact hc hsum
  · rintro ⟨a, ha, b, hb, hab⟩
    have hmem : (a, b) ∈ Finset.antidiagonal φ.isPWO_support ψ.isPWO_support c :=
      Finset.mem_antidiagonal.mpr ⟨ha, hb, hab⟩
    have hterm : φ.coeff a * ψ.coeff b = 1 := by
      have ha1 : φ.coeff a = 1 := BoolSemifield.ne_zero_iff_eq_one.mp ((mem_support _ _).mp ha)
      have hb1 : ψ.coeff b = 1 := BoolSemifield.ne_zero_iff_eq_one.mp ((mem_support _ _).mp hb)
      rw [ha1, hb1, mul_one]
    intro hzero
    have hterm0 : φ.coeff a * ψ.coeff b = 0 := by
      have hsplit := Finset.add_sum_erase
        (Finset.antidiagonal φ.isPWO_support ψ.isPWO_support c)
        (fun ij ↦ φ.coeff ij.1 * ψ.coeff ij.2) hmem
      rw [hzero] at hsplit
      dsimp only at hsplit
      exact IsZeroSumFree.eq_zero_of_add_eq_zero_left hsplit
    exact one_ne_zero (hterm.symm.trans hterm0)

/-- The Boolean support series map `Supp : R⟦Γ⟧ → BoolSemifield⟦Γ⟧` induced by the
trivial Boolean valuation `BoolSemifield.trivialVal`. -/
noncomputable def suppMap (Γ R : Type*) [PartialOrder Γ] [Zero R]
    (x : HahnSeries Γ R) : HahnSeries Γ BoolSemifield :=
  x.map ({ toFun := BoolSemifield.trivialVal, map_zero' := BoolSemifield.trivialVal_zero } :
    ZeroHom R BoolSemifield)

/-- Definitional formula for `suppMap`. -/
theorem suppMap_def {Γ R : Type*} [PartialOrder Γ] [Zero R] (x : HahnSeries Γ R) :
    suppMap Γ R x = x.map
      ({ toFun := BoolSemifield.trivialVal, map_zero' := BoolSemifield.trivialVal_zero } :
        ZeroHom R BoolSemifield) := by
  rfl

@[simp]
theorem coeff_suppMap {Γ R : Type*} [PartialOrder Γ] [Zero R] (x : HahnSeries Γ R)
    (g : Γ) : (suppMap Γ R x).coeff g = BoolSemifield.trivialVal (x.coeff g) := by
  simp [suppMap]

@[simp]
theorem support_suppMap {Γ R : Type*} [PartialOrder Γ] [Zero R] (x : HahnSeries Γ R) :
    (suppMap Γ R x).support = x.support := by
  ext g; simp [mem_support]

@[simp]
theorem suppMap_eq_zero_iff {Γ R : Type*} [PartialOrder Γ] [Zero R]
    {x : HahnSeries Γ R} : suppMap Γ R x = 0 ↔ x = 0 := by
  rw [← support_eq_empty_iff, support_suppMap, support_eq_empty_iff]

/-- Commutativity of `orderTop` with `suppMap` (`eq:ord_comm_with_supp`). -/
@[simp]
theorem orderTop_suppMap {Γ R : Type*} [LinearOrder Γ] [Zero R] (x : HahnSeries Γ R) :
    (suppMap Γ R x).orderTop = x.orderTop := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [orderTop_zero]
  · rw [orderTop_of_ne_zero hx]
    refine orderTop_eq_of_le ?_ fun g hg ↦ ?_
    · rw [support_suppMap]
      exact x.isWF_support.min_mem (support_nonempty_iff.mpr hx)
    · rw [support_suppMap] at hg
      exact x.isWF_support.min_le _ hg

theorem support_embDomain_eq {Γ Γ' R : Type*} [PartialOrder Γ] [PartialOrder Γ'] [Zero R]
    (f : Γ ↪o Γ') (x : HahnSeries Γ R) :
    (HahnSeries.embDomain f x).support = f '' x.support := by
  refine subset_antisymm HahnSeries.support_embDomain_subset ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_support, HahnSeries.embDomain_coeff]
  exact (mem_support _ _).mp hg

/-- Canonical order-preserving embedding of Boolean formal power series `BoolSemifield⟦ℕ⟧`
into Boolean Laurent series `BoolSemifield⟦ℤ⟧`. -/
noncomputable def natToIntBool :
    HahnSeries ℕ BoolSemifield →+* HahnSeries ℤ BoolSemifield :=
  HahnSeries.embDomainRingHom (Nat.castAddMonoidHom ℤ) Nat.cast_injective fun _ _ ↦ Nat.cast_le

/-- Canonical order-preserving embedding of Boolean Laurent series `BoolSemifield⟦ℤ⟧`
into Boolean real Hahn series `BoolSemifield⟦ℝ⟧`. -/
noncomputable def intToRealBool :
    HahnSeries ℤ BoolSemifield →+* HahnSeries ℝ BoolSemifield :=
  HahnSeries.embDomainRingHom (Int.castRingHom ℝ).toAddMonoidHom Int.cast_injective
    fun _ _ ↦ Int.cast_le

/-- Canonical order-preserving embedding of Boolean power series `BoolSemifield⟦ℕ⟧`
into Boolean real Hahn series `BoolSemifield⟦ℝ⟧`. -/
noncomputable def natToRealBool :
    HahnSeries ℕ BoolSemifield →+* HahnSeries ℝ BoolSemifield :=
  HahnSeries.embDomainRingHom (Nat.castAddMonoidHom ℝ) Nat.cast_injective fun _ _ ↦ Nat.cast_le

@[simp]
theorem support_natToIntBool (φ : HahnSeries ℕ BoolSemifield) :
    (natToIntBool φ).support = (Nat.cast '' φ.support : Set ℤ) := by
  change (HahnSeries.embDomain _ φ).support = _
  rw [support_embDomain_eq]
  ext z; simp

@[simp]
theorem support_intToRealBool (φ : HahnSeries ℤ BoolSemifield) :
    (intToRealBool φ).support = (Int.cast '' φ.support : Set ℝ) := by
  change (HahnSeries.embDomain _ φ).support = _
  rw [support_embDomain_eq]
  ext r; simp

@[simp]
theorem support_natToRealBool (φ : HahnSeries ℕ BoolSemifield) :
    (natToRealBool φ).support = (Nat.cast '' φ.support : Set ℝ) := by
  change (HahnSeries.embDomain _ φ).support = _
  rw [support_embDomain_eq]
  ext r; simp

@[simp]
theorem orderTop_natToIntBool (φ : HahnSeries ℕ BoolSemifield) :
    (natToIntBool φ).orderTop = WithTop.map Nat.cast φ.orderTop := by
  change (HahnSeries.embDomain _ φ).orderTop = _
  exact HahnSeries.orderTop_embDomain

@[simp]
theorem orderTop_intToRealBool (φ : HahnSeries ℤ BoolSemifield) :
    (intToRealBool φ).orderTop = WithTop.map Int.cast φ.orderTop := by
  change (HahnSeries.embDomain _ φ).orderTop = _
  exact HahnSeries.orderTop_embDomain

@[simp]
theorem orderTop_natToRealBool (φ : HahnSeries ℕ BoolSemifield) :
    (natToRealBool φ).orderTop = WithTop.map Nat.cast φ.orderTop := by
  change (HahnSeries.embDomain _ φ).orderTop = _
  exact HahnSeries.orderTop_embDomain

end BoolHahnSeries

/-! ### 2. Tropical formal differentiation and differential monomials -/

section TropDiffOp

private lemma preimage_add_const_isPWO {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {s : Set Γ} (hs : s.IsPWO) (c : Γ) :
    { g : Γ | g + c ∈ s }.IsPWO := by
  rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq] at hs ⊢
  intro f hf hmem
  exact hs (fun n ↦ f n + c) (fun _ _ hab ↦ by dsimp only; have := hf hab; gcongr) hmem

/-- Formal tropical derivative `d/dt : BoolSemifield⟦Γ⟧ → BoolSemifield⟦Γ⟧`, shifting every
nonzero exponent `a ≠ 0` to `a - 1` and annihilating exponent `0`. -/
noncomputable def tropDeriv {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (φ : HahnSeries Γ BoolSemifield) :
    HahnSeries Γ BoolSemifield where
  coeff g := by classical exact if g + 1 = 0 then 0 else φ.coeff (g + 1)
  isPWO_support' := by
    refine (preimage_add_const_isPWO φ.isPWO_support (1 : Γ)).mono ?_
    intro g hg
    classical
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hg ⊢
    split_ifs at hg with h
    · exact absurd rfl hg
    · exact hg

/-- Definitional coefficient formula for `tropDeriv`. -/
theorem coeff_tropDeriv {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (φ : HahnSeries Γ BoolSemifield) (g : Γ) :
    (tropDeriv φ).coeff g = (by classical exact if g + 1 = 0 then 0 else φ.coeff (g + 1)) := by
  rfl

theorem mem_support_tropDeriv {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] {φ : HahnSeries Γ BoolSemifield} {g : Γ} :
    g ∈ (tropDeriv φ).support ↔ g + 1 ≠ 0 ∧ g + 1 ∈ φ.support := by
  classical
  simp only [mem_support, coeff_tropDeriv, ne_eq]
  split_ifs with h <;> simp [h]

@[simp]
theorem tropDeriv_zero {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] : tropDeriv (0 : HahnSeries Γ BoolSemifield) = 0 := by
  ext g; classical simp [coeff_tropDeriv]

@[simp]
theorem tropDeriv_add {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (φ ψ : HahnSeries Γ BoolSemifield) :
    tropDeriv (φ + ψ) = tropDeriv φ + tropDeriv ψ := by
  ext g; classical
  simp only [coeff_tropDeriv, coeff_add]
  split_ifs with h <;> simp

/-- Support membership characterization for the `j`-th iterate of `tropDeriv`. -/
theorem mem_support_iterate_tropDeriv {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (φ : HahnSeries Γ BoolSemifield) (j : ℕ) (g : Γ) :
    g ∈ (tropDeriv^[j] φ).support ↔
      g + j • (1 : Γ) ∈ φ.support ∧ ∀ m < j, g + j • (1 : Γ) ≠ m • (1 : Γ) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', mem_support_tropDeriv, ih (g + 1)]
    have hshift : (g + 1) + j • (1 : Γ) = g + (j + 1) • (1 : Γ) := by
      rw [add_assoc, ← succ_nsmul']
    rw [hshift]
    constructor
    · rintro ⟨hg1, hmem, hlt⟩
      refine ⟨hmem, fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm_eq
      · exact hlt m hm'
      · rw [hm_eq]
        intro heq
        have heq' : g + 1 + j • (1 : Γ) = 0 + j • (1 : Γ) := by
          rw [zero_add]; exact hshift.trans heq
        exact hg1 (add_right_cancel heq')
    · rintro ⟨hmem, hall⟩
      refine ⟨fun hg1 ↦ ?_, hmem, fun m hm ↦ hall m (Nat.lt_succ_of_lt hm)⟩
      have hbad : g + (j + 1) • (1 : Γ) = j • (1 : Γ) := by
        rw [← hshift, hg1, zero_add]
      exact hall j (Nat.lt_succ_self j) hbad

/-- Compatibility of `tropDeriv` on `BoolSemifield⟦ℕ⟧` with `PowerSeries.derivative`. -/
theorem toPowerSeries_tropDeriv (φ : HahnSeries ℕ BoolSemifield) :
    HahnSeries.toPowerSeries (tropDeriv φ) =
      PowerSeries.derivative (HahnSeries.toPowerSeries φ) := by
  apply PowerSeries.ext; intro n
  rw [HahnSeries.coeff_toPowerSeries, coeff_tropDeriv, PowerSeries.coeff_derivative,
    HahnSeries.coeff_toPowerSeries, ite_eq_right (Nat.add_one_ne_zero n)]
  have hsmul : ((n + 1 : ℕ) : BoolSemifield) = 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ih, BoolSemifield.one_add_one]
  rw [Nat.cast_add, Nat.cast_one] at hsmul
  rw [hsmul, mul_one]

/-- Bridge on `Γ = ℕ`: `orderTop ((tropDeriv)^[i] φ)` matches `PowerSeries.tropDerivVal`
from `PaperLib.RingTheory.Derivation.Tropical`. -/
theorem orderTop_iterate_tropDeriv_nat_eq_tropDerivVal (φ : HahnSeries ℕ BoolSemifield)
    (i : ℕ) :
    ((tropDeriv^[i] φ).orderTop : ℕ∞) = PowerSeries.tropDerivVal i φ.support := by
  have hset : (tropDeriv^[i] φ).support = { k : ℕ | k + i ∈ φ.support } := by
    ext k; rw [mem_support_iterate_tropDeriv]
    simp only [smul_eq_mul, mul_one, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, fun m hm ↦ by omega⟩⟩
  by_cases hzero : tropDeriv^[i] φ = 0
  · have hsupp_empty : { k : ℕ | k + i ∈ φ.support } = ∅ := by rw [← hset, hzero, support_zero]
    have hlt : ∀ a ∈ φ.support, a < i := by
      intro a ha; by_contra hge
      have hmem : a - i ∈ { k : ℕ | k + i ∈ φ.support } := by
        simp only [Set.mem_ofPred_eq]; rwa [Nat.sub_add_cancel (le_of_not_gt hge)]
      rw [hsupp_empty] at hmem; exact hmem
    rw [hzero, orderTop_zero, PowerSeries.tropDerivVal_eq_top_iff.mpr hlt]
    rfl
  · have hmem : (tropDeriv^[i] φ).order ∈ (tropDeriv^[i] φ).support :=
      (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hzero)
    have hle : ∀ k ∈ (tropDeriv^[i] φ).support, (tropDeriv^[i] φ).order ≤ k :=
      fun k hk ↦ HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hk)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hzero]
    rw [hset] at hmem hle
    have hk_mem : (tropDeriv^[i] φ).order + i ∈ φ.support := hmem
    have hik : i ≤ (tropDeriv^[i] φ).order + i := Nat.le_add_left i _
    have hmin : ∀ a ∈ φ.support, i ≤ a → (tropDeriv^[i] φ).order + i ≤ a := by
      intro a ha hia
      have := hle (a - i) (by simp only [Set.mem_ofPred_eq]; rwa [Nat.sub_add_cancel hia])
      omega
    have hval : PowerSeries.tropDerivVal i φ.support =
        (((tropDeriv^[i] φ).order + i - i : ℕ) : ℕ∞) := by
      refine le_antisymm (PowerSeries.tropDerivVal_le_of_mem hk_mem hik) (le_sInf ?_)
      rintro _ ⟨a, ⟨ha, hia⟩, rfl⟩
      exact Nat.cast_le.mpr (by have := hmin a ha hia; omega)
    rw [Nat.add_sub_cancel] at hval
    exact hval.symm

/-- Order `ord(M) = max {i | M i ≠ 0}` of a differential monomial `M : ℕ →₀ ℕ`. -/
def diffOrder (M : ℕ →₀ ℕ) : ℕ := M.support.sup id

/-- Definitional formula for `diffOrder`. -/
theorem diffOrder_def (M : ℕ →₀ ℕ) : diffOrder M = M.support.sup id := by
  rfl

/-- Degree `deg(M) = ∑ i, M i` of a differential monomial `M : ℕ →₀ ℕ`. -/
def diffDeg (M : ℕ →₀ ℕ) : ℕ := M.sum fun _ m ↦ m

/-- Definitional formula for `diffDeg`. -/
theorem diffDeg_def (M : ℕ →₀ ℕ) : diffDeg M = M.sum fun _ m ↦ m := by
  rfl

theorem diffDeg_eq_sum (M : ℕ →₀ ℕ) : diffDeg M = ∑ i ∈ M.support, M i := by
  rw [diffDeg_def, Finsupp.sum]

theorem diffOrder_mem_support {M : ℕ →₀ ℕ} (hM : M ≠ 0) : diffOrder M ∈ M.support := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hM
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup M.support ⟨j, hj⟩ id
  simpa [diffOrder_def, hsup] using hm

@[simp]
theorem diffOrder_zero : diffOrder 0 = 0 := by simp [diffOrder]

@[simp]
theorem diffDeg_zero : diffDeg 0 = 0 := by simp [diffDeg]

@[simp]
theorem diffOrder_single (i : ℕ) {m : ℕ} (hm : m ≠ 0) :
    diffOrder (Finsupp.single i m) = i := by
  simp [diffOrder, hm]

@[simp]
theorem diffDeg_single (i m : ℕ) : diffDeg (Finsupp.single i m) = m := by
  simp [diffDeg]

theorem le_diffOrder_of_ne_zero {M : ℕ →₀ ℕ} {i : ℕ} (hi : M i ≠ 0) : i ≤ diffOrder M :=
  Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hi)

theorem diffOrder_le_iff {M : ℕ →₀ ℕ} {k : ℕ} :
    diffOrder M ≤ k ↔ ∀ i ∈ M.support, i ≤ k := by
  simp [diffOrder]

theorem diffDeg_pos_iff {M : ℕ →₀ ℕ} : 0 < diffDeg M ↔ M ≠ 0 := by
  classical
  simp only [diffDeg, Finsupp.sum]
  constructor
  · intro h h0; subst h0; simp at h
  · intro hne
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hpos : 0 < M i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Differential evaluation `E_M(φ) = ∏_i (d^i φ / dt^i)^{M i}` in `BoolSemifield⟦Γ⟧`. -/
noncomputable def diffMonomialEval {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (M : ℕ →₀ ℕ) (φ : HahnSeries Γ BoolSemifield) :
    HahnSeries Γ BoolSemifield :=
  M.prod fun i m ↦ (tropDeriv^[i] φ) ^ m

/-- Definitional formula for `diffMonomialEval`. -/
theorem diffMonomialEval_def {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (M : ℕ →₀ ℕ) (φ : HahnSeries Γ BoolSemifield) :
    diffMonomialEval M φ = M.prod fun i m ↦ (tropDeriv^[i] φ) ^ m := by
  rfl

@[simp]
theorem diffMonomialEval_zero_monomial {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (φ : HahnSeries Γ BoolSemifield) :
    diffMonomialEval 0 φ = 1 := by
  simp [diffMonomialEval]

@[simp]
theorem diffMonomialEval_single {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (i m : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    diffMonomialEval (Finsupp.single i m) φ = (tropDeriv^[i] φ) ^ m := by
  simp [diffMonomialEval]

theorem orderTop_mul_bool {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] (x y : HahnSeries Γ BoolSemifield) :
    (x * y).orderTop = x.orderTop + y.orderTop :=
  HahnSeries.orderTop_mul x y

theorem orderTop_pow_bool {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] (x : HahnSeries Γ BoolSemifield) (m : ℕ) :
    (x ^ m).orderTop = m • x.orderTop := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, orderTop_mul_bool, ih, succ_nsmul]

/-- Exact valuation formula `ord_t(E_M(φ)) = ∑_i M(i) • ord_t(d^i φ / dt^i)` in `WithTop Γ`. -/
theorem orderTop_diffMonomialEval {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (M : ℕ →₀ ℕ) (φ : HahnSeries Γ BoolSemifield) :
    (diffMonomialEval M φ).orderTop = M.sum fun i m ↦ m • (tropDeriv^[i] φ).orderTop := by
  rw [diffMonomialEval_def, Finsupp.prod, Finsupp.sum]
  induction M.support using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, orderTop_mul_bool, orderTop_pow_bool, ih]

/-- Exact agreement on `Γ = ℕ` with `MvPolynomial.tropDiffMonomialEval`. -/
theorem orderTop_diffMonomialEval_nat_eq_tropDiffMonomialEval (M : ℕ →₀ ℕ)
    (φ : HahnSeries ℕ BoolSemifield) :
    ((diffMonomialEval M φ).orderTop : ℕ∞) = MvPolynomial.tropDiffMonomialEval M φ.support := by
  rw [orderTop_diffMonomialEval, MvPolynomial.tropDiffMonomialEval_def, Finsupp.sum, Finsupp.sum]
  induction M.support using Finset.induction_on with
  | empty => rfl
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hadd : ∀ x y : WithTop ℕ,
        (((x + y : WithTop ℕ) : ℕ∞)) = (x : ℕ∞) + (y : ℕ∞) := by
      intro x y; rcases x with _ | u <;> rcases y with _ | v <;> rfl
    rw [hadd, ih]
    congr 1
    rw [← orderTop_iterate_tropDeriv_nat_eq_tropDerivVal φ a]
    have hnsmul : ∀ (m : ℕ) (x : WithTop ℕ),
        ((m • x : WithTop ℕ) : ℕ∞) = m • (x : ℕ∞) := by
      intro m x
      induction m with
      | zero => rfl
      | succ m _ => rw [succ_nsmul]
    exact hnsmul (M a) (tropDeriv^[a] φ).orderTop

end TropDiffOp

end Papers.arxiv_2606_21829
