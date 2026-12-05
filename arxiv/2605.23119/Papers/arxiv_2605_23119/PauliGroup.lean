module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2605_23119.Defs
public import Papers.arxiv_2605_23119.SymplecticCodes

import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Generalized Pauli Group, Projective Projection `τ`, and Constructive Lifts

Formalization of Section 2.3 (lines 275–319) of Guanmin Guo and Ruihu Li, *Construction of EAQECCs
with imperfect ebits* (`arXiv:2605.23119v1`).

## Main declarations

- `Papers.arxiv_2605_23119.traceSymplecticInner`: trace-symplectic inner product
  `tr_{F / ZMod p}(⟨x, y⟩_s) ∈ ZMod p`.
- `Papers.arxiv_2605_23119.pauliTau`, `Papers.arxiv_2605_23119.pauliTau_mul`,
  `Papers.arxiv_2605_23119.pauliTau_eq_zero_iff_mem_center`: projective projection `τ` from
  `Matrix.quditPauliGroup` onto `SymplecticSpace`.
- `Papers.arxiv_2605_23119.commute_quditPauliGroup_iff`,
  `Papers.arxiv_2605_23119.isAbelian_iff_traceSymplecticIsotropic`,
  `Papers.arxiv_2605_23119.isAbelian_iff_symplecticIsotropic_zmod`,
  `Papers.arxiv_2605_23119.isAbelian_iff_isSymplecticIsotropic_zmod`: commutation and Abelian
  subgroup characterizations in `Matrix.quditPauliGroup`.
- `Papers.arxiv_2605_23119.pauliWeight_eq_zero_iff`,
  `Papers.arxiv_2605_23119.strictPauliSubgroup`,
  `Papers.arxiv_2605_23119.pauliLiftGroupElem`,
  `Papers.arxiv_2605_23119.exists_abelian_pauli_lift`: Pauli weight, strict `p`-th-root Pauli
  subgroup, and constructive order-`p` Abelian Pauli lifts for all primes `p`.
- `Papers.arxiv_2605_23119.erratum_2a_strictPauli_no_lift_charTwo`,
  `Papers.arxiv_2605_23119.erratum_2b_abelian_not_symplectic_isotropic`: counterexamples
  documenting source discrepancies in Section 2.3.

## Source correspondence

`arXiv:2605.23119v1`, Section 2.3 (lines 275–319):
- Definition 4, projection `τ`, and Lemma 2: `pauliTau`, `pauliTau_eq_zero_iff_mem_center`,
  `commute_quditPauliGroup_iff`, `isAbelian_iff_traceSymplecticIsotropic`,
  `isAbelian_iff_symplecticIsotropic_zmod`, `isAbelian_iff_isSymplecticIsotropic_zmod`,
  `exists_abelian_pauli_lift`.

## Source notes

- Section 2.3 (`ℰ_n` at `p = 2` and Lemma 2 for `q > p`): restricting phases in `ℰ_n` to `p`-th
  roots of unity leaves no scalar-free lift of `span{(1 | 1)}` at `p = 2`
  (`erratum_2a_strictPauli_no_lift_charTwo`), and for `q = p^r` with `r > 1` an Abelian Pauli
  subgroup corresponds to a `tr_{𝔽_q/𝔽_p}`-isotropic `𝔽_p`-subspace rather than an
  `𝔽_q`-symplectic subspace (`erratum_2b_abelian_not_symplectic_isotropic`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_23119

/-! ### 1. Generalized Pauli Group, Projection `τ`, and Constructive Lift (Section 2.3) -/

/-- Trace-symplectic inner product `tr_{F / ZMod p}(⟨x, y⟩_s) ∈ ZMod p`. -/
@[expose]
noncomputable def traceSymplecticInner (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (x y : SymplecticSpace F J) : ZMod p :=
  Algebra.trace (ZMod p) F (symplecticInner x y)

/-- Definitional expansion of `Papers.arxiv_2605_23119.traceSymplecticInner`. -/
theorem traceSymplecticInner_def (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (x y : SymplecticSpace F J) :
    traceSymplecticInner p x y = Algebra.trace (ZMod p) F (symplecticInner x y) := rfl

private lemma forall_mem_tau_image_iff {p : ℕ} [Fact p.Prime] {F I J R : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Semiring R] [Module R (SymplecticSpace F J)]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {𝒜 : Subgroup (Matrix.quditPauliGroup α β J)}
    {S : Submodule R (SymplecticSpace F J)}
    (hS : pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    (P : SymplecticSpace F J → SymplecticSpace F J → Prop) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, P (pauliTau hαβ U) (pauliTau hαβ V)) ↔
      ∀ x ∈ S, ∀ y ∈ S, P x y := by
  constructor
  · intro h x hx y hy
    have hx' : x ∈ pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β J)) := hS ▸ hx
    have hy' : y ∈ pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β J)) := hS ▸ hy
    obtain ⟨U, hU, rfl⟩ := hx'
    obtain ⟨V, hV, rfl⟩ := hy'
    exact h U hU V hV
  · intro h U hU V hV
    have hU' : pauliTau hαβ U ∈ (S : Set (SymplecticSpace F J)) := hS ▸ ⟨U, hU, rfl⟩
    have hV' : pauliTau hαβ V ∈ (S : Set (SymplecticSpace F J)) := hS ▸ ⟨V, hV, rfl⟩
    exact h _ hU' _ hV'

section PauliGroupSymplectic

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

omit [Finite F] in
/-- Relation between `Matrix.quditSymplecticTrace` and `traceSymplecticInner`. -/
theorem quditSymplecticTrace_sub_eq_neg_traceSymplecticInner {J : Type*} [Fintype J]
    (x y : SymplecticSpace F J) :
    Matrix.quditSymplecticTrace p y.1 x.2 - Matrix.quditSymplecticTrace p x.1 y.2 =
      -traceSymplecticInner p x y := by
  rw [traceSymplecticInner, symplecticInner_def, map_sum, ← Finset.sum_neg_distrib,
    Matrix.quditSymplecticTrace_def, Matrix.quditSymplecticTrace_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_sub, ← map_neg]
  congr 1
  ring

private lemma quditHalfPhase_pow_val_eq_rootOfUnity {q : ℕ} [NeZero q] (r : ZMod (2 * q)) :
    Matrix.quditHalfPhase q ^ r.val = WeylHeisenberg.rootOfUnity r := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Matrix.quditHalfPhase_def, ← Complex.exp_nat_mul, WeylHeisenberg.rootOfUnity_def]
  congr 1; push_cast; field_simp [hq]

/-- Injectivity of the parameterized Pauli elements `(r, a, b) ↦ ω_p^{r/2} E_{a,b}`. -/
theorem quditHalfPhase_smul_quditPauli_injective {J : Type*} [Fintype J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (r₁ r₂ : ZMod (2 * p))
    (a₁ b₁ a₂ b₂ : J → F)
    (heq : (Matrix.quditHalfPhase p ^ r₁.val) • Matrix.quditPauli α β a₁ b₁ =
      (Matrix.quditHalfPhase p ^ r₂.val) • Matrix.quditPauli α β a₂ b₂) :
    r₁ = r₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  let _ := Fintype.ofFinite F
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (Fact.out : p.Prime).ne_zero⟩
  have htr := congrArg (fun M ↦ ((Matrix.quditPauli α β a₁ b₁)ᴴ * M).trace) heq
  simp only [mul_smul_comm, Matrix.trace_smul, Matrix.quditPauli_conjTranspose_mul_self,
    Matrix.trace_one, Matrix.trace_conjTranspose_quditPauli_mul hαβ, smul_eq_mul] at htr
  have hcard_eq : Fintype.card (J → I → ZMod p) = Fintype.card F ^ Fintype.card J := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card p]
    congr 1
    rw [← ZMod.card p, ← Fintype.card_fun]
    exact Fintype.card_congr α.equivFun.symm.toEquiv
  rw [hcard_eq] at htr
  have hcard : ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hphase : Matrix.quditHalfPhase p ^ r₁.val ≠ 0 := by
    rw [quditHalfPhase_pow_val_eq_rootOfUnity, WeylHeisenberg.rootOfUnity_def]
    exact Complex.exp_ne_zero _
  by_cases hab : a₁ = a₂ ∧ b₁ = b₂
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte] at htr
    have hpow : Matrix.quditHalfPhase p ^ r₁.val = Matrix.quditHalfPhase p ^ r₂.val :=
      mul_right_cancel₀ hcard htr
    rw [quditHalfPhase_pow_val_eq_rootOfUnity, quditHalfPhase_pow_val_eq_rootOfUnity,
      WeylHeisenberg.rootOfUnity_def, WeylHeisenberg.rootOfUnity_def,
      Complex.exp_eq_exp_iff_exists_int] at hpow
    obtain ⟨k, hk⟩ := hpow
    have h2p : ((2 * p : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) (Fact.out : p.Prime).ne_zero)
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h1 : (2 * Real.pi * Complex.I) * (r₁.val : ℂ) =
        (2 * Real.pi * Complex.I) * ((r₂.val : ℂ) + (k : ℂ) * ((2 * p : ℕ) : ℂ)) := by
      have hmul := congrArg (· * ((2 * p : ℕ) : ℂ)) hk
      calc
        (2 * Real.pi * Complex.I) * (r₁.val : ℂ)
            = (2 * Real.pi * Complex.I * (r₁.val : ℂ) / ((2 * p : ℕ) : ℂ)) *
                ((2 * p : ℕ) : ℂ) := by
                rw [div_mul_cancel₀ _ h2p]
        _ = (2 * Real.pi * Complex.I * (r₂.val : ℂ) / ((2 * p : ℕ) : ℂ) +
              (k : ℂ) * (2 * Real.pi * Complex.I)) * ((2 * p : ℕ) : ℂ) := hmul
        _ = (2 * Real.pi * Complex.I) * ((r₂.val : ℂ) + (k : ℂ) * ((2 * p : ℕ) : ℂ)) := by
              rw [add_mul, div_mul_cancel₀ _ h2p]; ring
    have hZ : (r₁.val : ℤ) = (r₂.val : ℤ) + k * ((2 * p : ℕ) : ℤ) := by
      exact_mod_cast mul_left_cancel₀ hpi h1
    have hr : r₁ = r₂ := by
      have hcast := congrArg (Int.cast : ℤ → ZMod (2 * p)) hZ
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero] at hcast
      exact hcast
    exact ⟨hr, rfl, rfl⟩
  · simp only [hab, ↓reduceIte, mul_zero] at htr
    exact absurd htr (mul_ne_zero hphase hcard)

/-- Specification of `pauliTau`: every `U` has `(U : Matrix _ _ ℂ) = ω_p^{r/2} • E_{pauliTau U}`. -/
theorem pauliTau_spec {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    ∃ r : ZMod (2 * p),
      (U.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
        (Matrix.quditHalfPhase p ^ r.val) •
          Matrix.quditPauli α β (pauliTau hαβ U).1 (pauliTau hαβ U).2 := by
  let h := (Matrix.mem_quditPauliGroup_iff hαβ).mp U.2
  rw [pauliTau_def]
  exact ⟨h.choose, h.choose_spec.choose_spec.choose_spec⟩

/-- Uniqueness characterization of `pauliTau`. -/
theorem pauliTau_eq_of_eq_smul {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) {U : Matrix.quditPauliGroup α β J}
    {r : ZMod (2 * p)} {a b : J → F}
    (hU : (U.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b) :
    pauliTau hαβ U = (a, b) := by
  obtain ⟨r', hr'⟩ := pauliTau_spec hαβ U
  have h := quditHalfPhase_smul_quditPauli_injective hαβ r' r (pauliTau hαβ U).1
    (pauliTau hαβ U).2 a b (hr'.symm.trans hU)
  exact Prod.ext h.2.1 h.2.2

@[simp]
theorem pauliTau_one {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) :
    pauliTau hαβ (1 : Matrix.quditPauliGroup α β J) = 0 :=
  pauliTau_eq_of_eq_smul hαβ (r := 0) (a := 0) (b := 0) (by simp [ZMod.val_zero])

@[simp]
theorem pauliTau_mul {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U V : Matrix.quditPauliGroup α β J) :
    pauliTau hαβ (U * V) = pauliTau hαβ U + pauliTau hαβ V := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨r₁, hr₁⟩ := pauliTau_spec hαβ U
  obtain ⟨r₂, hr₂⟩ := pauliTau_spec hαβ V
  let c : ZMod p := Matrix.quditSymplecticTrace p (pauliTau hαβ V).1 (pauliTau hαβ U).2
  let r₃ : ZMod (2 * p) := r₁ + r₂ + ((2 * c.val : ℕ) : ZMod (2 * p))
  refine pauliTau_eq_of_eq_smul hαβ (r := r₃) ?_
  change U.1.1 * V.1.1 = _
  have hlt : 2 * c.val < 2 * p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (by omega)
  have hlift : WeylHeisenberg.rootOfUnity (((2 * c.val : ℕ) : ZMod (2 * p))) =
      WeylHeisenberg.rootOfUnity c := by
    rw [← quditHalfPhase_pow_val_eq_rootOfUnity, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      pow_mul, Matrix.quditHalfPhase_sq, WeylHeisenberg.rootOfUnity_pow, mul_one,
      ZMod.natCast_zmod_val]
  rw [hr₁, hr₂, smul_mul_smul_comm, Matrix.quditPauli_mul hαβ, smul_smul,
    quditHalfPhase_pow_val_eq_rootOfUnity, quditHalfPhase_pow_val_eq_rootOfUnity,
    ← WeylHeisenberg.rootOfUnity_add, ← hlift, ← WeylHeisenberg.rootOfUnity_add,
    quditHalfPhase_pow_val_eq_rootOfUnity (r := r₃)]

@[simp]
theorem pauliTau_inv {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    pauliTau hαβ U⁻¹ = -pauliTau hαβ U := by
  have h := pauliTau_mul hαβ U U⁻¹
  rw [mul_inv_cancel, pauliTau_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Kernel of `pauliTau` is precisely the center `Subgroup.center (quditPauliGroup α β J)`. -/
theorem pauliTau_eq_zero_iff_mem_center {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    pauliTau hαβ U = 0 ↔ U ∈ Subgroup.center (Matrix.quditPauliGroup α β J) := by
  rw [Matrix.mem_center_quditPauliGroup_iff hαβ]
  constructor
  · intro h0
    obtain ⟨r, hr⟩ := pauliTau_spec hαβ U
    rw [h0] at hr
    exact ⟨r, by simpa using hr⟩
  · rintro ⟨r, hr⟩
    exact pauliTau_eq_of_eq_smul hαβ (r := r) (a := 0) (b := 0) (by simpa using hr)

/-- Commutation in `quditPauliGroup` is equivalent to vanishing of `traceSymplecticInner p`. -/
theorem commute_quditPauliGroup_iff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U V : Matrix.quditPauliGroup α β J) :
    Commute U V ↔ traceSymplecticInner p (pauliTau hαβ U) (pauliTau hαβ V) = 0 := by
  obtain ⟨r₁, hr₁⟩ := pauliTau_spec hαβ U
  obtain ⟨r₂, hr₂⟩ := pauliTau_spec hαβ V
  have hr₁_ne : Matrix.quditHalfPhase p ^ r₁.val ≠ 0 := by
    rw [Matrix.quditHalfPhase_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have hr₂_ne : Matrix.quditHalfPhase p ^ r₂.val ≠ 0 := by
    rw [Matrix.quditHalfPhase_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have hprod_ne : Matrix.quditPauli α β (pauliTau hαβ V).1 (pauliTau hαβ V).2 *
      Matrix.quditPauli α β (pauliTau hαβ U).1 (pauliTau hαβ U).2 ≠ 0 := by
    intro h0
    have h1 : (Matrix.quditPauli α β (pauliTau hαβ V).1 (pauliTau hαβ V).2 *
        Matrix.quditPauli α β (pauliTau hαβ U).1 (pauliTau hαβ U).2) *
        ((Matrix.quditPauli α β (pauliTau hαβ U).1 (pauliTau hαβ U).2)ᴴ *
         (Matrix.quditPauli α β (pauliTau hαβ V).1 (pauliTau hαβ V).2)ᴴ) = 1 := by
      rw [← mul_assoc, mul_assoc (Matrix.quditPauli α β _ _),
        Matrix.quditPauli_mul_conjTranspose_self, mul_one,
        Matrix.quditPauli_mul_conjTranspose_self]
    rw [h0, zero_mul] at h1
    have h00 := congr_fun₂ h1.symm (0 : J → I → ZMod p) (0 : J → I → ZMod p)
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  rw [Commute, SemiconjBy]
  have hiff : U * V = V * U ↔ U.1.1 * V.1.1 = V.1.1 * U.1.1 :=
    ⟨fun h ↦ congrArg (fun g : Matrix.quditPauliGroup α β J ↦ g.1.1) h,
     fun h ↦ Subtype.ext (Subtype.ext h)⟩
  rw [hiff, hr₁, hr₂, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (Matrix.quditHalfPhase p ^ r₁.val),
    smul_right_inj (mul_ne_zero hr₂_ne hr₁_ne), Matrix.quditPauli_mul_comm hαβ,
    quditSymplecticTrace_sub_eq_neg_traceSymplecticInner]
  constructor
  · intro hmat
    have hroot :
        WeylHeisenberg.rootOfUnity (-traceSymplecticInner p (pauliTau hαβ U) (pauliTau hαβ V)) =
          1 :=
      smul_left_injective ℂ hprod_ne (by simpa using hmat)
    exact neg_eq_zero.mp ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hroot)
  · intro h0
    rw [h0, neg_zero, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- **Lemma 2** (general `q = p^r`, Section 2.3): a subgroup `𝒜 ≤ Matrix.quditPauliGroup α β J`
is Abelian if and only if `pauliTau hαβ '' 𝒜` is totally isotropic with respect to
`traceSymplecticInner p`. -/
theorem isAbelian_iff_traceSymplecticIsotropic {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒜 : Subgroup (Matrix.quditPauliGroup α β J)) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ↔
      ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, traceSymplecticInner p (pauliTau hαβ U) (pauliTau hαβ V) = 0 :=
  forall₂_congr fun U _ ↦ forall₂_congr fun V _ ↦ commute_quditPauliGroup_iff hαβ U V

/-- **Lemma 2** (general `q = p^r`, `ZMod p`-subspace form): if `pauliTau hαβ '' 𝒜 = S` as a
`ZMod p`-subspace, then `𝒜` is Abelian if and only if `traceSymplecticInner p` vanishes on `S`. -/
theorem isAbelian_iff_traceSymplecticIsotropic_of_image {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒜 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule (ZMod p) (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J))) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ↔
      ∀ x ∈ S, ∀ y ∈ S, traceSymplecticInner p x y = 0 :=
  (isAbelian_iff_traceSymplecticIsotropic hαβ 𝒜).trans
    (forall_mem_tau_image_iff hαβ hS fun x y ↦ traceSymplecticInner p x y = 0)

/-- When `Module.finrank (ZMod p) F = 1`, `traceSymplecticInner p x y = 0` holds if and only if
`symplecticInner x y = 0`. -/
theorem traceSymplecticInner_eq_zero_iff_of_finrank_eq_one {J : Type*} [Fintype J]
    (hF : Module.finrank (ZMod p) F = 1) (x y : SymplecticSpace F J) :
    traceSymplecticInner p x y = 0 ↔ symplecticInner x y = 0 := by
  have htr : algebraMap (ZMod p) F (traceSymplecticInner p x y) = symplecticInner x y := by
    rw [traceSymplecticInner_def, FiniteField.algebraMap_trace_zmod_eq_sum_range_pow p, hF,
      Finset.sum_range_one, pow_zero, pow_one]
  exact (map_eq_zero_iff (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective).symm.trans
    (by rw [htr])

/-- **Lemma 2** (prime field `q = p` via `Module.finrank (ZMod p) F = 1`): a subgroup
`𝒜 ≤ Matrix.quditPauliGroup α β J` is Abelian if and only if its projection `τ(𝒜)` is
`symplecticInner`-isotropic. -/
theorem isAbelian_iff_symplecticIsotropic_of_finrank_eq_one {J : Type*} [Fintype J] [DecidableEq J]
    (hF : Module.finrank (ZMod p) F = 1) (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒜 : Subgroup (Matrix.quditPauliGroup α β J)) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ↔
      ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, symplecticInner (pauliTau hαβ U) (pauliTau hαβ V) = 0 := by
  rw [isAbelian_iff_traceSymplecticIsotropic hαβ 𝒜]
  exact forall₂_congr fun U _ ↦ forall₂_congr fun V _ ↦
    traceSymplecticInner_eq_zero_iff_of_finrank_eq_one hF _ _

/-- **Lemma 2** (prime field `q = p`, subspace form via `Module.finrank (ZMod p) F = 1`): when
`pauliTau hαβ '' 𝒜 = S`, `𝒜` is Abelian if and only if `IsSymplecticIsotropic S`. -/
theorem isAbelian_iff_isSymplecticIsotropic_of_finrank_eq_one {J : Type*} [Fintype J]
    [DecidableEq J] (hF : Module.finrank (ZMod p) F = 1)
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒜 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J))) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ↔ IsSymplecticIsotropic S :=
  ((isAbelian_iff_symplecticIsotropic_of_finrank_eq_one hF hαβ 𝒜).trans
    (forall_mem_tau_image_iff hαβ hS fun x y ↦ symplecticInner x y = 0)).trans
    isSymplecticIsotropic_iff.symm

@[simp]
theorem pauliWeight_eq_zero_iff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    pauliWeight hαβ U = 0 ↔ U ∈ Subgroup.center (Matrix.quditPauliGroup α β J) := by
  rw [pauliWeight_def, symplecticWeight_eq_zero_iff, pauliTau_eq_zero_iff_mem_center]

/-- The scalar `p`-th root of unity matrix `ω_p • 1` belongs to `Matrix.unitaryGroup n ℂ`. -/
theorem rootOfUnity_one_smul_one_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℕ) :
    WeylHeisenberg.rootOfUnity (1 : ZMod p) • (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  have hmem := Submonoid.mul_mem (Matrix.unitaryGroup n ℂ)
    (Matrix.quditHalfPhase_smul_one_mem_unitaryGroup (n := n) p)
    (Matrix.quditHalfPhase_smul_one_mem_unitaryGroup (n := n) p)
  rw [smul_mul_assoc, one_mul, ← mul_smul, ← sq, Matrix.quditHalfPhase_sq p] at hmem
  exact hmem

/-- Strict Pauli subgroup generated by phase-free Pauli operators and `p`-th roots of unity
`ω_p I` (corresponding to `ℰ_n` in line 291 without half-phases). -/
noncomputable def strictPauliSubgroup (α β : Module.Basis I (ZMod p) F)
    (J : Type*) [Fintype J] [DecidableEq J] :
    Subgroup (Matrix.unitaryGroup (J → I → ZMod p) ℂ) :=
  Subgroup.closure
    ({U : Matrix.unitaryGroup (J → I → ZMod p) ℂ |
        (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ∈ Matrix.quditPauliSet α β J} ∪
      {⟨WeylHeisenberg.rootOfUnity (1 : ZMod p) • 1,
        rootOfUnity_one_smul_one_mem_unitaryGroup p⟩})

private lemma quditPauli_pow {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : J → F) (m : ℕ) :
    Matrix.quditPauli α β a b ^ m =
      WeylHeisenberg.rootOfUnity (((m * (m - 1)) / 2 : ℕ) • Matrix.quditSymplecticTrace p a b) •
        Matrix.quditPauli α β (m • a) (m • b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, smul_mul_assoc, Matrix.quditPauli_mul hαβ, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add]
    have htr : Matrix.quditSymplecticTrace p a (m • b) =
        (m : ZMod p) * Matrix.quditSymplecticTrace p a b := by
      rw [Matrix.quditSymplecticTrace_def, Matrix.quditSymplecticTrace_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, mul_smul_comm, map_nsmul, nsmul_eq_mul]
    have hdiv : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      rcases m with _ | m
      · simp
      · have h2 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h2, Nat.add_mul_div_left _ _ (by omega)]
    rw [Nat.add_sub_cancel, htr, hdiv, add_nsmul, nsmul_eq_mul,
      nsmul_eq_mul m (Matrix.quditSymplecticTrace p a b), succ_nsmul, succ_nsmul]

/-- Order-`p` Pauli lift `(quditHalfPhase p)^((p - 1) * val(tr(a·b))) • quditPauli α β a b`
in `Matrix.quditPauliGroup α β J`, which works uniformly for both `p = 2` and odd primes `p`. -/
noncomputable def pauliLiftGroupElem {J : Type*} [Fintype J] [DecidableEq J]
    (x : SymplecticSpace F J) :
    Matrix.quditPauliGroup α β J :=
  let t : ℕ := (Matrix.quditSymplecticTrace p x.1 x.2).val
  let uPhase : Matrix.quditPauliGroup α β J :=
    ⟨⟨Matrix.quditHalfPhase p • 1, Matrix.quditHalfPhase_smul_one_mem_unitaryGroup p⟩,
      Matrix.quditHalfPhase_one_mem_quditPauliGroup α β J⟩
  let uPauli : Matrix.quditPauliGroup α β J :=
    ⟨⟨Matrix.quditPauli α β x.1 x.2, Matrix.quditPauli_mem_unitaryGroup α β x.1 x.2⟩,
      Matrix.quditPauli_unitary_mem_quditPauliGroup α β x.1 x.2⟩
  uPhase ^ ((p - 1) * t) * uPauli

theorem pauliTau_pauliLiftGroupElem {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (x : SymplecticSpace F J) :
    pauliTau hαβ (pauliLiftGroupElem (α := α) (β := β) x) = x := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (Fact.out : p.Prime).ne_zero⟩
  set t : ℕ := (Matrix.quditSymplecticTrace p x.1 x.2).val
  refine pauliTau_eq_of_eq_smul hαβ (r := (((p - 1) * t : ℕ) : ZMod (2 * p))) ?_
  change ((Matrix.quditHalfPhase p • (1 : Matrix _ _ ℂ)) ^ ((p - 1) * t)) *
    Matrix.quditPauli α β x.1 x.2 =
    (Matrix.quditHalfPhase p ^ (((p - 1) * t : ℕ) : ZMod (2 * p)).val) •
      Matrix.quditPauli α β x.1 x.2
  rw [smul_pow, one_pow, smul_mul_assoc, one_mul, ZMod.val_natCast]
  conv_lhs =>
    rw [← Nat.div_add_mod ((p - 1) * t) (2 * p), pow_add, pow_mul,
      Matrix.quditHalfPhase_pow_two_mul, one_pow, one_mul]

theorem pauliLiftGroupElem_pow_prime {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (x : SymplecticSpace F J) :
    pauliLiftGroupElem (α := α) (β := β) x ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have hchar : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  set t : ℕ := (Matrix.quditSymplecticTrace p x.1 x.2).val
  set uPhase : Matrix.quditPauliGroup α β J :=
    ⟨⟨Matrix.quditHalfPhase p • 1, Matrix.quditHalfPhase_smul_one_mem_unitaryGroup p⟩,
      Matrix.quditHalfPhase_one_mem_quditPauliGroup α β J⟩
  set uPauli : Matrix.quditPauliGroup α β J :=
    ⟨⟨Matrix.quditPauli α β x.1 x.2, Matrix.quditPauli_mem_unitaryGroup α β x.1 x.2⟩,
      Matrix.quditPauli_unitary_mem_quditPauliGroup α β x.1 x.2⟩
  have hcomm : Commute (uPhase ^ ((p - 1) * t)) uPauli := by
    apply Subtype.ext; apply Subtype.ext
    change ((Matrix.quditHalfPhase p • (1 : Matrix _ _ ℂ)) ^ ((p - 1) * t)) *
      Matrix.quditPauli α β x.1 x.2 =
      Matrix.quditPauli α β x.1 x.2 *
      ((Matrix.quditHalfPhase p • (1 : Matrix _ _ ℂ)) ^ ((p - 1) * t))
    rw [smul_pow, one_pow, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  apply Subtype.ext; apply Subtype.ext
  change (pauliLiftGroupElem (α := α) (β := β) x ^ p).1.1 = 1
  have hpow : pauliLiftGroupElem (α := α) (β := β) x ^ p =
      uPhase ^ ((p - 1) * t * p) * uPauli ^ p := by
    change (uPhase ^ ((p - 1) * t) * uPauli) ^ p = uPhase ^ ((p - 1) * t * p) * uPauli ^ p
    rw [hcomm.mul_pow, ← pow_mul]
  rw [hpow]
  change ((Matrix.quditHalfPhase p • (1 : Matrix _ _ ℂ)) ^ ((p - 1) * t * p)) *
    (Matrix.quditPauli α β x.1 x.2 ^ p) = 1
  rw [smul_pow, one_pow, quditPauli_pow hαβ, smul_mul_smul_comm, one_mul]
  have hpa : p • x.1 = 0 := by ext j; simp [CharP.cast_eq_zero]
  have hpb : p • x.2 = 0 := by ext j; simp [CharP.cast_eq_zero]
  rw [hpa, hpb, Matrix.quditPauli_zero_zero]
  have h2dvd : 2 ∣ p * (p - 1) := by
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
  set s : ℕ := p * (p - 1) / 2
  have hs2 : 2 * s = p * (p - 1) := Nat.mul_div_cancel' h2dvd
  have hexp : (p - 1) * t * p = 2 * (s * t) := by
    calc
      (p - 1) * t * p = (p * (p - 1)) * t := by ring
      _ = (2 * s) * t := by rw [hs2]
      _ = 2 * (s * t) := by ring
  rw [hexp, pow_mul, Matrix.quditHalfPhase_sq p, WeylHeisenberg.rootOfUnity_pow,
    ← WeylHeisenberg.rootOfUnity_add]
  have hsum0 : ((s * t : ℕ) : ZMod p) * (1 : ZMod p) +
      s • Matrix.quditSymplecticTrace p x.1 x.2 = 0 := by
    rw [mul_one, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← add_mul, ← Nat.cast_add,
      ← two_mul, hs2, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  rw [hsum0, WeylHeisenberg.rootOfUnity_zero, one_smul]

private def finProd {G : Type*} [Monoid G] : ∀ {d : ℕ}, (Fin d → G) → G
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

private lemma finProd_one {G : Type*} [Monoid G] :
    ∀ d : ℕ, finProd (fun _ : Fin d ↦ (1 : G)) = 1
  | 0 => rfl
  | d + 1 => by simp [finProd, finProd_one d]

private lemma commute_finProd {G : Type*} [Monoid G] :
    ∀ {d : ℕ} (f : Fin d → G) (y : G), (∀ i, Commute (f i) y) → Commute (finProd f) y
  | 0, _, _, _ => Commute.one_left _
  | _ + 1, f, y, h =>
    Commute.mul_left (h 0) (commute_finProd (fun i ↦ f i.succ) y fun i ↦ h i.succ)

private lemma finProd_mul_of_comm {G : Type*} [Monoid G] :
    ∀ {d : ℕ} (f g : Fin d → G), (∀ i j, Commute (f i) (g j)) →
      finProd f * finProd g = finProd (fun i ↦ f i * g i)
  | 0, _, _, _ => by simp [finProd]
  | _ + 1, f, g, h => by
    dsimp [finProd]
    have hc : Commute (finProd (fun i ↦ f i.succ)) (g 0) :=
      commute_finProd _ _ fun i ↦ h i.succ 0
    calc
      (f 0 * finProd (fun i ↦ f i.succ)) * (g 0 * finProd (fun i ↦ g i.succ))
          = f 0 * (finProd (fun i ↦ f i.succ) * g 0) * finProd (fun i ↦ g i.succ) := by
              simp [mul_assoc]
      _ = f 0 * (g 0 * finProd (fun i ↦ f i.succ)) * finProd (fun i ↦ g i.succ) := by
            rw [hc.eq]
      _ = (f 0 * g 0) * (finProd (fun i ↦ f i.succ) * finProd (fun i ↦ g i.succ)) := by
            simp [mul_assoc]
      _ = (f 0 * g 0) * finProd (fun i ↦ f i.succ * g i.succ) := by
            rw [finProd_mul_of_comm _ _ fun i j ↦ h i.succ j.succ]

private lemma pauliTau_finProd {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) :
    ∀ {d : ℕ} (f : Fin d → Matrix.quditPauliGroup α β J),
      pauliTau hαβ (finProd f) = ∑ i : Fin d, pauliTau hαβ (f i)
  | 0, _ => by simp [finProd]
  | _ + 1, f => by simp [finProd, Fin.sum_univ_succ, pauliTau_finProd]

/-- **Constructive Abelian Pauli Lift**: every `traceSymplecticInner p`-isotropic `ZMod p`-subspace
`S ≤ SymplecticSpace F J` lifts to an Abelian subgroup `𝒮 ≤ Matrix.quditPauliGroup α β J`
intersecting the center trivially, projecting onto `S`, and having cardinality `Nat.card S`. -/
theorem exists_abelian_pauli_lift {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (S : Submodule (ZMod p) (SymplecticSpace F J))
    (hS : ∀ x ∈ S, ∀ y ∈ S, traceSymplecticInner p x y = 0) :
    ∃ 𝒮 : Subgroup (Matrix.quditPauliGroup α β J),
      (∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V) ∧
      Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)) ∧
      (pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) = (S : Set (SymplecticSpace F J))) ∧
      Nat.card 𝒮 = Nat.card S := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite S
  let d : ℕ := Module.finrank (ZMod p) S
  let b : Module.Basis (Fin d) (ZMod p) S := Module.finBasis (ZMod p) S
  let g : Fin d → Matrix.quditPauliGroup α β J := fun i ↦ pauliLiftGroupElem (b i).1
  have hg_comm : ∀ i j, Commute (g i) (g j) := fun i j ↦ by
    rw [commute_quditPauliGroup_iff hαβ, pauliTau_pauliLiftGroupElem,
      pauliTau_pauliLiftGroupElem]
    exact hS (b i).1 (b i).2 (b j).1 (b j).2
  have hg_pow : ∀ i, g i ^ p = 1 := fun i ↦ pauliLiftGroupElem_pow_prime hαβ (b i).1
  have hg_pow_add : ∀ (i : Fin d) (u v : ZMod p),
      g i ^ (u + v).val = g i ^ u.val * g i ^ v.val := fun i u v ↦ by
    have hval : u.val + v.val = p * ((u.val + v.val) / p) + (u + v).val := by
      rw [ZMod.val_add, Nat.div_add_mod]
    calc
      g i ^ (u + v).val = 1 ^ ((u.val + v.val) / p) * g i ^ (u + v).val := by simp
      _ = (g i ^ p) ^ ((u.val + v.val) / p) * g i ^ (u + v).val := by rw [hg_pow i]
      _ = g i ^ (p * ((u.val + v.val) / p) + (u + v).val) := by rw [← pow_mul, ← pow_add]
      _ = g i ^ (u.val + v.val) := by rw [← hval]
      _ = g i ^ u.val * g i ^ v.val := pow_add (g i) u.val v.val
  let liftFun : (Fin d → ZMod p) → Matrix.quditPauliGroup α β J :=
    fun c ↦ finProd (fun i : Fin d ↦ g i ^ (c i).val)
  have hlift_add : ∀ c₁ c₂ : Fin d → ZMod p, liftFun (c₁ + c₂) = liftFun c₁ * liftFun c₂ := by
    intro c₁ c₂
    dsimp [liftFun]
    rw [finProd_mul_of_comm _ _ fun i j ↦ (hg_comm i j).pow_pow _ _]
    exact congrArg finProd (funext fun i ↦ hg_pow_add i (c₁ i) (c₂ i))
  have hlift_zero : liftFun 0 = 1 := by
    dsimp [liftFun]
    have h0 : (fun i : Fin d ↦ g i ^ ((0 : Fin d → ZMod p) i).val) = fun _ ↦ 1 :=
      funext fun i ↦ by simp [ZMod.val_zero]
    exact (congrArg finProd h0).trans (finProd_one d)
  let liftHom : Multiplicative (Fin d → ZMod p) →* Matrix.quditPauliGroup α β J :=
    { toFun := fun c ↦ liftFun (Multiplicative.toAdd c)
      map_one' := hlift_zero
      map_mul' := fun c₁ c₂ ↦ hlift_add _ _ }
  have hpow_tau : ∀ (n : ℕ) (U : Matrix.quditPauliGroup α β J),
      pauliTau hαβ (U ^ n) = n • pauliTau hαβ U := fun n U ↦ by
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ, pauliTau_mul, ihn, succ_nsmul]
  have htau_lift : ∀ c : Fin d → ZMod p,
      pauliTau hαβ (liftFun c) = (b.equivFun.symm c : SymplecticSpace F J) := by
    intro c
    dsimp [liftFun]
    rw [pauliTau_finProd]
    have hcoeff : ∀ i : Fin d, pauliTau hαβ (g i ^ (c i).val) = (c i • b i : S).1 := fun i ↦ by
      rw [hpow_tau, pauliTau_pauliLiftGroupElem, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_zmod_val]
      rfl
    simp_rw [hcoeff]
    have hsum : ∑ i : Fin d, (c i • b i : S).1 =
        ((∑ i : Fin d, c i • b i : S) : SymplecticSpace F J) := by
      clear hlift_add hlift_zero liftFun liftHom
      induction (Finset.univ : Finset (Fin d)) using Finset.induction with
      | empty => simp
      | insert k s hk _ => simp [Finset.sum_insert hk]
    rw [hsum]
    congr 1
    rw [Module.Basis.equivFun_symm_apply]
  have hlift_inj : Function.Injective liftFun := by
    intro c₁ c₂ heq
    have htau := congrArg (pauliTau hαβ) heq
    rw [htau_lift, htau_lift] at htau
    exact b.equivFun.symm.injective (Subtype.ext htau)
  refine ⟨liftHom.range, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    rw [commute_quditPauliGroup_iff hαβ]
    change traceSymplecticInner p (pauliTau hαβ (liftFun _)) (pauliTau hαβ (liftFun _)) = 0
    rw [htau_lift, htau_lift]
    exact hS _ (b.equivFun.symm _).2 _ (b.equivFun.symm _).2
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨c, rfl⟩ hcent
    have h0 : pauliTau hαβ (liftHom c) = 0 := (pauliTau_eq_zero_iff_mem_center hαβ _).mpr hcent
    change pauliTau hαβ (liftFun _) = 0 at h0
    rw [htau_lift] at h0
    have hc0 : Multiplicative.toAdd c = 0 :=
      b.equivFun.symm.map_eq_zero_iff.mp (Subtype.ext h0)
    change liftFun (Multiplicative.toAdd c) = 1
    rw [hc0, hlift_zero]
  · ext x
    simp only [Set.mem_image, SetLike.mem_coe, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      change pauliTau hαβ (liftFun _) ∈ S
      rw [htau_lift]
      exact (b.equivFun.symm _).2
    · intro hx
      refine ⟨liftFun (b.equivFun ⟨x, hx⟩), ⟨Multiplicative.ofAdd (b.equivFun ⟨x, hx⟩), rfl⟩, ?_⟩
      rw [htau_lift]
      simp
  · have hbij : Function.Bijective (fun c : Fin d → ZMod p ↦
        (⟨liftFun c, ⟨Multiplicative.ofAdd c, rfl⟩⟩ : liftHom.range)) := by
      refine ⟨fun c₁ c₂ h ↦ hlift_inj (congrArg Subtype.val h), ?_⟩
      rintro ⟨_, ⟨c, rfl⟩⟩
      exact ⟨Multiplicative.toAdd c, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_congr b.equivFun.toEquiv]

end PauliGroupSymplectic

section PauliGroupZMod

/-- Over the prime field `F = ZMod p`, `traceSymplecticInner p` equals `symplecticInner`. -/
theorem traceSymplecticInner_zmod_eq {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]
    (x y : SymplecticSpace (ZMod p) J) :
    traceSymplecticInner p x y = symplecticInner x y := by
  rw [traceSymplecticInner_def, Algebra.trace_self_apply]

/-- **Lemma 2** (prime field `F = ZMod p`, Section 2.3): a subgroup
`𝒜 ≤ Matrix.quditPauliGroup α β J` is Abelian if and only if its projection `τ(𝒜)` is
`symplecticInner`-isotropic. -/
theorem isAbelian_iff_symplecticIsotropic_zmod {p : ℕ} [Fact p.Prime] {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) (ZMod p)}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒜 : Subgroup (Matrix.quditPauliGroup α β J)) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ↔
      ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, symplecticInner (pauliTau hαβ U) (pauliTau hαβ V) = 0 := by
  rw [isAbelian_iff_traceSymplecticIsotropic hαβ 𝒜]
  exact forall₂_congr fun U _ ↦ forall₂_congr fun V _ ↦ by
    rw [traceSymplecticInner_zmod_eq]

/-- **Lemma 2** (prime field `F = ZMod p`, subspace form, Section 2.3): when
`pauliTau hαβ '' 𝒜 = S`, `𝒜` is Abelian if and only if `IsSymplecticIsotropic S`. -/
theorem isAbelian_iff_isSymplecticIsotropic_zmod {p : ℕ} [Fact p.Prime] {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) (ZMod p)}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒜 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule (ZMod p) (SymplecticSpace (ZMod p) J))
    (hS : pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace (ZMod p) J))) :
    (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ↔ IsSymplecticIsotropic S :=
  ((isAbelian_iff_symplecticIsotropic_zmod hαβ 𝒜).trans
    (forall_mem_tau_image_iff hαβ hS fun x y ↦ symplecticInner x y = 0)).trans
    isSymplecticIsotropic_iff.symm

end PauliGroupZMod

/-! ### 2. Section 2.3 Source Discrepancy Counterexamples -/

/-- **Section 2.3 discrepancy 2(a) counterexample**: At `p = 2` (`F = ZMod 2`, `J = Unit`), the
strict Pauli subgroup `strictPauliSubgroup` (with only `p`-th roots `{±I}`) contains no scalar-free
subgroup lifting `{(0, 0), (1, 1)}`, because every element of `strictPauliSubgroup` projecting to
`(1, 1)` squares to `-I ≠ I`. -/
theorem erratum_2a_strictPauli_no_lift_charTwo
    (α β : Module.Basis Unit (ZMod 2) (ZMod 2))
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ¬ ∃ 𝒮 : Subgroup (Matrix.unitaryGroup (Unit → Unit → ZMod 2) ℂ),
      𝒮 ≤ strictPauliSubgroup α β Unit ∧
      (∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V) ∧
      (⟨WeylHeisenberg.rootOfUnity (1 : ZMod 2) • 1,
        rootOfUnity_one_smul_one_mem_unitaryGroup 2⟩ ∉ 𝒮) ∧
      ∃ U ∈ 𝒮, (U : Matrix (Unit → Unit → ZMod 2) (Unit → Unit → ZMod 2) ℂ) =
        Matrix.quditPauli α β (fun _ ↦ 1) (fun _ ↦ 1) ∨
        (U : Matrix (Unit → Unit → ZMod 2) (Unit → Unit → ZMod 2) ℂ) =
        WeylHeisenberg.rootOfUnity (1 : ZMod 2) •
          Matrix.quditPauli α β (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro ⟨𝒮, -, -, hno_neg, U, hU, hmat⟩
  have hsq : (U * U : Matrix.unitaryGroup (Unit → Unit → ZMod 2) ℂ) =
      ⟨WeylHeisenberg.rootOfUnity (1 : ZMod 2) • 1,
        rootOfUnity_one_smul_one_mem_unitaryGroup 2⟩ := by
    apply Subtype.ext
    change U.1 * U.1 = _
    have htr : Matrix.quditSymplecticTrace 2 (fun _ : Unit ↦ (1 : ZMod 2))
        (fun _ : Unit ↦ (1 : ZMod 2)) = 1 := by
      simp [Matrix.quditSymplecticTrace_def]
    have htwo : (fun _ : Unit ↦ (1 : ZMod 2)) + (fun _ : Unit ↦ (1 : ZMod 2)) = 0 := by
      funext _; simp [CharTwo.add_self_eq_zero]
    rcases hmat with h1 | h2
    · rw [h1, Matrix.quditPauli_mul hαβ, htr, htwo, Matrix.quditPauli_zero_zero]
    · rw [h2, smul_mul_smul_comm, Matrix.quditPauli_mul hαβ, htr, htwo,
        Matrix.quditPauli_zero_zero, smul_smul, ← WeylHeisenberg.rootOfUnity_add,
        ← WeylHeisenberg.rootOfUnity_add]
      have h3 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
      rw [h3]
  exact hno_neg (hsq ▸ 𝒮.mul_mem hU hU)

/-- **Section 2.3 discrepancy 2(b) counterexample**: Over `F = GaloisField 2 2` (`q = 4`, `p = 2`,
`J = Unit`), there exists an Abelian subgroup `𝒜 ≤ Matrix.quditPauliGroup α β Unit` of cardinality
`4` whose symplectic projection `pauliTau '' 𝒜` is NOT totally isotropic with respect to
`symplecticInner` over `F` (it is only isotropic for `traceSymplecticInner 2`). -/
theorem erratum_2b_abelian_not_symplectic_isotropic
    {I : Type*} [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod 2) (GaloisField 2 2))
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ 𝒜 : Subgroup (Matrix.quditPauliGroup α β Unit),
      (∀ U ∈ 𝒜, ∀ V ∈ 𝒜, Commute U V) ∧
      ∃ U ∈ 𝒜, ∃ V ∈ 𝒜,
        symplecticInner (pauliTau hαβ U) (pauliTau hαβ V) ≠ 0 := by
  let x : SymplecticSpace (GaloisField 2 2) Unit := (fun _ ↦ 1, fun _ ↦ 0)
  let y : SymplecticSpace (GaloisField 2 2) Unit := (fun _ ↦ 0, fun _ ↦ 1)
  have htr : traceSymplecticInner 2 x y = 0 := by
    have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by omega)
    have hdeg : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
      GaloisField.finrank 2 (by omega)
    have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
    apply (algebraMap (ZMod 2) (GaloisField 2 2)).injective
    rw [map_zero, traceSymplecticInner, FiniteField.algebraMap_trace_eq_sum_pow, hdeg,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hs : symplecticInner x y = 1 := by simp [symplecticInner_def, x, y]
    rw [hs]
    simp only [Nat.card_eq_fintype_card, ZMod.card, pow_zero, pow_one, one_pow]
    linear_combination h2
  let S : Submodule (ZMod 2) (SymplecticSpace (GaloisField 2 2) Unit) :=
    Submodule.span (ZMod 2) {x, y}
  have hadd_l : ∀ u₁ u₂ v : SymplecticSpace (GaloisField 2 2) Unit,
      traceSymplecticInner 2 (u₁ + u₂) v =
        traceSymplecticInner 2 u₁ v + traceSymplecticInner 2 u₂ v := fun u₁ u₂ v ↦ by
    rw [traceSymplecticInner, symplecticInner_add_left, map_add]; rfl
  have hadd_r : ∀ u v₁ v₂ : SymplecticSpace (GaloisField 2 2) Unit,
      traceSymplecticInner 2 u (v₁ + v₂) =
        traceSymplecticInner 2 u v₁ + traceSymplecticInner 2 u v₂ := fun u v₁ v₂ ↦ by
    rw [traceSymplecticInner, symplecticInner_add_right, map_add]; rfl
  have hsmul_l : ∀ (c : ZMod 2) (u v : SymplecticSpace (GaloisField 2 2) Unit),
      traceSymplecticInner 2 (c • u) v = c * traceSymplecticInner 2 u v := fun c u v ↦ by
    rw [traceSymplecticInner, ← algebraMap_smul (GaloisField 2 2) c u,
      symplecticInner_smul_left, ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl
  have hsmul_r : ∀ (c : ZMod 2) (u v : SymplecticSpace (GaloisField 2 2) Unit),
      traceSymplecticInner 2 u (c • v) = c * traceSymplecticInner 2 u v := fun c u v ↦ by
    rw [traceSymplecticInner, ← algebraMap_smul (GaloisField 2 2) c v,
      symplecticInner_smul_right, ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl
  have hS : ∀ u ∈ S, ∀ v ∈ S, traceSymplecticInner 2 u v = 0 := by
    intro u hu v hv
    rw [Submodule.mem_span_pair] at hu hv
    obtain ⟨a₁, b₁, rfl⟩ := hu
    obtain ⟨a₂, b₂, rfl⟩ := hv
    have hxx : traceSymplecticInner 2 x x = 0 := by simp [traceSymplecticInner]
    have hyy : traceSymplecticInner 2 y y = 0 := by simp [traceSymplecticInner]
    have hyx : traceSymplecticInner 2 y x = 0 := by
      rw [traceSymplecticInner, symplecticInner_neg_swap, map_neg, ← traceSymplecticInner, htr,
        neg_zero]
    rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_l, hsmul_l, hsmul_l, hsmul_r, hsmul_r, hsmul_r,
      hsmul_r, hxx, htr, hyx, hyy]
    simp
  obtain ⟨𝒜, hcomm, -, htau_img, -⟩ := exists_abelian_pauli_lift hαβ S hS
  have hx_img : x ∈ pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β Unit)) := by
    rw [htau_img]
    exact Submodule.subset_span (by simp)
  have hy_img : y ∈ pauliTau hαβ '' (𝒜 : Set (Matrix.quditPauliGroup α β Unit)) := by
    rw [htau_img]
    exact Submodule.subset_span (by simp)
  obtain ⟨U, hU, hUx⟩ := hx_img
  obtain ⟨V, hV, hVy⟩ := hy_img
  refine ⟨𝒜, hcomm, U, hU, V, hV, ?_⟩
  rw [hUx, hVy]
  simp [symplecticInner_def, x, y]

end Papers.arxiv_2605_23119
