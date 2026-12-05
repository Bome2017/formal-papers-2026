module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Kevin Batz, Alexandra
   Silva, "SMT-Based Active Learning of Weighted Automata", arXiv:2605.07758,
   https://arxiv.org/abs/2605.07758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07758.Equations
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import TauCeti.Computability.Primrec.Bitwise

/-!
# Deciding Tropical Semiring Equation Systems (Section 5.1)

This module formalizes Section 5.1 (`sec:decidable_semirings`, lines 928–945) of Ferreira, Batz,
and Silva, "SMT-Based Active Learning of Weighted Automata" (`arXiv:2605.07758`):

* Exact QF-LIA encoding of the Tropical semiring `𝕋 = MinTropical ℕ∞` into
  `{-1, 0, 1, 2, ...} ⊆ ℤ` (`encodeTropical`, `decodeTropical`, `tropicalLiaAdd`,
  `tropicalLiaMul`, `tropical_sat_iff_liaSat`).
* Linear-form expansion and small-model bound (`tropicalSolutionBound`, `tropical_small_model`)
  via `CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution.exists_int_mulVec_le_abs_le`.
* Genuine computable (primitive-recursive) `DecidableSemiring TropicalSemiring` instance
  (`instDecidableSemiringTropical`) proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_07758

universe v

/-! ### 1. Tropical Semiring `𝕋` (Section 5.1, lines 928–945) -/

section TropicalEncoding

/-- Encode `TropicalSemiring = ℕ ∪ {∞}` into `{-1, 0, 1, 2, ...} ⊆ ℤ`, sending `∞ ↦ -1` and
`n ↦ n` (Section 5.1, line 932). -/
def encodeTropical (x : TropicalSemiring) : ℤ :=
  match TropicalSemiring.toOptionEquiv x with
  | none => -1
  | some n => (n : ℤ)

@[simp] theorem encodeTropical_zero : encodeTropical 0 = -1 := by rfl

@[simp] theorem encodeTropical_ofNat (n : ℕ) :
    encodeTropical (TropicalSemiring.ofNat n) = (n : ℤ) := by rfl

/-- Decode an integer `z ≥ -1` back into `TropicalSemiring`. -/
def decodeTropical (z : ℤ) : TropicalSemiring :=
  if z < 0 then 0 else TropicalSemiring.ofNat z.toNat

/-- QF-LIA encoding of tropical addition `⊕ = min` (Section 5.1, lines 935–937). -/
def tropicalLiaAdd (t t' : ℤ) : ℤ :=
  if t = -1 ∨ t' = -1 then max t t' else min t t'

/-- QF-LIA encoding of tropical multiplication `⊙ = +` (Section 5.1, lines 939–941). -/
def tropicalLiaMul (t t' : ℤ) : ℤ :=
  if t = -1 ∨ t' = -1 then -1 else t + t'

private theorem toOptionEquiv_zero : TropicalSemiring.toOptionEquiv 0 = none := rfl

private theorem toOptionEquiv_ofNat (n : ℕ) :
    TropicalSemiring.toOptionEquiv (TropicalSemiring.ofNat n) = some n := rfl

theorem encodeTropical_ge_neg_one (x : TropicalSemiring) : -1 ≤ encodeTropical x := by
  cases hx : x.untrop with
  | top =>
    have hx0 : x = 0 := MinTropical.untrop_injective hx
    subst hx0; simp
  | coe n =>
    have hxn : x = TropicalSemiring.ofNat n := MinTropical.untrop_injective hx
    subst hxn; simp

theorem decodeTropical_encodeTropical (x : TropicalSemiring) :
    decodeTropical (encodeTropical x) = x := by
  cases hx : x.untrop with
  | top =>
    have hx0 : x = 0 := MinTropical.untrop_injective hx
    subst hx0
    simp [decodeTropical]
  | coe n =>
    have hxn : x = TropicalSemiring.ofNat n := MinTropical.untrop_injective hx
    subst hxn
    simp only [encodeTropical_ofNat, decodeTropical]
    have hneg : ¬ ((n : ℤ) < 0) := by omega
    simp [hneg]

theorem encodeTropical_decodeTropical {z : ℤ} (hz : -1 ≤ z) :
    encodeTropical (decodeTropical z) = z := by
  by_cases hneg : z < 0
  · have hz1 : z = -1 := by omega
    subst hz1
    simp [decodeTropical]
  · simp only [decodeTropical, hneg, ↓reduceIte, encodeTropical_ofNat]
    omega

/-- Homomorphism property for QF-LIA tropical addition (Section 5.1, lines 935–937). -/
theorem encodeTropical_add (x y : TropicalSemiring) :
    encodeTropical (x + y) = tropicalLiaAdd (encodeTropical x) (encodeTropical y) := by
  cases hx : x.untrop with
  | top =>
    have hx0 : x = 0 := MinTropical.untrop_injective hx
    subst hx0
    have hy := encodeTropical_ge_neg_one y
    simp only [zero_add, encodeTropical_zero, tropicalLiaAdd, true_or, ↓reduceIte]
    exact (max_eq_right hy).symm
  | coe m =>
    have hxm : x = TropicalSemiring.ofNat m := MinTropical.untrop_injective hx
    subst hxm
    cases hy : y.untrop with
    | top =>
      have hy0 : y = 0 := MinTropical.untrop_injective hy
      subst hy0
      simp only [add_zero, encodeTropical_ofNat, encodeTropical_zero, tropicalLiaAdd, or_true,
        ↓reduceIte]
      omega
    | coe n =>
      have hyn : y = TropicalSemiring.ofNat n := MinTropical.untrop_injective hy
      subst hyn
      rw [TropicalSemiring.ofNat_add_ofNat]
      simp only [encodeTropical_ofNat, tropicalLiaAdd]
      have hne : ¬ ((m : ℤ) = -1 ∨ (n : ℤ) = -1) := by omega
      simp only [hne, ↓reduceIte]
      omega

/-- Homomorphism property for QF-LIA tropical multiplication (Section 5.1, lines 939–941). -/
theorem encodeTropical_mul (x y : TropicalSemiring) :
    encodeTropical (x * y) = tropicalLiaMul (encodeTropical x) (encodeTropical y) := by
  cases hx : x.untrop with
  | top =>
    have hx0 : x = 0 := MinTropical.untrop_injective hx
    subst hx0
    simp [tropicalLiaMul]
  | coe m =>
    have hxm : x = TropicalSemiring.ofNat m := MinTropical.untrop_injective hx
    subst hxm
    cases hy : y.untrop with
    | top =>
      have hy0 : y = 0 := MinTropical.untrop_injective hy
      subst hy0
      simp [tropicalLiaMul]
    | coe n =>
      have hyn : y = TropicalSemiring.ofNat n := MinTropical.untrop_injective hy
      subst hyn
      rw [TropicalSemiring.ofNat_mul_ofNat]
      simp only [encodeTropical_ofNat, tropicalLiaMul]
      have hne : ¬ ((m : ℤ) = -1 ∨ (n : ℤ) = -1) := by omega
      simp only [hne, ↓reduceIte]
      omega

/-- Evaluate a `TropicalSemiring` term via its QF-LIA encoding over `ℤ`. -/
def evalTropicalLia {V : Type v} (ρ : V → ℤ) : SemiringTerm TropicalSemiring V → ℤ
  | .const s => encodeTropical s
  | .var x => ρ x
  | .add t₁ t₂ => tropicalLiaAdd (evalTropicalLia ρ t₁) (evalTropicalLia ρ t₂)
  | .mul t₁ t₂ => tropicalLiaMul (evalTropicalLia ρ t₁) (evalTropicalLia ρ t₂)

/-- QF-LIA satisfaction of a tropical equation system under integer assignment `ρ : V → ℤ`
satisfying domain constraints `∀ x, -1 ≤ ρ x` (Section 5.1, lines 932–944). -/
def SatisfiesTropicalLia {V : Type v} (ρ : V → ℤ) (φ : EquationSystem TropicalSemiring V) : Prop :=
  (∀ x : V, -1 ≤ ρ x) ∧
    (∀ p ∈ φ.toList, evalTropicalLia ρ p.1 = evalTropicalLia ρ p.2)

private theorem evalTropicalLia_encode {V : Type v} (ρ : V → TropicalSemiring)
    (t : SemiringTerm TropicalSemiring V) :
    evalTropicalLia (fun x ↦ encodeTropical (ρ x)) t = encodeTropical (t.eval ρ) := by
  induction t with
  | const s => simp [evalTropicalLia]
  | var x => simp [evalTropicalLia]
  | add t₁ t₂ ih₁ ih₂ => simp [evalTropicalLia, ih₁, ih₂, encodeTropical_add]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalTropicalLia, ih₁, ih₂, encodeTropical_mul]

/-- **Section 5.1 (lines 928–945)**: an equation system over the Tropical semiring `𝕋` is
satisfiable iff its QF-LIA encoding over `ℤ` (with domain `z ≥ -1`) is satisfiable. -/
theorem tropical_sat_iff_liaSat {V : Type v} (φ : EquationSystem TropicalSemiring V) :
    φ.IsSatisfiable ↔ ∃ ρ : V → ℤ, SatisfiesTropicalLia ρ φ := by
  rw [EquationSystem.isSatisfiable_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun x ↦ encodeTropical (ρ x), fun x ↦ encodeTropical_ge_neg_one (ρ x), ?_⟩
    intro p hp
    rw [evalTropicalLia_encode, evalTropicalLia_encode]
    exact congrArg encodeTropical ((φ.satisfies_iff_forall_toList ρ).mp hρ p hp)
  · rintro ⟨ρ, hdom, heqs⟩
    refine ⟨fun x ↦ decodeTropical (ρ x), (φ.satisfies_iff_forall_toList _).mpr fun p hp ↦ ?_⟩
    have heq_enc : (fun x ↦ encodeTropical (decodeTropical (ρ x))) = ρ := by
      funext x; exact encodeTropical_decodeTropical (hdom x)
    have h1 := evalTropicalLia_encode (fun x ↦ decodeTropical (ρ x)) p.1
    have h2 := evalTropicalLia_encode (fun x ↦ decodeTropical (ρ x)) p.2
    rw [heq_enc] at h1 h2
    have he := heqs p hp
    rw [h1, h2] at he
    have := congrArg decodeTropical he
    rwa [decodeTropical_encodeTropical, decodeTropical_encodeTropical] at this

/-! #### Small-Model Property and Computable Decidability of `𝕋` -/

/-- A nonnegative linear form `∑ i, coeff i * y_i + const` over `Fin k`. -/
private structure TropLinForm (k : ℕ) where
  coeff : Fin k → ℕ
  const : ℕ

private def TropLinForm.evalTrop {k : ℕ} (x : Fin k → TropicalSemiring) (lf : TropLinForm k) :
    TropicalSemiring :=
  (∏ i : Fin k, x i ^ lf.coeff i) * TropicalSemiring.ofNat lf.const

private def TropLinForm.evalNat {k : ℕ} (y : Fin k → ℕ) (lf : TropLinForm k) : ℕ :=
  (∑ i : Fin k, lf.coeff i * y i) + lf.const

private theorem tropLinForm_evalTrop_mul {k : ℕ} (x : Fin k → TropicalSemiring)
    (l₁ l₂ : TropLinForm k) :
    (TropLinForm.mk (l₁.coeff + l₂.coeff) (l₁.const + l₂.const)).evalTrop x =
      l₁.evalTrop x * l₂.evalTrop x := by
  simp only [TropLinForm.evalTrop, Pi.add_apply, pow_add, Finset.prod_mul_distrib,
    ← TropicalSemiring.ofNat_mul_ofNat]
  ring

private def expandTropTerm {k : ℕ} (idx : ℕ → Option (Fin k)) :
    SemiringTerm TropicalSemiring ℕ → List (TropLinForm k)
  | .const c =>
    match TropicalSemiring.toOptionEquiv c with
    | none => []
    | some n => [⟨0, n⟩]
  | .var v =>
    match idx v with
    | some i => [⟨fun j ↦ if j = i then 1 else 0, 0⟩]
    | none => [⟨0, 0⟩]
  | .add t₁ t₂ => expandTropTerm idx t₁ ++ expandTropTerm idx t₂
  | .mul t₁ t₂ =>
    (expandTropTerm idx t₁).flatMap fun l₁ ↦
      (expandTropTerm idx t₂).map fun l₂ ↦ ⟨l₁.coeff + l₂.coeff, l₁.const + l₂.const⟩

private theorem sum_expandTropTerm {k : ℕ} (idx : ℕ → Option (Fin k))
    (x : Fin k → TropicalSemiring) (ρ : ℕ → TropicalSemiring)
    (hidx : ∀ v i, idx v = some i → ρ v = x i)
    (t : SemiringTerm TropicalSemiring ℕ) (ht : ∀ v ∈ t.vars, (idx v).isSome) :
    ((expandTropTerm idx t).map (TropLinForm.evalTrop x)).sum = t.eval ρ := by
  induction t with
  | const c =>
    cases hc : c.untrop with
    | top =>
      have hc0 : c = 0 := MinTropical.untrop_injective hc
      subst hc0
      simp [expandTropTerm, toOptionEquiv_zero]
    | coe n =>
      have hcn : c = TropicalSemiring.ofNat n := MinTropical.untrop_injective hc
      subst hcn
      simp [expandTropTerm, toOptionEquiv_ofNat, TropLinForm.evalTrop]
  | var v =>
    have hv : (idx v).isSome := ht v (by simp)
    cases hi : idx v with
    | none => simp [hi] at hv
    | some i =>
      simp only [expandTropTerm, hi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, TropLinForm.evalTrop, TropicalSemiring.ofNat_zero, mul_one,
        SemiringTerm.eval_var]
      rw [Finset.prod_eq_single i]
      · simp [hidx v i hi]
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [expandTropTerm, List.map_append, List.sum_append, SemiringTerm.eval_add]
    rw [ih₁ fun v hv ↦ ht v (by simp [hv]),
        ih₂ fun v hv ↦ ht v (by simp [hv])]
  | mul t₁ t₂ ih₁ ih₂ =>
    have h1 := ih₁ fun v hv ↦ ht v (by simp [hv])
    have h2 := ih₂ fun v hv ↦ ht v (by simp [hv])
    simp only [expandTropTerm, SemiringTerm.eval_mul, ← h1, ← h2]
    clear h1 h2 ih₁ ih₂ ht
    induction expandTropTerm idx t₁ with
    | nil => simp
    | cons l₁ ls₁ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul, ih]
      congr 1
      induction expandTropTerm idx t₂ with
      | nil => simp
      | cons l₂ ls₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih₂, tropLinForm_evalTrop_mul]

/-- Maximum finite constant occurring in a tropical term. -/
def tropicalTermMaxConst : SemiringTerm TropicalSemiring ℕ → ℕ
  | .const c => (TropicalSemiring.toOptionEquiv c).getD 0
  | .var _ => 0
  | .add t₁ t₂ => max (tropicalTermMaxConst t₁) (tropicalTermMaxConst t₂)
  | .mul t₁ t₂ => max (tropicalTermMaxConst t₁) (tropicalTermMaxConst t₂)

/-- Maximum finite constant occurring in a tropical equation system. -/
def tropicalSysMaxConst : EquationSystem TropicalSemiring ℕ → ℕ
  | .eq l r => max (tropicalTermMaxConst l) (tropicalTermMaxConst r)
  | .and φ₁ φ₂ => max (tropicalSysMaxConst φ₁) (tropicalSysMaxConst φ₂)

private theorem expandTropTerm_bounds {k : ℕ} (idx : ℕ → Option (Fin k))
    (t : SemiringTerm TropicalSemiring ℕ) :
    (expandTropTerm idx t).length ≤ 2 ^ t.size ∧
    ∀ lf ∈ expandTropTerm idx t,
      (∀ i, lf.coeff i ≤ 2 ^ t.size) ∧
      lf.const ≤ tropicalTermMaxConst t * 2 ^ t.size := by
  induction t with
  | const c =>
    cases hc : c.untrop with
    | top =>
      have hc0 : c = 0 := MinTropical.untrop_injective hc
      subst hc0
      simp [expandTropTerm, toOptionEquiv_zero]
    | coe n =>
      have hcn : c = TropicalSemiring.ofNat n := MinTropical.untrop_injective hc
      subst hcn
      simp only [expandTropTerm, toOptionEquiv_ofNat, List.length_singleton,
        SemiringTerm.size_const, pow_one, List.mem_singleton, tropicalTermMaxConst,
        Option.getD_some]
      refine ⟨by omega, ?_⟩
      rintro lf rfl
      exact ⟨fun _ ↦ by simp, by dsimp only; omega⟩
  | var v =>
    cases hi : idx v with
    | none =>
      simp only [expandTropTerm, hi, List.length_singleton, SemiringTerm.size_var, pow_one,
        List.mem_singleton, tropicalTermMaxConst]
      refine ⟨by omega, ?_⟩
      rintro lf rfl
      exact ⟨fun _ ↦ by simp, by simp⟩
    | some i =>
      simp only [expandTropTerm, hi, List.length_singleton, SemiringTerm.size_var, pow_one,
        List.mem_singleton, tropicalTermMaxConst]
      refine ⟨by omega, ?_⟩
      rintro lf rfl
      refine ⟨fun j ↦ ?_, by simp⟩
      dsimp only
      split_ifs <;> omega
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hlen₁, hb₁⟩ := ih₁
    obtain ⟨hlen₂, hb₂⟩ := ih₂
    have hp₁ : 2 ^ t₁.size ≤ 2 ^ (t₁.size + t₂.size + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp₂ : 2 ^ t₂.size ≤ 2 ^ (t₁.size + t₂.size + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsum_pow : 2 ^ t₁.size + 2 ^ t₂.size ≤ 2 ^ (t₁.size + t₂.size + 1) := by
      have hmax : max (2 ^ t₁.size) (2 ^ t₂.size) ≤ 2 ^ (t₁.size + t₂.size) :=
        max_le (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 ^ t₁.size + 2 ^ t₂.size
          ≤ 2 * 2 ^ (t₁.size + t₂.size) := by omega
        _ = 2 ^ (t₁.size + t₂.size + 1) := by rw [Nat.pow_succ]; omega
    refine ⟨?_, ?_⟩
    · simp only [expandTropTerm, List.length_append, SemiringTerm.size_add]
      omega
    · intro lf hlf
      simp only [expandTropTerm, List.mem_append, SemiringTerm.size_add,
        tropicalTermMaxConst] at hlf ⊢
      rcases hlf with h | h
      · obtain ⟨hc, hk⟩ := hb₁ lf h
        exact ⟨fun i ↦ (hc i).trans hp₁,
          hk.trans (Nat.mul_le_mul (le_max_left _ _) hp₁)⟩
      · obtain ⟨hc, hk⟩ := hb₂ lf h
        exact ⟨fun i ↦ (hc i).trans hp₂,
          hk.trans (Nat.mul_le_mul (le_max_right _ _) hp₂)⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hlen₁, hb₁⟩ := ih₁
    obtain ⟨hlen₂, hb₂⟩ := ih₂
    have hpow_mul : 2 ^ t₁.size * 2 ^ t₂.size ≤ 2 ^ (t₁.size + t₂.size + 1) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_add : 2 ^ t₁.size + 2 ^ t₂.size ≤ 2 ^ (t₁.size + t₂.size + 1) := by
      have hmax : max (2 ^ t₁.size) (2 ^ t₂.size) ≤ 2 ^ (t₁.size + t₂.size) :=
        max_le (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 ^ t₁.size + 2 ^ t₂.size
          ≤ 2 * 2 ^ (t₁.size + t₂.size) := by omega
        _ = 2 ^ (t₁.size + t₂.size + 1) := by rw [Nat.pow_succ]; omega
    refine ⟨?_, ?_⟩
    · simp only [expandTropTerm, SemiringTerm.size_mul]
      have hflat : ((expandTropTerm idx t₁).flatMap fun l₁ ↦
          (expandTropTerm idx t₂).map fun l₂ ↦
            TropLinForm.mk (l₁.coeff + l₂.coeff) (l₁.const + l₂.const)).length =
          (expandTropTerm idx t₁).length * (expandTropTerm idx t₂).length := by
        induction expandTropTerm idx t₁ with
        | nil => simp
        | cons _ _ ih => simp [ih, Nat.add_mul, Nat.add_comm]
      rw [hflat]
      exact (Nat.mul_le_mul hlen₁ hlen₂).trans hpow_mul
    · intro lf hlf
      simp only [expandTropTerm, List.mem_flatMap, List.mem_map] at hlf
      obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := hlf
      obtain ⟨hc₁, hk₁⟩ := hb₁ l₁ hl₁
      obtain ⟨hc₂, hk₂⟩ := hb₂ l₂ hl₂
      simp only [SemiringTerm.size_mul, tropicalTermMaxConst, Pi.add_apply]
      refine ⟨fun i ↦ (Nat.add_le_add (hc₁ i) (hc₂ i)).trans hpow_add, ?_⟩
      calc l₁.const + l₂.const
          ≤ tropicalTermMaxConst t₁ * 2 ^ t₁.size + tropicalTermMaxConst t₂ * 2 ^ t₂.size :=
            Nat.add_le_add hk₁ hk₂
        _ ≤ max (tropicalTermMaxConst t₁) (tropicalTermMaxConst t₂) * 2 ^ t₁.size +
              max (tropicalTermMaxConst t₁) (tropicalTermMaxConst t₂) * 2 ^ t₂.size :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
              (Nat.mul_le_mul_right _ (le_max_right _ _))
        _ = max (tropicalTermMaxConst t₁) (tropicalTermMaxConst t₂) *
              (2 ^ t₁.size + 2 ^ t₂.size) := (Nat.mul_add _ _ _).symm
        _ ≤ max (tropicalTermMaxConst t₁) (tropicalTermMaxConst t₂) *
              2 ^ (t₁.size + t₂.size + 1) := Nat.mul_le_mul_left _ hpow_add

private theorem tropLinForm_evalTrop_of_fin {k : ℕ} (F : Fin k → Bool) (y : Fin k → ℕ)
    (lf : TropLinForm k) :
    let x : Fin k → TropicalSemiring := fun i ↦ if F i then TropicalSemiring.ofNat (y i) else 0
    lf.evalTrop x =
      if ∀ i, F i = false → lf.coeff i = 0 then
        TropicalSemiring.ofNat (lf.evalNat y)
      else 0 := by
  intro x
  by_cases hact : ∀ i, F i = false → lf.coeff i = 0
  · rw [ite_eq_left hact]
    simp only [TropLinForm.evalTrop, TropLinForm.evalNat]
    have hprod : (∏ i : Fin k, x i ^ lf.coeff i) =
        TropicalSemiring.ofNat (∑ i : Fin k, lf.coeff i * y i) := by
      have hterm : ∀ i : Fin k, x i ^ lf.coeff i = TropicalSemiring.ofNat (lf.coeff i * y i) := by
        intro i
        cases hFi : F i with
        | true =>
          simp only [x, hFi, ↓reduceIte]
          induction lf.coeff i with
          | zero => simp
          | succ c ih =>
            rw [pow_succ, ih, TropicalSemiring.ofNat_mul_ofNat]
            congr 1; ring
        | false =>
          have hc0 : lf.coeff i = 0 := hact i hFi
          simp [hc0]
      simp_rw [hterm]
      clear hterm
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, TropicalSemiring.ofNat_mul_ofNat]
    rw [hprod, TropicalSemiring.ofNat_mul_ofNat]
  · rw [ite_eq_right hact]
    push Not at hact
    obtain ⟨i, hFi, hci⟩ := hact
    simp only [TropLinForm.evalTrop]
    have hzero : x i ^ lf.coeff i = 0 := by
      simp [x, hFi, zero_pow hci]
    have hprod0 : (∏ j : Fin k, x j ^ lf.coeff j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod0, zero_mul]

private theorem trop_list_sum_ofNat_eq_min {l : List ℕ} (hl : l ≠ []) :
    ∃ m ∈ l, (l.map TropicalSemiring.ofNat).sum = TropicalSemiring.ofNat m ∧
      ∀ n ∈ l, m ≤ n := by
  match l with
  | [a] => exact ⟨a, List.mem_singleton_self a, by simp, fun n hn ↦ by simp_all⟩
  | a :: b :: bs =>
    obtain ⟨m, hm, hsum, hle⟩ := trop_list_sum_ofNat_eq_min (l := b :: bs) (List.cons_ne_nil _ _)
    have hstep : ((a :: b :: bs).map TropicalSemiring.ofNat).sum =
        TropicalSemiring.ofNat (min a m) := by
      rw [List.map_cons, List.sum_cons, hsum, TropicalSemiring.ofNat_add_ofNat]
    by_cases hab : a ≤ m
    · refine ⟨a, List.mem_cons_self, by rw [hstep, Nat.min_eq_left hab], fun n hn ↦ ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn'
      · exact le_rfl
      · exact hab.trans (hle n hn')
    · refine ⟨m, List.mem_cons_of_mem a hm, by rw [hstep, Nat.min_eq_right (by omega)], ?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn'
      · omega
      · exact hle n hn'

private theorem trop_list_sum_ofNat_eq_of_min {l : List ℕ} {m : ℕ}
    (hm : m ∈ l) (hle : ∀ n ∈ l, m ≤ n) :
    (l.map TropicalSemiring.ofNat).sum = TropicalSemiring.ofNat m := by
  have hl : l ≠ [] := fun h ↦ by subst h; exact List.not_mem_nil hm
  obtain ⟨m', hm', hsum, hle'⟩ := trop_list_sum_ofNat_eq_min hl
  have heq : m' = m := le_antisymm (hle' m hm) (hle m' hm')
  rwa [← heq]

/-- Explicit computable upper bound on finite variable values for satisfiable equation systems
over `TropicalSemiring`, derived via `Matrix.nonnegIntSolutionBound` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution`. -/
def tropicalSolutionBound (φ : EquationSystem TropicalSemiring ℕ) : ℕ :=
  let k := φ.vars.length
  let s := φ.size
  let c := tropicalSysMaxConst φ
  let m := k + s * (2 + 2 * 2 ^ s)
  let B := max 1 ((c + 1) * 2 ^ s)
  Matrix.nonnegIntSolutionBound m (2 * k + m) (B + 1)

private theorem toList_bounds (φ : EquationSystem TropicalSemiring ℕ) :
    φ.toList.length ≤ φ.size ∧
    ∀ p ∈ φ.toList,
      p.1.size ≤ φ.size ∧ p.2.size ≤ φ.size ∧
      tropicalTermMaxConst p.1 ≤ tropicalSysMaxConst φ ∧
      tropicalTermMaxConst p.2 ≤ tropicalSysMaxConst φ ∧
      (∀ v ∈ p.1.vars, v ∈ φ.vars) ∧ (∀ v ∈ p.2.vars, v ∈ φ.vars) := by
  induction φ with
  | eq l r =>
    simp only [EquationSystem.toList_eq, List.length_singleton, EquationSystem.size_eq,
      List.mem_singleton, tropicalSysMaxConst, EquationSystem.vars_eq]
    refine ⟨by omega, ?_⟩
    rintro p rfl
    exact ⟨by dsimp; omega, by dsimp; omega, le_max_left _ _, le_max_right _ _,
      fun v hv ↦ List.mem_append_left _ hv, fun v hv ↦ List.mem_append_right _ hv⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨hl₁, hb₁⟩ := ih₁
    obtain ⟨hl₂, hb₂⟩ := ih₂
    simp only [EquationSystem.toList_and, List.length_append, EquationSystem.size_and,
      List.mem_append, tropicalSysMaxConst, EquationSystem.vars_and]
    refine ⟨by omega, ?_⟩
    rintro p (hp | hp)
    · obtain ⟨hs1, hs2, hc1, hc2, hv1, hv2⟩ := hb₁ p hp
      exact ⟨by omega, by omega, hc1.trans (le_max_left _ _), hc2.trans (le_max_left _ _),
        fun v hv ↦ Or.inl (hv1 v hv), fun v hv ↦ Or.inl (hv2 v hv)⟩
    · obtain ⟨hs1, hs2, hc1, hc2, hv1, hv2⟩ := hb₂ p hp
      exact ⟨by omega, by omega, hc1.trans (le_max_right _ _), hc2.trans (le_max_right _ _),
        fun v hv ↦ Or.inr (hv1 v hv), fun v hv ↦ Or.inr (hv2 v hv)⟩

/-- **Small-Model Property for `TropicalSemiring`**: every satisfiable equation system `φ` over
`MinTropical ℕ∞` admits a satisfying assignment whose finite values are bounded by
`tropicalSolutionBound φ`. -/
theorem tropical_small_model (φ : EquationSystem TropicalSemiring ℕ) (hsat : φ.IsSatisfiable) :
    ∃ ρ : ℕ → TropicalSemiring, φ.Satisfies ρ ∧
      ∀ v ∈ φ.vars, ρ v = 0 ∨ ∃ n ≤ tropicalSolutionBound φ, ρ v = TropicalSemiring.ofNat n := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := φ.isSatisfiable_iff.mp hsat
  let k := φ.vars.length
  let s := φ.size
  let c := tropicalSysMaxConst φ
  let m := k + s * (2 + 2 * 2 ^ s)
  let B := max 1 ((c + 1) * 2 ^ s)
  let vs := φ.vars.dedup
  have hvs_le : vs.length ≤ k := List.Sublist.length_le (List.dedup_sublist _)
  let idx : ℕ → Option (Fin k) := fun v ↦
    if h : v ∈ vs then
      let pos := vs.idxOf v
      some ⟨pos, (List.idxOf_lt_length_of_mem h).trans_le hvs_le⟩
    else none
  let F : Fin k → Bool := fun i ↦
    if h : i.val < vs.length then decide (ρ₀ vs[i.val] ≠ 0) else false
  let y₀ : Fin k → ℕ := fun i ↦
    if h : i.val < vs.length then (TropicalSemiring.toOptionEquiv (ρ₀ vs[i.val])).getD 0 else 0
  let x₀ : Fin k → TropicalSemiring := fun i ↦
    if F i then TropicalSemiring.ofNat (y₀ i) else 0
  have hidx_spec : ∀ v i, idx v = some i → ρ₀ v = x₀ i := by
    intro v i hi
    by_cases hv : v ∈ vs
    · simp only [idx, dite_eq_left hv, Option.some.injEq] at hi
      subst hi
      have hlt : vs.idxOf v < vs.length := List.idxOf_lt_length_of_mem hv
      have hget : vs[vs.idxOf v] = v := List.getElem_idxOf hlt
      simp only [x₀, F, y₀, dite_eq_left hlt, hget]
      cases hval : (ρ₀ v).untrop with
      | top =>
        have h0 : ρ₀ v = 0 := MinTropical.untrop_injective hval
        simp [h0]
      | coe n =>
        have hn : ρ₀ v = TropicalSemiring.ofNat n := MinTropical.untrop_injective hval
        have hne : TropicalSemiring.ofNat n ≠ 0 := MinTropical.trop_coe_ne_zero n
        simp [hn, hne, toOptionEquiv_ofNat]
    · simp [idx, hv] at hi
  have hidx_some : ∀ v ∈ φ.vars, (idx v).isSome := by
    intro v hv
    have hv' : v ∈ vs := List.mem_dedup.mpr hv
    simp [idx, hv']
  let isActive (lf : TropLinForm k) : Bool :=
    decide (∀ i : Fin k, F i = false → lf.coeff i = 0)
  have hsum_active : ∀ (y : Fin k → ℕ) (t : SemiringTerm TropicalSemiring ℕ),
      let x : Fin k → TropicalSemiring := fun i ↦ if F i then TropicalSemiring.ofNat (y i) else 0
      ((expandTropTerm idx t).map (TropLinForm.evalTrop x)).sum =
        (((expandTropTerm idx t).filter isActive).map
          (fun lf ↦ TropicalSemiring.ofNat (lf.evalNat y))).sum := by
    intro y t x
    induction expandTropTerm idx t with
    | nil => simp
    | cons lf lfs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      rw [tropLinForm_evalTrop_of_fin F y lf]
      cases hact : isActive lf with
      | true =>
        have hprop : ∀ i : Fin k, F i = false → lf.coeff i = 0 := of_decide_eq_true hact
        rw [ite_eq_left hprop]
        simp
      | false =>
        have hprop : ¬ ∀ i : Fin k, F i = false → lf.coeff i = 0 := of_decide_eq_false hact
        rw [ite_eq_right hprop]
        simp
  let ineqOf (l₁ l₂ : TropLinForm k) : (Fin k → ℤ) × ℤ :=
    (fun j ↦ (l₁.coeff j : ℤ) - (l₂.coeff j : ℤ), (l₂.const : ℤ) - (l₁.const : ℤ))
  have hineqOf_iff : ∀ (l₁ l₂ : TropLinForm k) (y : Fin k → ℕ),
      (∑ j : Fin k, (ineqOf l₁ l₂).1 j * (y j : ℤ)) ≤ (ineqOf l₁ l₂).2 ↔
        l₁.evalNat y ≤ l₂.evalNat y := by
    intro l₁ l₂ y
    have h1 : (∑ j : Fin k, (l₁.coeff j : ℤ) * (y j : ℤ)) =
        ((∑ j : Fin k, l₁.coeff j * y j : ℕ) : ℤ) := by
      push_cast; rfl
    have h2 : (∑ j : Fin k, (l₂.coeff j : ℤ) * (y j : ℤ)) =
        ((∑ j : Fin k, l₂.coeff j * y j : ℕ) : ℤ) := by
      push_cast; rfl
    simp only [ineqOf, TropLinForm.evalNat, sub_mul, Finset.sum_sub_distrib, h1, h2]
    omega
  obtain ⟨hlen_sys, hsys_bounds⟩ := toList_bounds φ
  have heq_ineqs : ∀ p ∈ φ.toList,
      ∃ ineqs : List ((Fin k → ℤ) × ℤ),
        ineqs.length ≤ 2 + 2 * 2 ^ s ∧
        (∀ q ∈ ineqs, (∀ j, |q.1 j| ≤ (B : ℤ)) ∧ |q.2| ≤ (B : ℤ)) ∧
        (∀ q ∈ ineqs, (∑ j : Fin k, q.1 j * (y₀ j : ℤ)) ≤ q.2) ∧
        (∀ y : Fin k → ℕ, (∀ q ∈ ineqs, (∑ j : Fin k, q.1 j * (y j : ℤ)) ≤ q.2) →
          let x : Fin k → TropicalSemiring :=
            fun i ↦ if F i then TropicalSemiring.ofNat (y i) else 0
          ((expandTropTerm idx p.1).map (TropLinForm.evalTrop x)).sum =
            ((expandTropTerm idx p.2).map (TropLinForm.evalTrop x)).sum) := by
    intro p hp
    obtain ⟨hs1, hs2, hc1, hc2, hv1, hv2⟩ := hsys_bounds p hp
    have hsat_p : p.1.eval ρ₀ = p.2.eval ρ₀ := (φ.satisfies_iff_forall_toList ρ₀).mp hρ₀ p hp
    have he1 := sum_expandTropTerm idx x₀ ρ₀ hidx_spec p.1 fun v hv ↦ hidx_some v (hv1 v hv)
    have he2 := sum_expandTropTerm idx x₀ ρ₀ hidx_spec p.2 fun v hv ↦ hidx_some v (hv2 v hv)
    rw [← he1, ← he2, hsum_active y₀ p.1, hsum_active y₀ p.2] at hsat_p
    set L₁ := (expandTropTerm idx p.1).filter isActive
    set L₂ := (expandTropTerm idx p.2).filter isActive
    obtain ⟨hlen1, hb1⟩ := expandTropTerm_bounds idx p.1
    obtain ⟨hlen2, hb2⟩ := expandTropTerm_bounds idx p.2
    have hL1_len : L₁.length ≤ 2 ^ s :=
      (List.length_filter_le _ _).trans (hlen1.trans (Nat.pow_le_pow_right (by omega) hs1))
    have hL2_len : L₂.length ≤ 2 ^ s :=
      (List.length_filter_le _ _).trans (hlen2.trans (Nat.pow_le_pow_right (by omega) hs2))
    have hB_bound : ∀ l₁ l₂,
        (∀ i, l₁.coeff i ≤ 2 ^ s) → l₁.const ≤ c * 2 ^ s →
        (∀ i, l₂.coeff i ≤ 2 ^ s) → l₂.const ≤ c * 2 ^ s →
        (∀ j, |(ineqOf l₁ l₂).1 j| ≤ (B : ℤ)) ∧ |(ineqOf l₁ l₂).2| ≤ (B : ℤ) := by
      intro l₁ l₂ h1c h1k h2c h2k
      have hpow_le : (2 ^ s : ℕ) ≤ B := by
        have : 2 ^ s ≤ (c + 1) * 2 ^ s := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
        exact this.trans (le_max_right _ _)
      have hc_le : c * 2 ^ s ≤ B :=
        (Nat.mul_le_mul_right _ (Nat.le_succ c)).trans (le_max_right _ _)
      constructor
      · intro j
        have a1 := h1c j; have a2 := h2c j
        simp only [ineqOf]
        rw [abs_le]; constructor <;> omega
      · simp only [ineqOf]
        rw [abs_le]; constructor <;> omega
    have hL1_elem : ∀ lf ∈ L₁, (∀ i, lf.coeff i ≤ 2 ^ s) ∧ lf.const ≤ c * 2 ^ s := by
      intro lf hlf
      have hmem := (List.mem_filter.mp hlf).1
      obtain ⟨hfc, hfk⟩ := hb1 lf hmem
      exact ⟨fun i ↦ (hfc i).trans (Nat.pow_le_pow_right (by omega) hs1),
        hfk.trans (Nat.mul_le_mul hc1 (Nat.pow_le_pow_right (by omega) hs1))⟩
    have hL2_elem : ∀ lf ∈ L₂, (∀ i, lf.coeff i ≤ 2 ^ s) ∧ lf.const ≤ c * 2 ^ s := by
      intro lf hlf
      have hmem := (List.mem_filter.mp hlf).1
      obtain ⟨hfc, hfk⟩ := hb2 lf hmem
      exact ⟨fun i ↦ (hfc i).trans (Nat.pow_le_pow_right (by omega) hs2),
        hfk.trans (Nat.mul_le_mul hc2 (Nat.pow_le_pow_right (by omega) hs2))⟩
    cases hL1 : L₁ with
    | nil =>
      cases hL2 : L₂ with
      | nil =>
        refine ⟨[], by simp, fun _ h ↦ False.elim (List.not_mem_nil h),
          fun _ h ↦ False.elim (List.not_mem_nil h), fun y _ ↦ ?_⟩
        dsimp only
        rw [hsum_active y p.1, hsum_active y p.2]
        change (L₁.map fun lf ↦ TropicalSemiring.ofNat (lf.evalNat y)).sum =
          (L₂.map fun lf ↦ TropicalSemiring.ofNat (lf.evalNat y)).sum
        rw [hL1, hL2]
      | cons l₂ ls₂ =>
        rw [hL1, hL2] at hsat_p
        obtain ⟨m₂, _, hm₂, _⟩ :=
          trop_list_sum_ofNat_eq_min (l := (l₂ :: ls₂).map (TropLinForm.evalNat y₀))
            (List.cons_ne_nil _ _)
        simp only [List.map_map, Function.comp_def] at hm₂
        simp only [List.map_nil, List.sum_nil] at hsat_p
        rw [hm₂] at hsat_p
        exact absurd hsat_p.symm (MinTropical.trop_coe_ne_zero m₂)
    | cons l₁ ls₁ =>
      cases hL2 : L₂ with
      | nil =>
        rw [hL1, hL2] at hsat_p
        obtain ⟨m₁, _, hm₁, _⟩ :=
          trop_list_sum_ofNat_eq_min (l := (l₁ :: ls₁).map (TropLinForm.evalNat y₀))
            (List.cons_ne_nil _ _)
        simp only [List.map_map, Function.comp_def] at hm₁
        simp only [List.map_nil, List.sum_nil] at hsat_p
        rw [hm₁] at hsat_p
        exact absurd hsat_p (MinTropical.trop_coe_ne_zero m₁)
      | cons l₂ ls₂ =>
        have hL1_ne : L₁ ≠ [] := by rw [hL1]; exact List.cons_ne_nil _ _
        have hL2_ne : L₂ ≠ [] := by rw [hL2]; exact List.cons_ne_nil _ _
        obtain ⟨m₁, hm₁_mem, hm₁_sum, hm₁_le⟩ :=
          trop_list_sum_ofNat_eq_min (l := L₁.map (TropLinForm.evalNat y₀))
            (by simp [hL1_ne])
        obtain ⟨m₂, hm₂_mem, hm₂_sum, hm₂_le⟩ :=
          trop_list_sum_ofNat_eq_min (l := L₂.map (TropLinForm.evalNat y₀))
            (by simp [hL2_ne])
        obtain ⟨lf₁, hlf₁, hlf₁_val⟩ := List.mem_map.mp hm₁_mem
        obtain ⟨lf₂, hlf₂, hlf₂_val⟩ := List.mem_map.mp hm₂_mem
        simp only [List.map_map, Function.comp_def] at hm₁_sum hm₂_sum
        rw [hm₁_sum, hm₂_sum] at hsat_p
        have hm_eq : m₁ = m₂ := by
          have := MinTropical.trop_inj_iff (m₁ : ℕ∞) (m₂ : ℕ∞) |>.mp hsat_p
          exact_mod_cast this
        let ineqs : List ((Fin k → ℤ) × ℤ) :=
          ineqOf lf₁ lf₂ :: ineqOf lf₂ lf₁ ::
            (L₁.map (ineqOf lf₁) ++ L₂.map (ineqOf lf₂))
        refine ⟨ineqs, ?_, ?_, ?_, ?_⟩
        · simp only [ineqs, List.length_cons, List.length_append, List.length_map]
          omega
        · intro q hq
          simp only [ineqs, List.mem_cons, List.mem_append, List.mem_map] at hq
          obtain ⟨h1c, h1k⟩ := hL1_elem lf₁ hlf₁
          obtain ⟨h2c, h2k⟩ := hL2_elem lf₂ hlf₂
          rcases hq with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          · exact hB_bound lf₁ lf₂ h1c h1k h2c h2k
          · exact hB_bound lf₂ lf₁ h2c h2k h1c h1k
          · obtain ⟨huc, huk⟩ := hL1_elem u hu
            exact hB_bound lf₁ u h1c h1k huc huk
          · obtain ⟨huc, huk⟩ := hL2_elem u hu
            exact hB_bound lf₂ u h2c h2k huc huk
        · intro q hq
          simp only [ineqs, List.mem_cons, List.mem_append, List.mem_map] at hq
          rcases hq with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          · rw [hineqOf_iff, hlf₁_val, hlf₂_val, hm_eq]
          · rw [hineqOf_iff, hlf₁_val, hlf₂_val, hm_eq]
          · rw [hineqOf_iff, hlf₁_val]
            exact hm₁_le _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
          · rw [hineqOf_iff, hlf₂_val]
            exact hm₂_le _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
        · intro y hy
          dsimp only
          rw [hsum_active y p.1, hsum_active y p.2]
          have h12 : lf₁.evalNat y ≤ lf₂.evalNat y :=
            (hineqOf_iff lf₁ lf₂ y).mp (hy _ List.mem_cons_self)
          have h21 : lf₂.evalNat y ≤ lf₁.evalNat y :=
            (hineqOf_iff lf₂ lf₁ y).mp (hy _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have heq_y : lf₁.evalNat y = lf₂.evalNat y := le_antisymm h12 h21
          have hmin1 : (L₁.map fun lf ↦ TropicalSemiring.ofNat (lf.evalNat y)).sum =
              TropicalSemiring.ofNat (lf₁.evalNat y) := by
            have h := trop_list_sum_ofNat_eq_of_min (l := L₁.map (TropLinForm.evalNat y))
              (List.mem_map.mpr ⟨lf₁, hlf₁, rfl⟩) fun n hn ↦ by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
                have hmem : ineqOf lf₁ u ∈ ineqs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
                exact (hineqOf_iff lf₁ u y).mp (hy _ hmem)
            simpa [List.map_map, Function.comp_def] using h
          have hmin2 : (L₂.map fun lf ↦ TropicalSemiring.ofNat (lf.evalNat y)).sum =
              TropicalSemiring.ofNat (lf₂.evalNat y) := by
            have h := trop_list_sum_ofNat_eq_of_min (l := L₂.map (TropLinForm.evalNat y))
              (List.mem_map.mpr ⟨lf₂, hlf₂, rfl⟩) fun n hn ↦ by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
                have hmem : ineqOf lf₂ u ∈ ineqs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
                exact (hineqOf_iff lf₂ u y).mp (hy _ hmem)
            simpa [List.map_map, Function.comp_def] using h
          rw [hmin1, hmin2, heq_y]
  let nonnegIneqs : List ((Fin k → ℤ) × ℤ) :=
    (List.finRange k).map fun i ↦ (fun j ↦ if j = i then (-1 : ℤ) else 0, 0)
  let eqIneqsList : List ((Fin k → ℤ) × ℤ) :=
    φ.toList.attach.flatMap fun p ↦ (heq_ineqs p.1 p.2).choose
  let allIneqs : List ((Fin k → ℤ) × ℤ) := nonnegIneqs ++ eqIneqsList
  have hall_len : allIneqs.length ≤ m := by
    have hnn : nonnegIneqs.length = k := by simp [nonnegIneqs]
    have heq_len : eqIneqsList.length ≤ φ.toList.length * (2 + 2 * 2 ^ s) := by
      have hspec_len : ∀ p ∈ φ.toList.attach,
          ((heq_ineqs p.1 p.2).choose).length ≤ 2 + 2 * 2 ^ s :=
        fun p _ ↦ (heq_ineqs p.1 p.2).choose_spec.1
      have hflat : ∀ (L : List { p // p ∈ φ.toList }),
          (∀ p ∈ L, ((heq_ineqs p.1 p.2).choose).length ≤ 2 + 2 * 2 ^ s) →
          (L.flatMap fun p ↦ (heq_ineqs p.1 p.2).choose).length ≤
            L.length * (2 + 2 * 2 ^ s) := by
        intro L hL
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hL a List.mem_cons_self
          have h2 := ih fun p hp ↦ hL p (List.mem_cons_of_mem a hp)
          have hmul : (as.length + 1) * (2 + 2 * 2 ^ s) =
              as.length * (2 + 2 * 2 ^ s) + (2 + 2 * 2 ^ s) := by
            rw [Nat.add_mul, one_mul]
          omega
      simpa [eqIneqsList, List.length_attach] using hflat φ.toList.attach hspec_len
    have hmul_le : φ.toList.length * (2 + 2 * 2 ^ s) ≤ s * (2 + 2 * 2 ^ s) :=
      Nat.mul_le_mul_right _ hlen_sys
    simp only [allIneqs, List.length_append, hnn]
    omega
  let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun r j ↦
    if h : r.val < allIneqs.length then allIneqs[r.val].1 j else 0
  let rhs : Fin m → ℤ := fun r ↦
    if h : r.val < allIneqs.length then allIneqs[r.val].2 else 0
  have hB_pos : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_max_left 1 ((c + 1) * 2 ^ s)
  have hA_bound : ∀ r j, |A r j| ≤ (B : ℤ) := by
    intro r j
    simp only [A, Matrix.of_apply]
    split_ifs with hr
    · have hmem : allIneqs[r.val] ∈ allIneqs := List.getElem_mem hr
      simp only [allIneqs, List.mem_append] at hmem
      rcases hmem with hnn | heq_m
      · simp only [nonnegIneqs, List.mem_map, List.mem_finRange, true_and] at hnn
        obtain ⟨i, hi⟩ := hnn
        rw [← hi]
        dsimp only
        split_ifs <;> simp [hB_pos]
      · simp only [eqIneqsList, List.mem_flatMap] at heq_m
        obtain ⟨p, _, hpq⟩ := heq_m
        exact ((heq_ineqs p.1 p.2).choose_spec.2.1 _ hpq).1 j
    · simp
  have hrhs_bound : ∀ r, |rhs r| ≤ (B : ℤ) := by
    intro r
    simp only [rhs]
    split_ifs with hr
    · have hmem : allIneqs[r.val] ∈ allIneqs := List.getElem_mem hr
      simp only [allIneqs, List.mem_append] at hmem
      rcases hmem with hnn | heq_m
      · simp only [nonnegIneqs, List.mem_map, List.mem_finRange, true_and] at hnn
        obtain ⟨i, hi⟩ := hnn
        rw [← hi]; simp
      · simp only [eqIneqsList, List.mem_flatMap] at heq_m
        obtain ⟨p, _, hpq⟩ := heq_m
        exact ((heq_ineqs p.1 p.2).choose_spec.2.1 _ hpq).2
    · simp
  have hAy₀ : A.mulVec (fun j ↦ (y₀ j : ℤ)) ≤ rhs := by
    intro r
    simp only [Matrix.mulVec, dotProduct, A, rhs, Matrix.of_apply]
    split_ifs with hr
    · have hmem : allIneqs[r.val] ∈ allIneqs := List.getElem_mem hr
      simp only [allIneqs, List.mem_append] at hmem
      rcases hmem with hnn | heq_m
      · simp only [nonnegIneqs, List.mem_map, List.mem_finRange, true_and] at hnn
        obtain ⟨i, hi⟩ := hnn
        rw [← hi]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        omega
      · simp only [eqIneqsList, List.mem_flatMap] at heq_m
        obtain ⟨p, _, hpq⟩ := heq_m
        exact (heq_ineqs p.1 p.2).choose_spec.2.2.1 _ hpq
    · simp
  -- Invoke `CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution`.
  obtain ⟨y_int, hAy, hy_bound⟩ := Matrix.exists_int_mulVec_le_abs_le hA_bound hrhs_bound hAy₀
  have hy_nonneg : ∀ i : Fin k, 0 ≤ y_int i := by
    intro i
    have hlt_all : i.val < allIneqs.length := by
      simp only [allIneqs, nonnegIneqs, List.length_append, List.length_map, List.length_finRange]
      omega
    have hlt_m : i.val < m := hlt_all.trans_le hall_len
    have hrow := hAy ⟨i.val, hlt_m⟩
    simp only [Matrix.mulVec, dotProduct, A, rhs, Matrix.of_apply, dite_eq_left hlt_all] at hrow
    have hget : allIneqs[i.val] = (fun j ↦ if j = i then (-1 : ℤ) else 0, 0) := by
      have hlt_nn : i.val < nonnegIneqs.length := by simp [nonnegIneqs]
      rw [List.getElem_append_left hlt_nn]
      simp [nonnegIneqs]
    rw [hget] at hrow
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
    omega
  let y : Fin k → ℕ := fun i ↦ (y_int i).toNat
  have hy_cast : ∀ i, (y i : ℤ) = y_int i := fun i ↦ Int.toNat_of_nonneg (hy_nonneg i)
  have hy_le_M : ∀ i : Fin k, y i ≤ tropicalSolutionBound φ := by
    intro i
    have hb := hy_bound i
    simp only [Fintype.card_fin] at hb
    have hle : y_int i ≤ (tropicalSolutionBound φ : ℤ) := (le_abs_self (y_int i)).trans hb
    rw [← hy_cast i] at hle
    exact_mod_cast hle
  let x : Fin k → TropicalSemiring := fun i ↦ if F i then TropicalSemiring.ofNat (y i) else 0
  let ρ : ℕ → TropicalSemiring := fun v ↦
    match idx v with
    | some i => x i
    | none => 0
  have hρ_idx : ∀ v i, idx v = some i → ρ v = x i := fun v i hi ↦ by simp [ρ, hi]
  refine ⟨ρ, (φ.satisfies_iff_forall_toList ρ).mpr fun p hp ↦ ?_, ?_⟩
  · obtain ⟨_, _, _, _, hv1, hv2⟩ := hsys_bounds p hp
    rw [← sum_expandTropTerm idx x ρ hρ_idx p.1 fun v hv ↦ hidx_some v (hv1 v hv),
        ← sum_expandTropTerm idx x ρ hρ_idx p.2 fun v hv ↦ hidx_some v (hv2 v hv)]
    refine (heq_ineqs p hp).choose_spec.2.2.2 y fun q hq ↦ ?_
    have hq_mem : q ∈ allIneqs := by
      refine List.mem_append_right _ ?_
      exact List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, hq⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hq_mem
    have hrm : r < m := hr.trans_le hall_len
    have hrow := hAy ⟨r, hrm⟩
    simp only [Matrix.mulVec, dotProduct, A, rhs, Matrix.of_apply, dite_eq_left hr, hget] at hrow
    simpa [hy_cast] using hrow
  · intro v hv
    have hvs_mem : v ∈ vs := List.mem_dedup.mpr hv
    simp only [ρ, idx, dite_eq_left hvs_mem, x]
    split_ifs with hFi
    · right; exact ⟨y _, hy_le_M _, rfl⟩
    · left; rfl

private theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ ↦ n.rec (motive := fun _ ↦ ℕ) 1 fun k ih ↦ (k + 1) * ih) :=
    Primrec.nat_rec₁ 1
      (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => simpa [Nat.factorial_succ] using congrArg ((k + 1) * ·) ih

/-- `tropicalSolutionBound` is primitive recursive. -/
theorem primrec_tropicalSolutionBound :
    @Primrec (EquationSystem TropicalSemiring ℕ) ℕ
      (@instPrimcodableEquationSystem TropicalSemiring ℕ TropicalSemiring.primcodable _) _
      tropicalSolutionBound := by
  let _ : Primcodable TropicalSemiring := TropicalSemiring.primcodable
  let _ : Primcodable (SemiringTerm TropicalSemiring ℕ) := instPrimcodableSemiringTerm
  let _ : Primcodable (EquationSystem TropicalSemiring ℕ) := instPrimcodableEquationSystem
  have htermVars : Primrec (SemiringTerm.vars : SemiringTerm TropicalSemiring ℕ → List ℕ) := by
    have h2 : Primrec₂ fun (_ : Unit) (t : SemiringTerm TropicalSemiring ℕ) ↦ t.vars :=
      SemiringTerm.primrec₂_rec
        (Primrec.to₂ <| Primrec.const [])
        (Primrec.to₂ <| Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.to₂ <| Primrec.list_append.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.to₂ <| Primrec.list_append.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ _ ↦ SemiringTerm.vars_const _)
        (fun _ _ ↦ SemiringTerm.vars_var _)
        (fun _ _ _ ↦ SemiringTerm.vars_add _ _)
        (fun _ _ _ ↦ SemiringTerm.vars_mul _ _)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hsysVars : Primrec (EquationSystem.vars : EquationSystem TropicalSemiring ℕ → List ℕ) := by
    have h2 : Primrec₂ fun (_ : Unit) (φ : EquationSystem TropicalSemiring ℕ) ↦ φ.vars :=
      EquationSystem.primrec₂_rec
        (Primrec.to₂ <| Primrec.list_append.comp
          (htermVars.comp (Primrec.fst.comp Primrec.snd))
          (htermVars.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.to₂ <| Primrec.list_append.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ _ _ ↦ EquationSystem.vars_eq _ _)
        (fun _ _ _ ↦ EquationSystem.vars_and _ _)
    exact h2.comp (Primrec.const ()) Primrec.id
  have htermSize : Primrec (SemiringTerm.size : SemiringTerm TropicalSemiring ℕ → ℕ) := by
    have h2 : Primrec₂ fun (_ : Unit) (t : SemiringTerm TropicalSemiring ℕ) ↦ t.size :=
      SemiringTerm.primrec₂_rec
        (Primrec.to₂ <| Primrec.const 1)
        (Primrec.to₂ <| Primrec.const 1)
        (Primrec.to₂ <| Primrec.succ.comp (Primrec.nat_add.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (Primrec.to₂ <| Primrec.succ.comp (Primrec.nat_add.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (fun _ _ ↦ SemiringTerm.size_const _)
        (fun _ _ ↦ SemiringTerm.size_var _)
        (fun _ _ _ ↦ SemiringTerm.size_add _ _)
        (fun _ _ _ ↦ SemiringTerm.size_mul _ _)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hsysSize : Primrec (EquationSystem.size : EquationSystem TropicalSemiring ℕ → ℕ) := by
    have h2 : Primrec₂ fun (_ : Unit) (φ : EquationSystem TropicalSemiring ℕ) ↦ φ.size :=
      EquationSystem.primrec₂_rec
        (Primrec.to₂ <| Primrec.succ.comp (Primrec.nat_add.comp
          (htermSize.comp (Primrec.fst.comp Primrec.snd))
          (htermSize.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.to₂ <| Primrec.succ.comp (Primrec.nat_add.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (fun _ _ _ ↦ EquationSystem.size_eq _ _)
        (fun _ _ _ ↦ EquationSystem.size_and _ _)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hconstVal : Primrec fun c : TropicalSemiring ↦
      (TropicalSemiring.toOptionEquiv c).getD 0 :=
    Primrec.option_getD.comp (Primrec.of_equiv (e := TropicalSemiring.toOptionEquiv))
      (Primrec.const 0)
  have htermMax : Primrec tropicalTermMaxConst := by
    have h2 : Primrec₂ fun (_ : Unit) (t : SemiringTerm TropicalSemiring ℕ) ↦
        tropicalTermMaxConst t :=
      SemiringTerm.primrec₂_rec
        (Primrec.to₂ <| hconstVal.comp Primrec.snd)
        (Primrec.to₂ <| Primrec.const 0)
        (Primrec.to₂ <| Primrec.nat_max.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.to₂ <| Primrec.nat_max.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hsysMax : Primrec tropicalSysMaxConst := by
    have h2 : Primrec₂ fun (_ : Unit) (φ : EquationSystem TropicalSemiring ℕ) ↦
        tropicalSysMaxConst φ :=
      EquationSystem.primrec₂_rec
        (Primrec.to₂ <| Primrec.nat_max.comp
          (htermMax.comp (Primrec.fst.comp Primrec.snd))
          (htermMax.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.to₂ <| Primrec.nat_max.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hbound3 : Primrec fun p : (ℕ × ℕ) × ℕ ↦
      Matrix.nonnegIntSolutionBound p.1.1 p.1.2 p.2 := by
    have hm : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
    have hn : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
    have hB : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.2 := Primrec.snd
    have hK : Primrec fun p : (ℕ × ℕ) × ℕ ↦
        p.1.2.factorial * (p.1.1 * ((p.1.2 + 1) * p.2) ^ 2 + 1) ^ p.1.2 :=
      Primrec.nat_mul.comp (primrec_factorial.comp hn)
        (Primrec.nat_pow.comp
          (Primrec.succ.comp (Primrec.nat_mul.comp hm
            (Primrec.nat_pow.comp
              (Primrec.nat_mul.comp (Primrec.succ.comp hn) hB) (Primrec.const 2))))
          hn)
    have hC : Primrec fun p : (ℕ × ℕ) × ℕ ↦
        p.2 + p.1.2 * p.2 *
          (p.1.2.factorial * (p.1.1 * ((p.1.2 + 1) * p.2) ^ 2 + 1) ^ p.1.2) :=
      Primrec.nat_add.comp hB (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn hB) hK)
    have hD : Primrec fun p : (ℕ × ℕ) × ℕ ↦
        p.1.2.factorial *
          (p.1.1 * (p.2 + p.1.2 * p.2 *
            (p.1.2.factorial * (p.1.1 * ((p.1.2 + 1) * p.2) ^ 2 + 1) ^ p.1.2)) ^ 2 + 1) ^
            p.1.2 :=
      Primrec.nat_mul.comp (primrec_factorial.comp hn)
        (Primrec.nat_pow.comp
          (Primrec.succ.comp (Primrec.nat_mul.comp hm
            (Primrec.nat_pow.comp hC (Primrec.const 2))))
          hn)
    exact (Primrec.nat_max.comp hK hD).of_eq fun _ ↦ rfl
  have hk : Primrec fun φ : EquationSystem TropicalSemiring ℕ ↦ φ.vars.length :=
    Primrec.list_length.comp hsysVars
  have hpow2 : Primrec fun φ : EquationSystem TropicalSemiring ℕ ↦ 2 ^ φ.size :=
    Primrec.nat_pow.comp (Primrec.const 2) hsysSize
  have hm : Primrec fun φ : EquationSystem TropicalSemiring ℕ ↦
      φ.vars.length + φ.size * (2 + 2 * 2 ^ φ.size) :=
    Primrec.nat_add.comp hk
      (Primrec.nat_mul.comp hsysSize
        (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) hpow2)))
  have hB : Primrec fun φ : EquationSystem TropicalSemiring ℕ ↦
      max 1 ((tropicalSysMaxConst φ + 1) * 2 ^ φ.size) :=
    Primrec.nat_max.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp hsysMax) hpow2)
  exact hbound3.comp
    (Primrec.pair
      (Primrec.pair hm (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) hm))
      (Primrec.succ.comp hB))

/-- **Section 5.1**: the infinite Tropical semiring `𝕋 = MinTropical ℕ∞` is a `DecidableSemiring`
with a genuinely computable (primitive-recursive) equation solver proved under standard Lean
axioms. -/
instance instDecidableSemiringTropical : DecidableSemiring TropicalSemiring := by
  let _ : Primcodable TropicalSemiring := TropicalSemiring.primcodable
  let _ : Primcodable (EquationSystem TropicalSemiring ℕ) := instPrimcodableEquationSystem
  let cand : EquationSystem TropicalSemiring ℕ → List TropicalSemiring := fun φ ↦
    0 :: (List.range (tropicalSolutionBound φ + 1)).map TropicalSemiring.ofNat
  have hofNat : Primrec TropicalSemiring.ofNat :=
    (Primrec.of_equiv_symm (e := TropicalSemiring.toOptionEquiv)).comp Primrec.option_some
  have hcand : Primrec cand :=
    Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp primrec_tropicalSolutionBound))
        (hofNat.comp Primrec.snd).to₂)
  refine decidableSemiringOfSmallModel TropicalSemiring.primcodable
    TropicalSemiring.primrec₂_add TropicalSemiring.primrec₂_mul cand hcand ?_
  intro φ hsat
  obtain ⟨ρ, hρsat, hρb⟩ := tropical_small_model φ hsat
  refine ⟨ρ, hρsat, fun v hv ↦ ?_⟩
  rcases hρb v hv with h0 | ⟨n, hn, hval⟩
  · rw [h0]; exact List.mem_cons_self
  · refine List.mem_cons_of_mem 0 ?_
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), hval.symm⟩

end TropicalEncoding

end Papers.arxiv_2605_07758
