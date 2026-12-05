module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2604_26709.Defs
public import Papers.arxiv_2604_26709.LinearClauseInference
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import Mathlib.Tactic.Ring

/-!
# Real Non-Linear Module (`arXiv:2604.26709`, §3.6)

Formalization of the model-finding real non-linear module from Section 3.6 (`main.tex:923-970`):
rational-to-`ZMod p` translation (`num * den⁻¹` when `p ∤ den`), homomorphism and
integer-polynomial equation preservation, quadratic-radical (`√α`) translation via
Tonelli–Shanks, disequation non-preservation explaining the post-translation check
(`main.tex:946`), soundness of the model verifier, and solution-set equivalence between
the original equations and a (reduced) Gröbner basis (`main.tex:948`).

## Main definitions

- `ratToZMod`: maps `q : ℚ` to `some ((q.num : ZMod p) * (q.den : ZMod p)⁻¹)` when
  `(q.den : ZMod p) ≠ 0`, and `none` otherwise (`main.tex:926, 942`).
- `sqrtZMod`: computable square root in `ZMod p` for every prime `p` (handling `p = 2`
  and invoking `tonelliShanks` for odd primes).
- `RealModelVal`, `RealModelVal.toReal`, `translateRealVal`: rational and quadratic-radical
  (`√α`) real model values and their `ZMod p` translation (`main.tex:940-944`).
- `realNonLinearCheck`: translates a candidate real model and verifies all asserted
  literals (`main.tex:938-946`).

## Main results

- `ratToZMod_add`, `ratToZMod_neg`, `ratToZMod_mul`: `ratToZMod` is a ring homomorphism
  on `p`-integral rationals.
- `ratToZMod_eval_mvPolynomial`, `ratModel_preserves_equations`: rational solutions whose
  denominators are not divisible by `p` automatically preserve all integer polynomial
  equations in `ZMod p` (`main.tex:926, 942`).
- `ratModel_diseq_not_preserved`: rational disequations need not be preserved modulo `p`,
  justifying the post-translation check (`main.tex:946`).
- `sqrtZMod_sound`, `sqrtZMod_isSome_iff`, `translateRealVal_sqrt_sound`: correctness of
  quadratic-radical translation (`main.tex:943`).
- `realNonLinearCheck_sound`: whenever `realNonLinearCheck` returns `sat α`, `α` is a
  valid `ZMod p`-model (`main.tex:946`).
- `groebnerBasis_same_zeros`: a (reduced) Gröbner basis `G` of `⟨S⟩` has the exact same
  `ZMod p`-solutions as `S` (`main.tex:948`).
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial

section RationalTranslation

/-- Translate a rational number `q : ℚ` into `ZMod p` (`main.tex:926, 942`):
if `p ∣ q.den` (i.e. `(q.den : ZMod p) = 0`), return `none`; otherwise multiply the
numerator by the multiplicative inverse of the denominator in `ZMod p`. -/
public def ratToZMod (p : ℕ) (q : ℚ) : Option (ZMod p) :=
  if (q.den : ZMod p) = 0 then none
  else some ((q.num : ZMod p) * (q.den : ZMod p)⁻¹)

/-- `ratToZMod p q` succeeds if and only if `¬ p ∣ q.den`. -/
public theorem ratToZMod_isSome_iff (p : ℕ) (q : ℚ) :
    (ratToZMod p q).isSome ↔ ¬ p ∣ q.den := by
  unfold ratToZMod
  split_ifs with hd
  · simp [← ZMod.natCast_eq_zero_iff, hd]
  · simp [← ZMod.natCast_eq_zero_iff, hd]

/-- Helper: if `q = a / b` in `ℚ` with `(b : ZMod p) ≠ 0` and `(q.den : ZMod p) ≠ 0`,
then `ratToZMod p q = some ((a : ZMod p) * (b : ZMod p)⁻¹)`. -/
private lemma ratToZMod_eq_of_eq_div {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : (b : ZMod p) ≠ 0) (hq : q = (a : ℚ) / (b : ℚ))
    (hden : (q.den : ZMod p) ≠ 0) :
    ratToZMod p q = some ((a : ZMod p) * (b : ZMod p)⁻¹) := by
  have hb_ne_zero : (b : ℚ) ≠ 0 := by
    intro h0
    have : b = 0 := by exact_mod_cast h0
    exact hb (by simp [this])
  have hqden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    field_simp [hqden_ne, hb_ne_zero] at h1
    linarith
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_mod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) hcross_z
    simpa using this
  unfold ratToZMod
  simp only [hden, ↓reduceIte]
  congr 1
  field_simp [hden, hb]
  rw [mul_comm (q.den : ZMod p) (a : ZMod p)]
  exact hcross_mod

@[simp]
public theorem ratToZMod_zero (p : ℕ) [Fact p.Prime] :
    ratToZMod p 0 = some 0 := by
  unfold ratToZMod
  simp

@[simp]
public theorem ratToZMod_one (p : ℕ) [Fact p.Prime] :
    ratToZMod p 1 = some 1 := by
  unfold ratToZMod
  simp

@[simp]
public theorem ratToZMod_intCast (p : ℕ) [Fact p.Prime] (k : ℤ) :
    ratToZMod p (k : ℚ) = some (k : ZMod p) := by
  unfold ratToZMod
  simp

/-- Translation of a fraction `a / b` (`a : ℤ`, `b : ℕ`) when `p ∤ b` (`main.tex:926, 942`). -/
public theorem ratToZMod_div_nat {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ}
    (hb : (b : ZMod p) ≠ 0) :
    ratToZMod p ((a : ℚ) / (b : ℚ)) = some ((a : ZMod p) * (b : ZMod p)⁻¹) := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hb_ne : (b : ℚ) ≠ 0 := by
    intro h0
    have : b = 0 := by exact_mod_cast h0
    exact hb (by simp [this])
  have hqden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    field_simp [hqden_ne, hb_ne] at h1
    linarith
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hdvd_nat : q.den ∣ q.num.natAbs * b := by
    have hnat : q.num.natAbs * b = a.natAbs * q.den := by
      have := congrArg Int.natAbs hcross_z
      simpa [Int.natAbs_mul] using this
    exact ⟨a.natAbs, by rw [hnat, mul_comm]⟩
  have hden_dvd_b : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hden_ne : (q.den : ZMod p) ≠ 0 := by
    intro h0
    have hp_dvd : p ∣ q.den := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact hb ((ZMod.natCast_eq_zero_iff _ _).mpr (hp_dvd.trans hden_dvd_b))
  exact ratToZMod_eq_of_eq_div hb rfl hden_ne

/-- `ratToZMod` preserves negation on `p`-integral rationals. -/
public theorem ratToZMod_neg {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ZMod p}
    (hq : ratToZMod p q = some a) :
    ratToZMod p (-q) = some (-a) := by
  unfold ratToZMod at hq ⊢
  split_ifs at hq with hd
  injection hq with ha
  have hden_neg : (-q).den = q.den := Rat.neg_den q
  have hnum_neg : (-q).num = -q.num := Rat.neg_num q
  simp only [hden_neg, hnum_neg, hd, ↓reduceIte]
  congr 1
  rw [← ha, Int.cast_neg, neg_mul]

/-- `ratToZMod` preserves addition on `p`-integral rationals (`main.tex:926, 942`). -/
public theorem ratToZMod_add {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ} {a₁ a₂ : ZMod p}
    (h1 : ratToZMod p q₁ = some a₁) (h2 : ratToZMod p q₂ = some a₂) :
    ratToZMod p (q₁ + q₂) = some (a₁ + a₂) := by
  have hd1 : (q₁.den : ZMod p) ≠ 0 := by
    unfold ratToZMod at h1; split_ifs at h1 with hd; exact hd
  have hd2 : (q₂.den : ZMod p) ≠ 0 := by
    unfold ratToZMod at h2; split_ifs at h2 with hd; exact hd
  have ha1 : a₁ = (q₁.num : ZMod p) * (q₁.den : ZMod p)⁻¹ := by
    unfold ratToZMod at h1; simp only [hd1, ↓reduceIte] at h1; injection h1 with h; exact h.symm
  have ha2 : a₂ = (q₂.num : ZMod p) * (q₂.den : ZMod p)⁻¹ := by
    unfold ratToZMod at h2; simp only [hd2, ↓reduceIte] at h2; injection h2 with h; exact h.symm
  have hprod_ne : ((q₁.den * q₂.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul]; exact mul_ne_zero hd1 hd2
  have hden_add : ((q₁ + q₂).den : ZMod p) ≠ 0 := by
    intro h0
    have hdvd1 : p ∣ (q₁ + q₂).den := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd2 : (q₁ + q₂).den ∣ q₁.den * q₂.den := Rat.add_den_dvd q₁ q₂
    exact hprod_ne ((ZMod.natCast_eq_zero_iff _ _).mpr (hdvd1.trans hdvd2))
  have hqeq : q₁ + q₂ =
      ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
    have h1' : (q₁.den : ℚ) ≠ 0 := by exact_mod_cast q₁.den_nz
    have h2' : (q₂.den : ℚ) ≠ 0 := by exact_mod_cast q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    field_simp [h1', h2']
  rw [ratToZMod_eq_of_eq_div hprod_ne hqeq hden_add]
  congr 1
  rw [ha1, ha2]
  push_cast
  field_simp [hd1, hd2]

/-- `ratToZMod` preserves multiplication on `p`-integral rationals (`main.tex:926, 942`). -/
public theorem ratToZMod_mul {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ} {a₁ a₂ : ZMod p}
    (h1 : ratToZMod p q₁ = some a₁) (h2 : ratToZMod p q₂ = some a₂) :
    ratToZMod p (q₁ * q₂) = some (a₁ * a₂) := by
  have hd1 : (q₁.den : ZMod p) ≠ 0 := by
    unfold ratToZMod at h1; split_ifs at h1 with hd; exact hd
  have hd2 : (q₂.den : ZMod p) ≠ 0 := by
    unfold ratToZMod at h2; split_ifs at h2 with hd; exact hd
  have ha1 : a₁ = (q₁.num : ZMod p) * (q₁.den : ZMod p)⁻¹ := by
    unfold ratToZMod at h1; simp only [hd1, ↓reduceIte] at h1; injection h1 with h; exact h.symm
  have ha2 : a₂ = (q₂.num : ZMod p) * (q₂.den : ZMod p)⁻¹ := by
    unfold ratToZMod at h2; simp only [hd2, ↓reduceIte] at h2; injection h2 with h; exact h.symm
  have hprod_ne : ((q₁.den * q₂.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul]; exact mul_ne_zero hd1 hd2
  have hden_mul : ((q₁ * q₂).den : ZMod p) ≠ 0 := by
    intro h0
    have hdvd1 : p ∣ (q₁ * q₂).den := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd2 : (q₁ * q₂).den ∣ q₁.den * q₂.den := Rat.mul_den_dvd q₁ q₂
    exact hprod_ne ((ZMod.natCast_eq_zero_iff _ _).mpr (hdvd1.trans hdvd2))
  have hqeq : q₁ * q₂ =
      ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
    have h1' : (q₁.den : ℚ) ≠ 0 := by exact_mod_cast q₁.den_nz
    have h2' : (q₂.den : ℚ) ≠ 0 := by exact_mod_cast q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    field_simp [h1', h2']
  rw [ratToZMod_eq_of_eq_div hprod_ne hqeq hden_mul]
  congr 1
  rw [ha1, ha2]
  push_cast
  field_simp [hd1, hd2]

/-- Multivariate polynomial evaluation commutes with `ratToZMod` (`main.tex:926, 942`):
if `β : σ → ℚ` translates via `ratToZMod p` to `α : σ → ZMod p`, then for every integer
polynomial `f : MvPolynomial σ ℤ`, `ratToZMod p (eval β f_ℚ) = some (eval α f_{ZMod p})`. -/
public theorem ratToZMod_eval_mvPolynomial {σ : Type*} {p : ℕ} [Fact p.Prime]
    {β : σ → ℚ} {α : σ → ZMod p}
    (hβ : ∀ x : σ, ratToZMod p (β x) = some (α x))
    (f : MvPolynomial σ ℤ) :
    ratToZMod p (MvPolynomial.eval β (MvPolynomial.map (Int.castRingHom ℚ) f)) =
      some (MvPolynomial.eval α (MvPolynomial.map (Int.castRingHom (ZMod p)) f)) := by
  induction f using MvPolynomial.induction_on with
  | C k =>
    simp [ratToZMod_intCast]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add]
    exact ratToZMod_add ih₁ ih₂
  | mul_X f₁ x ih =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    exact ratToZMod_mul ih (hβ x)

/-- Rational model preservation for polynomial equations (`main.tex:926, 942`):
if `β : σ → ℚ` satisfies `f(β) = 0` over `ℚ` and every coordinate of `β` translates via
`ratToZMod p` to `α`, then `α` satisfies `f(α) = 0` over `ZMod p`. -/
public theorem ratModel_preserves_equations {σ : Type*} {p : ℕ} [Fact p.Prime]
    {β : σ → ℚ} {α : σ → ZMod p}
    (hβ : ∀ x : σ, ratToZMod p (β x) = some (α x))
    (f : MvPolynomial σ ℤ)
    (hzero : MvPolynomial.eval β (MvPolynomial.map (Int.castRingHom ℚ) f) = 0) :
    MvPolynomial.eval α (MvPolynomial.map (Int.castRingHom (ZMod p)) f) = 0 := by
  have h := ratToZMod_eval_mvPolynomial hβ f
  rw [hzero, ratToZMod_zero] at h
  injection h with heq
  exact heq.symm

/-- Non-preservation of disequations under rational translation, explaining mathematically why
the post-translation literal check (`main.tex:946`) is essential: for every prime `p`, the
polynomial `X () - p` evaluates to `-p ≠ 0` at `x = 0` over `ℚ`, yet vanishes at the
translated point `0` in `ZMod p`. -/
public theorem ratModel_diseq_not_preserved (p : ℕ) [Fact p.Prime] :
    let f : MvPolynomial Unit ℤ := MvPolynomial.X () - MvPolynomial.C (p : ℤ)
    MvPolynomial.eval (fun _ : Unit ↦ (0 : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) f) ≠ 0 ∧
    ratToZMod p 0 = some 0 ∧
    MvPolynomial.eval (fun _ : Unit ↦ (0 : ZMod p))
      (MvPolynomial.map (Int.castRingHom (ZMod p)) f) = 0 := by
  intro f
  refine ⟨?_, ratToZMod_zero p, ?_⟩
  · have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp [f, hp]
  · simp [f]

end RationalTranslation

section RealModelValues

/-- Computable square root in `ZMod p` for every prime `p` (`p = 2` via identity, odd primes
via `tonelliShanks`, `main.tex:943`). -/
public def sqrtZMod (p : ℕ) [Fact p.Prime] (a : ZMod p) : Option (ZMod p) :=
  if h2 : p = 2 then
    some a
  else
    tonelliShanks p h2 a

/-- Soundness of `sqrtZMod`: if `sqrtZMod p a = some r`, then `r ^ 2 = a`. -/
public theorem sqrtZMod_sound {p : ℕ} [Fact p.Prime] {a r : ZMod p}
    (h : sqrtZMod p a = some r) : r ^ 2 = a := by
  unfold sqrtZMod at h
  split_ifs at h with h2
  · subst h2
    injection h with hr
    rw [← hr]
    exact ZMod.pow_card a
  · exact tonelliShanks_sound h2 h

/-- Completeness of `sqrtZMod`: `sqrtZMod p a` succeeds iff `IsSquare a`. -/
public theorem sqrtZMod_isSome_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (sqrtZMod p a).isSome ↔ IsSquare a := by
  unfold sqrtZMod
  split_ifs with h2
  · subst h2
    simp only [Option.isSome_some, true_iff]
    exact ⟨a, by rw [← sq, ZMod.pow_card a]⟩
  · exact tonelliShanks_isSome_iff h2 a

/-- Real model coordinate values supported by the Real Non-Linear Module (`main.tex:940-944`):
either a rational number `q ∈ ℚ` or a quadratic radical `√q` with `q ∈ ℚ`. -/
public inductive RealModelVal : Type
  | rat (q : ℚ)
  | sqrtRat (q : ℚ)

/-- Denotation of a `RealModelVal` as a real number in `ℝ`. -/
public noncomputable def RealModelVal.toReal : RealModelVal → ℝ
  | .rat q => (q : ℝ)
  | .sqrtRat q => Real.sqrt (q : ℝ)

/-- Translate a `RealModelVal` into `Option (ZMod p)` (`main.tex:940-944`). -/
public def translateRealVal (p : ℕ) [Fact p.Prime] : RealModelVal → Option (ZMod p)
  | .rat q => ratToZMod p q
  | .sqrtRat q => (ratToZMod p q).bind (sqrtZMod p)

/-- Constructor equation for `translateRealVal` on rationals. -/
@[simp]
public theorem translateRealVal_rat (p : ℕ) [Fact p.Prime] (q : ℚ) :
    translateRealVal p (.rat q) = ratToZMod p q := by rfl

/-- Constructor equation for `translateRealVal` on quadratic radicals. -/
@[simp]
public theorem translateRealVal_sqrtRat (p : ℕ) [Fact p.Prime] (q : ℚ) :
    translateRealVal p (.sqrtRat q) = (ratToZMod p q).bind (sqrtZMod p) := by rfl

/-- Soundness of quadratic-radical translation (`main.tex:943`):
if `translateRealVal p (.sqrtRat q) = some r`, then `ratToZMod p q = some (r ^ 2)`. -/
public theorem translateRealVal_sqrt_sound {p : ℕ} [Fact p.Prime] {q : ℚ} {r : ZMod p}
    (h : translateRealVal p (.sqrtRat q) = some r) :
    ratToZMod p q = some (r ^ 2) := by
  unfold translateRealVal at h
  dsimp only at h
  cases hq : ratToZMod p q with
  | none => rw [hq] at h; exact nomatch h
  | some a =>
    rw [hq, Option.bind_some] at h
    rw [sqrtZMod_sound h]

/-- Translate a full candidate real model `β : σ → RealModelVal` and verify whether the
resulting `ZMod p`-assignment satisfies all asserted literals `A` (`main.tex:938-946`). -/
public noncomputable def realNonLinearCheck {σ : Type*} (p : ℕ) [Fact p.Prime]
    (A : List (PolyLit σ p)) (β : σ → RealModelVal) : SolverVerdict σ p := by
  classical
  exact if h : ∃ α : σ → ZMod p,
      (∀ x : σ, translateRealVal p (β x) = some (α x)) ∧ SatConj α A then
    .sat h.choose
  else
    .unknown

/-- Soundness of the Real Non-Linear Module (`main.tex:938-946`):
whenever `realNonLinearCheck` returns `sat α`, `α` is a genuine `ZMod p`-model of `A`
obtained by translating `β` coordinatewise. -/
public theorem realNonLinearCheck_sound {σ : Type*} {p : ℕ} [Fact p.Prime]
    {A : List (PolyLit σ p)} {β : σ → RealModelVal} {α : σ → ZMod p}
    (h : realNonLinearCheck p A β = .sat α) :
    (∀ x : σ, translateRealVal p (β x) = some (α x)) ∧ SatConj α A := by
  classical
  unfold realNonLinearCheck at h
  split_ifs at h with hex
  injection h with hα
  rw [← hα]
  exact hex.choose_spec

/-- Completeness of `realNonLinearCheck` for valid translatable models: if `β` translates
coordinatewise to a `ZMod p`-model `α` of `A`, then `realNonLinearCheck` returns `sat α`. -/
public theorem realNonLinearCheck_eq_sat_of_model {σ : Type*} {p : ℕ} [Fact p.Prime]
    {A : List (PolyLit σ p)} {β : σ → RealModelVal} {α : σ → ZMod p}
    (htrans : ∀ x : σ, translateRealVal p (β x) = some (α x))
    (hsat : SatConj α A) :
    realNonLinearCheck p A β = .sat α := by
  classical
  have hex : ∃ α' : σ → ZMod p,
      (∀ x : σ, translateRealVal p (β x) = some (α' x)) ∧ SatConj α' A :=
    ⟨α, htrans, hsat⟩
  unfold realNonLinearCheck
  simp only [hex, ↓reduceDIte]
  congr 1
  funext x
  have h1 := hex.choose_spec.1 x
  have h2 := htrans x
  rw [h1] at h2
  injection h2

end RealModelValues

section GroebnerModelEquivalence

/-- Gröbner basis zero-set equivalence (`main.tex:948`):
if `G` is a Gröbner basis (in particular, a reduced Gröbner basis) of `Ideal.span S` over
`ZMod p`, then an assignment `α : σ → ZMod p` satisfies all equations in `G` if and only
if it satisfies all equations in `S`. -/
public theorem groebnerBasis_same_zeros {σ : Type*} {p : ℕ} [Fact p.Prime]
    (m : MonomialOrder σ) {S G : Set (MvPolynomial σ (ZMod p))}
    (hG : m.IsGroebnerBasis G (Ideal.span S)) (α : σ → ZMod p) :
    (∀ g ∈ G, MvPolynomial.eval α g = 0) ↔ (∀ f ∈ S, MvPolynomial.eval α f = 0) := by
  constructor
  · intro hαG f hf
    have hrem : m.IsRemainder f G 0 :=
      ((MonomialOrder.isGroebnerBasis_iff_isRemainder_zero (m := m)).mp hG).2 f
        (Ideal.subset_span hf)
    rcases hrem.exists_linearCombination with ⟨c, hfc, _⟩
    rw [add_zero] at hfc
    rw [hfc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [smul_eq_mul, map_mul, hαG b.1 b.2, mul_zero]
  · intro hαS g hg
    have hker : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval α) := by
      rw [Ideal.span_le]
      exact hαS
    exact hker (hG.subset hg)

/-- Specialization of `groebnerBasis_same_zeros` to a reduced Gröbner basis (`main.tex:948`). -/
public theorem reducedGroebnerBasis_same_zeros {σ : Type*} {p : ℕ} [Fact p.Prime]
    (m : MonomialOrder σ) {S G : Set (MvPolynomial σ (ZMod p))}
    (hG : m.IsReducedGroebnerBasis G (Ideal.span S)) (α : σ → ZMod p) :
    (∀ g ∈ G, MvPolynomial.eval α g = 0) ↔ (∀ f ∈ S, MvPolynomial.eval α f = 0) :=
  groebnerBasis_same_zeros m hG.isGroebnerBasis α

end GroebnerModelEquivalence

end Papers.arxiv_2604_26709

end
