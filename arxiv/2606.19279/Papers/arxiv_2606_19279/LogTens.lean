module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19279.Monads
public import PaperLib.Analysis.SpecialFunctions.Softmax
public import TauCeti.Analysis.SpecialFunctions.Log.SumExp

/-!
# The Logarithmic Tensor Monad $\mathcal{T}_{\log}$ (`LogTens`) and Log-Semiring Semantics

This module formalizes the logarithmic-coordinate tensor monad `LogTens`, the log-semiring
$(\mathbb{R}, \mathrm{logsumexp}, +)$ and its extended completion `LogReal` over `WithBot ℝ`,
the tensor evaluation `toTens`, the semantic quotient `LogTensQuot`, and the smoothness of
marginal log-sum-exp evaluations from Daniel Romero Schellhorn, Till Mossakowski, and Björn
Gehrke, *NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics for
Neurosymbolic Learning* (`arXiv:2606.19279v1`).

## Main declarations

- **Binary and finite log-sum-exp semiring identities**:
  - `Papers.arxiv_2606_19279.logaddexp`, `logaddexp_comm`, `logaddexp_assoc`,
    `logaddexp_add_const`, `logaddexp_eq_max_add`, `logaddexp_eq_finset_logSumExp_fin2`:
    binary log-addition $\mathrm{logaddexp}(x, y) = \log(e^x + e^y)$, Blanchard et al. (2021)
    max-shift stability identity, and identification with `Finset.univ.logSumExp ![x, y]`.
  - `Papers.arxiv_2606_19279.logsumexp_eq_max_add_log_sum_exp_sub`,
    `Papers.arxiv_2606_19279.logsumexp_sub_max_bounds`: finite max-shift stabilization and
    log-cardinality bounds specializing `TauCeti`'s `Finset.log_sum_exp_eq_add_log_sum_exp_sub`,
    `Finset.one_le_sum_exp_sub_sup'`, and `Finset.sum_exp_sub_sup'_le_card`.
- **Extended log-semiring `LogReal`**:
  - `Papers.arxiv_2606_19279.LogReal`, `LogReal.ofReal`, `LogReal.toExp`,
    `LogReal.toExp_injective`, `CommSemiring LogReal`, `LogReal.expRingHom`: extended log-semiring
    over `WithBot ℝ` with `⊥` representing $\log 0 = -\infty$ and an injective ring homomorphism
    `LogReal →+* ℝ`.
- **Free lazy log-tensor monad `LogTens` and quotient monad `LogTensQuot`**:
  - `Papers.arxiv_2606_19279.LogTens`, `LogTens.logDefer`, `LogTens.ofFinFun`,
    `Papers.arxiv_2606_19279.not_lawfulMonad_logTens`: free inductive AST monad
    `LogTens : Type u → Type (u + 1)` with `.pure`, `.bind`, and `.logLeaf` constructors, the
    deferred leaf builder `LogTens.logDefer`, finite log-logit leaves `LogTens.ofFinFun`, and
    refutation of syntactic `LawfulMonad LogTens`.
  - `Papers.arxiv_2606_19279.toTens`, `Papers.arxiv_2606_19279.SemEquiv`,
    `Papers.arxiv_2606_19279.LogTensQuot`, `Papers.arxiv_2606_19279.toTensHom`:
    semantic evaluation `LogTens A → Tens A`, equivalence quotient `LogTensQuot` inheriting
    `Monad`, `LawfulMonad`, and `CategoryTheory.CommMonad`, and the universe-polymorphic monad
    morphism `TypeMonadHom LogTensQuot.{u} Tens.{u}`.
- **Log-space marginalization and $C^\omega$ smoothness**:
  - `Papers.arxiv_2606_19279.toTens_ofFinFun_bind_bind_pure`,
    `Papers.arxiv_2606_19279.log_toTens_ofFinFun_bind_bind_pure`,
    `Papers.arxiv_2606_19279.contDiff_log_toTens_ofFinFun_bind_bind_pure`: exact two-leaf
    marginalization formula as a fiber `logSumExp` and `ContDiff ℝ (⊤ : ℕ∞ω)` smoothness in the
    logit vectors.

## Source correspondence

- `nesy2026-paper.tex`:
  - Section 2 Table 1 (`\label{tab:monads-nesycat}`, lines 138–140) and "Three monad layers"
    (lines 158–159): `LogTens`, `logaddexp`, `LogReal`, `toTens`.
  - Section 4 (lines 414, 422–446): `LogTens`, `LogTens.logDefer`, `LogTens.ofFinFun`,
    `logsumexp_eq_max_add_log_sum_exp_sub`, `log_toTens_ofFinFun_bind_bind_pure`,
    `contDiff_log_toTens_ofFinFun_bind_bind_pure`.
  - Section 5 (line 517): `LogReal` with `⊥` representing $\log 0 = -\infty$.
-/

public section

open scoped BigOperators ContDiff

namespace Papers.arxiv_2606_19279

universe u

/-! ### 1. Binary & Finite Log-Sum-Exp Semiring Operations -/

section LogSumExpOps

/-- Binary log-addition $\mathrm{logaddexp}(x, y) = \log(e^x + e^y)$ over the real log-semiring
$(\mathbb{R}, \mathrm{logsumexp}, +)$ (Section 2, Table 1 and Section 4, lines 423–425). -/
noncomputable def logaddexp (x y : ℝ) : ℝ :=
  Real.log (Real.exp x + Real.exp y)

/-- Definitional expansion of `logaddexp`. -/
lemma logaddexp_def (x y : ℝ) :
    logaddexp x y = Real.log (Real.exp x + Real.exp y) := (rfl)

/-- Exponential of `logaddexp x y` recovers `Real.exp x + Real.exp y`. -/
@[simp, grind =]
lemma exp_logaddexp (x y : ℝ) :
    Real.exp (logaddexp x y) = Real.exp x + Real.exp y := by
  rw [logaddexp_def, Real.exp_log (add_pos (Real.exp_pos x) (Real.exp_pos y))]

/-- Commutativity of `logaddexp`. -/
theorem logaddexp_comm (x y : ℝ) : logaddexp x y = logaddexp y x := by
  simp only [logaddexp_def, add_comm]

/-- Associativity of `logaddexp`. -/
theorem logaddexp_assoc (x y z : ℝ) :
    logaddexp (logaddexp x y) z = logaddexp x (logaddexp y z) := by
  simp only [logaddexp_def, Real.exp_log (add_pos (Real.exp_pos _) (Real.exp_pos _)), add_assoc]

/-- Right distributivity of `+` over `logaddexp`: shifting both arguments by `c` shifts
`logaddexp` by `c`. -/
theorem logaddexp_add_const (x y c : ℝ) :
    logaddexp (x + c) (y + c) = logaddexp x y + c := by
  apply Real.exp_injective
  simp only [exp_logaddexp, Real.exp_add, add_mul]

/-- Left distributivity of `+` over `logaddexp`. -/
theorem const_add_logaddexp (c x y : ℝ) :
    logaddexp (c + x) (c + y) = c + logaddexp x y := by
  simpa only [add_comm c] using logaddexp_add_const x y c

/-- Blanchard et al. (2021) numerically stable max-shift formula for binary log-addition:
$\mathrm{logaddexp}(x, y) = \max(x, y) + \log(1 + \exp(-|x - y|))$
(Section 4, lines 439–440). -/
theorem logaddexp_eq_max_add (x y : ℝ) :
    logaddexp x y = max x y + Real.log (1 + Real.exp (-|x - y|)) := by
  apply Real.exp_injective
  rw [exp_logaddexp, Real.exp_add, Real.exp_log (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, mul_add, mul_one,
      ← Real.exp_add]
    ring_nf
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx), mul_add, mul_one, ← Real.exp_add]
    ring_nf

/-- Binary `logaddexp x y` agrees with `Finset.univ.logSumExp ![x, y]` over `Fin 2`. -/
theorem logaddexp_eq_finset_logSumExp_fin2 (x y : ℝ) :
    logaddexp x y = (Finset.univ : Finset (Fin 2)).logSumExp ![x, y] := by
  rw [logaddexp_def, Finset.logSumExp_def, Fin.sum_univ_two]
  rfl

/-- Blanchard et al. (2021) max-shift identity for finite log-sum-exp, specializing
`TauCeti`'s `Finset.log_sum_exp_eq_add_log_sum_exp_sub` to `c = s.sup' hs f`
(Section 4, lines 439–440). -/
theorem logsumexp_eq_max_add_log_sum_exp_sub {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) :
    s.logSumExp f = s.sup' hs f + Real.log (∑ i ∈ s, Real.exp (f i - s.sup' hs f)) := by
  rw [Finset.logSumExp_def, s.log_sum_exp_eq_add_log_sum_exp_sub hs f (s.sup' hs f)]

/-- Two-sided residual bounds `0 ≤ s.logSumExp f - s.sup' hs f ≤ Real.log s.card`, derived
from `TauCeti`'s `Finset.one_le_sum_exp_sub_sup'` and `Finset.sum_exp_sub_sup'_le_card`. -/
theorem logsumexp_sub_max_bounds {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    0 ≤ s.logSumExp f - s.sup' hs f ∧ s.logSumExp f - s.sup' hs f ≤ Real.log s.card := by
  have heq :
      s.logSumExp f - s.sup' hs f = Real.log (∑ i ∈ s, Real.exp (f i - s.sup' hs f)) := by
    rw [logsumexp_eq_max_add_log_sum_exp_sub s hs f, add_sub_cancel_left]
  rw [heq]
  have h1 : (1 : ℝ) ≤ ∑ i ∈ s, Real.exp (f i - s.sup' hs f) :=
    s.one_le_sum_exp_sub_sup' hs f
  have h2 : ∑ i ∈ s, Real.exp (f i - s.sup' hs f) ≤ s.card :=
    s.sum_exp_sub_sup'_le_card hs f
  exact ⟨Real.log_nonneg h1, Real.log_le_log (zero_lt_one.trans_le h1) h2⟩

end LogSumExpOps

/-! ### 2. Extended Log-Semiring `LogReal` over `WithBot ℝ` -/

section ExtendedLogSemiring

/-- Dedicated extended log-semiring carrier over `WithBot ℝ` (so no orphan algebraic instances are
placed on `WithBot ℝ`): `⊥` represents $\log 0 = -\infty$, and finite elements `(r : ℝ)` represent
$\log(\exp r)$ (Section 2, Table 1 and Section 5, line 517). -/
@[ext]
structure LogReal : Type where
  /-- Underlying element of `WithBot ℝ`, where `⊥` stands for `log 0 = -∞`. -/
  toWithBot : WithBot ℝ

namespace LogReal

/-- Embed a real log-value `r : ℝ` into `LogReal`. -/
def ofReal (r : ℝ) : LogReal :=
  ⟨(r : WithBot ℝ)⟩

@[simp, grind =]
lemma ofReal_toWithBot (r : ℝ) : (ofReal r).toWithBot = (r : WithBot ℝ) := (rfl)

theorem ofReal_injective : Function.Injective ofReal := by
  intro r₁ r₂ h
  have h' : (r₁ : WithBot ℝ) = (r₂ : WithBot ℝ) := congrArg toWithBot h
  exact WithBot.coe_injective h'

@[simp]
lemma ofReal_inj {r₁ r₂ : ℝ} : ofReal r₁ = ofReal r₂ ↔ r₁ = r₂ :=
  ofReal_injective.eq_iff

/-- Exponentiate a `LogReal` element back into `ℝ`, sending `⊥` (`log 0`) to `0` and `(r : ℝ)` to
`Real.exp r`. -/
noncomputable def toExp (x : LogReal) : ℝ :=
  WithBot.recBotCoe 0 Real.exp x.toWithBot

lemma toExp_def (x : LogReal) :
    x.toExp = WithBot.recBotCoe 0 Real.exp x.toWithBot := (rfl)

@[simp, grind =]
lemma toExp_ofReal (r : ℝ) : (ofReal r).toExp = Real.exp r := (rfl)

lemma toExp_nonneg (x : LogReal) : 0 ≤ x.toExp := by
  rcases x with ⟨x⟩
  induction x using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe r => exact (Real.exp_pos r).le

/-- `LogReal.toExp : LogReal → ℝ` is injective, faithfully identifying `LogReal` with
$\mathbb{R}_{\ge 0}$. -/
theorem toExp_injective : Function.Injective toExp := by
  intro ⟨x⟩ ⟨y⟩ hxy
  induction x using WithBot.recBotCoe with
  | bot =>
    induction y using WithBot.recBotCoe with
    | bot => rfl
    | coe b =>
      have h0 : (0 : ℝ) = Real.exp b := hxy
      exact absurd h0 (Real.exp_pos b).ne
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot =>
      have h0 : Real.exp a = 0 := hxy
      exact absurd h0 (Real.exp_pos a).ne'
    | coe b =>
      have hab : a = b := Real.exp_injective hxy
      rw [hab]

@[simp]
lemma toExp_inj {x y : LogReal} : x.toExp = y.toExp ↔ x = y :=
  toExp_injective.eq_iff

instance : Zero LogReal where
  zero := ⟨⊥⟩

instance : One LogReal where
  one := ofReal 0

noncomputable instance : Add LogReal where
  add x y :=
    WithBot.recBotCoe y
      (fun a ↦ WithBot.recBotCoe (ofReal a) (fun b ↦ ofReal (logaddexp a b)) y.toWithBot)
      x.toWithBot

instance : Mul LogReal where
  mul x y :=
    WithBot.recBotCoe (0 : LogReal)
      (fun a ↦ WithBot.recBotCoe (0 : LogReal) (fun b ↦ ofReal (a + b)) y.toWithBot)
      x.toWithBot

@[simp, grind =]
lemma zero_toWithBot : (0 : LogReal).toWithBot = ⊥ := (rfl)

@[simp, grind =]
lemma one_toWithBot : (1 : LogReal).toWithBot = ((0 : ℝ) : WithBot ℝ) := (rfl)

lemma one_eq_ofReal_zero : (1 : LogReal) = ofReal 0 := (rfl)

@[simp, grind =]
lemma toExp_zero : (0 : LogReal).toExp = 0 := (rfl)

@[simp, grind =]
lemma toExp_one : (1 : LogReal).toExp = 1 := by
  simp [one_eq_ofReal_zero]

@[simp, grind =]
lemma ofReal_add_ofReal (a b : ℝ) : ofReal a + ofReal b = ofReal (logaddexp a b) := (rfl)

@[simp, grind =]
lemma ofReal_mul_ofReal (a b : ℝ) : ofReal a * ofReal b = ofReal (a + b) := (rfl)

@[simp, grind =]
lemma toExp_add (x y : LogReal) : (x + y).toExp = x.toExp + y.toExp := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  induction x using WithBot.recBotCoe with
  | bot =>
    have hadd : (⟨⊥⟩ + ⟨y⟩ : LogReal) = ⟨y⟩ := rfl
    have hzero : (⟨⊥⟩ : LogReal).toExp = 0 := rfl
    rw [hadd, hzero, zero_add]
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot =>
      have hadd : (⟨(a : WithBot ℝ)⟩ + ⟨⊥⟩ : LogReal) = ofReal a := rfl
      have hzero : (⟨⊥⟩ : LogReal).toExp = 0 := rfl
      rw [hadd, hzero, add_zero]
      rfl
    | coe b =>
      have hadd : (⟨(a : WithBot ℝ)⟩ + ⟨(b : WithBot ℝ)⟩ : LogReal) =
          ofReal (logaddexp a b) := rfl
      rw [hadd, toExp_ofReal, exp_logaddexp]
      rfl

@[simp, grind =]
lemma toExp_mul (x y : LogReal) : (x * y).toExp = x.toExp * y.toExp := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  induction x using WithBot.recBotCoe with
  | bot =>
    have hmul : (⟨⊥⟩ * ⟨y⟩ : LogReal) = 0 := rfl
    have hzero : (⟨⊥⟩ : LogReal).toExp = 0 := rfl
    rw [hmul, toExp_zero, hzero, zero_mul]
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot =>
      have hmul : (⟨(a : WithBot ℝ)⟩ * ⟨⊥⟩ : LogReal) = 0 := rfl
      have hzero : (⟨⊥⟩ : LogReal).toExp = 0 := rfl
      rw [hmul, toExp_zero, hzero, mul_zero]
    | coe b =>
      have hmul : (⟨(a : WithBot ℝ)⟩ * ⟨(b : WithBot ℝ)⟩ : LogReal) =
          ofReal (a + b) := rfl
      rw [hmul, toExp_ofReal, Real.exp_add]
      rfl

noncomputable instance : CommSemiring LogReal where
  add_assoc a b c := toExp_injective (by simp [add_assoc])
  zero_add a := toExp_injective (by simp)
  add_zero a := toExp_injective (by simp)
  nsmul := nsmulRec
  add_comm a b := toExp_injective (by simp [add_comm])
  left_distrib a b c := toExp_injective (by simp [mul_add])
  right_distrib a b c := toExp_injective (by simp [add_mul])
  zero_mul a := toExp_injective (by simp)
  mul_zero a := toExp_injective (by simp)
  mul_assoc a b c := toExp_injective (by simp [mul_assoc])
  one_mul a := toExp_injective (by simp)
  mul_one a := toExp_injective (by simp)
  npow := npowRec
  mul_comm a b := toExp_injective (by simp [mul_comm])

/-- Canonical injective semiring homomorphism `LogReal →+* ℝ` sending `⊥ ↦ 0` and
`(r : ℝ) ↦ Real.exp r`. -/
noncomputable def expRingHom : LogReal →+* ℝ where
  toFun := toExp
  map_one' := toExp_one
  map_mul' := toExp_mul
  map_zero' := toExp_zero
  map_add' := toExp_add

@[simp, grind =]
lemma expRingHom_apply (x : LogReal) : expRingHom x = x.toExp := (rfl)

theorem expRingHom_injective : Function.Injective expRingHom :=
  toExp_injective

/-- Finite sums in `LogReal` over a nonempty index set equal `ofReal (s.logSumExp f)`. -/
theorem sum_ofReal_eq_logSumExp {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    (∑ i ∈ s, ofReal (f i)) = ofReal (s.logSumExp f) := by
  apply expRingHom_injective
  rw [map_sum, expRingHom_apply, toExp_ofReal, s.exp_logSumExp hs f]
  simp only [expRingHom_apply, toExp_ofReal]

/-- Finite products in `LogReal` equal `ofReal (∑ i ∈ s, f i)`. -/
theorem prod_ofReal_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, ofReal (f i)) = ofReal (∑ i ∈ s, f i) := by
  apply expRingHom_injective
  rw [map_prod, expRingHom_apply, toExp_ofReal, Real.exp_sum]
  simp only [expRingHom_apply, toExp_ofReal]

end LogReal

end ExtendedLogSemiring

/-! ### 3. Free Lazy Log-Tensor Monad `LogTens` -/

section FreeLogTens

/-- Free lazy logarithmic-tensor AST monad $\mathcal{T}_{\log}(A)$
(Section 2, Table 1 and Section 4, lines 429–436): constructors represent pure values,
deferred monadic binds over an arbitrary intermediate type `B : Type u` (raising the universe
to `Type (u + 1)`), and finite log-weight leaves `logLeaf`. -/
inductive LogTens : Type u → Type (u + 1) where
  /-- Pure monadic leaf embedding a value of type `A`. -/
  | pure {A : Type u} (value : A) : LogTens A
  /-- Deferred monadic bind node pairing `dist : LogTens B` with `func : B → LogTens A`. -/
  | bind {A B : Type u} (dist : LogTens B) (func : B → LogTens A) : LogTens A
  /-- Finite log-weight leaf storing support list `support` and log-weights `logWeights`. -/
  | logLeaf {A : Type u} (support : List A)
      (logWeights : Fin support.length → ℝ) : LogTens A

namespace LogTens

/-- Functorial pushforward on the free AST `LogTens`. -/
def map {A B : Type u} (g : A → B) (t : LogTens A) : LogTens B :=
  LogTens.bind t (fun a ↦ LogTens.pure (g a))

lemma map_eq_bind {A B : Type u} (g : A → B) (t : LogTens A) :
    map g t = LogTens.bind t (fun a ↦ LogTens.pure (g a)) := (rfl)

instance : Monad LogTens.{u} where
  pure := LogTens.pure
  bind := LogTens.bind
  map := LogTens.map

@[simp]
lemma pure_def {A : Type u} (x : A) : (Pure.pure x : LogTens A) = LogTens.pure x := (rfl)

@[simp]
lemma bind_def {A B : Type u} (t : LogTens A) (f : A → LogTens B) :
    (t >>= f) = LogTens.bind t f := (rfl)

@[simp]
lemma map_def {A B : Type u} (g : A → B) (t : LogTens A) :
    (g <$> t) = LogTens.map g t := (rfl)

/-- Deferred log-leaf constructor `LogDefer(support, x, model)` building a `logLeaf` on `support`
with log-weights `model x` (Section 4, line 414). -/
def logDefer {I : Type*} {A : Type u} (support : List A) (x : I)
    (model : I → Fin support.length → ℝ) : LogTens A :=
  logLeaf support (model x)

lemma logDefer_def {I : Type*} {A : Type u} (support : List A) (x : I)
    (model : I → Fin support.length → ℝ) :
    logDefer support x model = logLeaf support (model x) := (rfl)

/-- Construct a `LogTens (Fin n)` leaf from a logit vector `z : Fin n → ℝ` supported on
`List.finRange n`. -/
def ofFinFun {n : ℕ} (z : Fin n → ℝ) : LogTens (Fin n) :=
  logLeaf (List.finRange n) (fun i ↦ z ((List.finRange n).get i))

lemma ofFinFun_def {n : ℕ} (z : Fin n → ℝ) :
    ofFinFun z = logLeaf (List.finRange n) (fun i ↦ z ((List.finRange n).get i)) := (rfl)

end LogTens

/-- The free syntactic AST monad `LogTens.{u}` does not satisfy `LawfulMonad`: `pure_bind` fails
syntactically because `.bind (.pure x) f` and `f x` are distinct inductive trees. -/
theorem not_lawfulMonad_logTens : ¬ LawfulMonad LogTens.{u} := by
  intro h
  have hpb := h.pure_bind PUnit.unit (fun _ : PUnit.{u + 1} ↦ LogTens.pure PUnit.unit)
  simp only [LogTens.pure_def, LogTens.bind_def] at hpb
  cases hpb

end FreeLogTens

/-! ### 4. Tensor Evaluation, Quotient Lawful Commutative Monad, and Smoothness -/

section TensorEvaluation

private lemma tens_sum_apply {ι : Type*} {X : Type u} (t : Finset ι) (f : ι → Tens X)
    (x : X) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [ha, ih]

/-- Evaluate a deferred `LogTens A` expression into a finitely supported real tensor `Tens A`
by exponentiating leaf log-weights and executing monadic linear pushforwards (Section 2, Table 1
and Section 4, lines 423–445). -/
noncomputable def toTens {A : Type u} : LogTens A → Tens A
  | .pure x => Tens.pure x
  | .bind d f => Tens.bind (toTens d) (fun b ↦ toTens (f b))
  | .logLeaf s w => ∑ i : Fin s.length, Real.exp (w i) • Tens.pure (s.get i)

@[simp]
lemma toTens_pure {A : Type u} (x : A) :
    toTens (LogTens.pure x) = Tens.pure x := (rfl)

@[simp]
lemma toTens_bind {A B : Type u} (d : LogTens B) (f : B → LogTens A) :
    toTens (LogTens.bind d f) = Tens.bind (toTens d) (fun b ↦ toTens (f b)) := (rfl)

@[simp]
lemma toTens_map {A B : Type u} (g : A → B) (t : LogTens A) :
    toTens (LogTens.map g t) = Tens.map g (toTens t) := by
  rw [LogTens.map, toTens_bind]
  simp only [toTens_pure, ← Tens.pure_def, ← Tens.bind_def, bind_pure_comp, Tens.map_def]

lemma toTens_logLeaf {A : Type u} (s : List A) (w : Fin s.length → ℝ) :
    toTens (LogTens.logLeaf s w) =
      ∑ i : Fin s.length, Real.exp (w i) • Tens.pure (s.get i) := (rfl)

@[simp, grind =]
lemma toTens_logLeaf_apply {A : Type u} [DecidableEq A] (s : List A)
    (w : Fin s.length → ℝ) (a : A) :
    toTens (LogTens.logLeaf s w) a =
      ∑ i : Fin s.length, if s.get i = a then Real.exp (w i) else 0 := by
  rw [toTens_logLeaf, tens_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Tens.smul_apply, Tens.pure_apply]
  split_ifs <;> simp

@[simp, grind =]
lemma toTens_logDefer_apply {I : Type*} {A : Type u} [DecidableEq A] (support : List A) (x : I)
    (model : I → Fin support.length → ℝ) (a : A) :
    toTens (LogTens.logDefer support x model) a =
      ∑ i : Fin support.length, if support.get i = a then Real.exp (model x i) else 0 := by
  rw [LogTens.logDefer_def, toTens_logLeaf_apply]

@[simp, grind =]
lemma toTens_ofFinFun_apply {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    toTens (LogTens.ofFinFun z) j = Real.exp (z j) := by
  rw [LogTens.ofFinFun_def, toTens_logLeaf_apply]
  have hget : ∀ i : Fin (List.finRange n).length,
      (List.finRange n).get i = finCongr List.length_finRange i := by
    intro i
    exact List.get_finRange i
  have hsum : (∑ i : Fin (List.finRange n).length,
      if (List.finRange n).get i = j then Real.exp (z ((List.finRange n).get i)) else 0) =
      ∑ k : Fin n, if k = j then Real.exp (z k) else 0 := by
    refine Fintype.sum_equiv (finCongr List.length_finRange) _ _ fun i ↦ ?_
    rw [hget i]
  rw [hsum, Finset.sum_ite_eq']
  simp

lemma toTens_ofFinFun {n : ℕ} (z : Fin n → ℝ) :
    toTens (LogTens.ofFinFun z) = Tens.ofFun (fun j ↦ Real.exp (z j)) := by
  ext j
  rw [Tens.toFinsupp_apply, Tens.toFinsupp_apply, toTens_ofFinFun_apply, Tens.ofFun_apply]

theorem toTens_pure_bind {A B : Type u} (x : A) (f : A → LogTens B) :
    toTens (LogTens.bind (LogTens.pure x) f) = toTens (f x) := by
  simp

theorem toTens_bind_pure {A : Type u} (t : LogTens A) :
    toTens (LogTens.bind t LogTens.pure) = toTens t := by
  simp [Tens.bind_pure]

theorem toTens_bind_assoc {A B C : Type u} (t : LogTens A) (f : A → LogTens B)
    (g : B → LogTens C) :
    toTens (LogTens.bind (LogTens.bind t f) g) =
      toTens (LogTens.bind t (fun a ↦ LogTens.bind (f a) g)) := by
  simp [Tens.bind_assoc]

theorem toTens_bind_comm {A B C : Type u} (t₁ : LogTens A) (t₂ : LogTens B)
    (k : A → B → LogTens C) :
    toTens (LogTens.bind t₁ (fun a ↦ LogTens.bind t₂ (fun b ↦ k a b))) =
      toTens (LogTens.bind t₂ (fun b ↦ LogTens.bind t₁ (fun a ↦ k a b))) := by
  simp only [toTens_bind]
  exact Tens.bind_comm (toTens t₁) (toTens t₂) (fun a b ↦ toTens (k a b))

/-- Semantic equivalence on `LogTens A`: two syntax trees are equivalent iff they evaluate to
the same tensor in `Tens A`. -/
def SemEquiv {A : Type u} (x y : LogTens A) : Prop :=
  toTens x = toTens y

lemma semEquiv_def {A : Type u} (x y : LogTens A) :
    SemEquiv x y = (toTens x = toTens y) := (rfl)

@[simp, grind =]
lemma semEquiv_iff {A : Type u} {x y : LogTens A} :
    SemEquiv x y ↔ toTens x = toTens y := (Iff.rfl)

theorem semEquiv_equivalence (A : Type u) : Equivalence (@SemEquiv A) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Semantic equivalence setoid on `LogTens A`. -/
def semSetoid (A : Type u) : Setoid (LogTens A) where
  r := SemEquiv
  iseqv := semEquiv_equivalence A

@[simp, grind =]
lemma semSetoid_r {A : Type u} (x y : LogTens A) :
    (semSetoid A).r x y ↔ toTens x = toTens y := (Iff.rfl)

/-- Quotient of `LogTens A` modulo semantic tensor equivalence `SemEquiv`. This yields a
lawful commutative monad `LogTensQuot : Type u → Type (u + 1)` admitting a monad morphism to
`Tens` (Section 4, lines 422–445). -/
def LogTensQuot (A : Type u) : Type (u + 1) :=
  Quotient (semSetoid A)

namespace LogTensQuot

/-- Canonical quotient map `LogTens A → LogTensQuot A`. -/
def mk {A : Type u} (t : LogTens A) : LogTensQuot A :=
  Quotient.mk (semSetoid A) t

/-- Induction principle for `LogTensQuot A`. -/
theorem ind {A : Type u} {P : LogTensQuot A → Prop} (h : ∀ t : LogTens A, P (mk t))
    (q : LogTensQuot A) : P q :=
  Quotient.ind h q

@[simp]
theorem mk_eq_mk_iff {A : Type u} {t₁ t₂ : LogTens A} :
    mk t₁ = mk t₂ ↔
      Papers.arxiv_2606_19279.toTens t₁ = Papers.arxiv_2606_19279.toTens t₂ :=
  Quotient.eq

/-- Evaluation `LogTensQuot A → Tens A` descended along `SemEquiv`. -/
noncomputable def toTens {A : Type u} (q : LogTensQuot A) : Tens A :=
  Quotient.lift Papers.arxiv_2606_19279.toTens (fun _ _ h ↦ h) q

@[simp, grind =]
lemma toTens_mk {A : Type u} (t : LogTens A) :
    (mk t).toTens = Papers.arxiv_2606_19279.toTens t := (rfl)

theorem toTens_injective {A : Type u} : Function.Injective (@toTens A) := by
  intro q₁ q₂ h
  induction q₁ using LogTensQuot.ind with | _ t₁ =>
  induction q₂ using LogTensQuot.ind with | _ t₂ =>
  exact Quotient.sound h

@[simp]
theorem toTens_inj {A : Type u} {q₁ q₂ : LogTensQuot A} :
    q₁.toTens = q₂.toTens ↔ q₁ = q₂ :=
  toTens_injective.eq_iff

private lemma toTens_out {A : Type u} (q : LogTensQuot A) :
    Papers.arxiv_2606_19279.toTens q.out = q.toTens := by
  have h : (mk q.out).toTens = q.toTens := congrArg toTens (Quotient.out_eq q)
  simpa only [toTens_mk] using h

/-- Monadic unit on `LogTensQuot`. -/
def pure {A : Type u} (x : A) : LogTensQuot A :=
  mk (LogTens.pure x)

/-- Monadic bind on `LogTensQuot`. -/
noncomputable def bind {A B : Type u} (q : LogTensQuot A)
    (f : A → LogTensQuot B) : LogTensQuot B :=
  Quotient.liftOn q
    (fun t ↦ mk (LogTens.bind t (fun a ↦ (f a).out)))
    (fun t₁ t₂ ht ↦ Quotient.sound <| by
      simp only [semSetoid_r, Papers.arxiv_2606_19279.toTens_bind] at ht ⊢
      rw [ht])

/-- Functorial map on `LogTensQuot`. -/
noncomputable def map {A B : Type u} (g : A → B) (q : LogTensQuot A) : LogTensQuot B :=
  bind q (fun a ↦ pure (g a))

/-- Finite log-weight leaf in `LogTensQuot`. -/
def logLeaf {A : Type u} (s : List A) (w : Fin s.length → ℝ) : LogTensQuot A :=
  mk (LogTens.logLeaf s w)

/-- Finite logit-vector leaf in `LogTensQuot (Fin n)`. -/
def ofFinFun {n : ℕ} (z : Fin n → ℝ) : LogTensQuot (Fin n) :=
  mk (LogTens.ofFinFun z)

lemma pure_eq_mk {A : Type u} (x : A) :
    pure x = mk (LogTens.pure x) := (rfl)

lemma logLeaf_eq_mk {A : Type u} (s : List A) (w : Fin s.length → ℝ) :
    logLeaf s w = mk (LogTens.logLeaf s w) := (rfl)

lemma ofFinFun_eq_mk {n : ℕ} (z : Fin n → ℝ) :
    ofFinFun z = mk (LogTens.ofFinFun z) := (rfl)

@[simp]
lemma toTens_pure {A : Type u} (x : A) :
    (pure x).toTens = Tens.pure x := by
  rw [pure, toTens_mk, Papers.arxiv_2606_19279.toTens_pure]

@[simp]
lemma toTens_bind {A B : Type u} (q : LogTensQuot A) (f : A → LogTensQuot B) :
    (bind q f).toTens = Tens.bind q.toTens (fun a ↦ (f a).toTens) := by
  induction q using LogTensQuot.ind with | _ t =>
  change Papers.arxiv_2606_19279.toTens (LogTens.bind t (fun a ↦ (f a).out)) =
    Tens.bind (Papers.arxiv_2606_19279.toTens t) (fun a ↦ (f a).toTens)
  rw [Papers.arxiv_2606_19279.toTens_bind]
  congr 1
  funext a
  exact toTens_out (f a)

@[simp]
lemma toTens_map {A B : Type u} (g : A → B) (q : LogTensQuot A) :
    (map g q).toTens = Tens.map g q.toTens := by
  rw [map, toTens_bind]
  simp only [toTens_pure, ← Tens.pure_def, ← Tens.bind_def, bind_pure_comp, Tens.map_def]

@[simp, grind =]
lemma toTens_logLeaf_apply {A : Type u} [DecidableEq A] (s : List A)
    (w : Fin s.length → ℝ) (a : A) :
    (logLeaf s w).toTens a =
      ∑ i : Fin s.length, if s.get i = a then Real.exp (w i) else 0 := by
  rw [logLeaf, toTens_mk, Papers.arxiv_2606_19279.toTens_logLeaf_apply]

@[simp, grind =]
lemma toTens_ofFinFun_apply {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    (ofFinFun z).toTens j = Real.exp (z j) := by
  rw [ofFinFun, toTens_mk, Papers.arxiv_2606_19279.toTens_ofFinFun_apply]

theorem mk_bind {A B : Type u} (t : LogTens A) (f : A → LogTens B) :
    bind (mk t) (fun a ↦ mk (f a)) = mk (LogTens.bind t f) := by
  apply toTens_injective
  simp

theorem mk_map {A B : Type u} (g : A → B) (t : LogTens A) :
    map g (mk t) = mk (LogTens.map g t) := by
  apply toTens_injective
  simp

noncomputable instance : Monad LogTensQuot.{u} where
  pure := pure
  bind := bind
  map := map

@[simp]
lemma pure_def {A : Type u} (x : A) : (Pure.pure x : LogTensQuot A) = pure x := (rfl)

@[simp]
lemma bind_def {A B : Type u} (q : LogTensQuot A) (f : A → LogTensQuot B) :
    (q >>= f) = bind q f := (rfl)

@[simp]
lemma map_def {A B : Type u} (g : A → B) (q : LogTensQuot A) :
    (g <$> q) = map g q := (rfl)

theorem pure_bind {A B : Type u} (x : A) (f : A → LogTensQuot B) :
    bind (pure x) f = f x := by
  apply toTens_injective
  simp

theorem bind_pure {A : Type u} (q : LogTensQuot A) :
    bind q pure = q := by
  apply toTens_injective
  simp [Tens.bind_pure]

theorem bind_assoc {A B C : Type u} (q : LogTensQuot A) (f : A → LogTensQuot B)
    (g : B → LogTensQuot C) :
    bind (bind q f) g = bind q (fun a ↦ bind (f a) g) := by
  apply toTens_injective
  simp [Tens.bind_assoc]

theorem bind_comm {A B C : Type u} (q₁ : LogTensQuot A) (q₂ : LogTensQuot B)
    (k : A → B → LogTensQuot C) :
    bind q₁ (fun a ↦ bind q₂ (fun b ↦ k a b)) =
      bind q₂ (fun b ↦ bind q₁ (fun a ↦ k a b)) := by
  apply toTens_injective
  simp only [toTens_bind]
  exact Tens.bind_comm q₁.toTens q₂.toTens (fun a b ↦ (k a b).toTens)

noncomputable instance : LawfulMonad LogTensQuot.{u} := LawfulMonad.mk'
  (id_map := bind_pure)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)
  (bind_pure_comp := fun _ _ ↦ rfl)

noncomputable instance : CategoryTheory.CommMonad LogTensQuot.{u} where
  bind_comm := bind_comm

end LogTensQuot

/-- Semantic tensor evaluation `LogTensQuot → Tens` bundled as a universe-polymorphic monad
morphism `TypeMonadHom LogTensQuot.{u} Tens.{u}`. -/
noncomputable def toTensHom : TypeMonadHom LogTensQuot.{u} Tens.{u} where
  app q := q.toTens
  map_pure x := LogTensQuot.toTens_pure x
  map_bind q f := LogTensQuot.toTens_bind q f

@[simp, grind =]
lemma toTensHom_app {A : Type u} (q : LogTensQuot A) :
    toTensHom.app q = q.toTens := (rfl)

/-- Evaluating two bound `LogTens.ofFinFun` leaves along `g : Fin n₁ → Fin n₂ → C` yields the
exact fiber sum of exponentiated sums of log-weights (Section 4, lines 438–445). -/
theorem toTens_ofFinFun_bind_bind_pure {n₁ n₂ : ℕ} {C : Type} [DecidableEq C]
    (z₁ : Fin n₁ → ℝ) (z₂ : Fin n₂ → ℝ) (g : Fin n₁ → Fin n₂ → C) (c : C) :
    toTens ((LogTens.ofFinFun z₁).bind fun i ↦
      (LogTens.ofFinFun z₂).bind fun j ↦ LogTens.pure (g i j)) c =
      ∑ p : Fin n₁ × Fin n₂ with g p.1 p.2 = c, Real.exp (z₁ p.1 + z₂ p.2) := by
  simp only [toTens_bind, Tens.bind_apply_fintype, toTens_ofFinFun_apply, toTens_pure,
    Tens.pure_apply, Finset.mul_sum]
  have hpair : (∑ i : Fin n₁, ∑ j : Fin n₂,
      Real.exp (z₁ i) * (Real.exp (z₂ j) * if g i j = c then (1 : ℝ) else 0)) =
      ∑ p : Fin n₁ × Fin n₂,
        if g p.1 p.2 = c then Real.exp (z₁ p.1 + z₂ p.2) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [Real.exp_add]
  rw [hpair, Finset.sum_filter]

/-- Positivity of a two-leaf marginal over a nonempty fiber `g⁻¹(c)`. -/
theorem toTens_ofFinFun_bind_bind_pure_pos {n₁ n₂ : ℕ} {C : Type} [DecidableEq C]
    (z₁ : Fin n₁ → ℝ) (z₂ : Fin n₂ → ℝ) (g : Fin n₁ → Fin n₂ → C) (c : C)
    (hc : ({p : Fin n₁ × Fin n₂ | g p.1 p.2 = c} : Finset (Fin n₁ × Fin n₂)).Nonempty) :
    0 < toTens ((LogTens.ofFinFun z₁).bind fun i ↦
      (LogTens.ofFinFun z₂).bind fun j ↦ LogTens.pure (g i j)) c := by
  rw [toTens_ofFinFun_bind_bind_pure]
  exact Finset.sum_exp_pos hc _

/-- Taking the logarithm of a two-leaf marginal yields the exact finite `Finset.logSumExp` of
pairwise logit sums `z₁ p.1 + z₂ p.2` over the fiber `g⁻¹(c)` (Section 4, lines 438–445). -/
theorem log_toTens_ofFinFun_bind_bind_pure {n₁ n₂ : ℕ} {C : Type} [DecidableEq C]
    (z₁ : Fin n₁ → ℝ) (z₂ : Fin n₂ → ℝ) (g : Fin n₁ → Fin n₂ → C) (c : C) :
    Real.log (toTens ((LogTens.ofFinFun z₁).bind fun i ↦
      (LogTens.ofFinFun z₂).bind fun j ↦ LogTens.pure (g i j)) c) =
      ({p : Fin n₁ × Fin n₂ | g p.1 p.2 = c} : Finset (Fin n₁ × Fin n₂)).logSumExp
        (fun p ↦ z₁ p.1 + z₂ p.2) := by
  rw [toTens_ofFinFun_bind_bind_pure, Finset.logSumExp_def]

/-- The log-marginal of two bound `LogTens.ofFinFun` leaves over any nonempty fiber `g⁻¹(c)` is
real-analytic (`ContDiff ℝ (⊤ : ℕ∞ω)`) in the pair of logit vectors `(z₁, z₂)`, via
`Finset.contDiff_logSumExp` (Section 2, Table 1 and Section 4, lines 438–445). -/
theorem contDiff_log_toTens_ofFinFun_bind_bind_pure {n₁ n₂ : ℕ} {C : Type} [DecidableEq C]
    (g : Fin n₁ → Fin n₂ → C) (c : C)
    (hc : ({p : Fin n₁ × Fin n₂ | g p.1 p.2 = c} : Finset (Fin n₁ × Fin n₂)).Nonempty) :
    ContDiff ℝ (⊤ : ℕ∞ω) fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      Real.log (toTens ((LogTens.ofFinFun z.1).bind fun i ↦
        (LogTens.ofFinFun z.2).bind fun j ↦ LogTens.pure (g i j)) c) := by
  have hfn : (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      Real.log (toTens ((LogTens.ofFinFun z.1).bind fun i ↦
        (LogTens.ofFinFun z.2).bind fun j ↦ LogTens.pure (g i j)) c)) =
      ({p : Fin n₁ × Fin n₂ | g p.1 p.2 = c} : Finset (Fin n₁ × Fin n₂)).logSumExp ∘
        (ContinuousLinearMap.pi fun p : Fin n₁ × Fin n₂ ↦
          (ContinuousLinearMap.proj p.1).comp
              (ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)) +
            (ContinuousLinearMap.proj p.2).comp
              (ContinuousLinearMap.snd ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ))) := by
    ext z
    exact log_toTens_ofFinFun_bind_bind_pure z.1 z.2 g c
  rw [hfn]
  exact (Finset.contDiff_logSumExp hc (n := (⊤ : ℕ∞ω))).comp (ContinuousLinearMap.contDiff _)

/-- Quotient-level two-leaf marginalization formula in the lawful monad `LogTensQuot`. -/
theorem LogTensQuot.toTens_ofFinFun_bind_bind_pure {n₁ n₂ : ℕ} {C : Type} [DecidableEq C]
    (z₁ : Fin n₁ → ℝ) (z₂ : Fin n₂ → ℝ) (g : Fin n₁ → Fin n₂ → C) (c : C) :
    ((LogTensQuot.ofFinFun z₁ >>= fun i ↦
      LogTensQuot.ofFinFun z₂ >>= fun j ↦
        (Pure.pure (g i j) : LogTensQuot C)).toTens c) =
      ∑ p : Fin n₁ × Fin n₂ with g p.1 p.2 = c, Real.exp (z₁ p.1 + z₂ p.2) := by
  simp only [LogTensQuot.bind_def, LogTensQuot.pure_def, LogTensQuot.toTens_bind,
    LogTensQuot.toTens_pure, LogTensQuot.toTens_ofFinFun_apply, Tens.bind_apply_fintype,
    Tens.pure_apply, Finset.mul_sum]
  have hpair : (∑ i : Fin n₁, ∑ j : Fin n₂,
      Real.exp (z₁ i) * (Real.exp (z₂ j) * if g i j = c then (1 : ℝ) else 0)) =
      ∑ p : Fin n₁ × Fin n₂,
        if g p.1 p.2 = c then Real.exp (z₁ p.1 + z₂ p.2) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [Real.exp_add]
  rw [hpair, Finset.sum_filter]

end TensorEvaluation

end Papers.arxiv_2606_19279
