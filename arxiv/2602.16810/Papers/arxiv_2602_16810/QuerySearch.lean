module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.NormalForm
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-box `TFΣ₂^{dt}` Search Problems and Encodings

This module formalizes Section 2 (`def:void`, `def:many_one_red`, `lem:FFequiv`) and the concrete
total search problems `LOP`, `StrongAvoid`, and `LeastNumber` from `arXiv:2602.16810`.

## Main definitions

* `Papers.arxiv_2602_16810.logLen`, `PolyLogBound`: discrete polylogarithmic growth bounds.
* `QuerySearchInstance`, `QuerySearchProblem`: black-box total query search problems.
* `Sigma2SearchInstance`, `Sigma2SearchProblem`, `InTFSigma2`: `TFΣ₂^{dt}` search problems.
* `Formulation`, `DtReducible`, `DtEquiv`: decision-tree reductions (`≤_dt`).
* `FalseFormulaInstance`, `falseFormulaProblem`: false formula search problem `FF_F`.
* `LOP`, `StrongAvoid`, `LeastNumber`: canonical `TFΣ₂^{dt}` search problems.

## Main results

* `lem_FFequiv`: every `R ∈ TFΣ₂^{dt}` is `=_{dt}`-equivalent to `FF_{F_R}` for an unsatisfiable
  collection `F_R` of polylog-width DNFs (`Main.tex:496-498`).
* `lop_inTFSigma2`, `strongAvoid_inTFSigma2`, `leastNumber_inTFSigma2`: membership in `TFΣ₂^{dt}`.
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.DecisionTree Cslib.Logic.PL

/-! ### Polylogarithmic Growth Bounds -/

/-- The discrete logarithmic bit-length `⌈log₂(n + 2)⌉`, always at least `1`. -/
@[expose] def logLen (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 2)

/-- `logLen n` is always at least `1`. -/
theorem one_le_logLen (n : ℕ) : 1 ≤ logLen n := by
  unfold logLen
  exact Nat.clog_pos (by omega) (by omega)

/-- `logLen n` is strictly positive. -/
theorem logLen_pos (n : ℕ) : 0 < logLen n :=
  one_le_logLen n

/-- `n + 2 ≤ 2 ^ logLen n`. -/
theorem add_two_le_two_pow_logLen (n : ℕ) : n + 2 ≤ 2 ^ logLen n :=
  Nat.le_pow_clog (by omega) (n + 2)

/-- `n < 2 ^ logLen n`. -/
theorem lt_two_pow_logLen (n : ℕ) : n < 2 ^ logLen n := by
  have := add_two_le_two_pow_logLen n
  omega

/-- `logLen` is monotone. -/
theorem logLen_mono {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b :=
  Nat.clog_mono_right 2 (by omega)

/-- `Nat.clog 2 a ≤ logLen b` whenever `a ≤ b + 2`. -/
theorem clog_le_logLen {a b : ℕ} (h : a ≤ b + 2) : Nat.clog 2 a ≤ logLen b :=
  Nat.clog_mono_right 2 h

/-- `logLen (2 ^ b) ≤ b + 2`. -/
theorem logLen_two_pow_le (b : ℕ) : logLen (2 ^ b) ≤ b + 2 := by
  unfold logLen
  rw [Nat.clog_le_iff_le_pow (by omega)]
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  omega

/-- `logLen (a * b) ≤ logLen a + logLen b`. -/
theorem logLen_mul_le (a b : ℕ) : logLen (a * b) ≤ logLen a + logLen b := by
  unfold logLen
  rw [Nat.clog_le_iff_le_pow (by omega), pow_add]
  have ha : a + 2 ≤ 2 ^ Nat.clog 2 (a + 2) := Nat.le_pow_clog (by omega) _
  have hb : b + 2 ≤ 2 ^ Nat.clog 2 (b + 2) := Nat.le_pow_clog (by omega) _
  have hprod : (a + 2) * (b + 2) ≤ 2 ^ Nat.clog 2 (a + 2) * 2 ^ Nat.clog 2 (b + 2) :=
    Nat.mul_le_mul ha hb
  nlinarith

/-- `logLen (a + b) ≤ logLen a + logLen b`. -/
theorem logLen_add_le (a b : ℕ) : logLen (a + b) ≤ logLen a + logLen b := by
  unfold logLen
  rw [Nat.clog_le_iff_le_pow (by omega), pow_add]
  have ha : a + 2 ≤ 2 ^ Nat.clog 2 (a + 2) := Nat.le_pow_clog (by omega) _
  have hb : b + 2 ≤ 2 ^ Nat.clog 2 (b + 2) := Nat.le_pow_clog (by omega) _
  have hprod : (a + 2) * (b + 2) ≤ 2 ^ Nat.clog 2 (a + 2) * 2 ^ Nat.clog 2 (b + 2) :=
    Nat.mul_le_mul ha hb
  nlinarith

/-- `logLen (n ^ 2) ≤ 2 * logLen n`. -/
theorem logLen_sq_le (n : ℕ) : logLen (n ^ 2) ≤ 2 * logLen n := by
  rw [sq, two_mul]
  exact logLen_mul_le n n

/-- A function `f : ℕ → ℕ` is polylogarithmic in `size : ℕ → ℕ` if there exist constants `C, k`
such that `f n ≤ C * (logLen (size n)) ^ k` for all `n`. -/
@[expose] def PolyLogBound (size : ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n, f n ≤ C * (logLen (size n)) ^ k

/-- Constant functions satisfy `PolyLogBound`. -/
theorem PolyLogBound.const (size : ℕ → ℕ) (c : ℕ) : PolyLogBound size (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

/-- Pointwise upper bounds preserve `PolyLogBound`. -/
theorem PolyLogBound.of_le {size f g : ℕ → ℕ} (hg : PolyLogBound size g) (h : ∀ n, f n ≤ g n) :
    PolyLogBound size f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun n => (h n).trans (hC n)⟩

/-- `PolyLogBound` is closed under pointwise addition. -/
theorem PolyLogBound.add {size f g : ℕ → ℕ} (hf : PolyLogBound size f) (hg : PolyLogBound size g) :
    PolyLogBound size (fun n => f n + g n) := by
  obtain ⟨C1, k1, h1⟩ := hf
  obtain ⟨C2, k2, h2⟩ := hg
  refine ⟨C1 + C2, max k1 k2, fun n => ?_⟩
  have hpos : 1 ≤ logLen (size n) := one_le_logLen (size n)
  have hp1 : (logLen (size n)) ^ k1 ≤ (logLen (size n)) ^ max k1 k2 :=
    Nat.pow_le_pow_right hpos (le_max_left _ _)
  have hp2 : (logLen (size n)) ^ k2 ≤ (logLen (size n)) ^ max k1 k2 :=
    Nat.pow_le_pow_right hpos (le_max_right _ _)
  calc f n + g n
      ≤ C1 * (logLen (size n)) ^ k1 + C2 * (logLen (size n)) ^ k2 :=
        Nat.add_le_add (h1 n) (h2 n)
    _ ≤ C1 * (logLen (size n)) ^ max k1 k2 + C2 * (logLen (size n)) ^ max k1 k2 :=
        Nat.add_le_add (Nat.mul_le_mul_left C1 hp1) (Nat.mul_le_mul_left C2 hp2)
    _ = (C1 + C2) * (logLen (size n)) ^ max k1 k2 := (Nat.add_mul _ _ _).symm

/-- `PolyLogBound` is closed under pointwise multiplication. -/
theorem PolyLogBound.mul {size f g : ℕ → ℕ} (hf : PolyLogBound size f) (hg : PolyLogBound size g) :
    PolyLogBound size (fun n => f n * g n) := by
  obtain ⟨C1, k1, h1⟩ := hf
  obtain ⟨C2, k2, h2⟩ := hg
  refine ⟨C1 * C2, k1 + k2, fun n => ?_⟩
  calc f n * g n
      ≤ (C1 * (logLen (size n)) ^ k1) * (C2 * (logLen (size n)) ^ k2) :=
        Nat.mul_le_mul (h1 n) (h2 n)
    _ = (C1 * C2) * (logLen (size n)) ^ (k1 + k2) := by rw [pow_add]; ring

/-- `logLen ∘ size` itself satisfies `PolyLogBound size`. -/
theorem PolyLogBound.of_logLen (size : ℕ → ℕ) : PolyLogBound size (fun n => logLen (size n)) :=
  ⟨1, 1, fun _ => by simp⟩

/-- Composition of a polylog bound on `size₂` with a quasipolynomial size map
(`logLen (size₂ (m n)) ≤ polylog (size₁ n)`) remains polylogarithmic in `size₁`. -/
theorem PolyLogBound.comp_quasipoly {size₁ size₂ f : ℕ → ℕ} {m : ℕ → ℕ}
    (hf : PolyLogBound size₂ f)
    (hm : PolyLogBound size₁ (fun n => Papers.arxiv_2602_16810.logLen (size₂ (m n)))) :
    PolyLogBound size₁ (fun n => f (m n)) := by
  obtain ⟨Cf, kf, hCf⟩ := hf
  obtain ⟨Cm, km, hCm⟩ := hm
  refine ⟨Cf * Cm ^ kf, km * kf, fun n => ?_⟩
  calc f (m n)
      ≤ Cf * (Papers.arxiv_2602_16810.logLen (size₂ (m n))) ^ kf := hCf (m n)
    _ ≤ Cf * (Cm * (Papers.arxiv_2602_16810.logLen (size₁ n)) ^ km) ^ kf :=
        Nat.mul_le_mul_left Cf (Nat.pow_le_pow_left (hCm n) kf)
    _ = Cf * Cm ^ kf * (Papers.arxiv_2602_16810.logLen (size₁ n)) ^ (km * kf) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Exponential growth eventually dominates any polynomial bound: for every `k : ℕ`,
`m ^ k < 2 ^ m` holds for sufficiently large `m`. -/
private theorem exists_pow_lt_two_pow (C k : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, C * (2 * m + 3) ^ k < 2 ^ m := by
  -- Use `2 ^ t ≥ t + 1` repeatedly via `(t + 1) ^ (k + 1) ≤ 2 ^ ((k + 1) * t)`.
  -- Actually `2 ^ (m / (k + 1))` grows exponentially while `m` is linear.
  -- Prove by induction on `k` that `∀ A, ∃ M, ∀ m ≥ M, A * m ^ k < 2 ^ m`?
  -- Even simpler: prove `∀ A k, ∃ M, ∀ m ≥ M, A * (m + 1) ^ k < 2 ^ m` directly.
  suffices h : ∀ k A : ℕ, ∃ M : ℕ, ∀ m ≥ M, A * (m + 1) ^ k < 2 ^ m by
    obtain ⟨M, hM⟩ := h k (C * 3 ^ k)
    refine ⟨max M 1, fun m hm => ?_⟩
    have hmM : m ≥ M := le_of_max_le_left hm
    have hm1 : 1 ≤ m := le_of_max_le_right hm
    have hstep : 2 * m + 3 ≤ 3 * (m + 1) := by omega
    calc C * (2 * m + 3) ^ k
        ≤ C * (3 * (m + 1)) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hstep k)
      _ = (C * 3 ^ k) * (m + 1) ^ k := by rw [mul_pow]; ring
      _ < 2 ^ m := hM m hmM
  intro k
  induction k with
  | zero =>
    intro A
    refine ⟨A + 1, fun m hm => ?_⟩
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    simp only [pow_zero, mul_one]
    omega
  | succ k ih =>
    intro A
    -- Split `2 ^ m = 2 ^ (m / 2) * 2 ^ (m - m / 2)` or use induction step:
    -- For `m ≥ M`, `(m + 2) / (m + 1) ≤ 3/2 < 2`, or simpler:
    -- `A * (m + 1) ^ (k + 1) = (A * (m + 1)) * (m + 1) ^ k`; use `m + 1 ≤ 2 ^ (m / 2)`?
    -- Wait: by IH on `k` with `A' = 2 * A` we have `2 * A * (t + 1) ^ k < 2 ^ t`.
    -- Better: by induction on `m` once `m ≥ max M (2 * (k + 1) + 2)`!
    -- Wait: `(m + 1) ^ (k + 1)` doubles at ratio `((m + 2)/(m + 1))^(k+1)`.
    -- For `t ≥ 2 * (k + 1)`: `(t + 1) ^ (k + 1) ≤ ...` Use `Nat.lt_two_pow_self` on `r`:
    -- Pick `r` with `r = m / 2`: `m + 1 ≤ 2 ^ r` for `r ≥ 3`,Wait: `2 ^ r ≥ r + 1`!
    -- Better yet: prove `∀ A, ∃ M, ∀ m ≥ M, A * (m + 1) ^ (k + 1) < 2 ^ m`:
    -- From IH with `4 * A * 2 ^ k`: get `M0` s.t. `∀ t ≥ M0, 4 * A * 2 ^ k * (t + 1) ^ k < 2 ^ t`.
    -- Let `M := 2 * max M0 4`. For `m ≥ M`, set `t = m / 2 ≥ max M0 4`:
    -- then `m + 1 ≤ 2 * (t + 1)`, so:
    -- `A * (m + 1) ^ (k + 1) ≤ A * 2 ^ (k + 1) * (t + 1) ^ (k + 1)`
    --   `= (2 * A * 2 ^ k * (t + 1) ^ k) * (t + 1) < 2 ^ t * 2 ^ t = 2 ^ (2 * t) ≤ 2 ^ m`!
    obtain ⟨M0, hM0⟩ := ih (2 * A * 2 ^ k)
    refine ⟨2 * max M0 4, fun m hm => ?_⟩
    set t := m / 2
    have htM0 : t ≥ M0 := by omega
    have ht4 : t ≥ 4 := by omega
    have hm_le : m + 1 ≤ 2 * (t + 1) := by omega
    have ht_lt : t + 1 ≤ 2 ^ t := by
      have hlt : t < 2 ^ t := Nat.lt_two_pow_self
      omega
    have hIH := hM0 t htM0
    have h2t : 2 * t ≤ m := by omega
    have hpow : 2 ^ t * 2 ^ t ≤ 2 ^ m := by
      rw [← pow_add, ← two_mul]
      exact Nat.pow_le_pow_right (by omega) h2t
    calc A * (m + 1) ^ (k + 1)
        ≤ A * (2 * (t + 1)) ^ (k + 1) := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hm_le _)
      _ = (2 * A * 2 ^ k * (t + 1) ^ k) * (t + 1) := by rw [mul_pow, pow_succ, pow_succ]; ring
      _ < 2 ^ t * 2 ^ t := by
          have hpos : 0 < t + 1 := Nat.succ_pos t
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hIH hpos)
            (Nat.mul_le_mul_left _ ht_lt)
      _ ≤ 2 ^ m := hpow

/-- Any polylogarithmic function of `(n + 1) ^ 2` is eventually strictly smaller than `(n + 1) / c`
for any positive constant `c`. -/
theorem exists_polylog_lt_div (C k c : ℕ) (hc : 0 < c) :
    ∃ n : ℕ, 300 ≤ n + 1 ∧ C * (logLen ((n + 1) ^ 2)) ^ k < (n + 1) / c := by
  obtain ⟨M, hM⟩ := exists_pow_lt_two_pow (c * C + c) k
  set m := max M 10
  set N := 2 ^ m
  have hN300 : 300 ≤ N := by
    have : 2 ^ 10 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  have hNpos : 1 ≤ N := by omega
  refine ⟨N - 1, by omega, ?_⟩
  have hsub : N - 1 + 1 = N := by omega
  rw [hsub]
  have hlog : logLen (N ^ 2) ≤ 2 * m + 3 := by
    have hsq : N ^ 2 = 2 ^ (2 * m) := by rw [show N = 2 ^ m from rfl, ← pow_mul]; ring
    rw [hsq]
    have := logLen_two_pow_le (2 * m)
    omega
  have hlt := hM m (le_max_left _ _)
  have hpow_le : C * (logLen (N ^ 2)) ^ k ≤ C * (2 * m + 3) ^ k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog k)
  have hcmul : c * (C * (logLen (N ^ 2)) ^ k + 1) ≤ (c * C + c) * (2 * m + 3) ^ k := by
    have h1 : 1 ≤ (2 * m + 3) ^ k := Nat.one_le_pow k _ (by omega)
    calc c * (C * (logLen (N ^ 2)) ^ k + 1)
        ≤ c * (C * (2 * m + 3) ^ k + (2 * m + 3) ^ k) :=
          Nat.mul_le_mul_left c (Nat.add_le_add hpow_le h1)
      _ = (c * C + c) * (2 * m + 3) ^ k := by ring
  have hltN : c * (C * (logLen (N ^ 2)) ^ k + 1) < N := lt_of_le_of_lt hcmul hlt
  have hle_div : C * (logLen (N ^ 2)) ^ k + 1 ≤ N / c :=
    (Nat.le_div_iff_mul_le hc).mpr (by nlinarith)
  omega

/-! ### Total Query Search Problems and `TFΣ₂^{dt}` -/

/-- A single total black-box query search problem `R ⊆ {0,1}^{Var} × Out`. -/
structure QuerySearchInstance where
  /-- The finite index type of input Boolean variables. -/
  Var : Type
  /-- The finite type of candidate outputs. -/
  Out : Type
  /-- Finiteness of input variables. -/
  [instFintypeVar : Fintype Var]
  /-- Decidable equality on input variables. -/
  [instDecEqVar : DecidableEq Var]
  /-- Finiteness of outputs. -/
  [instFintypeOut : Fintype Out]
  /-- Decidable equality on outputs. -/
  [instDecEqOut : DecidableEq Out]
  /-- Search relation: `rel x o` means `o` is a valid solution for input `x`. -/
  rel : (Var → Bool) → Out → Prop
  /-- Totality: every input has at least one valid solution. -/
  total : ∀ x, ∃ o, rel x o

/-- Scoped `Fintype` instance for input variables of a `QuerySearchInstance`. -/
scoped instance instQuerySearchFintypeVar (I : QuerySearchInstance) : Fintype I.Var :=
  I.instFintypeVar

/-- Scoped `DecidableEq` instance for input variables of a `QuerySearchInstance`. -/
scoped instance instQuerySearchDecEqVar (I : QuerySearchInstance) : DecidableEq I.Var :=
  I.instDecEqVar

/-- Scoped `Fintype` instance for outputs of a `QuerySearchInstance`. -/
scoped instance instQuerySearchFintypeOut (I : QuerySearchInstance) : Fintype I.Out :=
  I.instFintypeOut

/-- Scoped `DecidableEq` instance for outputs of a `QuerySearchInstance`. -/
scoped instance instQuerySearchDecEqOut (I : QuerySearchInstance) : DecidableEq I.Out :=
  I.instDecEqOut

/-- A sequence of total black-box query search problems `R = (R_n)_{n ∈ ℕ}`. -/
structure QuerySearchProblem where
  /-- The `n`-th search problem instance in the sequence. -/
  inst : ℕ → QuerySearchInstance

/-- Number of input bits of the `n`-th instance of `R`. -/
@[expose] def QuerySearchProblem.inputCard (R : QuerySearchProblem) (n : ℕ) : ℕ :=
  Fintype.card (R.inst n).Var

/-- A single `TFΣ₂^{dt}` search problem instance (Definition 2.1 and Section 5 Notation of
`arXiv:2602.16810`): a ternary relation `R(x, o; w)` computed by decision trees `verifier o w`,
where `o` is a valid output for `x` iff `∀ w, (verifier o w).eval x = true`. -/
structure Sigma2SearchInstance where
  /-- The finite index type of input Boolean variables. -/
  Var : Type
  /-- The finite type of candidate outputs `𝒪`. -/
  Out : Type
  /-- The finite type of witnesses `𝒲`. -/
  Wit : Type
  /-- Finiteness of input variables. -/
  [instFintypeVar : Fintype Var]
  /-- Decidable equality on input variables. -/
  [instDecEqVar : DecidableEq Var]
  /-- Finiteness of outputs. -/
  [instFintypeOut : Fintype Out]
  /-- Decidable equality on outputs. -/
  [instDecEqOut : DecidableEq Out]
  /-- Finiteness of witnesses. -/
  [instFintypeWit : Fintype Wit]
  /-- Decidable equality on witnesses. -/
  [instDecEqWit : DecidableEq Wit]
  /-- Nonemptiness of the witness space (`{0, 1}^ℓ` is always nonempty). -/
  [instNonemptyWit : Nonempty Wit]
  /-- Verifier decision tree `V_{o,w}` checking `R(x, o; w)`. -/
  verifier : Out → Wit → DecisionTree Var Bool
  /-- Totality: every input admits an output accepted for every witness. -/
  total : ∀ x, ∃ o, ∀ w, (verifier o w).eval x = true

/-- Scoped `Fintype` instance for input variables of a `Sigma2SearchInstance`. -/
scoped instance instSigma2FintypeVar (I : Sigma2SearchInstance) : Fintype I.Var :=
  I.instFintypeVar

/-- Scoped `DecidableEq` instance for input variables of a `Sigma2SearchInstance`. -/
scoped instance instSigma2DecEqVar (I : Sigma2SearchInstance) : DecidableEq I.Var :=
  I.instDecEqVar

/-- Scoped `Fintype` instance for outputs of a `Sigma2SearchInstance`. -/
scoped instance instSigma2FintypeOut (I : Sigma2SearchInstance) : Fintype I.Out :=
  I.instFintypeOut

/-- Scoped `DecidableEq` instance for outputs of a `Sigma2SearchInstance`. -/
scoped instance instSigma2DecEqOut (I : Sigma2SearchInstance) : DecidableEq I.Out :=
  I.instDecEqOut

/-- Scoped `Fintype` instance for witnesses of a `Sigma2SearchInstance`. -/
scoped instance instSigma2FintypeWit (I : Sigma2SearchInstance) : Fintype I.Wit :=
  I.instFintypeWit

/-- Scoped `DecidableEq` instance for witnesses of a `Sigma2SearchInstance`. -/
scoped instance instSigma2DecEqWit (I : Sigma2SearchInstance) : DecidableEq I.Wit :=
  I.instDecEqWit

/-- Scoped `Nonempty` instance for witnesses of a `Sigma2SearchInstance`. -/
scoped instance instSigma2NonemptyWit (I : Sigma2SearchInstance) : Nonempty I.Wit :=
  I.instNonemptyWit

/-- The ternary verification relation `R(x, o; w)`. -/
@[expose] def Sigma2SearchInstance.check (R : Sigma2SearchInstance)
    (x : R.Var → Bool) (o : R.Out) (w : R.Wit) : Prop :=
  (R.verifier o w).eval x = true

/-- The induced binary solution relation `R(x, o) ↔ ∀ w, R(x, o; w)`. -/
@[expose] def Sigma2SearchInstance.rel (R : Sigma2SearchInstance)
    (x : R.Var → Bool) (o : R.Out) : Prop :=
  ∀ w, R.check x o w

/-- Forget the `Σ₂` witness structure to obtain a `QuerySearchInstance`. -/
@[expose] def Sigma2SearchInstance.toQuerySearch (R : Sigma2SearchInstance) :
    QuerySearchInstance where
  Var := R.Var
  Out := R.Out
  rel := R.rel
  total := R.total

/-- Maximum decision tree depth among all verifiers `V_{o, w}` of `R`. -/
@[expose] def Sigma2SearchInstance.maxVerifierDepth (R : Sigma2SearchInstance) : ℕ :=
  Finset.univ.sup fun p : R.Out × R.Wit => (R.verifier p.1 p.2).depth

/-- Every verifier decision tree has depth at most `maxVerifierDepth`. -/
theorem Sigma2SearchInstance.depth_verifier_le (R : Sigma2SearchInstance) (o : R.Out) (w : R.Wit) :
    (R.verifier o w).depth ≤ R.maxVerifierDepth :=
  Finset.le_sup (f := fun p : R.Out × R.Wit => (R.verifier p.1 p.2).depth) (Finset.mem_univ (o, w))

/-- Bit-length `⌈log₂(|𝒲| + 1)⌉` needed to index witnesses of `R`. -/
@[expose] def Sigma2SearchInstance.witBitLen (R : Sigma2SearchInstance) : ℕ :=
  Nat.clog 2 (Fintype.card R.Wit + 1)

/-- The canonical DNF axiom `D_o = ⋁_w ¬V_{o, w}` for output `o`, encoding that `o` is not a valid
solution. -/
@[expose] noncomputable def Sigma2SearchInstance.axiomDNF (R : Sigma2SearchInstance) (o : R.Out) :
    DNF R.Var :=
  Finset.univ.toList.flatMap fun w => ((R.verifier o w).map not).toDNF

/-- `D_o(x) = true` iff there exists a witness `w` rejecting `(x, o)`. -/
theorem Sigma2SearchInstance.eval_axiomDNF_eq_true_iff (R : Sigma2SearchInstance)
    (o : R.Out) (x : R.Var → Bool) :
    (R.axiomDNF o).eval x = true ↔ ∃ w : R.Wit, (R.verifier o w).eval x = false := by
  rw [DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t, ht, htx⟩
    simp only [axiomDNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at ht
    obtain ⟨w, hw⟩ := ht
    refine ⟨w, ?_⟩
    have hev : (((R.verifier o w).map not).toDNF).eval x = true :=
      DNF.eval_eq_true_iff x _ |>.mpr ⟨t, hw, htx⟩
    rw [eval_toDNF, eval_map] at hev
    simpa using hev
  · rintro ⟨w, hw⟩
    have hev : (((R.verifier o w).map not).toDNF).eval x = true := by
      rw [eval_toDNF, eval_map, hw]
      rfl
    obtain ⟨t, ht, htx⟩ := (DNF.eval_eq_true_iff x _).mp hev
    refine ⟨t, ?_, htx⟩
    simp only [axiomDNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨w, ht⟩

/-- `D_o(x) = false` iff `o` is a valid solution to `R` on input `x`. -/
theorem Sigma2SearchInstance.eval_axiomDNF_eq_false_iff (R : Sigma2SearchInstance)
    (o : R.Out) (x : R.Var → Bool) :
    (R.axiomDNF o).eval x = false ↔ R.rel x o := by
  constructor
  · intro h w
    by_contra hne
    have hfalse : (R.verifier o w).eval x = false := by
      cases hv : (R.verifier o w).eval x
      · rfl
      · exact (hne hv).elim
    have htrue := (R.eval_axiomDNF_eq_true_iff o x).mpr ⟨w, hfalse⟩
    rw [h] at htrue
    exact Bool.false_ne_true htrue
  · intro h
    cases hval : (R.axiomDNF o).eval x with
    | false => rfl
    | true =>
      obtain ⟨w, hw⟩ := (R.eval_axiomDNF_eq_true_iff o x).mp hval
      have htrue := h w
      rw [check, hw] at htrue
      exact (Bool.false_ne_true htrue).elim

/-- Every term in `R.axiomDNF o` has width at most `R.maxVerifierDepth`. -/
theorem Sigma2SearchInstance.length_le_of_mem_axiomDNF (R : Sigma2SearchInstance)
    (o : R.Out) {t : Term R.Var} (ht : t ∈ R.axiomDNF o) :
    t.length ≤ R.maxVerifierDepth := by
  simp only [axiomDNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at ht
  obtain ⟨w, hw⟩ := ht
  have h1 := length_le_depth_of_mem_toDNF hw
  rw [depth_map] at h1
  exact h1.trans (R.depth_verifier_le o w)

/-- Membership characterization for `R.axiomDNF o`. -/
theorem Sigma2SearchInstance.mem_axiomDNF_iff (R : Sigma2SearchInstance) (o : R.Out)
    (t : Term R.Var) :
    t ∈ R.axiomDNF o ↔ ∃ w : R.Wit, t ∈ ((R.verifier o w).map not).toDNF := by
  simp only [axiomDNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]

/-- The canonical unsatisfiable collection of DNF axioms `F_R = {D_o}_{o ∈ 𝒪}` associated to `R`. -/
@[expose] noncomputable def Sigma2SearchInstance.toFormula (R : Sigma2SearchInstance) :
    List (DNF R.Var) :=
  Finset.univ.toList.map R.axiomDNF

/-- Membership characterization for `R.toFormula`. -/
theorem Sigma2SearchInstance.mem_toFormula_iff (R : Sigma2SearchInstance) (D : DNF R.Var) :
    D ∈ R.toFormula ↔ ∃ o : R.Out, R.axiomDNF o = D := by
  simp only [toFormula, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]

/-- The number of axiom DNFs in `R.toFormula` equals `|R.Out|`. -/
theorem Sigma2SearchInstance.length_toFormula (R : Sigma2SearchInstance) :
    R.toFormula.length = Fintype.card R.Out := by
  rw [toFormula, List.length_map, Finset.length_toList, Finset.card_univ]

/-- The length of `R.toFormula` equals the length of `(Finset.univ : Finset R.Out).toList`. -/
theorem Sigma2SearchInstance.length_toFormula_eq_toList (R : Sigma2SearchInstance) :
    R.toFormula.length = (Finset.univ : Finset R.Out).toList.length := by
  rw [toFormula, List.length_map]

/-- Indexing into `R.toFormula` recovers the corresponding `R.axiomDNF`. -/
theorem Sigma2SearchInstance.getElem_toFormula (R : Sigma2SearchInstance) (k : ℕ)
    (hk : k < R.toFormula.length) :
    R.toFormula[k] =
      R.axiomDNF ((Finset.univ : Finset R.Out).toList[k]'(R.length_toFormula_eq_toList ▸ hk)) := by
  simp only [toFormula, List.getElem_map]

/-- Every axiom in `R.toFormula` has all terms of width at most `R.maxVerifierDepth`. -/
theorem Sigma2SearchInstance.width_toFormula_le (R : Sigma2SearchInstance)
    {D : DNF R.Var} (hD : D ∈ R.toFormula) {t : Term R.Var} (ht : t ∈ D) :
    t.length ≤ R.maxVerifierDepth := by
  simp only [toFormula, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hD
  obtain ⟨o, rfl⟩ := hD
  exact R.length_le_of_mem_axiomDNF o ht

/-- `R.toFormula` is unsatisfiable: for every assignment `x`, some axiom evaluates to `false`. -/
theorem Sigma2SearchInstance.toFormula_unsat (R : Sigma2SearchInstance) (x : R.Var → Bool) :
    ∃ i : Fin R.toFormula.length, (R.toFormula.get i).eval x = false := by
  obtain ⟨o, ho⟩ := R.total x
  have hmem : R.axiomDNF o ∈ R.toFormula :=
    List.mem_map.mpr ⟨o, Finset.mem_toList.mpr (Finset.mem_univ o), rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  exact ⟨i, hi.symm ▸ (R.eval_axiomDNF_eq_false_iff o x).mpr ho⟩

/-- A sequence of `Σ₂` query search problem instances. -/
structure Sigma2SearchProblem where
  /-- The `n`-th `Σ₂` search problem instance. -/
  inst : ℕ → Sigma2SearchInstance

/-- The underlying `QuerySearchProblem` of a `Sigma2SearchProblem`. -/
@[expose] def Sigma2SearchProblem.toQuerySearch (R : Sigma2SearchProblem) : QuerySearchProblem where
  inst n := (R.inst n).toQuerySearch

/-- Number of input bits of the `n`-th instance of `R`. -/
@[expose] def Sigma2SearchProblem.inputCard (R : Sigma2SearchProblem) (n : ℕ) : ℕ :=
  Fintype.card (R.inst n).Var

/-- Membership in `TFΣ₂^{dt}` (Definition 2.1 of `arXiv:2602.16810`): verifier decision-tree
depths, witness bit-lengths, and output bit-lengths are all polylogarithmic in the input size. -/
@[expose] def InTFSigma2 (R : Sigma2SearchProblem) : Prop :=
  PolyLogBound R.inputCard (fun n => (R.inst n).maxVerifierDepth) ∧
    PolyLogBound R.inputCard (fun n => (R.inst n).witBitLen) ∧
    PolyLogBound R.inputCard (fun n => logLen (Fintype.card (R.inst n).Out))

/-! ### Decision-Tree Formulations (`def:many_one_red`) -/

/-- An `R`-formulation (decision-tree reduction) of `Q` (Definition 2.2 of `arXiv:2602.16810`). -/
structure Formulation (Q R : QuerySearchInstance) where
  /-- For each input bit `i` of `R`, a decision tree `f i` computing the `i`-th bit of `f(x)`. -/
  f : R.Var → DecisionTree Q.Var Bool
  /-- For each output `o` of `R`, a decision tree `g o` computing the translated `Q`-output. -/
  g : R.Out → DecisionTree Q.Var Q.Out
  /-- Correctness: `R(f(x), o) → Q(x, g_o(x))`. -/
  correct : ∀ x o, R.rel (fun i => (f i).eval x) o → Q.rel x ((g o).eval x)

/-- Depth of a formulation `max({depth(f_i)} ∪ {depth(g_o)})`. -/
@[expose] def Formulation.depth {Q R : QuerySearchInstance} (red : Formulation Q R) : ℕ :=
  max (Finset.univ.sup fun i => (red.f i).depth) (Finset.univ.sup fun o => (red.g o).depth)

/-- Every input tree `f i` has depth at most `red.depth`. -/
theorem Formulation.depth_f_le {Q R : QuerySearchInstance} (red : Formulation Q R) (i : R.Var) :
    (red.f i).depth ≤ red.depth :=
  (Finset.le_sup (f := fun j => (red.f j).depth) (Finset.mem_univ i)).trans (le_max_left _ _)

/-- Every output tree `g o` has depth at most `red.depth`. -/
theorem Formulation.depth_g_le {Q R : QuerySearchInstance} (red : Formulation Q R) (o : R.Out) :
    (red.g o).depth ≤ red.depth :=
  (Finset.le_sup (f := fun j => (red.g j).depth) (Finset.mem_univ o)).trans (le_max_right _ _)

/-- Characterization of `red.depth ≤ d`. -/
theorem Formulation.depth_le_iff {Q R : QuerySearchInstance} (red : Formulation Q R) (d : ℕ) :
    red.depth ≤ d ↔ (∀ i, (red.f i).depth ≤ d) ∧ (∀ o, (red.g o).depth ≤ d) := by
  simp only [depth, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Size of a formulation: number of input bits `m` of the target problem `R`. -/
@[expose] def Formulation.size {Q R : QuerySearchInstance} (_red : Formulation Q R) : ℕ :=
  Fintype.card R.Var

/-- Complexity `log m + d` of a formulation. -/
@[expose] def Formulation.complexity {Q R : QuerySearchInstance} (red : Formulation Q R) : ℕ :=
  logLen red.size + red.depth

/-- `red.depth ≤ red.complexity`. -/
theorem Formulation.depth_le_complexity {Q R : QuerySearchInstance} (red : Formulation Q R) :
    red.depth ≤ red.complexity :=
  Nat.le_add_left _ _

/-- `logLen red.size ≤ red.complexity`. -/
theorem Formulation.logLen_size_le_complexity {Q R : QuerySearchInstance} (red : Formulation Q R) :
    logLen red.size ≤ red.complexity :=
  Nat.le_add_right _ _

/-- `logLen red.size + red.depth ≤ red.complexity`. -/
theorem Formulation.logLen_size_add_depth_le {Q R : QuerySearchInstance} (red : Formulation Q R) :
    logLen red.size + red.depth ≤ red.complexity :=
  le_rfl

/-- Efficient decision-tree reducibility `Q ≤_{dt} R` (Definition 2.2 of `arXiv:2602.16810`). -/
@[expose] def DtReducible (Q R : QuerySearchProblem) : Prop :=
  ∃ C k : ℕ, ∀ n, ∃ m, ∃ red : Formulation (Q.inst n) (R.inst m),
    red.complexity ≤ C * (logLen (Q.inputCard n)) ^ k

/-- Mutual decision-tree reducibility `Q =_{dt} R`. -/
@[expose] def DtEquiv (Q R : QuerySearchProblem) : Prop :=
  DtReducible Q R ∧ DtReducible R Q

/-- Identity formulation of a search instance to itself. -/
def Formulation.refl (Q : QuerySearchInstance) : Formulation Q Q where
  f i := node i (leaf false) (leaf true)
  g o := leaf o
  correct x o h := by
    have heq : (fun i => (node i (leaf false) (leaf true)).eval x) = x := by
      funext i
      cases hx : x i <;> simp [hx]
    simpa [heq] using h

/-- Depth of the identity formulation is at most `1`. -/
theorem Formulation.depth_refl_le (Q : QuerySearchInstance) : (Formulation.refl Q).depth ≤ 1 := by
  unfold depth refl
  refine max_le (Finset.sup_le fun _ _ => ?_) (Finset.sup_le fun _ _ => ?_) <;> simp

/-- Composition of formulations `Q → P` and `P → R`. -/
def Formulation.comp {Q P R : QuerySearchInstance}
    (red₁ : Formulation Q P) (red₂ : Formulation P R) : Formulation Q R where
  f i := (red₂.f i).substitute red₁.f
  g o := ((red₂.g o).substitute red₁.f).bind red₁.g
  correct x o h := by
    have h1 : (fun i => ((red₂.f i).substitute red₁.f).eval x) =
        fun i => (red₂.f i).eval (fun j => (red₁.f j).eval x) := by
      funext i; exact eval_substitute _ _ _
    rw [h1] at h
    have hP := red₂.correct (fun j => (red₁.f j).eval x) o h
    have hQ := red₁.correct x _ hP
    simpa [eval_bind, eval_substitute] using hQ

/-- Input map of a composed formulation. -/
@[simp] theorem Formulation.comp_f {Q P R : QuerySearchInstance}
    (red₁ : Formulation Q P) (red₂ : Formulation P R) (i : R.Var) :
    (red₁.comp red₂).f i = (red₂.f i).substitute red₁.f := by
  simp [Formulation.comp]

/-- Output map of a composed formulation. -/
@[simp] theorem Formulation.comp_g {Q P R : QuerySearchInstance}
    (red₁ : Formulation Q P) (red₂ : Formulation P R) (o : R.Out) :
    (red₁.comp red₂).g o = ((red₂.g o).substitute red₁.f).bind red₁.g := by
  simp [Formulation.comp]

/-- Depth of a composed formulation `red₁.comp red₂` is bounded by
`(red₂.depth + 1) * red₁.depth`. -/
theorem Formulation.depth_comp_le {Q P R : QuerySearchInstance}
    (red₁ : Formulation Q P) (red₂ : Formulation P R) :
    (red₁.comp red₂).depth ≤ (red₂.depth + 1) * red₁.depth := by
  have hsub : ∀ {β : Type} (t : DecisionTree P.Var β),
      (t.substitute red₁.f).depth ≤ t.depth * red₁.depth := by
    intro β t
    induction t with
    | leaf b => simp
    | node j l r ihl ihr =>
      rw [substitute_node]
      refine (depth_bind_le _ _ (d := max l.depth r.depth * red₁.depth) fun b => ?_).trans ?_
      · cases b
        · exact ihl.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
        · exact ihr.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
      · have hj := red₁.depth_f_le j
        simp only [depth_node, Nat.add_mul, one_mul]
        omega
  rw [depth]
  refine max_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun o _ => ?_)
  · change ((red₂.f i).substitute red₁.f).depth ≤ (red₂.depth + 1) * red₁.depth
    refine (hsub (red₂.f i)).trans ?_
    exact Nat.mul_le_mul_right _ ((red₂.depth_f_le i).trans (Nat.le_succ _))
  · change (((red₂.g o).substitute red₁.f).bind red₁.g).depth ≤ (red₂.depth + 1) * red₁.depth
    refine (depth_bind_le _ _ (d := red₁.depth) fun b => red₁.depth_g_le b).trans ?_
    have ho := (hsub (red₂.g o)).trans (Nat.mul_le_mul_right _ (red₂.depth_g_le o))
    rw [Nat.add_mul, one_mul]
    omega

/-- `DtReducible` is reflexive. -/
theorem DtReducible.refl (Q : QuerySearchProblem) : DtReducible Q Q := by
  refine ⟨2, 1, fun n => ⟨n, Formulation.refl (Q.inst n), ?_⟩⟩
  have h1 := one_le_logLen (Q.inputCard n)
  have hd := Formulation.depth_refl_le (Q.inst n)
  simp only [Formulation.complexity, Formulation.size, pow_one, QuerySearchProblem.inputCard] at *
  omega

/-- `DtReducible` is transitive. -/
theorem DtReducible.trans {Q P R : QuerySearchProblem}
    (hQP : DtReducible Q P) (hPR : DtReducible P R) : DtReducible Q R := by
  obtain ⟨C1, k1, h1⟩ := hQP
  obtain ⟨C2, k2, h2⟩ := hPR
  choose m1 red1 hred1 using h1
  choose m2 red2 hred2 using fun n => h2 (m1 n)
  have hlogP : PolyLogBound Q.inputCard (fun n => logLen (P.inputCard (m1 n))) :=
    ⟨C1, k1, fun n => by
      have h := hred1 n
      simp only [Formulation.complexity, Formulation.size, QuerySearchProblem.inputCard] at h ⊢
      omega⟩
  have hdepth1 : PolyLogBound Q.inputCard (fun n => (red1 n).depth) :=
    ⟨C1, k1, fun n => by
      have h := hred1 n
      dsimp only [Formulation.complexity] at h ⊢
      omega⟩
  have hcomp2 : PolyLogBound Q.inputCard (fun n => (red2 n).complexity) := by
    have hbase : PolyLogBound P.inputCard (fun m => C2 * (logLen (P.inputCard m)) ^ k2) :=
      ⟨C2, k2, fun _ => le_rfl⟩
    exact (hbase.comp_quasipoly hlogP).of_le fun n => hred2 n
  have hlogR : PolyLogBound Q.inputCard (fun n => logLen (red2 n).size) :=
    hcomp2.of_le fun n => by simp only [Formulation.complexity]; omega
  have hdepth2 : PolyLogBound Q.inputCard (fun n => (red2 n).depth) :=
    hcomp2.of_le fun n => by simp only [Formulation.complexity]; omega
  have htotal : PolyLogBound Q.inputCard
      (fun n => logLen (red2 n).size + ((red2 n).depth + 1) * (red1 n).depth) :=
    hlogR.add ((hdepth2.add (PolyLogBound.const _ 1)).mul hdepth1)
  obtain ⟨C, k, hC⟩ := htotal
  refine ⟨C, k, fun n => ⟨m2 n, (red1 n).comp (red2 n), ?_⟩⟩
  have hdepth := Formulation.depth_comp_le (red1 n) (red2 n)
  have hsize : ((red1 n).comp (red2 n)).size = (red2 n).size := rfl
  calc ((red1 n).comp (red2 n)).complexity
      = logLen (red2 n).size + ((red1 n).comp (red2 n)).depth := by
        simp [Formulation.complexity, hsize]
    _ ≤ logLen (red2 n).size + ((red2 n).depth + 1) * (red1 n).depth :=
        Nat.add_le_add_left hdepth _
    _ ≤ C * (logLen (Q.inputCard n)) ^ k := hC n

/-! ### False Formula Search Problem (`FF_F`) and Lemma 2.4 (`lem:FFequiv`) -/

/-- The false formula search problem `FF_F ⊆ {0,1}^{V} × Fin F.length` associated to an
unsatisfiable collection of DNFs `F = D₁ ∧ … ∧ D_t` (`Main.tex:492-495`). -/
@[expose] def FalseFormulaInstance {V : Type} [Fintype V] [DecidableEq V]
    (F : List (DNF V)) (hUnsat : ∀ x : V → Bool, ∃ i : Fin F.length, (F.get i).eval x = false) :
    QuerySearchInstance where
  Var := V
  Out := Fin F.length
  rel x i := (F.get i).eval x = false
  total := hUnsat

/-- Sequence of false formula search problems for a family of unsatisfiable DNF collections. -/
@[expose] def falseFormulaProblem {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (F : ∀ n, List (DNF (V n)))
    (hUnsat : ∀ n (x : V n → Bool), ∃ i : Fin (F n).length, ((F n).get i).eval x = false) :
    QuerySearchProblem where
  inst n := FalseFormulaInstance (F n) (hUnsat n)

private theorem eval_varTree {α : Type} (x : α → Bool) :
    (fun i : α => (node i (leaf false) (leaf true)).eval x) = x := by
  funext i
  cases hx : x i <;> simp [hx]

private noncomputable def sigma2ToFF (R : Sigma2SearchInstance) :
    Formulation R.toQuerySearch (FalseFormulaInstance R.toFormula R.toFormula_unsat) where
  f i := node i (leaf false) (leaf true)
  g k := leaf ((Finset.univ : Finset R.Out).toList.get ⟨k.1, by
    have hk : k.1 < R.toFormula.length := k.2
    simpa [Sigma2SearchInstance.toFormula] using hk⟩)
  correct x k hk := by
    let x' : R.Var → Bool := x
    have hk' : (R.toFormula.get k).eval x' = false := by
      have heq := eval_varTree x'
      change (R.toFormula.get k).eval
        (fun i : R.Var => (node i (leaf false) (leaf true)).eval x') = false at hk
      rwa [heq] at hk
    let k' : Fin R.toFormula.length := k
    have hget : R.toFormula.get k' =
        R.axiomDNF ((Finset.univ : Finset R.Out).toList.get ⟨k'.1, by
          have hk2 : k'.1 < R.toFormula.length := k'.2
          simpa [Sigma2SearchInstance.toFormula] using hk2⟩) := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      simp [Sigma2SearchInstance.toFormula]
    rw [hget] at hk'
    exact (R.eval_axiomDNF_eq_false_iff _ x').mp hk'

private noncomputable def ffToSigma2 (R : Sigma2SearchInstance) :
    Formulation (FalseFormulaInstance R.toFormula R.toFormula_unsat) R.toQuerySearch := by
  classical
  have hidx : ∀ o : R.Out,
      ∃ k : Fin R.toFormula.length, R.toFormula.get k = R.axiomDNF o := fun o =>
    List.mem_iff_get.mp
      (List.mem_map.mpr ⟨o, Finset.mem_toList.mpr (Finset.mem_univ o), rfl⟩)
  choose idx hidx using hidx
  exact
    { f := fun i => node i (leaf false) (leaf true)
      g := fun o => leaf (idx o)
      correct := fun x o ho => by
        let x' : R.Var → Bool := x
        have ho' : R.rel x' o := by
          have heq := eval_varTree x'
          change R.rel (fun i : R.Var => (node i (leaf false) (leaf true)).eval x') o at ho
          rwa [heq] at ho
        change (R.toFormula.get (idx o)).eval x' = false
        rw [hidx o]
        exact (R.eval_axiomDNF_eq_false_iff o x').mpr ho' }

/-- **Lemma 2.4 (`lem:FFequiv`, `Main.tex:496-498`)**: For every `R ∈ TFΣ₂^{dt}`, the canonical
formula family `F_R` is unsatisfiable, has polylogarithmic DNF term widths, and satisfies
`R =_{dt} FF_{F_R}`. -/
theorem lem_FFequiv (R : Sigma2SearchProblem) (hR : InTFSigma2 R) :
    (∀ n x, ∃ i : Fin (R.inst n).toFormula.length,
        ((R.inst n).toFormula.get i).eval x = false) ∧
    PolyLogBound R.inputCard (fun n => (R.inst n).maxVerifierDepth) ∧
    (∀ n, ∀ D ∈ (R.inst n).toFormula, ∀ t ∈ D, t.length ≤ (R.inst n).maxVerifierDepth) ∧
    DtEquiv R.toQuerySearch
      (falseFormulaProblem (fun n => (R.inst n).toFormula)
        (fun n => (R.inst n).toFormula_unsat)) := by
  refine ⟨fun n => (R.inst n).toFormula_unsat, hR.1, fun n D hD t ht =>
    (R.inst n).width_toFormula_le hD ht, ?_, ?_⟩
  · refine ⟨2, 1, fun n => ⟨n, sigma2ToFF (R.inst n), ?_⟩⟩
    have h1 := one_le_logLen (R.inputCard n)
    have hd : (sigma2ToFF (R.inst n)).depth ≤ 1 := by
      unfold Formulation.depth
      refine max_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun o _ => ?_)
      · change (node i (leaf false) (leaf true)).depth ≤ 1; simp
      · exact Nat.zero_le 1
    have hsize : (sigma2ToFF (R.inst n)).size = R.inputCard n :=
      Fintype.card_congr (Equiv.refl _)
    have hqcard : R.toQuerySearch.inputCard n = R.inputCard n :=
      Fintype.card_congr (Equiv.refl _)
    change logLen (sigma2ToFF (R.inst n)).size + (sigma2ToFF (R.inst n)).depth ≤
      2 * (logLen (R.toQuerySearch.inputCard n)) ^ 1
    rw [hsize, hqcard, pow_one]
    omega
  · refine ⟨2, 1, fun n => ⟨n, ffToSigma2 (R.inst n), ?_⟩⟩
    have h1 := one_le_logLen (R.inputCard n)
    have hd : (ffToSigma2 (R.inst n)).depth ≤ 1 := by
      unfold Formulation.depth
      refine max_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun o _ => ?_)
      · change (node i (leaf false) (leaf true)).depth ≤ 1; simp
      · exact Nat.zero_le 1
    have hsize : (ffToSigma2 (R.inst n)).size = R.inputCard n :=
      Fintype.card_congr (Equiv.refl _)
    have hqcard : (falseFormulaProblem (fun n => (R.inst n).toFormula)
        (fun n => (R.inst n).toFormula_unsat)).inputCard n = R.inputCard n :=
      Fintype.card_congr (Equiv.refl _)
    change logLen (ffToSigma2 (R.inst n)).size + (ffToSigma2 (R.inst n)).depth ≤
      2 * (logLen ((falseFormulaProblem (fun n => (R.inst n).toFormula)
        (fun n => (R.inst n).toFormula_unsat)).inputCard n)) ^ 1
    rw [hsize, hqcard, pow_one]
    omega

/-! ### Concrete `TFΣ₂^{dt}` Problems: `LOP`, `StrongAvoid`, and `LeastNumber` -/

/-- Candidate outputs of the Linear Ordering Principle on `n` elements
(`Main.tex:336-341, 590-595`). -/
inductive LOPOut (n : ℕ) where
  /-- Minimal element `i`: `∀ j ≠ i, ¬(j ≺ i)`. -/
  | minEl (i : Fin n)
  /-- Irreflexivity violation: `i ≺ i`. -/
  | irrefl (i : Fin n)
  /-- Asymmetry violation for distinct `i, j`: `i ≺ j ∧ j ≺ i`. -/
  | asym (i j : Fin n) (hij : i ≠ j)
  /-- Transitivity violation for distinct `i, j, k`: `i ≺ j ∧ j ≺ k ∧ ¬(i ≺ k)`. -/
  | trans (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
  /-- Totality violation for distinct `i, j`: `¬(i ≺ j) ∧ ¬(j ≺ i)`. -/
  | tot (i j : Fin n) (hij : i ≠ j)
  deriving DecidableEq

/-- Sum-type representation used to equip `LOPOut n` with `Fintype`. -/
abbrev LOPOutSum (n : ℕ) : Type :=
  Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 ≠ p.2} ⊕
    {p : Fin n × Fin n × Fin n // p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2} ⊕
    {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Equivalence between `LOPOut n` and `LOPOutSum n`. -/
def lopOutEquiv (n : ℕ) : LOPOut n ≃ LOPOutSum n where
  toFun
    | .minEl i => .inl i
    | .irrefl i => .inr (.inl i)
    | .asym i j h => .inr (.inr (.inl ⟨(i, j), h⟩))
    | .trans i j k h1 h2 h3 => .inr (.inr (.inr (.inl ⟨(i, j, k), h1, h2, h3⟩)))
    | .tot i j h => .inr (.inr (.inr (.inr ⟨(i, j), h⟩)))
  invFun
    | .inl i => .minEl i
    | .inr (.inl i) => .irrefl i
    | .inr (.inr (.inl ⟨⟨i, j⟩, h⟩)) => .asym i j h
    | .inr (.inr (.inr (.inl ⟨⟨i, j, k⟩, h1, h2, h3⟩))) => .trans i j k h1 h2 h3
    | .inr (.inr (.inr (.inr ⟨⟨i, j⟩, h⟩))) => .tot i j h
  left_inv o := by cases o <;> rfl
  right_inv s := by
    rcases s with i | i | ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j, k⟩, h1, h2, h3⟩ | ⟨⟨i, j⟩, h⟩ <;> rfl

instance instFintypeLOPOut (n : ℕ) : Fintype (LOPOut n) :=
  Fintype.ofEquiv (LOPOutSum n) (lopOutEquiv n).symm

/-- Verifier decision tree for `LOP` on `n` elements (`hn : 0 < n`). -/
@[expose] def lopVerifier (n : ℕ) (hn : 0 < n) :
    LOPOut n → Fin n → DecisionTree (Fin n × Fin n) Bool
  | .minEl i, j =>
    if j = i then leaf true else node (j, i) (leaf true) (leaf false)
  | .irrefl i, w =>
    if w = ⟨0, hn⟩ then node (i, i) (leaf false) (leaf true) else leaf true
  | .asym i j _, w =>
    if w = ⟨0, hn⟩ then
      node (i, j) (leaf false) (node (j, i) (leaf false) (leaf true))
    else leaf true
  | .trans i j k _ _ _, w =>
    if w = ⟨0, hn⟩ then
      node (i, j) (leaf false)
        (node (j, k) (leaf false) (node (i, k) (leaf true) (leaf false)))
    else leaf true
  | .tot i j _, w =>
    if w = ⟨0, hn⟩ then
      node (i, j) (node (j, i) (leaf true) (leaf false)) (leaf false)
    else leaf true

/-- Every verifier tree of `LOP` has depth at most `3`. -/
theorem depth_lopVerifier_le (n : ℕ) (hn : 0 < n) (o : LOPOut n) (w : Fin n) :
    (lopVerifier n hn o w).depth ≤ 3 := by
  cases o <;> simp only [lopVerifier] <;> split_ifs <;> simp

/-- Totality of the Linear Ordering Principle on `n > 0` elements: any relation `x` either violates
irreflexivity, asymmetry, transitivity, or totality, or admits a minimal element `i`. -/
theorem lop_total (n : ℕ) (hn : 0 < n) (x : Fin n × Fin n → Bool) :
    ∃ o : LOPOut n, ∀ w : Fin n, (lopVerifier n hn o w).eval x = true := by
  by_cases hirr : ∃ i : Fin n, x (i, i) = true
  · obtain ⟨i, hi⟩ := hirr
    refine ⟨.irrefl i, fun w => ?_⟩
    simp only [lopVerifier]
    split_ifs <;> simp [hi]
  push Not at hirr
  by_cases hasym : ∃ i j : Fin n, i ≠ j ∧ x (i, j) = true ∧ x (j, i) = true
  · obtain ⟨i, j, hij, h1, h2⟩ := hasym
    refine ⟨.asym i j hij, fun w => ?_⟩
    simp only [lopVerifier]
    split_ifs <;> simp [h1, h2]
  push Not at hasym
  by_cases htrans :
      ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        x (i, j) = true ∧ x (j, k) = true ∧ x (i, k) = false
  · obtain ⟨i, j, k, h1, h2, h3, hij, hjk, hik⟩ := htrans
    refine ⟨.trans i j k h1 h2 h3, fun w => ?_⟩
    simp only [lopVerifier]
    split_ifs <;> simp [hij, hjk, hik]
  push Not at htrans
  by_cases htot : ∃ i j : Fin n, i ≠ j ∧ x (i, j) = false ∧ x (j, i) = false
  · obtain ⟨i, j, hij, h1, h2⟩ := htot
    refine ⟨.tot i j hij, fun w => ?_⟩
    simp only [lopVerifier]
    split_ifs <;> simp [h1, h2]
  push Not at htot
  -- Now `x` is a strict linear order on nonempty `Fin n`, so it has a minimal element.
  have hstrict_trans : ∀ a b c : Fin n, x (a, b) = true → x (b, c) = true → x (a, c) = true := by
    intro a b c hab hbc
    have hab_ne : a ≠ b := by
      rintro rfl; exact hirr a hab
    have hbc_ne : b ≠ c := by
      rintro rfl; exact hirr b hbc
    have hac_ne : a ≠ c := by
      rintro rfl; exact hasym a b hab_ne hab hbc
    by_contra hne
    have hfalse : x (a, c) = false := by
      cases hx : x (a, c)
      · rfl
      · exact (hne hx).elim
    exact htrans a b c hab_ne hbc_ne hac_ne hab hbc hfalse
  -- Induct on finite nonempty subsets `S ⊆ Fin n` to find an `x`-minimal element.
  have hmin : ∀ S : Finset (Fin n), S.Nonempty → ∃ m ∈ S, ∀ a ∈ S, x (a, m) = false := by
    intro S
    induction S using Finset.induction with
    | empty => rintro ⟨a, ha⟩; exact (Finset.notMem_empty a ha).elim
    | @insert b S hb ih =>
      intro _
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · refine ⟨b, Finset.mem_singleton_self b, fun a ha => ?_⟩
        rw [Finset.mem_singleton.mp ha]
        cases hbb : x (b, b)
        · rfl
        · exact (hirr b hbb).elim
      · obtain ⟨m, hmS, hm⟩ := ih hSne
        by_cases hbm : x (b, m) = true
        · refine ⟨b, Finset.mem_insert_self b S, fun a ha => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haS
          · cases hbb : x (a, a)
            · rfl
            · exact (hirr a hbb).elim
          · by_contra hab
            have hab_t : x (a, b) = true := by
              cases h : x (a, b)
              · exact (hab h).elim
              · rfl
            have ham : x (a, m) = true := hstrict_trans a b m hab_t hbm
            have hfalse := hm a haS
            rw [ham] at hfalse
            exact Bool.false_ne_true hfalse.symm
        · refine ⟨m, Finset.mem_insert_of_mem hmS, fun a ha => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haS
          · cases h : x (a, m)
            · rfl
            · exact (hbm h).elim
          · exact hm a haS
  obtain ⟨m, -, hm⟩ := hmin Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨.minEl m, fun w => ?_⟩
  simp only [lopVerifier]
  split_ifs
  · rfl
  · simp [hm w (Finset.mem_univ w)]

/-- The Linear Ordering Principle `LOP_n` on `n > 0` elements as a `Sigma2SearchInstance`. -/
@[expose] def LOPInstance (n : ℕ) (hn : 0 < n) : Sigma2SearchInstance where
  Var := Fin n × Fin n
  Out := LOPOut n
  Wit := Fin n
  instNonemptyWit := ⟨⟨0, hn⟩⟩
  verifier := lopVerifier n hn
  total := lop_total n hn

/-- Semantic evaluation of the `minEl` verifier in `LOPInstance`. -/
theorem eval_lopInstance_verifier_minEl {n : ℕ} (hn : 0 < n) (i j : Fin n)
    (x : Fin n × Fin n → Bool) :
    ((LOPInstance n hn).verifier (.minEl i) j).eval x = if j = i then true else !x (j, i) := by
  simp only [LOPInstance, lopVerifier]
  split_ifs
  · rfl
  · cases hx : x (j, i) <;> simp [hx]

/-- Semantic evaluation of the `irrefl` verifier at witness `0` in `LOPInstance`. -/
theorem eval_lopInstance_verifier_irrefl {n : ℕ} (hn : 0 < n) (i : Fin n)
    (x : Fin n × Fin n → Bool) :
    ((LOPInstance n hn).verifier (.irrefl i) ⟨0, hn⟩).eval x = x (i, i) := by
  simp only [LOPInstance, lopVerifier, ite_true]
  cases hx : x (i, i) <;> simp [hx]

/-- Semantic evaluation of the `asym` verifier at witness `0` in `LOPInstance`. -/
theorem eval_lopInstance_verifier_asym {n : ℕ} (hn : 0 < n) (i j : Fin n) (hij : i ≠ j)
    (x : Fin n × Fin n → Bool) :
    ((LOPInstance n hn).verifier (.asym i j hij) ⟨0, hn⟩).eval x = (x (i, j) && x (j, i)) := by
  simp only [LOPInstance, lopVerifier, ite_true]
  cases h1 : x (i, j) <;> cases h2 : x (j, i) <;> simp [h1, h2]

/-- Semantic evaluation of the `trans` verifier at witness `0` in `LOPInstance`. -/
theorem eval_lopInstance_verifier_trans {n : ℕ} (hn : 0 < n) (i j k : Fin n)
    (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) (x : Fin n × Fin n → Bool) :
    ((LOPInstance n hn).verifier (.trans i j k h1 h2 h3) ⟨0, hn⟩).eval x =
      (x (i, j) && x (j, k) && !x (i, k)) := by
  simp only [LOPInstance, lopVerifier, ite_true]
  cases ha : x (i, j) <;> cases hb : x (j, k) <;> cases hc : x (i, k) <;> simp [ha, hb, hc]

/-- Semantic evaluation of the `tot` verifier at witness `0` in `LOPInstance`. -/
theorem eval_lopInstance_verifier_tot {n : ℕ} (hn : 0 < n) (i j : Fin n) (hij : i ≠ j)
    (x : Fin n × Fin n → Bool) :
    ((LOPInstance n hn).verifier (.tot i j hij) ⟨0, hn⟩).eval x = (!x (i, j) && !x (j, i)) := by
  simp only [LOPInstance, lopVerifier, ite_true]
  cases h1 : x (i, j) <;> cases h2 : x (j, i) <;> simp [h1, h2]

/-- The Linear Ordering Principle problem family `LOP = (LOP_{n+1})_{n ∈ ℕ}`. -/
@[expose] def LOP : Sigma2SearchProblem where
  inst n := LOPInstance (n + 1) (Nat.succ_pos n)

/-- `LOP` belongs to `TFΣ₂^{dt}`. -/
theorem lop_inTFSigma2 : InTFSigma2 LOP := by
  have hcardV : ∀ n : ℕ, LOP.inputCard n = (n + 1) * (n + 1) := fun n =>
    (Fintype.card_congr (Equiv.refl (Fin (n + 1) × Fin (n + 1)))).trans
      (by rw [Fintype.card_prod, Fintype.card_fin])
  refine ⟨?_, ?_, ?_⟩
  · refine (PolyLogBound.const _ 3).of_le fun n => Finset.sup_le fun p _ => ?_
    exact depth_lopVerifier_le (n + 1) (Nat.succ_pos n) p.1 p.2
  · refine (PolyLogBound.of_logLen LOP.inputCard).of_le fun n => ?_
    have hcardW : Fintype.card (LOP.inst n).Wit = n + 1 :=
      (Fintype.card_congr (Equiv.refl (Fin (n + 1)))).trans (Fintype.card_fin _)
    rw [Sigma2SearchInstance.witBitLen, hcardW, logLen, hcardV n]
    exact Nat.clog_mono_right 2 (by nlinarith)
  · refine ((PolyLogBound.const LOP.inputCard (logLen 5)).add
      ((PolyLogBound.const LOP.inputCard 2).mul (PolyLogBound.of_logLen LOP.inputCard))).of_le
      fun n => ?_
    have hcardO : Fintype.card (LOP.inst n).Out ≤ 5 * (LOP.inputCard n) ^ 2 := by
      have h1 : Fintype.card (LOP.inst n).Out = Fintype.card (LOPOutSum (n + 1)) :=
        Fintype.card_congr (lopOutEquiv (n + 1))
      rw [h1, hcardV n]
      have hs1 : Fintype.card {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} ≤ (n + 1) ^ 2 := by
        refine (Fintype.card_subtype_le _).trans ?_
        rw [Fintype.card_prod, Fintype.card_fin, sq]
      have hs2 : Fintype.card {p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) //
          p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2} ≤ (n + 1) ^ 3 := by
        refine (Fintype.card_subtype_le _).trans ?_
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
        exact le_of_eq (by ring)
      simp only [LOPOutSum, Fintype.card_sum, Fintype.card_fin]
      have hpow : (n + 1) ^ 3 ≤ ((n + 1) * (n + 1)) ^ 2 := by
        calc (n + 1) ^ 3 = (n + 1) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (n + 1) ^ 3 * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = ((n + 1) * (n + 1)) ^ 2 := by ring
      have hsq : (n + 1) ^ 2 ≤ ((n + 1) * (n + 1)) ^ 2 := by
        have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        calc (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_left _ h1
          _ = ((n + 1) * (n + 1)) ^ 2 := by ring
      have hlin : n + 1 ≤ ((n + 1) * (n + 1)) ^ 2 :=
        (Nat.le_self_pow (by omega : 2 ≠ 0) (n + 1)).trans hsq
      omega
    exact (logLen_mono hcardO).trans ((logLen_mul_le _ _).trans
      (Nat.add_le_add_left (logLen_sq_le _) _))

/-! ### Strong Avoid (`StrongAvoid`, `Main.tex:348`) -/

/-- Interpret a bit vector `v : Fin b → Bool` as a natural number in binary (LSB first). -/
def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  Finset.univ.sum fun r : Fin b => if v r then 2 ^ r.1 else 0

/-- `bitsToNat` recovers `k` from its binary bits `k.testBit r` whenever `k < 2 ^ b`. -/
theorem bitsToNat_testBit {b k : ℕ} (hk : k < 2 ^ b) :
    bitsToNat (fun r : Fin b => k.testBit r.1) = k := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have : k = 0 := by omega
    subst this
    simp [bitsToNat]
  | succ b ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Nat.testBit_succ]
    have hdiv : k / 2 < 2 ^ b := by rw [pow_succ'] at hk; omega
    have hrec := ih hdiv
    unfold bitsToNat at hrec
    have hsum : (∑ x : Fin b, if (k / 2).testBit x.1 then 2 * 2 ^ x.1 else 0) =
        2 * ∑ x : Fin b, if (k / 2).testBit x.1 then 2 ^ x.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsum, hrec, Nat.testBit_zero]
    by_cases hodd : k % 2 = 1 <;> simp [hodd] <;> omega

/-- Decision tree querying the `b = ⌈log₂(m + 2)⌉` output bits of `C(u)` in `StrongAvoid_m`
and returning `min (bitsToNat bits) (m + 1) ∈ Fin (m + 2)`. -/
def strongAvoidDecode (m : ℕ) (u : Fin (m + 1)) :
    DecisionTree (Fin (m + 1) × Fin (Nat.clog 2 (m + 2))) (Fin (m + 2)) :=
  graft ((List.finRange (Nat.clog 2 (m + 2))).map fun r => (u, r))
    (fun a => leaf ⟨min (bitsToNat fun r => a (u, r)) (m + 1), by omega⟩)
    (fun _ => false)

/-- Evaluating `strongAvoidDecode m u` on input `x` decodes the `u`-th value of `C_x`. -/
theorem eval_strongAvoidDecode (m : ℕ) (u : Fin (m + 1))
    (x : Fin (m + 1) × Fin (Nat.clog 2 (m + 2)) → Bool) :
    (strongAvoidDecode m u).eval x =
      ⟨min (bitsToNat fun r => x (u, r)) (m + 1), by omega⟩ := by
  unfold strongAvoidDecode
  rw [eval_graft, eval_leaf]
  congr 1
  congr 1
  congr 1
  funext r
  have hmem : (u, r) ∈ (List.finRange (Nat.clog 2 (m + 2))).map fun r => (u, r) :=
    List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
  simp [hmem]

/-- Depth of `strongAvoidDecode m u` is at most `⌈log₂(m + 2)⌉`. -/
theorem depth_strongAvoidDecode_le (m : ℕ) (u : Fin (m + 1)) :
    (strongAvoidDecode m u).depth ≤ Nat.clog 2 (m + 2) := by
  unfold strongAvoidDecode
  refine (depth_graft_le _ _ _ (d := 0) fun _ => le_rfl).trans ?_
  simp

/-- The Strong Avoid instance `StrongAvoid_m` (`C : [m + 1] → [m + 2]`, `Main.tex:348`). -/
@[expose] def StrongAvoidInstance (m : ℕ) : Sigma2SearchInstance where
  Var := Fin (m + 1) × Fin (Nat.clog 2 (m + 2))
  Out := Fin (m + 2)
  Wit := Fin (m + 1)
  verifier y u := (strongAvoidDecode m u).map fun v => decide (v ≠ y)
  total x := by
    let f : Fin (m + 1) → Fin (m + 2) := fun u => (strongAvoidDecode m u).eval x
    have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (m + 2))).card := by
      have hle : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
        Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
      omega
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨y, fun u => ?_⟩
    rw [eval_map, decide_eq_true_eq]
    intro hEq
    exact hy (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hEq⟩)

/-- The Strong Avoid problem family `StrongAvoid = (StrongAvoid_m)_{m ∈ ℕ}`. -/
@[expose] def StrongAvoid : Sigma2SearchProblem where
  inst := StrongAvoidInstance

/-- The class `StrongAvoid^{dt}` of query search problems reducing to `StrongAvoid`. -/
@[expose] def InStrongAvoidDt (R : QuerySearchProblem) : Prop :=
  DtReducible R StrongAvoid.toQuerySearch

/-- `StrongAvoid` belongs to `TFΣ₂^{dt}`. -/
theorem strongAvoid_inTFSigma2 : InTFSigma2 StrongAvoid := by
  have hclog_pos : ∀ m : ℕ, 1 ≤ Nat.clog 2 (m + 2) := fun m => Nat.clog_pos (by omega) (by omega)
  have hcard_ge : ∀ m : ℕ, m + 1 ≤ StrongAvoid.inputCard m := fun m => by
    have hcard : StrongAvoid.inputCard m = (m + 1) * Nat.clog 2 (m + 2) :=
      (Fintype.card_congr (Equiv.refl (Fin (m + 1) × Fin (Nat.clog 2 (m + 2))))).trans
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ (hclog_pos m)
  refine ⟨?_, ?_, ?_⟩
  · refine (PolyLogBound.of_logLen StrongAvoid.inputCard).of_le fun m => Finset.sup_le fun p _ => ?_
    change ((strongAvoidDecode m p.2).map _).depth ≤ logLen (StrongAvoid.inputCard m)
    rw [depth_map]
    refine (depth_strongAvoidDecode_le m p.2).trans ?_
    rw [logLen]
    exact Nat.clog_mono_right 2 (by have := hcard_ge m; omega)
  · refine (PolyLogBound.of_logLen StrongAvoid.inputCard).of_le fun m => ?_
    have hcardW : Fintype.card (StrongAvoid.inst m).Wit = m + 1 :=
      (Fintype.card_congr (Equiv.refl (Fin (m + 1)))).trans (Fintype.card_fin _)
    rw [Sigma2SearchInstance.witBitLen, hcardW, logLen]
    exact Nat.clog_mono_right 2 (by have := hcard_ge m; omega)
  · refine ((PolyLogBound.const _ 2).add (PolyLogBound.of_logLen StrongAvoid.inputCard)).of_le
      fun m => ?_
    have hcardO : Fintype.card (StrongAvoid.inst m).Out = m + 2 :=
      (Fintype.card_congr (Equiv.refl (Fin (m + 2)))).trans (Fintype.card_fin _)
    rw [hcardO]
    have hle : m + 2 ≤ 2 * StrongAvoid.inputCard m := by have := hcard_ge m; omega
    exact (logLen_mono hle).trans ((logLen_mul_le 2 _).trans (by
      have : logLen 2 = 2 := by decide
      omega))

/-! ### Least Number (`LeastNumber`, `Main.tex:360, 1042-1048`) -/

/-- Verifier decision tree for `LeastNumber` on `n + 1` bits (`Main.tex:360, 1042-1046`):
* For `none` (`⊥`): checks `∀ j < n + 1, x_j = 0`.
* For `some i`: witness `n + 1` checks `x_i = 1`; witness `j < i` checks `x_j = 0`; other witnesses
  trivially return `true`. -/
@[expose] def leastNumberVerifier (n : ℕ) :
    Option (Fin (n + 1)) → Fin (n + 2) → DecisionTree (Fin (n + 1)) Bool
  | none, w =>
    if h : w.1 < n + 1 then node ⟨w.1, h⟩ (leaf true) (leaf false) else leaf true
  | some i, w =>
    if w.1 = n + 1 then node i (leaf false) (leaf true)
    else if h : w.1 < i.1 then node ⟨w.1, by omega⟩ (leaf true) (leaf false)
    else leaf true

/-- Every verifier tree of `LeastNumber` has depth at most `1`. -/
theorem depth_leastNumberVerifier_le (n : ℕ) (o : Option (Fin (n + 1))) (w : Fin (n + 2)) :
    (leastNumberVerifier n o w).depth ≤ 1 := by
  cases o <;> simp only [leastNumberVerifier] <;> split_ifs <;> simp

/-- Semantic evaluation of `leastNumberVerifier` for output `none`. -/
theorem eval_leastNumberVerifier_none (n : ℕ) (w : Fin (n + 2)) (x : Fin (n + 1) → Bool) :
    (leastNumberVerifier n none w).eval x = if h : w.1 < n + 1 then !x ⟨w.1, h⟩ else true := by
  simp only [leastNumberVerifier]
  split_ifs with h
  · cases hx : x ⟨w.1, h⟩ <;> simp [hx]
  · rfl

/-- Semantic evaluation of `leastNumberVerifier` for output `some i`. -/
theorem eval_leastNumberVerifier_some (n : ℕ) (i : Fin (n + 1)) (w : Fin (n + 2))
    (x : Fin (n + 1) → Bool) :
    (leastNumberVerifier n (some i) w).eval x =
      if w.1 = n + 1 then x i
      else if h : w.1 < i.1 then !x ⟨w.1, by omega⟩
      else true := by
  simp only [leastNumberVerifier]
  split_ifs with h1 h2
  · cases hx : x i <;> simp [hx]
  · cases hx : x ⟨w.1, by omega⟩ <;> simp [hx]
  · rfl

/-- Totality of `LeastNumber` on `n + 1` bits: either all bits are `false`, or there is a least
index `i` with `x i = true`. -/
theorem leastNumber_total (n : ℕ) (x : Fin (n + 1) → Bool) :
    ∃ o : Option (Fin (n + 1)), ∀ w : Fin (n + 2), (leastNumberVerifier n o w).eval x = true := by
  by_cases hex : ∃ k : ℕ, ∃ hk : k < n + 1, x ⟨k, hk⟩ = true
  · classical
    set k := Nat.find hex
    obtain ⟨hk, hxk⟩ := Nat.find_spec hex
    refine ⟨some ⟨k, hk⟩, fun w => ?_⟩
    simp only [leastNumberVerifier]
    split_ifs with h1 h2
    · simpa [k] using hxk
    · have hmin := Nat.find_min hex h2
      push Not at hmin
      have hne := hmin (by omega)
      cases hx : x ⟨w.1, by omega⟩
      · simp [hx]
      · exact (hne hx).elim
    · rfl
  · push Not at hex
    refine ⟨none, fun w => ?_⟩
    simp only [leastNumberVerifier]
    split_ifs with h1
    · have hne := hex w.1 h1
      cases hx : x ⟨w.1, h1⟩
      · simp [hx]
      · exact (hne hx).elim
    · rfl

/-- The Least Number instance `LeastNumber_n` on `n + 1` bits (`Main.tex:360`). -/
@[expose] def LeastNumberInstance (n : ℕ) : Sigma2SearchInstance where
  Var := Fin (n + 1)
  Out := Option (Fin (n + 1))
  Wit := Fin (n + 2)
  verifier := leastNumberVerifier n
  total := leastNumber_total n

/-- The Least Number problem family `LeastNumber = (LeastNumber_n)_{n ∈ ℕ}`. -/
@[expose] def LeastNumber : Sigma2SearchProblem where
  inst := LeastNumberInstance

/-- The class `LeastNumber^{dt}` of query search problems reducing to `LeastNumber`. -/
@[expose] def InLeastNumberDt (R : QuerySearchProblem) : Prop :=
  DtReducible R LeastNumber.toQuerySearch

/-- `LeastNumber` belongs to `TFΣ₂^{dt}`. -/
theorem leastNumber_inTFSigma2 : InTFSigma2 LeastNumber := by
  have hcardV : ∀ n : ℕ, LeastNumber.inputCard n = n + 1 := fun n =>
    (Fintype.card_congr (Equiv.refl (Fin (n + 1)))).trans (Fintype.card_fin _)
  refine ⟨?_, ?_, ?_⟩
  · refine (PolyLogBound.const _ 1).of_le fun n => Finset.sup_le fun p _ => ?_
    exact depth_leastNumberVerifier_le n p.1 p.2
  · refine (PolyLogBound.const _ 1 |>.add (PolyLogBound.of_logLen LeastNumber.inputCard)).of_le
      fun n => ?_
    have hcardW : Fintype.card (LeastNumber.inst n).Wit = n + 2 :=
      (Fintype.card_congr (Equiv.refl (Fin (n + 2)))).trans (Fintype.card_fin _)
    rw [Sigma2SearchInstance.witBitLen, hcardW, logLen, hcardV n]
    have hle : n + 2 + 1 ≤ 2 * (n + 1 + 2) := by omega
    have h1 : Nat.clog 2 (n + 2 + 1) ≤ Nat.clog 2 (2 * (n + 1 + 2)) :=
      Nat.clog_mono_right 2 hle
    have h2 : Nat.clog 2 (2 * (n + 1 + 2)) ≤ 1 + Nat.clog 2 (n + 1 + 2) := by
      rw [Nat.clog_le_iff_le_pow (by omega), pow_add, pow_one]
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega) _)
    omega
  · refine (PolyLogBound.const _ 2 |>.add (PolyLogBound.of_logLen LeastNumber.inputCard)).of_le
      fun n => ?_
    have hcardO : Fintype.card (LeastNumber.inst n).Out = n + 2 :=
      (Fintype.card_congr (Equiv.refl (Option (Fin (n + 1))))).trans
        (by rw [Fintype.card_option, Fintype.card_fin])
    rw [hcardO]
    have hle : n + 2 ≤ 2 * LeastNumber.inputCard n := by rw [hcardV n]; omega
    exact (logLen_mono hle).trans ((logLen_mul_le 2 _).trans (by
      have : logLen 2 = 2 := by decide
      omega))

end Papers.arxiv_2602_16810
