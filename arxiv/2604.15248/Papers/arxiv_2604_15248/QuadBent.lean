module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15248.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bent-Postprocessed IQP Acceptance Formula, Quadratic Form, and Bent Lemmas

This module formalizes Sections 3.1–3.3 and the bentness lemmas of Section 3.4 of Buzet and
Chailloux, *"IQP circuits for 2-Forrelation"* (`arXiv:2604.15248`, `2forr4.tex`):

- **Proposition 2** (`Proposition:2`, `2forr4.tex:25-54`): acceptance probability of an
  `(n + 1)`-qubit single-query IQP circuit with diagonal phases `ρ₀, ρ₁` and bent-transformed
  acceptance set `F = ({0} × T) ∪ ({1} × Tᶜ)` (`iqp_acceptProb_of_bent`), with `|F| = 2^n`
  (`card_bentAcceptSet`).
- **Impossibility Proposition** (`2forr4.tex:60-84`): for `n ≥ 1`, no `ρ₀, ρ₁, σ` satisfy
  `ρ₀(x) ρ₁(y) σ(x + y) = (-1)^{x · y}` for all `x, y ∈ {0, 1}^n`
  (`not_exists_factorization_sign_dot`), with sharpness witness at `n = 0`.
- **Quadratic form `Q` and Proposition `prop:Q-identity`** (`2forr4.tex:95-117`):
  `Q(x) = ∑_{i < j} x_i x_j = C(|x|, 2)` and `Q(x) + Q(y) + Q(x + y) ≡ x · y + |x||y| (mod 2)`.
- **Lemmas `Lemma:OddBent` and `Lemma:EvenBent`** (`2forr4.tex:139-152`, `176-189`): exact
  trigonometric Fourier transforms of `σ_odd` and `σ_even`, bentness `|σ̂(x)| = 1` for odd `n`,
  and exact mod-8 Hamming-weight membership characterizations.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString Cslib.Quantum
open scoped BigOperators ComplexConjugate

/-! ## Section 3.1: Proposition 2 (Accepting Probability of Bent-Postprocessed IQP Circuits) -/

/-- Acceptance set `F = ({0} × T) ∪ ({1} × Tᶜ)` on `BitString (n + 1)` (`2forr4.tex:30`). -/
@[expose]
def bentAcceptSet {n : ℕ} (T : Finset (BitString n)) : Finset (BitString (n + 1)) :=
  Finset.univ.filter fun bx : BitString (n + 1) ↦
    if bx 0 = false then Fin.tail bx ∈ T else Fin.tail bx ∉ T

/-- The acceptance set `F = ({0} × T) ∪ ({1} × Tᶜ)` always has cardinality `2^n`
(`introduction3d.tex:166`, `fourier3.tex:88`). -/
theorem card_bentAcceptSet {n : ℕ} (T : Finset (BitString n)) :
    #(bentAcceptSet T) = 2 ^ n := by
  let e : BitString (n + 1) ≃ Bool × BitString n :=
    ⟨fun bx ↦ (bx 0, Fin.tail bx), fun p ↦ Fin.cons p.1 p.2,
      fun bx ↦ Fin.cons_self_tail bx, fun ⟨b, x⟩ ↦ by simp [Fin.tail_cons]⟩
  have hcard : #(bentAcceptSet T) =
      #((Finset.univ : Finset (Bool × BitString n)).filter fun p ↦
        if p.1 = false then p.2 ∈ T else p.2 ∉ T) := by
    refine Finset.card_bij (fun bx _ ↦ e bx) (fun bx hbx ↦ ?_)
      (fun a _ b _ hab ↦ e.injective hab) (fun p hp ↦ ?_)
    · simp only [bentAcceptSet, Finset.mem_filter, Finset.mem_univ, true_and] at hbx ⊢
      exact hbx
    · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [bentAcceptSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e] using hp
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [↓reduceIte, Bool.true_eq_false, ← Finset.sum_add_distrib]
  have h1 : ∑ x : BitString n, ((if x ∈ T then (1 : ℕ) else 0) + if x ∈ T then 0 else 1) =
      ∑ _x : BitString n, (1 : ℕ) :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ T <;> simp [hx]
  simp only [ite_not]
  rw [h1]
  simp

/-- Combined diagonal phase `D · O_{f,g}` on `n + 1` qubits (`2forr4.tex:29-35`). -/
@[expose]
def pairDiagPhase {n : ℕ} (a b : BitString n → ℝ) (bx : BitString (n + 1)) : ℂ :=
  if bx 0 = false then (a (Fin.tail bx) : ℂ) else (b (Fin.tail bx) : ℂ)

theorem norm_pairDiagPhase {n : ℕ} {a b : BitString n → ℝ}
    (ha : ∀ x, |a x| = 1) (hb : ∀ x, |b x| = 1) (bx : BitString (n + 1)) :
    ‖pairDiagPhase a b bx‖ = 1 := by
  unfold pairDiagPhase
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, ha]
  · rw [Complex.norm_real, Real.norm_eq_abs, hb]

private theorem iqpState_pairDiagPhase_apply {n : ℕ} {a b : BitString n → ℝ}
    (ha : ∀ x, |a x| = 1) (hb : ∀ x, |b x| = 1) (bit : Bool) (y : BitString n) :
    (iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp (Fin.cons bit y) =
      (((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ *
        (hadamardTransformReal a y + signVal bit * hadamardTransformReal b y) : ℝ) : ℂ) := by
  rw [iqpState_apply]
  let e : BitString (n + 1) ≃ Bool × BitString n :=
    ⟨fun bx ↦ (bx 0, Fin.tail bx), fun p ↦ Fin.cons p.1 p.2,
      fun bx ↦ Fin.cons_self_tail bx, fun ⟨c, x⟩ ↦ by simp [Fin.tail_cons]⟩
  have hsum :
      ∑ bx : BitString (n + 1), dotSign ℂ (Fin.cons bit y) bx * pairDiagPhase a b bx =
        (∑ x : BitString n, dotSign ℂ y x * (a x : ℂ)) +
          (signVal bit : ℂ) * (∑ x : BitString n, dotSign ℂ y x * (b x : ℂ)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hdot : ∀ (c : Bool) (x : BitString n),
        dotSign ℂ (Fin.cons bit y) (Fin.cons c x) =
          (-1 : ℂ) ^ (bit && c).toNat * dotSign ℂ y x := by
      intro c x
      simp only [dotSign_eq_neg_one_pow, dotNat_eq_sum, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, pow_add]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      change dotSign ℂ (Fin.cons bit y) (Fin.cons false x) *
          pairDiagPhase a b (Fin.cons false x) = dotSign ℂ y x * (a x : ℂ)
      rw [hdot]
      simp [pairDiagPhase, Fin.tail_cons]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change dotSign ℂ (Fin.cons bit y) (Fin.cons true x) *
          pairDiagPhase a b (Fin.cons true x) = (signVal bit : ℂ) * (dotSign ℂ y x * (b x : ℂ))
      rw [hdot]
      simp only [pairDiagPhase, Fin.cons_zero, Bool.true_eq_false, ↓reduceIte, Fin.tail_cons,
        Bool.and_true, signVal_eq_neg_one_pow, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one]
      ring
  rw [hsum]
  have hcast_a : ∑ x : BitString n, dotSign ℂ y x * (a x : ℂ) =
      ((Real.sqrt ((2 : ℝ) ^ n) * hadamardTransformReal a y : ℝ) : ℂ) := by
    rw [hadamardTransformReal_apply, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    simp [dotSign_eq_neg_one_pow]
  have hcast_b : ∑ x : BitString n, dotSign ℂ y x * (b x : ℂ) =
      ((Real.sqrt ((2 : ℝ) ^ n) * hadamardTransformReal b y : ℝ) : ℂ) := by
    rw [hadamardTransformReal_apply, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    simp [dotSign_eq_neg_one_pow]
  rw [hcast_a, hcast_b]
  have hnorm : ((2 : ℝ) ^ (n + 1))⁻¹ * Real.sqrt ((2 : ℝ) ^ n) =
      (Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ := by
    have hpos1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt ((2 : ℝ) ^ (n + 2)) = 2 * Real.sqrt ((2 : ℝ) ^ n) := by
      rw [pow_add, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * Real.sqrt ((2 : ℝ) ^ n) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), pow_succ, mul_comm]
    rw [hsq, hpow]
    have hne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := hpos1.ne'
    field_simp
  have hreal :
      ((2 : ℂ) ^ (n + 1))⁻¹ *
        (↑(Real.sqrt ((2 : ℝ) ^ n) * hadamardTransformReal a y) +
          ↑(signVal bit) * ↑(Real.sqrt ((2 : ℝ) ^ n) * hadamardTransformReal b y)) =
      ↑(((2 : ℝ) ^ (n + 1))⁻¹ * Real.sqrt ((2 : ℝ) ^ n) *
        (hadamardTransformReal a y + signVal bit * hadamardTransformReal b y)) := by
    push_cast
    ring
  rw [hreal, hnorm]

/-- **Proposition 2** (`Proposition:2`, `2forr4.tex:25-54`): given `ρ₀, ρ₁ : {0, 1}^n → {-1, +1}`
and `σ : {0, 1}^n → ℝ` satisfying the bentness condition `∀ x, |σ̂(x)| = 1`, the `(n + 1)`-qubit
IQP circuit with diagonal `D · O_{f,g}` and acceptance set `F = ({0} × T) ∪ ({1} × Tᶜ)`
(where `T = {x | σ̂(x) = 1}`) accepts with probability
`P_acc = 1/2 + (1 / √(2^{3n+2})) ∑_{x,y} f(x) g(y) ρ₀(x) ρ₁(y) σ(x + y)`. -/
theorem iqp_acceptProb_of_bent {n : ℕ}
    (f g : BitString n → Bool) (ρ₀ ρ₁ : BitString n → ℝ) (σ : BitString n → ℝ)
    (hρ₀ : ∀ x, |ρ₀ x| = 1) (hρ₁ : ∀ x, |ρ₁ x| = 1)
    (hσ : ∀ x, |hadamardTransformReal σ x| = 1) :
    let a : BitString n → ℝ := fun x ↦ ρ₀ x * signVal (f x)
    let b : BitString n → ℝ := fun x ↦ ρ₁ x * signVal (g x)
    let ha : ∀ x, |a x| = 1 := fun x ↦ by simp [a, abs_mul, hρ₀ x, abs_signVal]
    let hb : ∀ x, |b x| = 1 := fun x ↦ by simp [b, abs_mul, hρ₁ x, abs_signVal]
    let T : Finset (BitString n) :=
      Finset.univ.filter fun x : BitString n ↦ hadamardTransformReal σ x = 1
    iqpAcceptProb (pairDiagPhase a b) (norm_pairDiagPhase ha hb) (bentAcceptSet T) =
      1 / 2 + (Real.sqrt ((2 : ℝ) ^ (3 * n + 2)))⁻¹ *
        ∑ x : BitString n, ∑ y : BitString n,
          signVal (f x) * signVal (g y) * ρ₀ x * ρ₁ y * σ (x + y) := by
  intro a b ha hb T
  rw [iqpAcceptProb_eq_sum]
  let e : BitString (n + 1) ≃ Bool × BitString n :=
    ⟨fun bx ↦ (bx 0, Fin.tail bx), fun p ↦ Fin.cons p.1 p.2,
      fun bx ↦ Fin.cons_self_tail bx, fun ⟨c, x⟩ ↦ by simp [Fin.tail_cons]⟩
  have hsum_split :
      ∑ bx ∈ bentAcceptSet T,
          ‖(iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp bx‖ ^ 2 =
        ((2 : ℝ) ^ (n + 2))⁻¹ *
          ((∑ x ∈ T, (hadamardTransformReal a x + hadamardTransformReal b x) ^ 2) +
            ∑ x ∈ Tᶜ, (hadamardTransformReal a x - hadamardTransformReal b x) ^ 2) := by
    have hbij :
        ∑ bx ∈ bentAcceptSet T,
            ‖(iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp bx‖ ^ 2 =
          (∑ x ∈ T,
            ‖(iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp
              (Fin.cons false x)‖ ^ 2)
          + ∑ x ∈ Tᶜ,
            ‖(iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp
              (Fin.cons true x)‖ ^ 2 := by
      have hsub : bentAcceptSet T = Finset.univ.filter (fun bx ↦ bx ∈ bentAcceptSet T) := by
        ext bx; simp
      rw [hsub, Finset.sum_filter]
      have hre :
          ∑ bx : BitString (n + 1),
              (if bx ∈ bentAcceptSet T then
                ‖(iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp bx‖ ^ 2 else 0) =
            ∑ p : Bool × BitString n,
              (if e.symm p ∈ bentAcceptSet T then
                ‖(iqpState (pairDiagPhase a b) (norm_pairDiagPhase ha hb)).ofLp (e.symm p)‖ ^ 2
              else 0) :=
        (e.symm.sum_comp _).symm
      rw [hre, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · rw [← Finset.sum_filter (s := Finset.univ)]
        have hfilt : (Finset.univ.filter fun x : BitString n ↦
            e.symm (false, x) ∈ bentAcceptSet T) = T := by
          ext x
          simp [e, bentAcceptSet, Fin.tail_cons]
        rw [hfilt]
        rfl
      · rw [← Finset.sum_filter (s := Finset.univ)]
        have hfilt : (Finset.univ.filter fun x : BitString n ↦
            e.symm (true, x) ∈ bentAcceptSet T) = Tᶜ := by
          ext x
          simp [e, bentAcceptSet, Fin.tail_cons]
        rw [hfilt]
        rfl
    rw [hbij, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsqinv : ((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹) ^ 2 = ((2 : ℝ) ^ (n + 2))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [iqpState_pairDiagPhase_apply ha hb false x, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_pow, hsqinv, signVal_false, one_mul]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [iqpState_pairDiagPhase_apply ha hb true x, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_pow, hsqinv, signVal_true]
      ring
  have hsigma_val : ∀ x : BitString n,
      hadamardTransformReal σ x = if x ∈ T then 1 else -1 := by
    intro x
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hσ x) with h1 | h1
    · have hx : x ∈ T := by simp [T, h1]
      simp [hx, h1]
    · have hx : x ∉ T := by norm_num [T, h1]
      simp [hx, h1]
  have hquad :
      (∑ x ∈ T, (hadamardTransformReal a x + hadamardTransformReal b x) ^ 2) +
        (∑ x ∈ Tᶜ, (hadamardTransformReal a x - hadamardTransformReal b x) ^ 2) =
      (∑ x : BitString n, (hadamardTransformReal a x ^ 2 + hadamardTransformReal b x ^ 2)) +
        2 * ∑ x : BitString n,
          hadamardTransformReal a x * hadamardTransformReal b x * hadamardTransformReal σ x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsplit_all :
        ∑ x : BitString n,
            ((hadamardTransformReal a x ^ 2 + hadamardTransformReal b x ^ 2) +
              2 * (hadamardTransformReal a x * hadamardTransformReal b x *
                hadamardTransformReal σ x)) =
          (∑ x ∈ T, ((hadamardTransformReal a x ^ 2 + hadamardTransformReal b x ^ 2) +
            2 * (hadamardTransformReal a x * hadamardTransformReal b x *
              hadamardTransformReal σ x))) +
          (∑ x ∈ Tᶜ, ((hadamardTransformReal a x ^ 2 + hadamardTransformReal b x ^ 2) +
            2 * (hadamardTransformReal a x * hadamardTransformReal b x *
              hadamardTransformReal σ x))) := by
      rw [Finset.sum_add_sum_compl]
    rw [hsplit_all]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hsigma_val x]
      simp only [hx, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x ∉ T := Finset.mem_compl.mp hx
      rw [hsigma_val x]
      simp only [hx', ↓reduceIte]
      ring
  have hparseval_a : ∑ x : BitString n, hadamardTransformReal a x ^ 2 = (2 : ℝ) ^ n := by
    rw [parseval_hadamardTransformReal]
    calc ∑ x : BitString n, a x ^ 2
        = ∑ _x : BitString n, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
          rw [← sq_abs, ha x, one_pow]
      _ = (2 : ℝ) ^ n := by simp
  have hparseval_b : ∑ x : BitString n, hadamardTransformReal b x ^ 2 = (2 : ℝ) ^ n := by
    rw [parseval_hadamardTransformReal]
    calc ∑ x : BitString n, b x ^ 2
        = ∑ _x : BitString n, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
          rw [← sq_abs, hb x, one_pow]
      _ = (2 : ℝ) ^ n := by simp
  have hconst : ((2 : ℝ) ^ (n + 2))⁻¹ * ((2 : ℝ) ^ n + (2 : ℝ) ^ n) = 1 / 2 := by
    have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by
      rw [pow_add]
      ring
    rw [hpow]
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  have hcoeff : ((2 : ℝ) ^ (n + 2))⁻¹ * 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
      (Real.sqrt ((2 : ℝ) ^ (3 * n + 2)))⁻¹ := by
    have hsqrt : Real.sqrt ((2 : ℝ) ^ (3 * n + 2)) =
        2 * (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) := by
      rw [show 3 * n + 2 = 2 * (n + 1) + n by omega, pow_add, Real.sqrt_mul (by positivity),
        show (2 : ℝ) ^ (2 * (n + 1)) = ((2 : ℝ) ^ (n + 1)) ^ 2 by rw [← pow_mul, mul_comm],
        Real.sqrt_sq (by positivity), pow_succ]
      ring
    rw [hsqrt]
    have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by
      rw [pow_add]
      ring
    rw [hpow]
    have hne1 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hne2 : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
    ring
  rw [hsum_split, hquad, Finset.sum_add_distrib, hparseval_a, hparseval_b, mul_add, hconst,
    sum_hadamardTransformReal_triple, ← mul_assoc, ← mul_assoc, hcoeff]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [a, b]
  ring

/-! ## Section 3.2: Impossibility Result (`2forr4.tex:60-84`) -/

/-- **Impossibility Proposition** (`2forr4.tex:60-84`): for `n ≥ 1`, there do not exist
`ρ₀, ρ₁ : {0, 1}^n → {-1, +1}` and `σ : {0, 1}^n → ℝ` satisfying
`ρ₀(x) ρ₁(y) σ(x + y) = (-1)^{x · y}` for all `x, y ∈ {0, 1}^n`. -/
theorem not_exists_factorization_sign_dot {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (ρ₀ ρ₁ : BitString n → ℝ) (σ : BitString n → ℝ),
      (∀ x, |ρ₀ x| = 1) ∧ (∀ x, |ρ₁ x| = 1) ∧
      ∀ x y, ρ₀ x * ρ₁ y * σ (x + y) = dotSign ℝ x y := by
  rintro ⟨ρ₀, ρ₁, σ, hρ₀, hρ₁, hfac⟩
  have hsq0 : ∀ x, ρ₀ x ^ 2 = 1 := fun x ↦ by rw [← sq_abs, hρ₀ x, one_pow]
  have hsq1 : ∀ x, ρ₁ x ^ 2 = 1 := fun x ↦ by rw [← sq_abs, hρ₁ x, one_pow]
  have hσ_sq : ∀ z, σ z ^ 2 = 1 := fun z ↦ by
    have h := hfac (zeroBits n) z
    have hadd : zeroBits n + z = z := by
      funext i
      change (false ^^ z i) = z i
      simp
    rw [hadd, dotSign_zeroBits_left] at h
    have hsq := congrArg (· ^ 2) h
    simp only [mul_pow, hsq0, hsq1, one_mul, one_pow] at hsq
    exact hsq
  let z : BitString n := fun i ↦ decide (i = ⟨0, by omega⟩)
  have hz_wt : hammingWeight z = 1 := by
    rw [hammingWeight_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ z i = true) = {⟨0, by omega⟩} := by
      ext i
      simp [z]
    rw [hfilt, Finset.card_singleton]
  have h1 := hfac (zeroBits n) z
  have h2 := hfac z (zeroBits n)
  have h3 := hfac (zeroBits n) (zeroBits n)
  have h4 := hfac z z
  have h0z : zeroBits n + z = z := by funext i; change (false ^^ z i) = z i; simp
  have hz0 : z + zeroBits n = z := by funext i; change (z i ^^ false) = z i; simp
  have h00 : zeroBits n + zeroBits n = zeroBits n := by
    funext i; change (false ^^ false) = false; rfl
  have hzz : z + z = zeroBits n := by
    funext i; change (z i ^^ z i) = false; exact Bool.xor_self _
  rw [h0z, dotSign_zeroBits_left] at h1
  rw [hz0, dotSign_zeroBits_right] at h2
  rw [h00, dotSign_zeroBits_left] at h3
  rw [hzz, dotSign_eq_neg_one_pow, dotNat_self, hz_wt, pow_one] at h4
  have hprod :
      (ρ₀ (zeroBits n) * ρ₁ z * σ z) * (ρ₀ z * ρ₁ (zeroBits n) * σ z) *
        (ρ₀ (zeroBits n) * ρ₁ (zeroBits n) * σ (zeroBits n)) *
        (ρ₀ z * ρ₁ z * σ (zeroBits n)) = -1 := by
    rw [h1, h2, h3, h4]
    norm_num
  have hprod_one :
      (ρ₀ (zeroBits n) * ρ₁ z * σ z) * (ρ₀ z * ρ₁ (zeroBits n) * σ z) *
        (ρ₀ (zeroBits n) * ρ₁ (zeroBits n) * σ (zeroBits n)) *
        (ρ₀ z * ρ₁ z * σ (zeroBits n)) = 1 := by
    calc (ρ₀ (zeroBits n) * ρ₁ z * σ z) * (ρ₀ z * ρ₁ (zeroBits n) * σ z) *
          (ρ₀ (zeroBits n) * ρ₁ (zeroBits n) * σ (zeroBits n)) *
          (ρ₀ z * ρ₁ z * σ (zeroBits n))
        = ρ₀ (zeroBits n) ^ 2 * ρ₀ z ^ 2 * ρ₁ (zeroBits n) ^ 2 * ρ₁ z ^ 2 *
          σ (zeroBits n) ^ 2 * σ z ^ 2 := by ring
      _ = 1 := by simp [hsq0, hsq1, hσ_sq]
  linarith

/-- Sharpness of `1 ≤ n` in `not_exists_factorization_sign_dot`: at `n = 0`, the constant `1`
functions trivially factor `(-1)^{x · y}`. -/
theorem exists_factorization_sign_dot_zero :
    ∃ (ρ₀ ρ₁ : BitString 0 → ℝ) (σ : BitString 0 → ℝ),
      (∀ x, |ρ₀ x| = 1) ∧ (∀ x, |ρ₁ x| = 1) ∧
      ∀ x y, ρ₀ x * ρ₁ y * σ (x + y) = dotSign ℝ x y :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun x y ↦ by simp [dotSign_eq_neg_one_pow, dotNat_eq_sum]⟩

/-! ## Section 3.3: The Quadratic Function `Q` (`2forr4.tex:93-119`) -/

/-- The quadratic function `Q(x) = ∑_{1 ≤ i < j ≤ n} x_i x_j` (`2forr4.tex:96`). -/
@[expose]
def quadForm {n : ℕ} (x : BitString n) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (x i && x j).toNat

private lemma sum_fin_trichotomy {n : ℕ} {α : Type*} [AddCommMonoid α] (i : Fin n)
    (f : Fin n → α) :
    ∑ j : Fin n, f j =
      f i + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f j) := by
  have h1 :
      ∑ j : Fin n, f j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j = i), f j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f j) := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · refine Finset.sum_congr (by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j i with h | h | h
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)) fun _ _ ↦ rfl
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with rfl | hlt
      · exact lt_irrefl _ hj2
      · exact lt_asymm hlt hj2
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_irrefl i (hj1 ▸ hj2)
  rw [h1]
  congr 2
  rw [Finset.sum_filter, Finset.sum_ite_eq']
  simp

/-- `Q(x) = C(|x|, 2)` (`2forr4.tex:99`). -/
theorem quadForm_eq_choose_two {n : ℕ} (x : BitString n) :
    quadForm x = (hammingWeight x).choose 2 := by
  have h2 : 2 * quadForm x = hammingWeight x * (hammingWeight x - 1) := by
    have hsq : hammingWeight x * hammingWeight x =
        ∑ i : Fin n, ∑ j : Fin n, (x i && x j).toNat := by
      rw [hammingWeight_eq_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      cases x i <;> cases x j <;> rfl
    have hdiag : ∑ i : Fin n, (x i && x i).toNat = hammingWeight x := by
      rw [hammingWeight_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n, (x i && x j).toNat =
          (∑ i : Fin n, (x i && x i).toNat) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
              (x i && x j).toNat) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
              (x i && x j).toNat) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ sum_fin_trichotomy i fun j ↦ (x i && x j).toNat
    have hsymm :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), (x i && x j).toNat) =
          quadForm x := by
      unfold quadForm
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Bool.and_comm]
    rw [hsplit, hdiag, hsymm] at hsq
    change hammingWeight x * hammingWeight x = hammingWeight x + quadForm x + quadForm x at hsq
    have hsub : hammingWeight x * (hammingWeight x - 1) + hammingWeight x =
        hammingWeight x * hammingWeight x := by
      cases h : hammingWeight x with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [Nat.choose_two_right]
  omega

/-- **Proposition `prop:Q-identity`** (`2forr4.tex:101-117`):
`Q(x) + Q(y) + Q(x + y) ≡ x · y + |x| |y| (mod 2)`. -/
theorem quadForm_add_mod_two {n : ℕ} (x y : BitString n) :
    (quadForm x + quadForm y + quadForm (x + y)) % 2 =
      (dotNat x y + hammingWeight x * hammingWeight y) % 2 := by
  have hz : ∀ (a b : ℕ), (a : ZMod 2) = (b : ZMod 2) → a % 2 = b % 2 := by
    intro a b h
    have h1 : a % 2 = (a : ZMod 2).val := (ZMod.val_natCast (n := 2) a).symm
    have h2 : b % 2 = (b : ZMod 2).val := (ZMod.val_natCast (n := 2) b).symm
    rw [h1, h2, h]
  apply hz
  have hcast_xor : ∀ (a b : Bool), (((a ^^ b).toNat : ℕ) : ZMod 2) =
      ((a.toNat : ℕ) : ZMod 2) + ((b.toNat : ℕ) : ZMod 2) := by
    intro a b
    cases a <;> cases b <;> decide
  have hcast_and : ∀ (a b : Bool), (((a && b).toNat : ℕ) : ZMod 2) =
      ((a.toNat : ℕ) : ZMod 2) * ((b.toNat : ℕ) : ZMod 2) := by
    intro a b
    cases a <;> cases b <;> decide
  have hpair :
      ((quadForm x + quadForm y + quadForm (x + y) : ℕ) : ZMod 2) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2) +
            ((y i).toNat : ZMod 2) * ((x j).toNat : ZMod 2)) := by
    simp only [quadForm, Nat.cast_add, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (((x i && x j).toNat : ℕ) : ZMod 2) + (((y i && y j).toNat : ℕ) : ZMod 2) +
        ((((x i ^^ y i) && (x j ^^ y j)).toNat : ℕ) : ZMod 2) = _
    rw [hcast_and, hcast_and, hcast_and, hcast_xor, hcast_xor]
    ring_nf
    have h2z : (2 : ZMod 2) = 0 := by decide
    simp [h2z]
  have hrhs :
      ((dotNat x y + hammingWeight x * hammingWeight y : ℕ) : ZMod 2) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2) +
            ((y i).toNat : ZMod 2) * ((x j).toNat : ZMod 2)) := by
    have hmul : ((hammingWeight x * hammingWeight y : ℕ) : ZMod 2) =
        ∑ i : Fin n, ∑ j : Fin n, ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2) := by
      rw [Nat.cast_mul, hammingWeight_eq_sum, hammingWeight_eq_sum, Nat.cast_sum, Nat.cast_sum,
        Finset.sum_mul_sum]
    have hdot : ((dotNat x y : ℕ) : ZMod 2) =
        ∑ i : Fin n, ((x i).toNat : ZMod 2) * ((y i).toNat : ZMod 2) := by
      rw [dotNat_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ hcast_and (x i) (y i)
    have hswap :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2)) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          ((y i).toNat : ZMod 2) * ((x j).toNat : ZMod 2) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have htri :
        (∑ i : Fin n, ∑ j : Fin n, ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2)) =
          (∑ i : Fin n, ((x i).toNat : ZMod 2) * ((y i).toNat : ZMod 2)) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
              ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2)) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
              ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦
        sum_fin_trichotomy i fun j ↦ ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2)
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, ((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2)) =
          (∑ i : Fin n, ((x i).toNat : ZMod 2) * ((y i).toNat : ZMod 2)) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
              (((x i).toNat : ZMod 2) * ((y j).toNat : ZMod 2) +
                ((y i).toNat : ZMod 2) * ((x j).toNat : ZMod 2))) := by
      rw [htri, hswap, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
    rw [Nat.cast_add, hdot, hmul, hsplit, ← add_assoc]
    have hchar2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
    rw [hchar2, zero_add]
  exact hpair.trans hrhs.symm

/-- Sign form of Proposition `prop:Q-identity`:
`(-1)^{Q(x) + Q(y) + Q(x+y)} = (-1)^{x · y} (-1)^{|x| |y|}`. -/
theorem neg_one_pow_quadForm_add {n : ℕ} (x y : BitString n) :
    (-1 : ℝ) ^ (quadForm x + quadForm y + quadForm (x + y)) =
      dotSign ℝ x y * (-1 : ℝ) ^ (hammingWeight x * hammingWeight y) := by
  have hmod := quadForm_add_mod_two x y
  rw [dotSign_eq_neg_one_pow, ← pow_add]
  have heq : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
    intro a b hab
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul]
    norm_num [hab]
  exact heq _ _ hmod

/-! ## Section 3.4: Bent Lemmas (`Lemma:OddBent` and `Lemma:EvenBent`) -/

/-- The odd-weight quadratic function `σ_odd(x) = √2 (-1)^{Q(x)}` for `|x|` odd, else `0`
(`2forr4.tex:132-136`). -/
@[expose]
noncomputable def sigmaOdd {n : ℕ} (x : BitString n) : ℝ :=
  if Odd (hammingWeight x) then Real.sqrt 2 * (-1 : ℝ) ^ quadForm x else 0

/-- The even-weight quadratic function `σ_even(x) = √2 (-1)^{Q(x)}` for `|x|` even, else `0`
(`2forr4.tex:174`). -/
@[expose]
noncomputable def sigmaEven {n : ℕ} (x : BitString n) : ℝ :=
  if Even (hammingWeight x) then Real.sqrt 2 * (-1 : ℝ) ^ quadForm x else 0

private lemma neg_one_pow_choose_two_mod_four (k : ℕ) :
    (if Odd k then (-1 : ℝ) ^ k.choose 2 else 0) = Real.sin (Real.pi / 2 * (k : ℝ)) ∧
    (if Even k then (-1 : ℝ) ^ k.choose 2 else 0) = Real.cos (Real.pi / 2 * (k : ℝ)) := by
  have hperiod : ∀ m : ℕ,
      (if Odd (m + 4) then (-1 : ℝ) ^ (m + 4).choose 2 else 0) =
        (if Odd m then (-1 : ℝ) ^ m.choose 2 else 0) ∧
      (if Even (m + 4) then (-1 : ℝ) ^ (m + 4).choose 2 else 0) =
        (if Even m then (-1 : ℝ) ^ m.choose 2 else 0) := by
    intro m
    have hodd : Odd (m + 4) ↔ Odd m := by
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    have heven : Even (m + 4) ↔ Even m := by
      rw [Nat.even_iff, Nat.even_iff]
      omega
    have hch : (m + 4).choose 2 % 2 = m.choose 2 % 2 := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      have h1 : (m + 4) * (m + 4 - 1) = m * (m - 1) + 4 * (2 * m + 3) := by
        cases m with
        | zero => norm_num
        | succ r => simp; ring
      rw [h1]
      omega
    have hpow : (-1 : ℝ) ^ (m + 4).choose 2 = (-1 : ℝ) ^ m.choose 2 := by
      rw [← Nat.div_add_mod ((m + 4).choose 2) 2, ← Nat.div_add_mod (m.choose 2) 2,
        pow_add, pow_add, pow_mul, pow_mul]
      norm_num [hch]
    constructor
    · simp only [hodd, hpow]
    · simp only [heven, hpow]
  have htrig : ∀ m : ℕ,
      Real.sin (Real.pi / 2 * ((m + 4 : ℕ) : ℝ)) = Real.sin (Real.pi / 2 * (m : ℝ)) ∧
      Real.cos (Real.pi / 2 * ((m + 4 : ℕ) : ℝ)) = Real.cos (Real.pi / 2 * (m : ℝ)) := by
    intro m
    have heq : Real.pi / 2 * ((m + 4 : ℕ) : ℝ) = Real.pi / 2 * (m : ℝ) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add_two_pi, Real.cos_add_two_pi]
    exact ⟨rfl, rfl⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Real.sin_zero, Real.cos_zero]
    | 1 => simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
    | 2 =>
      have h2 : Real.pi / 2 * (2 : ℝ) = Real.pi := by ring
      simp [h2, Real.sin_pi, Real.cos_pi]
    | 3 =>
      have h3 : Real.pi / 2 * ((3 : ℕ) : ℝ) = Real.pi / 2 + Real.pi := by norm_num; ring
      have hodd3 : Odd 3 := ⟨1, rfl⟩
      have heven3 : ¬Even 3 := by decide
      rw [h3, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [hodd3, heven3]
    | m + 4 =>
      have hm := ih m (by omega)
      exact ⟨(hperiod m).1.trans (hm.1.trans (htrig m).1.symm),
        (hperiod m).2.trans (hm.2.trans (htrig m).2.symm)⟩

/-- Core complex Hadamard transform identity used in both `Lemma:OddBent` and `Lemma:EvenBent`
(`2forr4.tex:145-150`, `182-187`). -/
private theorem hadamardTransform_exp_i_pi_div_two {n : ℕ} (x : BitString n) :
    hadamardTransform (fun y : BitString n ↦
        Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))) x =
      Complex.exp (Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ))) := by
  have h1 :
      ∑ y : BitString n,
          dotSign ℂ x y * Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ)) =
        ∏ j : Fin n, (1 + (-1 : ℂ) ^ (x j).toNat * Complex.I) := by
    have hexp_prod : ∀ y : BitString n,
        dotSign ℂ x y * Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ)) =
          ∏ j : Fin n, ((-1 : ℂ) ^ (x j && y j).toNat *
            Complex.exp (Complex.I * (Real.pi / 2) * ((y j).toNat : ℂ))) := by
      intro y
      rw [dotSign_eq_prod, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      rw [hammingWeight_eq_sum, Nat.cast_sum, Finset.mul_sum]
    calc ∑ y : BitString n,
          dotSign ℂ x y * Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))
        = ∑ y : BitString n, ∏ j : Fin n,
            ((-1 : ℂ) ^ (x j && y j).toNat *
              Complex.exp (Complex.I * (Real.pi / 2) * ((y j).toNat : ℂ))) :=
          Finset.sum_congr rfl fun y _ ↦ hexp_prod y
      _ = ∏ j : Fin n, ∑ b : Bool,
            ((-1 : ℂ) ^ (x j && b).toNat *
              Complex.exp (Complex.I * (Real.pi / 2) * (b.toNat : ℂ))) := by
          rw [Fintype.prod_sum]
      _ = ∏ j : Fin n, (1 + (-1 : ℂ) ^ (x j).toNat * Complex.I) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_bool, add_comm]
          have hepi : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
            rw [mul_comm, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
            simp
          simp [hepi]
  have hcos4 : Complex.cos (Real.pi / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
    push_cast
    rfl
  have hsin4 : Complex.sin (Real.pi / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
    push_cast
    rfl
  have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2)
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 := by ring
      _ = 2 / 2 := by rw [h2]
      _ = 1 := by norm_num
  have hplus : (1 : ℂ) + Complex.I =
      (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, hcos4, hsin4]
    calc (1 : ℂ) + Complex.I
        = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) +
            (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by rw [hsq]; ring
      _ = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) := by
          ring
  have hminus : (1 : ℂ) - Complex.I =
      (Real.sqrt 2 : ℂ) * Complex.exp (-(Complex.I * (Real.pi / 4))) := by
    rw [show -(Complex.I * (Real.pi / 4)) = (-(Real.pi / 4) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hcos4, hsin4]
    calc (1 : ℂ) - Complex.I
        = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) -
            (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by rw [hsq]; ring
      _ = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2 + -((Real.sqrt 2 : ℂ) / 2) * Complex.I) := by
          ring
  have hfactor :
      ∏ j : Fin n, (1 + (-1 : ℂ) ^ (x j).toNat * Complex.I) =
        ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ))) := by
    have hsqrt_pow : (Real.sqrt 2 : ℂ) ^ n = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      congr 1
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
        pow_mul, Real.sq_sqrt (by norm_num)]
    have hterm : ∀ j : Fin n,
        (1 + (-1 : ℂ) ^ (x j).toNat * Complex.I) =
          (Real.sqrt 2 : ℂ) *
            Complex.exp (Complex.I * (Real.pi / 4) * (1 - 2 * ((x j).toNat : ℂ))) := by
      intro j
      cases hxj : x j
      · simpa using hplus
      · have harg :
            Complex.I * (Real.pi / 4) * (1 - 2 * (1 : ℂ)) = -(Complex.I * (Real.pi / 4)) := by
          ring
        rw [show (true : Bool).toNat = 1 from rfl, Nat.cast_one, harg]
        simpa [sub_eq_add_neg] using hminus
    calc ∏ j : Fin n, (1 + (-1 : ℂ) ^ (x j).toNat * Complex.I)
        = ∏ j : Fin n, ((Real.sqrt 2 : ℂ) *
            Complex.exp (Complex.I * (Real.pi / 4) * (1 - 2 * ((x j).toNat : ℂ)))) :=
          Finset.prod_congr rfl fun j _ ↦ hterm j
      _ = (Real.sqrt 2 : ℂ) ^ n *
            Complex.exp (∑ j : Fin n, Complex.I * (Real.pi / 4) * (1 - 2 * ((x j).toNat : ℂ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Complex.exp_sum]
      _ = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ))) := by
          rw [hsqrt_pow]
          congr 2
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hammingWeight_eq_sum,
            Nat.cast_sum]
  rw [hadamardTransform_apply, h1, hfactor, ← mul_assoc]
  have hcancel : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) =
      1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
      Complex.ofReal_one]
  rw [hcancel, one_mul]

/-- **Lemma `Lemma:OddBent`** (`2forr4.tex:139-152`):
`σ̂_odd(x) = √2 sin((π / 4)(n - 2|x|))`. -/
theorem hadamardTransformReal_sigmaOdd {n : ℕ} (x : BitString n) :
    hadamardTransformReal sigmaOdd x =
      Real.sqrt 2 * Real.sin (Real.pi / 4 * ((n : ℝ) - 2 * (hammingWeight x : ℝ))) := by
  have hσ : ∀ y : BitString n,
      sigmaOdd y = Real.sqrt 2 *
        (Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))).im := by
    intro y
    rw [sigmaOdd, quadForm_eq_choose_two]
    have hmul :
        (if Odd (hammingWeight y) then Real.sqrt 2 * (-1 : ℝ) ^ (hammingWeight y).choose 2
          else 0) =
        Real.sqrt 2 *
          (if Odd (hammingWeight y) then (-1 : ℝ) ^ (hammingWeight y).choose 2 else 0) := by
      split_ifs <;> ring
    rw [hmul, (neg_one_pow_choose_two_mod_four (hammingWeight y)).1]
    have him : (Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))).im =
        Real.sin (Real.pi / 2 * (hammingWeight y : ℝ)) := by
      rw [show Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ) =
        (((Real.pi / 2 * (hammingWeight y : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    rw [him]
  have hre : hadamardTransformReal sigmaOdd x =
      Real.sqrt 2 * (hadamardTransform (fun y : BitString n ↦
        Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))) x).im := by
    simp only [hadamardTransformReal_apply, hadamardTransform_apply, hσ]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.im_sum]
    rw [← mul_assoc, mul_comm (Real.sqrt 2), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hd : dotSign ℂ x y = ((dotSign ℝ x y : ℝ) : ℂ) := by
      simp [dotSign_eq_neg_one_pow]
    rw [hd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hre, hadamardTransform_exp_i_pi_div_two]
  have him :
      (Complex.exp (Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ)))).im =
      Real.sin (Real.pi / 4 * ((n : ℝ) - 2 * (hammingWeight x : ℝ))) := by
    rw [show Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ)) =
      (((Real.pi / 4 * ((n : ℝ) - 2 * (hammingWeight x : ℝ))) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  rw [him]

/-- **Lemma `Lemma:EvenBent`** (`2forr4.tex:176-189`):
`σ̂_even(x) = √2 cos((π / 4)(n - 2|x|))`. -/
theorem hadamardTransformReal_sigmaEven {n : ℕ} (x : BitString n) :
    hadamardTransformReal sigmaEven x =
      Real.sqrt 2 * Real.cos (Real.pi / 4 * ((n : ℝ) - 2 * (hammingWeight x : ℝ))) := by
  have hσ : ∀ y : BitString n,
      sigmaEven y = Real.sqrt 2 *
        (Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))).re := by
    intro y
    rw [sigmaEven, quadForm_eq_choose_two]
    have hmul :
        (if Even (hammingWeight y) then Real.sqrt 2 * (-1 : ℝ) ^ (hammingWeight y).choose 2
          else 0) =
        Real.sqrt 2 *
          (if Even (hammingWeight y) then (-1 : ℝ) ^ (hammingWeight y).choose 2 else 0) := by
      split_ifs <;> ring
    rw [hmul, (neg_one_pow_choose_two_mod_four (hammingWeight y)).2]
    have hre' : (Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))).re =
        Real.cos (Real.pi / 2 * (hammingWeight y : ℝ)) := by
      rw [show Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ) =
        (((Real.pi / 2 * (hammingWeight y : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [hre']
  have hre : hadamardTransformReal sigmaEven x =
      Real.sqrt 2 * (hadamardTransform (fun y : BitString n ↦
        Complex.exp (Complex.I * (Real.pi / 2) * (hammingWeight y : ℂ))) x).re := by
    simp only [hadamardTransformReal_apply, hadamardTransform_apply, hσ]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    rw [← mul_assoc, mul_comm (Real.sqrt 2), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hd : dotSign ℂ x y = ((dotSign ℝ x y : ℝ) : ℂ) := by
      simp [dotSign_eq_neg_one_pow]
    rw [hd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hre, hadamardTransform_exp_i_pi_div_two]
  have hre' :
      (Complex.exp (Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ)))).re =
      Real.cos (Real.pi / 4 * ((n : ℝ) - 2 * (hammingWeight x : ℝ))) := by
    rw [show Complex.I * (Real.pi / 4) * ((n : ℂ) - 2 * (hammingWeight x : ℂ)) =
      (((Real.pi / 4 * ((n : ℝ) - 2 * (hammingWeight x : ℝ))) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre']

private lemma sqrt_two_mul_sin_cos_odd_int (m : ℤ) (hm : Odd m) :
    (Real.sqrt 2 * Real.sin (Real.pi / 4 * (m : ℝ)) =
      if m % 8 = 1 ∨ m % 8 = 3 then 1 else -1) ∧
    (Real.sqrt 2 * Real.cos (Real.pi / 4 * (m : ℝ)) =
      if m % 8 = 1 ∨ m % 8 = 7 then 1 else -1) := by
  have hdiv : m = 8 * (m / 8) + m % 8 := (Int.mul_ediv_add_emod m 8).symm
  have hshift : Real.pi / 4 * (m : ℝ) = Real.pi / 4 * ((m % 8 : ℤ) : ℝ) +
      ((m / 8 : ℤ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hdiv]
    push_cast
    ring
  rw [hshift, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hrem_odd : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k, rfl⟩ := hm
    omega
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  rcases hrem_odd with h | h | h | h
  · rw [h]
    simp only [Int.cast_one, mul_one, true_or, ↓reduceIte, Real.sin_pi_div_four,
      Real.cos_pi_div_four, hsq, and_self]
  · rw [h]
    have h3 : Real.pi / 4 * ((3 : ℤ) : ℝ) = Real.pi - Real.pi / 4 := by norm_num; ring
    rw [h3, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    constructor <;> simp [hsq]
  · rw [h]
    have h5 : Real.pi / 4 * ((5 : ℤ) : ℝ) = Real.pi / 4 + Real.pi := by norm_num; ring
    rw [h5, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    constructor <;> simp [hsq]
  · rw [h]
    have h7 : Real.pi / 4 * ((7 : ℤ) : ℝ) = 2 * Real.pi - Real.pi / 4 := by norm_num; ring
    rw [h7, Real.sin_two_pi_sub, Real.cos_two_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    constructor <;> simp [hsq]

/-- Bentness of `σ_odd` for odd `n` (`Lemma:OddBent`, `2forr4.tex:140`). -/
theorem abs_hadamardTransformReal_sigmaOdd_of_odd {n : ℕ} (hn : Odd n) (x : BitString n) :
    |hadamardTransformReal sigmaOdd x| = 1 := by
  rw [hadamardTransformReal_sigmaOdd]
  have hm : Odd ((n : ℤ) - 2 * (hammingWeight x : ℤ)) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨(k : ℤ) - (hammingWeight x : ℤ), by push_cast; ring⟩
  have hval := (sqrt_two_mul_sin_cos_odd_int ((n : ℤ) - 2 * (hammingWeight x : ℤ)) hm).1
  have hcast : ((n : ℝ) - 2 * (hammingWeight x : ℝ)) =
      (((n : ℤ) - 2 * (hammingWeight x : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, hval]
  split_ifs <;> norm_num

/-- Bentness of `σ_even` for odd `n` (`Lemma:EvenBent`, `2forr4.tex:177`). -/
theorem abs_hadamardTransformReal_sigmaEven_of_odd {n : ℕ} (hn : Odd n) (x : BitString n) :
    |hadamardTransformReal sigmaEven x| = 1 := by
  rw [hadamardTransformReal_sigmaEven]
  have hm : Odd ((n : ℤ) - 2 * (hammingWeight x : ℤ)) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨(k : ℤ) - (hammingWeight x : ℤ), by push_cast; ring⟩
  have hval := (sqrt_two_mul_sin_cos_odd_int ((n : ℤ) - 2 * (hammingWeight x : ℤ)) hm).2
  have hcast : ((n : ℝ) - 2 * (hammingWeight x : ℝ)) =
      (((n : ℤ) - 2 * (hammingWeight x : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, hval]
  split_ifs <;> norm_num

/-- Exact modular arithmetic test for `σ̂_odd(x) = 1` when `n` is odd. -/
theorem hadamardTransformReal_sigmaOdd_eq_one_iff {n : ℕ} (hn : Odd n) (x : BitString n) :
    hadamardTransformReal sigmaOdd x = 1 ↔
      (n + 6 * hammingWeight x) % 8 = 1 ∨ (n + 6 * hammingWeight x) % 8 = 3 := by
  rw [hadamardTransformReal_sigmaOdd]
  have hm : Odd ((n : ℤ) - 2 * (hammingWeight x : ℤ)) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨(k : ℤ) - (hammingWeight x : ℤ), by push_cast; ring⟩
  have hval := (sqrt_two_mul_sin_cos_odd_int ((n : ℤ) - 2 * (hammingWeight x : ℤ)) hm).1
  have hcast : ((n : ℝ) - 2 * (hammingWeight x : ℝ)) =
      (((n : ℤ) - 2 * (hammingWeight x : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, hval]
  have hmod : ((n : ℤ) - 2 * (hammingWeight x : ℤ)) % 8 =
      (((n + 6 * hammingWeight x) % 8 : ℕ) : ℤ) := by
    have heq : ((n : ℤ) - 2 * (hammingWeight x : ℤ)) =
        ((n + 6 * hammingWeight x : ℕ) : ℤ) + 8 * (-((hammingWeight x : ℤ))) := by
      push_cast; ring
    rw [heq, Int.add_mul_emod_self_left, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, Int.natCast_emod]
  rw [hmod]
  constructor
  · intro h
    split_ifs at h with hc
    · rcases hc with hc | hc <;> [left; right] <;> exact_mod_cast hc
    · norm_num at h
  · intro h
    have hc : (((n + 6 * hammingWeight x) % 8 : ℕ) : ℤ) = 1 ∨
        (((n + 6 * hammingWeight x) % 8 : ℕ) : ℤ) = 3 := by
      rcases h with h | h <;> [left; right] <;> exact_mod_cast h
    simp only [hc, ↓reduceIte]

/-- Exact modular arithmetic test for `σ̂_even(x) = 1` when `n` is odd. -/
theorem hadamardTransformReal_sigmaEven_eq_one_iff {n : ℕ} (hn : Odd n) (x : BitString n) :
    hadamardTransformReal sigmaEven x = 1 ↔
      (n + 6 * hammingWeight x) % 8 = 1 ∨ (n + 6 * hammingWeight x) % 8 = 7 := by
  rw [hadamardTransformReal_sigmaEven]
  have hm : Odd ((n : ℤ) - 2 * (hammingWeight x : ℤ)) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨(k : ℤ) - (hammingWeight x : ℤ), by push_cast; ring⟩
  have hval := (sqrt_two_mul_sin_cos_odd_int ((n : ℤ) - 2 * (hammingWeight x : ℤ)) hm).2
  have hcast : ((n : ℝ) - 2 * (hammingWeight x : ℝ)) =
      (((n : ℤ) - 2 * (hammingWeight x : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, hval]
  have hmod : ((n : ℤ) - 2 * (hammingWeight x : ℤ)) % 8 =
      (((n + 6 * hammingWeight x) % 8 : ℕ) : ℤ) := by
    have heq : ((n : ℤ) - 2 * (hammingWeight x : ℤ)) =
        ((n + 6 * hammingWeight x : ℕ) : ℤ) + 8 * (-((hammingWeight x : ℤ))) := by
      push_cast; ring
    rw [heq, Int.add_mul_emod_self_left, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, Int.natCast_emod]
  rw [hmod]
  constructor
  · intro h
    split_ifs at h with hc
    · rcases hc with hc | hc <;> [left; right] <;> exact_mod_cast hc
    · norm_num at h
  · intro h
    have hc : (((n + 6 * hammingWeight x) % 8 : ℕ) : ℤ) = 1 ∨
        (((n + 6 * hammingWeight x) % 8 : ℕ) : ℤ) = 7 := by
      rcases h with h | h <;> [left; right] <;> exact_mod_cast h
    simp only [hc, ↓reduceIte]

/-! ## Semantic API Projection Lemmas -/

theorem mem_bentAcceptSet_iff {n : ℕ} (T : Finset (BitString n)) (bx : BitString (n + 1)) :
    bx ∈ bentAcceptSet T ↔ if bx 0 = false then Fin.tail bx ∈ T else Fin.tail bx ∉ T := by
  simp [bentAcceptSet]

theorem pairDiagPhase_apply {n : ℕ} (a b : BitString n → ℝ) (bx : BitString (n + 1)) :
    pairDiagPhase a b bx = if bx 0 = false then (a (Fin.tail bx) : ℂ) else (b (Fin.tail bx) : ℂ) :=
  rfl

theorem quadForm_eq_sum {n : ℕ} (x : BitString n) :
    quadForm x = ∑ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (x i && x j).toNat := rfl

theorem sigmaOdd_apply {n : ℕ} (x : BitString n) :
    sigmaOdd x = if Odd (hammingWeight x) then Real.sqrt 2 * (-1 : ℝ) ^ quadForm x else 0 := rfl

theorem sigmaEven_apply {n : ℕ} (x : BitString n) :
    sigmaEven x = if Even (hammingWeight x) then Real.sqrt 2 * (-1 : ℝ) ^ quadForm x else 0 := rfl

end Papers.arxiv_2604_15248
