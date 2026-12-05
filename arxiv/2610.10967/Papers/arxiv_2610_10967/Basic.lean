module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Cellular Automata: Local Rules, Symmetries, and Periodic Realizations

Formalizes Section 2.1 of Zhu and Richard (`arXiv:2610.10967`): the binary alphabet `{0, 1}`,
Wolfram local rules indexed by `Fin 256` (including the explicit lookup table for ECA 74), the
complementary and mirror symmetries partitioning the 256 rules into 88 equivalence clusters,
and finite periodic realizations `R_n` on `n ≥ 4` cells with periodic boundary conditions.

## Main declarations

- `Papers.«arxiv-2610.10967».LocalRule`: Local transition rule `Bool × Bool × Bool → Bool`.
- `Papers.«arxiv-2610.10967».wolframRule`, `Papers.«arxiv-2610.10967».localRuleEquivFin256`,
  `Papers.«arxiv-2610.10967».card_localRule`: Wolfram's encoding of `r : Fin 256` and proof
  that there are exactly `256` local rules.
- `Papers.«arxiv-2610.10967».wolframRule_74_table`: Explicit 8-triple evaluation of ECA 74.
- `Papers.«arxiv-2610.10967».complementRule`, `Papers.«arxiv-2610.10967».mirrorRule`:
  Complementary and mirror symmetries of local rules.
- `Papers.«arxiv-2610.10967».clusterRep`, `Papers.«arxiv-2610.10967».card_clusterReps`:
  Minimal cluster representatives and proof that there are exactly `88` clusters.
- `Papers.«arxiv-2610.10967».State`, `Papers.«arxiv-2610.10967».globalRule`:
  Finite periodic realization `R_n : State n → State n` with periodic boundary conditions.
- `Papers.«arxiv-2610.10967».globalRule_shiftState`,
  `Papers.«arxiv-2610.10967».globalRule_mirrorRule_revState`,
  `Papers.«arxiv-2610.10967».globalRule_complementRule_compState`: Equivariance under cyclic
  shift, spatial reversal, and bitwise complementation.

## Source correspondence

- `ECA.tex`, Section 2.1 (`\label{fig:eca_rule74_local}`,
  `\label{fig_LiP}`, equations for `[R_n u](j)` on interior and boundary sites `j ∈ {1, ..., n}`).
-/

public section

namespace Papers.arxiv_2610_10967

/-- A local rule of an elementary cellular automaton on the binary alphabet `{0, 1}`, mapping a
left-center-right neighborhood triple `(u(j-1), u(j), u(j+1))` to the next state at site `j`. -/
abbrev LocalRule := Bool × Bool × Bool → Bool

/-- Binary encoding `(l, c, r) ↦ 4 l + 2 c + r ∈ Fin 8` of a 3-cell neighborhood triple. -/
@[expose] def tripleIndex (t : Bool × Bool × Bool) : Fin 8 :=
  ⟨(if t.1 then 4 else 0) + (if t.2.1 then 2 else 0) + (if t.2.2 then 1 else 0), by
    cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide⟩

lemma tripleIndex_def (t : Bool × Bool × Bool) :
    tripleIndex t =
      ⟨(if t.1 then 4 else 0) + (if t.2.1 then 2 else 0) + (if t.2.2 then 1 else 0), by
        cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide⟩ :=
  rfl

@[simp]
lemma tripleIndex_val (l c r : Bool) :
    (tripleIndex (l, c, r)).val =
      (if l then 4 else 0) + (if c then 2 else 0) + (if r then 1 else 0) :=
  rfl

/-- Wolfram's local rule indexed by `w : Fin 256`, whose `(4 l + 2 c + r)`-th binary digit gives
the output on `(l, c, r)`. -/
@[expose] def wolframRule (w : Fin 256) : LocalRule :=
  fun t ↦ ((w.val >>> (tripleIndex t).val) &&& 1) == 1

lemma wolframRule_def (w : Fin 256) :
    wolframRule w = fun t ↦ ((w.val >>> (tripleIndex t).val) &&& 1) == 1 :=
  rfl

@[simp]
lemma wolframRule_apply (w : Fin 256) (t : Bool × Bool × Bool) :
    wolframRule w t = (((w.val >>> (tripleIndex t).val) &&& 1) == 1) :=
  rfl

/-- Verification of all eight neighborhood transitions of ECA 74 (`01001010_2`). -/
theorem wolframRule_74_table :
    wolframRule 74 (true, true, true) = false ∧
    wolframRule 74 (true, true, false) = true ∧
    wolframRule 74 (true, false, true) = false ∧
    wolframRule 74 (true, false, false) = false ∧
    wolframRule 74 (false, true, true) = true ∧
    wolframRule 74 (false, true, false) = false ∧
    wolframRule 74 (false, false, true) = true ∧
    wolframRule 74 (false, false, false) = false := by
  decide

/-- Complementary local rule `R^c(l, c, r) = ¬ R(¬l, ¬c, ¬r)`. -/
@[expose] def complementRule (R : LocalRule) : LocalRule :=
  fun t ↦ !(R (!t.1, !t.2.1, !t.2.2))

lemma complementRule_def (R : LocalRule) :
    complementRule R = fun t ↦ !(R (!t.1, !t.2.1, !t.2.2)) :=
  rfl

@[simp]
lemma complementRule_apply (R : LocalRule) (l c r : Bool) :
    complementRule R (l, c, r) = !(R (!l, !c, !r)) :=
  rfl

@[simp]
lemma complementRule_complementRule (R : LocalRule) :
    complementRule (complementRule R) = R := by
  ext ⟨l, c, r⟩
  simp

/-- Mirrored (left-right reflected) local rule `R^m(l, c, r) = R(r, c, l)`. -/
@[expose] def mirrorRule (R : LocalRule) : LocalRule :=
  fun t ↦ R (t.2.2, t.2.1, t.1)

lemma mirrorRule_def (R : LocalRule) :
    mirrorRule R = fun t ↦ R (t.2.2, t.2.1, t.1) :=
  rfl

@[simp]
lemma mirrorRule_apply (R : LocalRule) (l c r : Bool) :
    mirrorRule R (l, c, r) = R (r, c, l) :=
  rfl

@[simp]
lemma mirrorRule_mirrorRule (R : LocalRule) :
    mirrorRule (mirrorRule R) = R := by
  ext ⟨l, c, r⟩
  simp

lemma complementRule_mirrorRule (R : LocalRule) :
    complementRule (mirrorRule R) = mirrorRule (complementRule R) := by
  ext ⟨l, c, r⟩
  simp

/-- Raw 8-bit integer value of a local rule `R : LocalRule`. -/
@[expose] def ruleCode (R : LocalRule) : ℕ :=
  (if R (false, false, false) then 1 else 0) +
  (if R (false, false, true) then 2 else 0) +
  (if R (false, true, false) then 4 else 0) +
  (if R (false, true, true) then 8 else 0) +
  (if R (true, false, false) then 16 else 0) +
  (if R (true, false, true) then 32 else 0) +
  (if R (true, true, false) then 64 else 0) +
  (if R (true, true, true) then 128 else 0)

lemma ruleCode_lt (R : LocalRule) : ruleCode R < 256 := by
  unfold ruleCode
  split_ifs <;> omega

/-- Rule index in `Fin 256` corresponding to a local rule `R : LocalRule`. -/
@[expose] def ruleNumber (R : LocalRule) : Fin 256 :=
  ⟨ruleCode R, ruleCode_lt R⟩

lemma ruleNumber_def (R : LocalRule) :
    ruleNumber R = ⟨ruleCode R, ruleCode_lt R⟩ :=
  rfl

private lemma ruleCode_nat_eq (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    ruleCode (fun t ↦ (((a + 16 * b) >>> (tripleIndex t).val) &&& 1) == 1) = a + 16 * b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma eq_of_fin256_grid {f g : ℕ → ℕ}
    (h : ∀ a b : ℕ, a < 16 → b < 16 → f (a + 16 * b) = g (a + 16 * b)) (w : Fin 256) :
    f w.val = g w.val := by
  have hw := w.isLt
  have ha : w.val % 16 < 16 := Nat.mod_lt _ (by omega)
  have hb : w.val / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have heq : w.val % 16 + 16 * (w.val / 16) = w.val := Nat.mod_add_div w.val 16
  rw [← heq]
  exact h (w.val % 16) (w.val / 16) ha hb

private lemma prop_of_fin256_grid {P : ℕ → Prop}
    (h : ∀ a b : ℕ, a < 16 → b < 16 → P (a + 16 * b)) (w : Fin 256) :
    P w.val := by
  have hw := w.isLt
  have ha : w.val % 16 < 16 := Nat.mod_lt _ (by omega)
  have hb : w.val / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have heq : w.val % 16 + 16 * (w.val / 16) = w.val := Nat.mod_add_div w.val 16
  rw [← heq]
  exact h (w.val % 16) (w.val / 16) ha hb

@[simp]
lemma ruleNumber_wolframRule (w : Fin 256) :
    ruleNumber (wolframRule w) = w :=
  Fin.ext (@eq_of_fin256_grid
    (fun n ↦ ruleCode (fun t ↦ ((n >>> (tripleIndex t).val) &&& 1) == 1))
    (fun n ↦ n) ruleCode_nat_eq w)

private lemma bit_ruleCode (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0) + (if b7 then 128 else 0)) >>> i.val) &&& 1 == 1) =
      [b0, b1, b2, b3, b4, b5, b6, b7][i.val] := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 i
  decide

@[simp]
lemma wolframRule_ruleNumber (R : LocalRule) :
    wolframRule (ruleNumber R) = R := by
  ext ⟨l, c, r⟩
  have h := bit_ruleCode
    (R (false, false, false)) (R (false, false, true))
    (R (false, true, false)) (R (false, true, true))
    (R (true, false, false)) (R (true, false, true))
    (R (true, true, false)) (R (true, true, true)) (tripleIndex (l, c, r))
  cases l <;> cases c <;> cases r <;> simpa [wolframRule_apply, ruleNumber_def, ruleCode] using h

/-- Equivalence between Wolfram indices `Fin 256` and all local ECA rules `LocalRule`. -/
@[expose] def localRuleEquivFin256 : Fin 256 ≃ LocalRule where
  toFun := wolframRule
  invFun := ruleNumber
  left_inv := ruleNumber_wolframRule
  right_inv := wolframRule_ruleNumber

@[simp]
lemma localRuleEquivFin256_apply (w : Fin 256) :
    localRuleEquivFin256 w = wolframRule w :=
  rfl

@[simp]
lemma localRuleEquivFin256_symm_apply (R : LocalRule) :
    localRuleEquivFin256.symm R = ruleNumber R :=
  rfl

/-- There exist exactly `256` elementary cellular automata local rules. -/
theorem card_localRule : Fintype.card LocalRule = 256 := by
  rw [← Fintype.card_congr localRuleEquivFin256, Fintype.card_fin]

/-- Wolfram index of the complementary rule `R^c`. -/
@[expose] def complementRuleIdx (w : Fin 256) : Fin 256 :=
  ruleNumber (complementRule (wolframRule w))

lemma complementRuleIdx_def (w : Fin 256) :
    complementRuleIdx w = ruleNumber (complementRule (wolframRule w)) :=
  rfl

@[simp]
lemma wolframRule_complementRuleIdx (w : Fin 256) :
    wolframRule (complementRuleIdx w) = complementRule (wolframRule w) :=
  wolframRule_ruleNumber _

/-- Wolfram index of the mirrored rule `R^m`. -/
@[expose] def mirrorRuleIdx (w : Fin 256) : Fin 256 :=
  ruleNumber (mirrorRule (wolframRule w))

lemma mirrorRuleIdx_def (w : Fin 256) :
    mirrorRuleIdx w = ruleNumber (mirrorRule (wolframRule w)) :=
  rfl

@[simp]
lemma wolframRule_mirrorRuleIdx (w : Fin 256) :
    wolframRule (mirrorRuleIdx w) = mirrorRule (wolframRule w) :=
  wolframRule_ruleNumber _

/-- Minimal decimal index representative of the symmetry cluster of `w : Fin 256`. -/
@[expose] def clusterRep (w : Fin 256) : Fin 256 :=
  min (min w (complementRuleIdx w))
    (min (mirrorRuleIdx w) (complementRuleIdx (mirrorRuleIdx w)))

lemma clusterRep_def (w : Fin 256) :
    clusterRep w =
      min (min w (complementRuleIdx w))
        (min (mirrorRuleIdx w) (complementRuleIdx (mirrorRuleIdx w))) :=
  rfl

/-- `clusterRep w` is minimal among all four members of the symmetry cluster of `w`. -/
theorem clusterRep_le (w : Fin 256) :
    clusterRep w ≤ w ∧ clusterRep w ≤ complementRuleIdx w ∧
    clusterRep w ≤ mirrorRuleIdx w ∧ clusterRep w ≤ complementRuleIdx (mirrorRuleIdx w) := by
  simp only [clusterRep_def, min_le_iff, le_refl, true_or, or_true, and_self]

/-- Symmetry equivalence on Wolfram indices generated by complementation and mirroring. -/
@[expose] def RuleEquiv (w₁ w₂ : Fin 256) : Prop :=
  w₂ = w₁ ∨ w₂ = complementRuleIdx w₁ ∨ w₂ = mirrorRuleIdx w₁ ∨
    w₂ = complementRuleIdx (mirrorRuleIdx w₁)

lemma ruleEquiv_def (w₁ w₂ : Fin 256) :
    RuleEquiv w₁ w₂ =
      (w₂ = w₁ ∨ w₂ = complementRuleIdx w₁ ∨ w₂ = mirrorRuleIdx w₁ ∨
        w₂ = complementRuleIdx (mirrorRuleIdx w₁)) :=
  rfl

instance instDecidableRuleEquiv (w₁ w₂ : Fin 256) : Decidable (RuleEquiv w₁ w₂) := by
  unfold RuleEquiv
  infer_instance

private def compNat (n : ℕ) : ℕ :=
  ruleCode (complementRule fun t ↦ ((n >>> (tripleIndex t).val) &&& 1) == 1)

private def mirNat (n : ℕ) : ℕ :=
  ruleCode (mirrorRule fun t ↦ ((n >>> (tripleIndex t).val) &&& 1) == 1)

private def repNat (n : ℕ) : ℕ :=
  min (min n (compNat n)) (min (mirNat n) (compNat (mirNat n)))

private lemma clusterRep_val (w : Fin 256) : (clusterRep w).val = repNat w.val := rfl

private lemma repNat_compNat (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    repNat (compNat (a + 16 * b)) = repNat (a + 16 * b) := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma repNat_mirNat (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    repNat (mirNat (a + 16 * b)) = repNat (a + 16 * b) := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma repNat_mem (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    repNat (a + 16 * b) = a + 16 * b ∨ repNat (a + 16 * b) = compNat (a + 16 * b) ∨
      repNat (a + 16 * b) = mirNat (a + 16 * b) ∨
      repNat (a + 16 * b) = compNat (mirNat (a + 16 * b)) := by
  interval_cases a <;> interval_cases b <;> decide

private lemma repNat_symm (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    a + 16 * b = repNat (a + 16 * b) ∨ a + 16 * b = compNat (repNat (a + 16 * b)) ∨
      a + 16 * b = mirNat (repNat (a + 16 * b)) ∨
      a + 16 * b = compNat (mirNat (repNat (a + 16 * b))) := by
  interval_cases a <;> interval_cases b <;> decide

theorem clusterRep_complementRuleIdx (w : Fin 256) :
    clusterRep (complementRuleIdx w) = clusterRep w :=
  Fin.ext (@eq_of_fin256_grid (fun n ↦ repNat (compNat n)) repNat repNat_compNat w)

theorem clusterRep_mirrorRuleIdx (w : Fin 256) :
    clusterRep (mirrorRuleIdx w) = clusterRep w :=
  Fin.ext (@eq_of_fin256_grid (fun n ↦ repNat (mirNat n)) repNat repNat_mirNat w)

theorem ruleEquiv_clusterRep (w : Fin 256) : RuleEquiv w (clusterRep w) := by
  simp only [RuleEquiv, Fin.ext_iff, clusterRep_val]
  exact @prop_of_fin256_grid
    (fun n ↦ repNat n = n ∨ repNat n = compNat n ∨ repNat n = mirNat n ∨
      repNat n = compNat (mirNat n)) repNat_mem w

theorem ruleEquiv_clusterRep_symm (w : Fin 256) : RuleEquiv (clusterRep w) w := by
  simp only [RuleEquiv, Fin.ext_iff, clusterRep_val]
  exact @prop_of_fin256_grid
    (fun n ↦ n = repNat n ∨ n = compNat (repNat n) ∨ n = mirNat (repNat n) ∨
      n = compNat (mirNat (repNat n))) repNat_symm w

private lemma repNat_compose_step (a b : ℕ) (ha : a < 16) (hb : b < 16) (k : ℕ)
    (hk : k = repNat (a + 16 * b) ∨ k = compNat (repNat (a + 16 * b)) ∨
          k = mirNat (repNat (a + 16 * b)) ∨ k = compNat (mirNat (repNat (a + 16 * b)))) :
    let n := a + 16 * b
    k = n ∨ k = compNat n ∨ k = mirNat n ∨ k = compNat (mirNat n) := by
  rcases hk with rfl | rfl | rfl | rfl <;>
    (interval_cases a <;> interval_cases b <;> decide)

theorem clusterRep_eq_iff_ruleEquiv (w₁ w₂ : Fin 256) :
    clusterRep w₁ = clusterRep w₂ ↔ RuleEquiv w₁ w₂ := by
  constructor
  · intro h
    have h2 : RuleEquiv (clusterRep w₂) w₂ := ruleEquiv_clusterRep_symm w₂
    rw [← h] at h2
    have hw := w₁.isLt
    have ha : w₁.val % 16 < 16 := Nat.mod_lt _ (by omega)
    have hb : w₁.val / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
    have heq : w₁.val % 16 + 16 * (w₁.val / 16) = w₁.val := Nat.mod_add_div w₁.val 16
    simp only [RuleEquiv, Fin.ext_iff, clusterRep_val] at h2 ⊢
    change w₂.val = repNat w₁.val ∨ w₂.val = compNat (repNat w₁.val) ∨
      w₂.val = mirNat (repNat w₁.val) ∨ w₂.val = compNat (mirNat (repNat w₁.val)) at h2
    change w₂.val = w₁.val ∨ w₂.val = compNat w₁.val ∨
      w₂.val = mirNat w₁.val ∨ w₂.val = compNat (mirNat w₁.val)
    rw [← heq] at h2 ⊢
    exact repNat_compose_step (w₁.val % 16) (w₁.val / 16) ha hb w₂.val h2
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · rfl
    · exact (clusterRep_complementRuleIdx w₁).symm
    · exact (clusterRep_mirrorRuleIdx w₁).symm
    · rw [clusterRep_complementRuleIdx, clusterRep_mirrorRuleIdx]

theorem equivalence_ruleEquiv : Equivalence RuleEquiv where
  refl _ := Or.inl rfl
  symm {a b} h :=
    (clusterRep_eq_iff_ruleEquiv b a).mp ((clusterRep_eq_iff_ruleEquiv a b).mpr h).symm
  trans {a b c} hab hbc :=
    (clusterRep_eq_iff_ruleEquiv a c).mp
      (((clusterRep_eq_iff_ruleEquiv a b).mpr hab).trans
        ((clusterRep_eq_iff_ruleEquiv b c).mpr hbc))

/-- Finite set of canonical minimal cluster representatives among the 256 ECA rules. -/
@[expose] def clusterReps : Finset (Fin 256) :=
  Finset.univ.filter fun w ↦ clusterRep w = w

lemma clusterReps_def :
    clusterReps = Finset.univ.filter fun w ↦ clusterRep w = w :=
  rfl

/-- Partition of the 256 elementary cellular automata into 88 equivalence clusters under
complementary and mirror symmetries. -/
theorem card_clusterReps : clusterReps.card = 88 := by
  have h :
      clusterReps.card =
        ((List.finRange 256).filter fun w ↦ decide (clusterRep w = w)).length := by
    simp [clusterReps, Finset.card, Finset.filter, Finset.univ, Fintype.elems]
  rw [h]
  rfl

/-- The state space `𝒜^𝒩` of a finite periodic realization on `n` cells (`Fin n → Bool`). -/
abbrev State (n : ℕ) := Fin n → Bool

theorem card_state (n : ℕ) : Fintype.card (State n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Left periodic neighbor `(j - 1) mod n` on the discrete circle `Fin n`. -/
@[expose] def leftNeighbor {n : ℕ} [NeZero n] (j : Fin n) : Fin n :=
  ⟨(j.val + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

lemma leftNeighbor_def {n : ℕ} [NeZero n] (j : Fin n) :
    leftNeighbor j = ⟨(j.val + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :=
  rfl

/-- Right periodic neighbor `(j + 1) mod n` on the discrete circle `Fin n`. -/
@[expose] def rightNeighbor {n : ℕ} [NeZero n] (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

lemma rightNeighbor_def {n : ℕ} [NeZero n] (j : Fin n) :
    rightNeighbor j = ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :=
  rfl

@[simp]
lemma rightNeighbor_leftNeighbor {n : ℕ} [NeZero n] (j : Fin n) :
    rightNeighbor (leftNeighbor j) = j := by
  ext
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hjlt := j.isLt
  simp only [rightNeighbor, leftNeighbor, Nat.mod_add_mod]
  have h1 : j.val + n - 1 + 1 = j.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]

@[simp]
lemma leftNeighbor_rightNeighbor {n : ℕ} [NeZero n] (j : Fin n) :
    leftNeighbor (rightNeighbor j) = j := by
  ext
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hjlt := j.isLt
  simp only [leftNeighbor, rightNeighbor]
  have hsub : (j.val + 1) % n + n - 1 = (j.val + 1) % n + (n - 1) := by omega
  rw [hsub, Nat.mod_add_mod]
  have h1 : j.val + 1 + (n - 1) = j.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]

/-- Global rule `R_n : 𝒜^𝒩 → 𝒜^𝒩` of a finite periodic realization on `n` cells. -/
@[expose] def globalRule {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) : State n :=
  fun j ↦ R (u (leftNeighbor j), u j, u (rightNeighbor j))

lemma globalRule_def {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) :
    globalRule R u = fun j ↦ R (u (leftNeighbor j), u j, u (rightNeighbor j)) :=
  rfl

@[simp]
lemma globalRule_apply {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) (j : Fin n) :
    globalRule R u j = R (u (leftNeighbor j), u j, u (rightNeighbor j)) :=
  rfl

/-- Interior evaluation formula `[R_n u](j) = R(u(j - 1), u(j), u(j + 1))` for `0 < j < n - 1`. -/
theorem globalRule_interior {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) (j : Fin n)
    (hj0 : 0 < j.val) (hjn : j.val + 1 < n) :
    globalRule R u j =
      R (u ⟨j.val - 1, (by omega : j.val - 1 < n)⟩, u j, u ⟨j.val + 1, hjn⟩) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hl : leftNeighbor j = ⟨j.val - 1, (by omega : j.val - 1 < n)⟩ := by
    ext
    simp only [leftNeighbor]
    have h1 : j.val + n - 1 = (j.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hr : rightNeighbor j = ⟨j.val + 1, hjn⟩ := by
    ext
    simp only [rightNeighbor, Nat.mod_eq_of_lt hjn]
  simp [hl, hr]

/-- Left periodic boundary condition `[R_n u](1) = R(u(n), u(1), u(2))` (in 0-based `Fin n`). -/
theorem globalRule_boundary_left {n : ℕ} (hn : 4 ≤ n) (R : LocalRule) (u : State n) :
    have : NeZero n := ⟨by omega⟩
    globalRule R u ⟨0, (by omega : 0 < n)⟩ =
      R (u ⟨n - 1, (by omega : n - 1 < n)⟩, u ⟨0, (by omega : 0 < n)⟩,
        u ⟨1, (by omega : 1 < n)⟩) := by
  have : NeZero n := ⟨by omega⟩
  have hl : leftNeighbor (⟨0, (by omega : 0 < n)⟩ : Fin n) = ⟨n - 1, (by omega : n - 1 < n)⟩ := by
    ext
    simp only [leftNeighbor, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hr : rightNeighbor (⟨0, (by omega : 0 < n)⟩ : Fin n) = ⟨1, (by omega : 1 < n)⟩ := by
    ext
    simp only [rightNeighbor, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [globalRule_apply, hl, hr]

/-- Right periodic boundary condition `[R_n u](n) = R(u(n-1), u(n), u(1))` (in 0-based `Fin n`). -/
theorem globalRule_boundary_right {n : ℕ} (hn : 4 ≤ n) (R : LocalRule) (u : State n) :
    have : NeZero n := ⟨by omega⟩
    globalRule R u ⟨n - 1, (by omega : n - 1 < n)⟩ =
      R (u ⟨n - 2, (by omega : n - 2 < n)⟩, u ⟨n - 1, (by omega : n - 1 < n)⟩,
        u ⟨0, (by omega : 0 < n)⟩) := by
  have : NeZero n := ⟨by omega⟩
  have hl :
      leftNeighbor (⟨n - 1, (by omega : n - 1 < n)⟩ : Fin n) = ⟨n - 2, (by omega : n - 2 < n)⟩ := by
    ext
    simp only [leftNeighbor]
    have h1 : n - 1 + n - 1 = (n - 2) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hr :
      rightNeighbor (⟨n - 1, (by omega : n - 1 < n)⟩ : Fin n) = ⟨0, (by omega : 0 < n)⟩ := by
    ext
    simp only [rightNeighbor]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, Nat.mod_self]
  simp only [globalRule_apply, hl, hr]

/-- Cyclic left shift `(σ u)(j) = u(j + 1 mod n)` on `State n`. -/
@[expose] def shiftState {n : ℕ} [NeZero n] (u : State n) : State n :=
  fun j ↦ u (rightNeighbor j)

lemma shiftState_def {n : ℕ} [NeZero n] (u : State n) :
    shiftState u = fun j ↦ u (rightNeighbor j) :=
  rfl

@[simp]
lemma shiftState_apply {n : ℕ} [NeZero n] (u : State n) (j : Fin n) :
    shiftState u j = u (rightNeighbor j) :=
  rfl

/-- Spatial reflection index `j ↦ -j mod n` on `Fin n`. -/
@[expose] def revIndex {n : ℕ} [NeZero n] (j : Fin n) : Fin n :=
  ⟨(n - j.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

lemma revIndex_def {n : ℕ} [NeZero n] (j : Fin n) :
    revIndex j = ⟨(n - j.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :=
  rfl

@[simp]
lemma revIndex_revIndex {n : ℕ} [NeZero n] (j : Fin n) :
    revIndex (revIndex j) = j := by
  ext
  have hjlt := j.isLt
  simp only [revIndex]
  by_cases hj : j.val = 0
  · simp [hj]
  · have hmod : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h2 : n - (n - j.val) = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt hjlt]

lemma revIndex_leftNeighbor {n : ℕ} [NeZero n] (j : Fin n) :
    revIndex (leftNeighbor j) = rightNeighbor (revIndex j) := by
  ext
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hjlt := j.isLt
  simp only [revIndex, leftNeighbor, rightNeighbor]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hn2 : 1 < n := by omega
    by_cases hj : j.val = 0
    · simp only [hj, zero_add, tsub_zero, Nat.mod_self]
      have hm1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1]
      have hm2 : (n - (n - 1)) % n = 1 := by
        have h : n - (n - 1) = 1 := by omega
        rw [h, Nat.mod_eq_of_lt hn2]
      have hm3 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt hn2
      rw [hm2, hm3]
    · by_cases hj_one : j.val = 1
      · simp only [hj_one]
        have hl1 : (1 + n - 1) % n = 0 := by
          have h : 1 + n - 1 = n := by omega
          rw [h, Nat.mod_self]
        have hr1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega : n - 1 < n)
        have hr2 : (n - 1 + 1) % n = 0 := by
          have h : n - 1 + 1 = n := by omega
          rw [h, Nat.mod_self]
        rw [hl1, tsub_zero, Nat.mod_self, hr1, hr2]
      · have hj1 : (j.val + n - 1) % n = j.val - 1 := by
          have h : j.val + n - 1 = (j.val - 1) + n := by omega
          rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < n)]
        have hmod1 : (n - (j.val - 1)) % n = n - j.val + 1 := by
          have h : n - (j.val - 1) = n - j.val + 1 := by omega
          rw [h, Nat.mod_eq_of_lt (by omega : n - j.val + 1 < n)]
        have hmod2 : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega : n - j.val < n)
        have hmod3 : (n - j.val + 1) % n = n - j.val + 1 :=
          Nat.mod_eq_of_lt (by omega : n - j.val + 1 < n)
        rw [hj1, hmod1, hmod2, hmod3]

lemma revIndex_rightNeighbor {n : ℕ} [NeZero n] (j : Fin n) :
    revIndex (rightNeighbor j) = leftNeighbor (revIndex j) := by
  have h := revIndex_leftNeighbor (rightNeighbor j)
  rw [leftNeighbor_rightNeighbor] at h
  rw [h, leftNeighbor_rightNeighbor]

/-- Spatial reflection `(ρ u)(j) = u(-j mod n)` on `State n`. -/
@[expose] def revState {n : ℕ} [NeZero n] (u : State n) : State n :=
  fun j ↦ u (revIndex j)

lemma revState_def {n : ℕ} [NeZero n] (u : State n) :
    revState u = fun j ↦ u (revIndex j) :=
  rfl

@[simp]
lemma revState_apply {n : ℕ} [NeZero n] (u : State n) (j : Fin n) :
    revState u j = u (revIndex j) :=
  rfl

@[simp]
lemma revState_revState {n : ℕ} [NeZero n] (u : State n) :
    revState (revState u) = u := by
  ext j
  simp

/-- Bitwise complement `(κ u)(j) = ¬ u(j)` on `State n`. -/
@[expose] def compState {n : ℕ} (u : State n) : State n :=
  fun j ↦ !(u j)

lemma compState_def {n : ℕ} (u : State n) :
    compState u = fun j ↦ !(u j) :=
  rfl

@[simp]
lemma compState_apply {n : ℕ} (u : State n) (j : Fin n) :
    compState u j = !(u j) :=
  rfl

@[simp]
lemma compState_compState {n : ℕ} (u : State n) :
    compState (compState u) = u := by
  ext j
  simp

/-- Shift equivariance of finite periodic realizations: `R_n (σ u) = σ (R_n u)`. -/
theorem globalRule_shiftState {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) :
    globalRule R (shiftState u) = shiftState (globalRule R u) := by
  ext j
  simp

/-- Mirror symmetry equivariance: `(R^m)_n (ρ u) = ρ (R_n u)`. -/
theorem globalRule_mirrorRule_revState {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) :
    globalRule (mirrorRule R) (revState u) = revState (globalRule R u) := by
  ext j
  simp [revIndex_leftNeighbor, revIndex_rightNeighbor]

/-- Complement symmetry equivariance: `(R^c)_n (κ u) = κ (R_n u)`. -/
theorem globalRule_complementRule_compState {n : ℕ} [NeZero n] (R : LocalRule) (u : State n) :
    globalRule (complementRule R) (compState u) = compState (globalRule R u) := by
  ext j
  simp

end Papers.arxiv_2610_10967
