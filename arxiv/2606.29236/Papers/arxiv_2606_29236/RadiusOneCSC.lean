module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29236.RadiusOneCode
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Section 2 (Part 2): LFSR Permutation, Radius-One CSC, and Short-Cycle Estimate

This module formalizes the linear-feedback shift register `lfsrStep` ($T$) and its inverse
`lfsrStepInv` ($T^{-1}$), Lemma 2.3 (`lem:T-permutation`), the state-cycle decomposition and
radius-one covering sequence code `radiusOneCSC` ($\mathcal{F}_m$), Proposition 2.4
(`prop:radius-one-CSC`), and Lemma 2.5 (`lem:short-cycles`) of Hoang Ta and Van Khu Vu,
*Near-Optimal Covering Sequences* (`arXiv:2606.29236`).

## Main declarations

* `lfsrStep`, `lfsrStepInv`, `lfsrPerm`, `bijective_lfsrStep` (Lemma 2.3, `lem:T-permutation`).
* `lfsrOut`, `lfsrPerm_pow_apply`, `lfsrOut_recurrence`, `lfsrOut_lfsrPerm_pow`.
* `StateCycle`, `cycleFinset`, `cycleBase`, `cycleLen`, `radiusOneCSC`.
* `cyclicTuples_radiusOneCSC`, `isIndexedCSC_radiusOneCSC`, `totalCyclicLength_radiusOneCSC`
  (Proposition 2.4, `prop:radius-one-CSC`).
* `card_fix_lfsrPerm_pow_le`, `short_cycles_total_length_le`, `short_cycles_total_length_lt`,
  `numComponents_radiusOneCSC_le` (Lemma 2.5, `lem:short-cycles`).
* `totalCyclicLength_radiusOneCSC_lower` (lower bound in `eq:Qm-bounds`).
-/

public section

namespace Papers.arxiv_2606_29236

open Finset Function InformationTheory TauCeti

/-! ### LFSR state-transition map and Lemma 2.3 (`lem:T-permutation`) -/

section LFSRPerm

/-- The state-transition map $T : \mathbb{Z}_q^k \to \mathbb{Z}_q^k$ (`eq:transition`). -/
noncomputable def lfsrStep (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) : Fin (kParam q m) → ZMod q :=
  fun j ↦
    if hj : j.1 + 1 < kParam q m then u ⟨j.1 + 1, hj⟩
    else -∑ i : Fin (kParam q m), lfsrCoeffs q m hq hm i * u i

/-- Explicit inverse $T^{-1} : \mathbb{Z}_q^k \to \mathbb{Z}_q^k$ of `lfsrStep`. -/
noncomputable def lfsrStepInv (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (v : Fin (kParam q m) → ZMod q) : Fin (kParam q m) → ZMod q :=
  fun j ↦
    if hj : j.1 = 0 then
      -v ⟨kParam q m - 1, by have := two_le_kParam hq hm; omega⟩ -
        ∑ i : Fin (kParam q m - 1),
          lfsrCoeffs q m hq hm ⟨i.1 + 1, by have := two_le_kParam hq hm; omega⟩ *
            v ⟨i.1, by omega⟩
    else v ⟨j.1 - 1, by omega⟩

private lemma sum_fin_split_zero {k : ℕ} (hk : 1 ≤ k) {R : Type*} [AddCommMonoid R]
    (f : Fin k → R) :
    ∑ i : Fin k, f i = f ⟨0, hk⟩ + ∑ i : Fin (k - 1), f ⟨i.1 + 1, by omega⟩ := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Fin.sum_univ_succ]
    congr 1

private lemma lfsrStepInv_lfsrStep (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) :
    lfsrStepInv q m hq hm (lfsrStep q m hq hm u) = u := by
  have hk2 : 2 ≤ kParam q m := two_le_kParam hq hm
  funext j
  by_cases hj : j.1 = 0
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0, lfsrStepInv, dite_eq_left rfl]
    have hlast : ¬ (kParam q m - 1 + 1 < kParam q m) := by omega
    have hstep_last :
        lfsrStep q m hq hm u ⟨kParam q m - 1, by omega⟩ =
          -∑ i : Fin (kParam q m), lfsrCoeffs q m hq hm i * u i := by
      rw [lfsrStep, dite_eq_right hlast]
    have hstep_tail : ∀ i : Fin (kParam q m - 1),
        lfsrStep q m hq hm u ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩ := by
      intro i
      rw [lfsrStep, dite_eq_left (by dsimp; omega)]
    rw [hstep_last]
    simp_rw [hstep_tail]
    rw [sum_fin_split_zero (by omega), lfsrCoeffs_zero q m hq hm, one_mul]
    ring
  · rw [lfsrStepInv, dite_eq_right hj, lfsrStep, dite_eq_left (by dsimp; omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)

private lemma lfsrStep_lfsrStepInv (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (v : Fin (kParam q m) → ZMod q) :
    lfsrStep q m hq hm (lfsrStepInv q m hq hm v) = v := by
  have hk2 : 2 ≤ kParam q m := two_le_kParam hq hm
  funext j
  by_cases hj : j.1 + 1 < kParam q m
  · rw [lfsrStep, dite_eq_left hj, lfsrStepInv, dite_eq_right (by dsimp; omega)]
    exact congrArg v (Fin.ext rfl)
  · have hjlast : j = ⟨kParam q m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hjlast, lfsrStep, dite_eq_right (by dsimp; omega)]
    rw [sum_fin_split_zero (by omega), lfsrCoeffs_zero q m hq hm, one_mul]
    have hinv0 :
        lfsrStepInv q m hq hm v ⟨0, by omega⟩ =
          -v ⟨kParam q m - 1, by omega⟩ -
            ∑ i : Fin (kParam q m - 1),
              lfsrCoeffs q m hq hm ⟨i.1 + 1, by omega⟩ * v ⟨i.1, by omega⟩ := by
      rw [lfsrStepInv, dite_eq_left rfl]
    have hinv_succ : ∀ i : Fin (kParam q m - 1),
        lfsrStepInv q m hq hm v ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩ := by
      intro i
      rw [lfsrStepInv, dite_eq_right (by dsimp; omega)]
      exact congrArg v (Fin.ext rfl)
    rw [hinv0]
    simp_rw [hinv_succ]
    ring

/-- The LFSR transition map as a permutation `Equiv.Perm (Fin k → ZMod q)` (Lemma 2.3). -/
noncomputable def lfsrPerm (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Equiv.Perm (Fin (kParam q m) → ZMod q) where
  toFun := lfsrStep q m hq hm
  invFun := lfsrStepInv q m hq hm
  left_inv := lfsrStepInv_lfsrStep q m hq hm
  right_inv := lfsrStep_lfsrStepInv q m hq hm

/-- Evaluation of `lfsrPerm` equals `lfsrStep`. -/
@[simp]
theorem lfsrPerm_apply (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) :
    lfsrPerm q m hq hm u = lfsrStep q m hq hm u := by
  rfl

/-- Lemma 2.3 (`lem:T-permutation`): the transition map $T$ is a bijection on $\mathbb{Z}_q^k$. -/
theorem bijective_lfsrStep (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Function.Bijective (lfsrStep q m hq hm) :=
  (lfsrPerm q m hq hm).bijective

end LFSRPerm

/-! ### State-output identity and linear recurrence (`eq:state-output`, `eq:global-recurrence`) -/

section StateOutput

/-- The output stream $x_t(u) = (T^t u)_0$ emanating from state $u \in \mathbb{Z}_q^k$. -/
noncomputable def lfsrOut (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) (t : ℕ) : ZMod q :=
  ((lfsrPerm q m hq hm ^ t) u) ⟨0, by have := two_le_kParam hq hm; omega⟩

/-- Equation (`eq:phase-shift-output`): $x_t(T^d u) = x_{t + d}(u)$. -/
theorem lfsrOut_lfsrPerm_pow (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) (d t : ℕ) :
    lfsrOut q m hq hm ((lfsrPerm q m hq hm ^ d) u) t = lfsrOut q m hq hm u (t + d) := by
  rw [lfsrOut, lfsrOut, ← Equiv.Perm.mul_apply, ← pow_add]

/-- Equation (`eq:state-output`): $(T^t u)_j = x_{t + j}(u)$ for every $t \ge 0$ and
$0 \le j < k$. -/
theorem lfsrPerm_pow_apply (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) (t : ℕ) (j : Fin (kParam q m)) :
    ((lfsrPerm q m hq hm ^ t) u) j = lfsrOut q m hq hm u (t + j.1) := by
  rcases j with ⟨j, hj⟩
  induction j generalizing t with
  | zero =>
    simp [lfsrOut]
  | succ j ih =>
    have hstep : ((lfsrPerm q m hq hm ^ (t + 1)) u) ⟨j, by omega⟩ =
        ((lfsrPerm q m hq hm ^ t) u) ⟨j + 1, hj⟩ := by
      rw [pow_succ', Equiv.Perm.mul_apply, lfsrPerm_apply, lfsrStep, dite_eq_left hj]
    rw [← hstep, ih (t + 1) (by omega)]
    congr 1
    dsimp
    omega

/-- Equation (`eq:global-recurrence`): $x_{t+k}(u) + \sum_{j=0}^{k-1} a_j x_{t+j}(u) = 0$. -/
theorem lfsrOut_recurrence (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) (t : ℕ) :
    lfsrOut q m hq hm u (t + kParam q m) +
      ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * lfsrOut q m hq hm u (t + j.1) = 0 := by
  have hk2 : 2 ≤ kParam q m := two_le_kParam hq hm
  have hlast :
      lfsrOut q m hq hm u (t + kParam q m) =
        ((lfsrPerm q m hq hm ^ (t + 1)) u) ⟨kParam q m - 1, by omega⟩ := by
    rw [lfsrPerm_pow_apply]
    congr 1
    dsimp
    omega
  rw [hlast, pow_succ', Equiv.Perm.mul_apply, lfsrPerm_apply, lfsrStep,
    dite_eq_right (by dsimp; omega)]
  simp_rw [lfsrPerm_pow_apply]
  ring

end StateOutput

/-! ### State-cycle decomposition and Proposition 2.4 (`prop:radius-one-CSC`) -/

section StateCycles

/-- Equivalence relation `SameCycle` as a `Setoid` for an arbitrary permutation `T`. -/
def sameCycleSetoid {α : Type*} (T : Equiv.Perm α) : Setoid α where
  r := T.SameCycle
  iseqv := ⟨fun _ ↦ Equiv.Perm.SameCycle.refl _ _,
    fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The finite type of directed state cycles of the LFSR permutation $T$ on $\mathbb{Z}_q^k$. -/
abbrev StateCycle (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) : Type :=
  Quotient (sameCycleSetoid (lfsrPerm q m hq hm))

/-- `StateCycle` is a finite type when `2 ≤ q` (via `ZMod q`). -/
noncomputable instance instFintypeStateCycle (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Fintype (StateCycle q m hq hm) := by
  classical
  exact Quotient.fintype (sameCycleSetoid (lfsrPerm q m hq hm))

/-- Decidable equality on `StateCycle`. -/
noncomputable instance instDecidableEqStateCycle (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    DecidableEq (StateCycle q m hq hm) :=
  Classical.decEq _

/-- Chosen fixed base state $u_\gamma \in \gamma$ for each state cycle $\gamma$. -/
noncomputable def cycleBase {q m : ℕ} {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) : Fin (kParam q m) → ZMod q :=
  Quotient.out γ

/-- The quotient class of `cycleBase γ` is `γ`. -/
theorem mk_cycleBase {q m : ℕ} {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) :
    (Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) (cycleBase γ) :
      StateCycle q m hq hm) = γ :=
  Quotient.out_eq γ

/-- The finset of states lying on a state cycle $\gamma$. -/
noncomputable def cycleFinset {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) : Finset (Fin (kParam q m) → ZMod q) := by
  classical
  exact Finset.univ.filter fun u ↦ (lfsrPerm q m hq hm).SameCycle (cycleBase γ) u

/-- Membership in `cycleFinset γ`. -/
theorem mem_cycleFinset_iff {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    {γ : StateCycle q m hq hm} {u : Fin (kParam q m) → ZMod q} :
    u ∈ cycleFinset γ ↔ (lfsrPerm q m hq hm).SameCycle (cycleBase γ) u := by
  classical
  simp [cycleFinset]

/-- The length $\ell = |\gamma|$ of a state cycle $\gamma$. -/
noncomputable def cycleLen {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) : ℕ :=
  (cycleFinset γ).card

private lemma iterate_perm_eq_pow {α : Type*} (T : Equiv.Perm α) (n : ℕ) (u : α) :
    (T : α → α)^[n] u = (T ^ n) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]

private lemma perm_minimalPeriod_pos {α : Type*} [Finite α] (T : Equiv.Perm α) (u : α) :
    0 < Function.minimalPeriod (T : α → α) u := by
  have hord : 0 < orderOf T := orderOf_pos T
  have hper : Function.IsPeriodicPt (T : α → α) (orderOf T) u := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_perm_eq_pow, pow_orderOf_eq_one]
    rfl
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf T, hord, hper⟩

private lemma perm_pow_minimalPeriod {α : Type*} (T : Equiv.Perm α) (u : α) :
    (T ^ Function.minimalPeriod (T : α → α) u) u = u := by
  rw [← iterate_perm_eq_pow]
  exact Function.iterate_minimalPeriod

private lemma perm_zpow_eq_pow_mod {α : Type*} [Finite α] (T : Equiv.Perm α) (u : α) (z : ℤ) :
    (T ^ z) u = (T ^ (z % (Function.minimalPeriod (T : α → α) u : ℤ)).toNat) u := by
  set p := Function.minimalPeriod (T : α → α) u
  have hp : 0 < p := perm_minimalPeriod_pos T u
  have hper_zpow : ∀ n : ℤ, (T ^ ((p : ℤ) * n)) u = u := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hmul : (p : ℤ) * ((k : ℤ) + 1) = (p : ℤ) + (p : ℤ) * (k : ℤ) := by ring
      rw [hmul, zpow_add, Equiv.Perm.mul_apply, ih, zpow_natCast, perm_pow_minimalPeriod]
    | pred k ih =>
      have hmul : (p : ℤ) * (-(k : ℤ) - 1) + (p : ℤ) = (p : ℤ) * (-(k : ℤ)) := by ring
      have h1 : (T ^ (p : ℤ)) ((T ^ ((p : ℤ) * (-(k : ℤ) - 1))) u) = u := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, hmul, ih]
      have h2 : (T ^ (p : ℤ)) u = u := by rw [zpow_natCast, perm_pow_minimalPeriod]
      exact (T ^ (p : ℤ)).injective (h1.trans h2.symm)
  have hdiv : z = (p : ℤ) * (z / (p : ℤ)) + z % (p : ℤ) := (Int.mul_ediv_add_emod z p).symm
  have hnonneg : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by omega)
  have htoNat : ((z % (p : ℤ)).toNat : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hnonneg
  conv_lhs => rw [hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hper_zpow, ← htoNat, zpow_natCast]

private lemma perm_pow_inj_lt_minimalPeriod {α : Type*} (T : Equiv.Perm α) (u : α)
    {d₁ d₂ : ℕ} (hd₁ : d₁ < Function.minimalPeriod (T : α → α) u)
    (hd₂ : d₂ < Function.minimalPeriod (T : α → α) u) (heq : (T ^ d₁) u = (T ^ d₂) u) :
    d₁ = d₂ := by
  by_contra hne
  wlog hlt : d₁ < d₂ generalizing d₁ d₂
  · exact this hd₂ hd₁ heq.symm (Ne.symm hne) (by omega)
  have hdiff_pos : 0 < d₂ - d₁ := by omega
  have hdiff_lt : d₂ - d₁ < Function.minimalPeriod (T : α → α) u := by omega
  have hfixed : (T ^ (d₂ - d₁)) u = u := by
    apply (T ^ d₁).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact heq.symm
  have hper : Function.IsPeriodicPt (T : α → α) (d₂ - d₁) u := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_perm_eq_pow]
    exact hfixed
  have hle : Function.minimalPeriod (T : α → α) u ≤ d₂ - d₁ :=
    hper.minimalPeriod_le hdiff_pos
  omega

private lemma cycleLen_eq_minimalPeriod {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) :
    cycleLen γ = Function.minimalPeriod (lfsrPerm q m hq hm : _ → _) (cycleBase γ) := by
  set T := lfsrPerm q m hq hm
  set u := cycleBase γ
  set p := Function.minimalPeriod (T : _ → _) u
  have hp : 0 < p := perm_minimalPeriod_pos T u
  rw [cycleLen]
  symm
  rw [← Finset.card_fin p]
  refine Finset.card_bij (fun (d : Fin p) _ ↦ (T ^ d.1) u)
    (fun d _ ↦ mem_cycleFinset_iff.mpr ⟨(d.1 : ℤ), by rw [zpow_natCast]⟩)
    (fun d₁ _ d₂ _ heq ↦ Fin.ext (perm_pow_inj_lt_minimalPeriod T u d₁.2 d₂.2 heq))
    (fun v hv ↦ ?_)
  obtain ⟨z, hz⟩ := mem_cycleFinset_iff.mp hv
  have hlt : (z % (p : ℤ)).toNat < p := by
    have h1 : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by omega)
    have h2 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by omega)
    omega
  refine ⟨⟨(z % (p : ℤ)).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
  rw [← hz]
  exact (perm_zpow_eq_pow_mod T u z).symm

/-- Every state cycle has positive length `0 < cycleLen γ`. -/
theorem cycleLen_pos {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) : 0 < cycleLen γ := by
  rw [cycleLen_eq_minimalPeriod]
  exact perm_minimalPeriod_pos (lfsrPerm q m hq hm) (cycleBase γ)

/-- Advancing any state $u \in \gamma$ by `cycleLen γ` steps returns $u$. -/
theorem lfsrPerm_pow_cycleLen {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) {u : Fin (kParam q m) → ZMod q} (hu : u ∈ cycleFinset γ) :
    (lfsrPerm q m hq hm ^ cycleLen γ) u = u := by
  obtain ⟨z, rfl⟩ := mem_cycleFinset_iff.mp hu
  rw [cycleLen_eq_minimalPeriod, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
    add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, perm_pow_minimalPeriod]

/-- Every state $u \in \gamma$ is of the form $T^d(u_\gamma)$ for some
$d < \mathrm{cycleLen}(\gamma)$. -/
theorem exists_phase_of_mem_cycleFinset {q m : ℕ} [NeZero q] {hq : 2 ≤ q} {hm : q + 1 ≤ m}
    (γ : StateCycle q m hq hm) {u : Fin (kParam q m) → ZMod q} (hu : u ∈ cycleFinset γ) :
    ∃ d : Fin (cycleLen γ), (lfsrPerm q m hq hm ^ d.1) (cycleBase γ) = u := by
  obtain ⟨z, hz⟩ := mem_cycleFinset_iff.mp hu
  set p := Function.minimalPeriod (lfsrPerm q m hq hm : _ → _) (cycleBase γ)
  have hp : 0 < p := perm_minimalPeriod_pos (lfsrPerm q m hq hm) (cycleBase γ)
  have hlt : (z % (p : ℤ)).toNat < cycleLen γ := by
    rw [cycleLen_eq_minimalPeriod]
    have h1 : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by omega)
    have h2 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by omega)
    omega
  refine ⟨⟨(z % (p : ℤ)).toNat, hlt⟩, ?_⟩
  rw [← hz]
  exact (perm_zpow_eq_pow_mod (lfsrPerm q m hq hm) (cycleBase γ) z).symm

/-- The cyclic output sequence $A_\gamma = (x_0(u_\gamma), \ldots, x_{\ell - 1}(u_\gamma))$
associated with state cycle $\gamma$ (`eq:output-cycle`). -/
noncomputable def radiusOneCSC (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    StateCycle q m hq hm → List (ZMod q) :=
  fun γ ↦ List.ofFn fun t : Fin (cycleLen γ) ↦ lfsrOut q m hq hm (cycleBase γ) t.1

/-- The length of `radiusOneCSC q m hq hm γ` equals `cycleLen γ`. -/
@[simp]
theorem length_radiusOneCSC (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (γ : StateCycle q m hq hm) :
    (radiusOneCSC q m hq hm γ).length = cycleLen γ := by
  simp [radiusOneCSC]

/-- Every member of `radiusOneCSC` is nonempty. -/
theorem radiusOneCSC_ne_nil (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (γ : StateCycle q m hq hm) :
    radiusOneCSC q m hq hm γ ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_radiusOneCSC]; exact cycleLen_pos γ)

private lemma cyclicTuple_radiusOneCSC_eq (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (γ : StateCycle q m hq hm) (d : Fin (radiusOneCSC q m hq hm γ).length) :
    InformationTheory.cyclicTuple (radiusOneCSC q m hq hm γ) m d =
      fun j : Fin m ↦ lfsrOut q m hq hm ((lfsrPerm q m hq hm ^ d.1) (cycleBase γ)) j.1 := by
  funext j
  rw [InformationTheory.cyclicTuple_apply, lfsrOut_lfsrPerm_pow]
  have hget : (radiusOneCSC q m hq hm γ)[(d.1 + j.1) % (radiusOneCSC q m hq hm γ).length]'(
      Nat.mod_lt _ (Nat.zero_lt_of_lt d.2)) =
      lfsrOut q m hq hm (cycleBase γ) ((d.1 + j.1) % cycleLen γ) := by
    simp [radiusOneCSC]
  rw [hget]
  have hper : ∀ t : ℕ, lfsrOut q m hq hm (cycleBase γ) (t % cycleLen γ) =
      lfsrOut q m hq hm (cycleBase γ) t := by
    intro t
    have hdiv := Nat.div_add_mod t (cycleLen γ)
    have hpow_mul : ∀ a : ℕ,
        (lfsrPerm q m hq hm ^ (cycleLen γ * a)) (cycleBase γ) = cycleBase γ := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
          lfsrPerm_pow_cycleLen γ (mem_cycleFinset_iff.mpr (Equiv.Perm.SameCycle.refl _ _)), ih]
    conv_rhs =>
      rw [← hdiv, add_comm, lfsrOut, pow_add, Equiv.Perm.mul_apply, hpow_mul]
    rfl
  rw [hper, add_comm]

/-- The union of all length-`m` cyclic windows of `radiusOneCSC` equals the additive code
$\mathcal{C}_m$. -/
theorem cyclicTuples_radiusOneCSC (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    (⋃ γ : StateCycle q m hq hm,
      InformationTheory.cyclicTuples (radiusOneCSC q m hq hm γ) m) =
      (radiusOneCode q m hq hm : Set (Fin m → ZMod q)) := by
  have hmk : rParam q m + kParam q m = m := rParam_add_kParam hm
  ext w
  simp only [Set.mem_iUnion, InformationTheory.mem_cyclicTuples, SetLike.mem_coe]
  constructor
  · rintro ⟨γ, d, rfl⟩
    rw [cyclicTuple_radiusOneCSC_eq, mem_radiusOneCode_iff]
    intro t
    exact lfsrOut_recurrence q m hq hm ((lfsrPerm q m hq hm ^ d.1) (cycleBase γ)) t.1
  · intro hw
    let u : Fin (kParam q m) → ZMod q := fun j ↦ w ⟨j.1, by omega⟩
    let γ : StateCycle q m hq hm := Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u
    have hu_mem : u ∈ cycleFinset γ := by
      rw [mem_cycleFinset_iff]
      have hqeq : Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) (cycleBase γ) =
          Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u := mk_cycleBase γ
      exact Quotient.exact hqeq
    obtain ⟨d, hd⟩ := exists_phase_of_mem_cycleFinset γ hu_mem
    refine ⟨γ, ⟨d.1, by rw [length_radiusOneCSC]; exact d.2⟩, ?_⟩
    rw [cyclicTuple_radiusOneCSC_eq]
    dsimp only
    rw [hd]
    funext i
    have hcoord : ∀ n (hn : n < m), w ⟨n, hn⟩ = lfsrOut q m hq hm u n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        by_cases hlt : n < kParam q m
        · have h0 := lfsrPerm_pow_apply q m hq hm u 0 ⟨n, hlt⟩
          simpa [u] using h0
        · let t : Fin (rParam q m) := ⟨n - kParam q m, by omega⟩
          have hw_t := (mem_radiusOneCode_iff hq hm).mp hw t
          have hrec_t := lfsrOut_recurrence q m hq hm u t.1
          have hidx : (⟨t.1 + kParam q m, by omega⟩ : Fin m) = ⟨n, hn⟩ :=
            Fin.ext (by dsimp [t]; omega)
          have hidx_nat : t.1 + kParam q m = n := by dsimp [t]; omega
          rw [hidx] at hw_t
          rw [hidx_nat] at hrec_t
          have hsum :
              ∑ j : Fin (kParam q m),
                lfsrCoeffs q m hq hm j * w ⟨t.1 + j.1, by omega⟩ =
              ∑ j : Fin (kParam q m),
                lfsrCoeffs q m hq hm j * lfsrOut q m hq hm u (t.1 + j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            exact ih (t.1 + j.1) (by dsimp [t]; omega) (by omega)
          have hadd : w ⟨n, hn⟩ +
              ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * lfsrOut q m hq hm u (t.1 + j.1) =
              lfsrOut q m hq hm u n +
              ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * lfsrOut q m hq hm u (t.1 + j.1) :=
            calc w ⟨n, hn⟩ + ∑ j : Fin (kParam q m),
                    lfsrCoeffs q m hq hm j * lfsrOut q m hq hm u (t.1 + j.1)
                = w ⟨n, hn⟩ + ∑ j : Fin (kParam q m),
                    lfsrCoeffs q m hq hm j * w ⟨t.1 + j.1, by omega⟩ := by rw [← hsum]
              _ = 0 := hw_t
              _ = lfsrOut q m hq hm u n + ∑ j : Fin (kParam q m),
                    lfsrCoeffs q m hq hm j * lfsrOut q m hq hm u (t.1 + j.1) := hrec_t.symm
          exact add_right_cancel hadd
    exact hcoord i.1 i.2

/-- Proposition 2.4 (Part 1, `prop:radius-one-CSC`): $\mathcal{F}_m$ is an $(m, 1)$-CSC. -/
theorem isIndexedCSC_radiusOneCSC (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    IsIndexedCSC (radiusOneCSC q m hq hm) m 1 := by
  have : Nonempty (StateCycle q m hq hm) :=
    ⟨Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) 0⟩
  rw [isIndexedCSC_iff_coveringRadius]
  refine ⟨radiusOneCSC_ne_nil q m hq hm, ?_⟩
  rw [cyclicTuples_radiusOneCSC]
  exact coveringRadius_radiusOneCode_le_one q m hq hm

private lemma sum_card_cycleFinset (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    ∑ γ : StateCycle q m hq hm, (cycleFinset γ).card = q ^ kParam q m := by
  classical
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (StateCycle q m hq hm)) : Set (StateCycle q m hq hm))
      (fun γ ↦ cycleFinset γ) := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := mem_cycleFinset_iff.mp hu₁
    have h2 := mem_cycleFinset_iff.mp hu₂
    have hq1 : Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) (cycleBase γ₁) =
        Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u := Quotient.sound h1
    have hq2 : Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) (cycleBase γ₂) =
        Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u := Quotient.sound h2
    exact hne ((mk_cycleBase γ₁).symm.trans (hq1.trans (hq2.symm.trans (mk_cycleBase γ₂))))
  have hunion : (Finset.univ : Finset (StateCycle q m hq hm)).biUnion cycleFinset =
      Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let γ : StateCycle q m hq hm := Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u
    refine ⟨γ, mem_cycleFinset_iff.mpr ?_⟩
    exact Quotient.exact (mk_cycleBase γ)
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

/-- Proposition 2.4 (Part 2, `eq:Fm-total-length`): $Q(\mathcal{F}_m) = q^k$. -/
theorem totalCyclicLength_radiusOneCSC (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    totalCyclicLength (radiusOneCSC q m hq hm) = q ^ kParam q m := by
  rw [totalCyclicLength_def]
  simp_rw [length_radiusOneCSC, cycleLen]
  exact sum_card_cycleFinset q m hq hm

/-- Lower bound from `eq:Qm-bounds`: for all $m \ge q + 1$, $q^m / m \le Q(\mathcal{F}_m)$. -/
theorem totalCyclicLength_radiusOneCSC_lower (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    (q : ℝ) ^ m / (m : ℝ) ≤ (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) := by
  rw [totalCyclicLength_radiusOneCSC]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hm_pos]
  have hmk : rParam q m + kParam q m = m := rParam_add_kParam hm
  have hpow : q ^ m = q ^ kParam q m * q ^ rParam q m := by
    rw [← pow_add, add_comm, hmk]
  have hrm : (q ^ rParam q m : ℝ) ≤ (m : ℝ) := by exact_mod_cast pow_rParam_le hm
  calc (q : ℝ) ^ m
      = (q : ℝ) ^ kParam q m * (q : ℝ) ^ rParam q m := by exact_mod_cast hpow
    _ ≤ (q : ℝ) ^ kParam q m * (m : ℝ) := mul_le_mul_of_nonneg_left hrm (by positivity)
    _ = ((q ^ kParam q m : ℕ) : ℝ) * (m : ℝ) := by push_cast; rfl

end StateCycles

/-! ### Short-cycle estimate (Lemma 2.5, `lem:short-cycles`) -/

section ShortCycles

/-- Equation (`eq:fix-bound`): $|\mathrm{Fix}(T^\ell)| \le q^\ell$ for every $\ell \ge 1$. -/
theorem card_fix_lfsrPerm_pow_le (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun u : Fin (kParam q m) → ZMod q ↦
      (lfsrPerm q m hq hm ^ ℓ) u = u).card ≤ q ^ ℓ := by
  let f : (Fin (kParam q m) → ZMod q) → (Fin ℓ → ZMod q) :=
    fun u i ↦ lfsrOut q m hq hm u i.1
  have hinj : Set.InjOn f
      (Finset.univ.filter fun u : Fin (kParam q m) → ZMod q ↦
        (lfsrPerm q m hq hm ^ ℓ) u = u : Set (Fin (kParam q m) → ZMod q)) := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu₁ hu₂
    have hper : ∀ (u : Fin (kParam q m) → ZMod q), (lfsrPerm q m hq hm ^ ℓ) u = u →
        ∀ t : ℕ, lfsrOut q m hq hm u t = lfsrOut q m hq hm u (t % ℓ) := by
      intro u hu t
      have hdiv := Nat.div_add_mod t ℓ
      have hmul : ∀ a : ℕ, (lfsrPerm q m hq hm ^ (ℓ * a)) u = u := by
        intro a
        induction a with
        | zero => simp
        | succ a ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hu, ih]
      conv_lhs => rw [← hdiv, add_comm, lfsrOut, pow_add, Equiv.Perm.mul_apply, hmul]
      rfl
    funext j
    have h1 := lfsrPerm_pow_apply q m hq hm u₁ 0 j
    have h2 := lfsrPerm_pow_apply q m hq hm u₂ 0 j
    simp only [pow_zero, Equiv.Perm.one_apply, zero_add] at h1 h2
    rw [h1, h2, hper u₁ hu₁ j.1, hper u₂ hu₂ j.1]
    exact congrFun hfeq ⟨j.1 % ℓ, Nat.mod_lt _ (by omega)⟩
  calc (Finset.univ.filter fun u : Fin (kParam q m) → ZMod q ↦
          (lfsrPerm q m hq hm ^ ℓ) u = u).card
      = ((Finset.univ.filter fun u : Fin (kParam q m) → ZMod q ↦
          (lfsrPerm q m hq hm ^ ℓ) u = u).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin ℓ → ZMod q)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = q ^ ℓ := by simp [ZMod.card]

/-- Lemma 2.5 (`eq:short-total`, Nat form): for every $h$, the total length of all members
of $\mathcal{F}_m$ of length strictly less than $h$ is at most $\sum_{\ell = 1}^{h - 1} q^\ell$. -/
theorem short_cycles_total_length_le (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (h : ℕ) :
    ∑ γ ∈ Finset.univ.filter (fun γ : StateCycle q m hq hm ↦
        (radiusOneCSC q m hq hm γ).length < h), (radiusOneCSC q m hq hm γ).length ≤
      ∑ ℓ ∈ Finset.Ico 1 h, q ^ ℓ := by
  classical
  have hpart :
      ∑ γ ∈ Finset.univ.filter (fun γ : StateCycle q m hq hm ↦
          (radiusOneCSC q m hq hm γ).length < h), (radiusOneCSC q m hq hm γ).length =
        ∑ ℓ ∈ Finset.Ico 1 h,
          ∑ γ ∈ Finset.univ.filter (fun γ : StateCycle q m hq hm ↦ cycleLen γ = ℓ),
            (cycleFinset γ).card := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun γ _ ↦ by rw [length_radiusOneCSC, cycleLen]
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, length_radiusOneCSC,
        Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · intro hlt
        exact ⟨cycleLen γ, ⟨cycleLen_pos γ, hlt⟩, rfl⟩
      · rintro ⟨ℓ, ⟨_, hlt⟩, heq⟩
        omega
    · intro ℓ₁ _ ℓ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro γ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpart]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Ico] at hℓ
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter fun γ : StateCycle q m hq hm ↦ cycleLen γ = ℓ) :
        Set (StateCycle q m hq hm))
      (fun γ ↦ cycleFinset γ) := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := mem_cycleFinset_iff.mp hu₁
    have h2 := mem_cycleFinset_iff.mp hu₂
    have hq1 : Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) (cycleBase γ₁) =
        Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u := Quotient.sound h1
    have hq2 : Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) (cycleBase γ₂) =
        Quotient.mk (sameCycleSetoid (lfsrPerm q m hq hm)) u := Quotient.sound h2
    exact hne ((mk_cycleBase γ₁).symm.trans (hq1.trans (hq2.symm.trans (mk_cycleBase γ₂))))
  rw [← Finset.card_biUnion hdisj]
  have hsub :
      ((Finset.univ.filter fun γ : StateCycle q m hq hm ↦ cycleLen γ = ℓ).biUnion cycleFinset) ⊆
      (Finset.univ.filter fun u : Fin (kParam q m) → ZMod q ↦
        (lfsrPerm q m hq hm ^ ℓ) u = u) := by
    intro u hu
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨γ, hlen, humem⟩ := hu
    rw [← hlen]
    exact lfsrPerm_pow_cycleLen γ humem
  exact (Finset.card_le_card hsub).trans (card_fix_lfsrPerm_pow_le q m hq hm hℓ.1)

/-- Strict geometric-series bound in `eq:short-total`:
$\sum_{\ell = 1}^{h - 1} q^\ell < \frac{q^h}{q - 1}$ for $q \ge 2$ and $h \ge 1$. -/
theorem sum_pow_Ico_lt (q h : ℕ) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    ((∑ ℓ ∈ Finset.Ico 1 h, q ^ ℓ : ℕ) : ℝ) < (q : ℝ) ^ h / ((q : ℝ) - 1) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [lt_div_iff₀ hq1_pos]
  have hgeom : (∑ ℓ ∈ Finset.range h, (q : ℝ) ^ ℓ) * ((q : ℝ) - 1) = (q : ℝ) ^ h - 1 :=
    geom_sum_mul (q : ℝ) h
  have hsplit : ∑ ℓ ∈ Finset.range h, (q : ℝ) ^ ℓ =
      1 + ∑ ℓ ∈ Finset.Ico 1 h, (q : ℝ) ^ ℓ := by
    have h0 : Finset.range h = insert 0 (Finset.Ico 1 h) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.sum_insert (by simp), pow_zero]
  have hcast : ((∑ ℓ ∈ Finset.Ico 1 h, q ^ ℓ : ℕ) : ℝ) =
      ∑ ℓ ∈ Finset.Ico 1 h, (q : ℝ) ^ ℓ := by
    push_cast; rfl
  rw [hcast]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  nlinarith

/-- Lemma 2.5 (`eq:short-total`, real form): the total length of short members of $\mathcal{F}_m$
is strictly less than $q^h / (q - 1)$. -/
theorem short_cycles_total_length_lt (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    {h : ℕ} (hh : 1 ≤ h) :
    ((∑ γ ∈ Finset.univ.filter (fun γ : StateCycle q m hq hm ↦
        (radiusOneCSC q m hq hm γ).length < h), (radiusOneCSC q m hq hm γ).length : ℕ) : ℝ) <
      (q : ℝ) ^ h / ((q : ℝ) - 1) := by
  have hle : ((∑ γ ∈ Finset.univ.filter (fun γ : StateCycle q m hq hm ↦
        (radiusOneCSC q m hq hm γ).length < h), (radiusOneCSC q m hq hm γ).length : ℕ) : ℝ) ≤
      ((∑ ℓ ∈ Finset.Ico 1 h, q ^ ℓ : ℕ) : ℝ) := by
    exact_mod_cast short_cycles_total_length_le q m hq hm h
  exact lt_of_le_of_lt hle (sum_pow_Ico_lt q h hq hh)

/-- Lemma 2.5 (`eq:number-components-general`): for every positive integer $h \ge 1$,
$D(\mathcal{F}_m) \le \frac{q^k}{h} + \frac{q^h}{q - 1}$. -/
theorem numComponents_radiusOneCSC_le (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    {h : ℕ} (hh : 1 ≤ h) :
    (numComponents (radiusOneCSC q m hq hm) : ℝ) ≤
      (q : ℝ) ^ kParam q m / (h : ℝ) + (q : ℝ) ^ h / ((q : ℝ) - 1) := by
  classical
  let Sshort := Finset.univ.filter (fun γ : StateCycle q m hq hm ↦
    (radiusOneCSC q m hq hm γ).length < h)
  let Slong := Finset.univ.filter (fun γ : StateCycle q m hq hm ↦
    ¬ (radiusOneCSC q m hq hm γ).length < h)
  have hcard_split : numComponents (radiusOneCSC q m hq hm) = Sshort.card + Slong.card := by
    rw [numComponents_def, ← Finset.card_univ]
    have hdisj : Disjoint Sshort Slong := by
      rw [Finset.disjoint_left]
      intro γ h1 h2
      simp only [Sshort, Slong, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion : Sshort ∪ Slong = Finset.univ := by
      ext γ
      simp only [Sshort, Slong, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlong_bound : (Slong.card : ℝ) ≤ (q : ℝ) ^ kParam q m / (h : ℝ) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    rw [le_div_iff₀ hh_pos]
    have hnat : Slong.card * h ≤ q ^ kParam q m := by
      calc Slong.card * h
          = ∑ _γ ∈ Slong, h := by simp
        _ ≤ ∑ γ ∈ Slong, (radiusOneCSC q m hq hm γ).length := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            simp only [Slong, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hγ
            exact hγ
        _ ≤ ∑ γ : StateCycle q m hq hm, (radiusOneCSC q m hq hm γ).length :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = totalCyclicLength (radiusOneCSC q m hq hm) := (totalCyclicLength_def _).symm
        _ = q ^ kParam q m := totalCyclicLength_radiusOneCSC q m hq hm
    exact_mod_cast hnat
  have hshort_bound : (Sshort.card : ℝ) ≤ (q : ℝ) ^ h / ((q : ℝ) - 1) := by
    have hnat : Sshort.card ≤ ∑ γ ∈ Sshort, (radiusOneCSC q m hq hm γ).length := by
      calc Sshort.card
          = ∑ _γ ∈ Sshort, 1 := by simp
        _ ≤ ∑ γ ∈ Sshort, (radiusOneCSC q m hq hm γ).length := by
            refine Finset.sum_le_sum fun γ _ ↦ ?_
            rw [length_radiusOneCSC]
            exact cycleLen_pos γ
    have h1 : (Sshort.card : ℝ) ≤
        ((∑ γ ∈ Sshort, (radiusOneCSC q m hq hm γ).length : ℕ) : ℝ) := by exact_mod_cast hnat
    exact h1.trans (short_cycles_total_length_lt q m hq hm hh).le
  rw [hcard_split, Nat.cast_add]
  linarith

end ShortCycles

end Papers.arxiv_2606_29236
