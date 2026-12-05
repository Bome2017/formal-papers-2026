module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.FourCallPower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Powering via Four-Call Composition and Cook–Mertz Interpolation

This module proves **Corollary 4.3.1** (`cor:four-call-sequential-powering`) of Antoine
Vinciguerra, *An Operator Approach to Register Programs for Catalytic Computing*
(`arXiv:2609.18692`).

## Main results

* `Papers.arxiv_2609_18692.RegInstr.inv`, `Papers.arxiv_2609_18692.RegProg.inv`: exact
  instruction-level inversion of register programs preserving `inputCount` and passiveness.
* `Papers.arxiv_2609_18692.four_call_sequential_powering_poly` and
  `Papers.arxiv_2609_18692.four_call_sequential_powering`
  (`cor:four-call-sequential-powering`): for every `r ≥ 2`, `δ = 2 * r - 1`, `N ≥ 1`, and field
  `K` of characteristic `0` or `> max δ (Nat.log δ N + 1)`, `X ^ N ∈ RP_K^pass(r + 1, q)` for
  some `q ≤ 4 * δ * N ^ (log 4 / log δ)`.
-/

public section

namespace Papers.arxiv_2609_18692

open Polynomial MvPolynomial

/-! ### Exact inversion of register programs -/

/-- Exact inverse of a single register instruction. -/
noncomputable def RegInstr.inv {R : Type*} [CommRing R] {r : ℕ} :
    RegInstr R r → RegInstr R r
  | .basic i p h => .basic i (-p) (by simpa [MvPolynomial.vars_neg] using h)
  | .input i c => .input i (-c)

/-- Exact inverse of a register program (reversed list of inverted instructions). -/
noncomputable def RegProg.inv {R : Type*} [CommRing R] {r : ℕ} (P : RegProg R r) : RegProg R r :=
  P.reverse.map RegInstr.inv

theorem RegInstr.evalA_inv_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}
    (instr : RegInstr R r) (x : A) (s : Fin r → A) :
    instr.inv.evalA x (instr.evalA x s) = s := by
  cases instr with
  | basic i p h =>
    simp only [RegInstr.inv, RegInstr.evalA_basic, map_neg]
    have haev : MvPolynomial.aeval (Function.update s i (s i + MvPolynomial.aeval s p)) p =
        MvPolynomial.aeval s p :=
      RegInstr.aeval_eq_of_eq_on_vars_aux p fun k hk =>
        Function.update_of_ne (by rintro rfl; exact h hk) _ _
    rw [haev]
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  | input i c =>
    simp only [RegInstr.inv, RegInstr.evalA_input, map_neg]
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]

theorem RegProg.evalA_inv_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}
    (P : RegProg R r) (x : A) (s : Fin r → A) :
    P.inv.evalA x (P.evalA x s) = s := by
  induction P generalizing s with
  | nil => simp [RegProg.inv]
  | cons instr P ih =>
    simp only [RegProg.inv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      RegProg.evalA_cons, RegProg.evalA_append]
    rw [show RegProg.evalA (P.reverse.map RegInstr.inv) x (RegProg.evalA P x (instr.evalA x s)) =
        instr.evalA x s from ih _,
      RegProg.evalA_nil, RegInstr.evalA_inv_left]

theorem RegProg.inputCount_inv {R : Type*} [CommRing R] {r : ℕ} (P : RegProg R r) :
    P.inv.inputCount = P.inputCount := by
  induction P with
  | nil => simp [RegProg.inv]
  | cons instr P ih =>
    simp only [RegProg.inv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      RegProg.inputCount_append, RegProg.inputCount_cons, RegProg.inputCount_nil, add_zero]
    change (RegProg.inv P).inputCount + (if instr.inv.isInput then 1 else 0) = _
    rw [ih]
    cases instr <;> simp [RegInstr.inv, Nat.add_comm]

theorem RegProg.isPassive_inv {R : Type*} [CommRing R] {r : ℕ} {o : Fin r} {P : RegProg R r}
    (hp : P.IsPassive o) : P.inv.IsPassive o := by
  intro instr hmem
  rcases List.mem_map.mp hmem with ⟨i₀, hi₀, rfl⟩
  have hmem₀ : i₀ ∈ P := List.mem_reverse.mp hi₀
  have hp₀ := hp i₀ hmem₀
  cases i₀ with
  | basic i p h =>
    rw [RegInstr.isPassive_basic] at hp₀
    rw [RegInstr.inv, RegInstr.isPassive_basic, MvPolynomial.vars_neg]
    exact hp₀
  | input i c =>
    simp [RegInstr.inv, RegInstr.isPassive_input]

/-! ### Clean composition on `r` registers with a passive inner program -/

/-- Clean (non-passive) composition `P_f ∘ P_g` on `r` registers when `P_g` is passive on `r`
registers: each input access `.input i lam` of `P_f` is replaced by `P_g.scaleOutput o_g lam`
reindexed along a bijection `Fin r ≃ Fin r` sending `o_g ↦ i`, recycling all remaining `r - 1`
registers catalytically. -/
private noncomputable def composeClean {R : Type*} [CommRing R] {r : ℕ}
    (o_g : Fin r) (P_f P_g : RegProg R r) : RegProg R r :=
  (List.map (fun instr =>
    match instr with
    | RegInstr.basic i p h => [RegInstr.basic i p h]
    | RegInstr.input i lam =>
      let e : Fin r ≃ Fin r := Equiv.swap o_g i
      (P_g.scaleOutput o_g lam).reindex e e.injective) P_f).flatten

private theorem composeClean_inputCount {R : Type*} [CommRing R] {r : ℕ}
    (o_g : Fin r) (P_f P_g : RegProg R r) :
    (composeClean o_g P_f P_g).inputCount = P_f.inputCount * P_g.inputCount := by
  induction P_f with
  | nil => simp [composeClean]
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      unfold composeClean
      simp only [List.map_cons, List.flatten_cons, List.singleton_append, RegProg.inputCount_cons,
        RegInstr.isInput_basic, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih
    | input i lam =>
      unfold composeClean
      simp only [List.map_cons, List.flatten_cons, RegProg.inputCount_cons,
        RegInstr.isInput_input, ↓reduceIte]
      rw [RegProg.inputCount_append, RegProg.inputCount_reindex, RegProg.inputCount_scaleOutput]
      change P_g.inputCount + (composeClean o_g P_f P_g).inputCount = _
      rw [ih]; ring

private theorem composeClean_evalA {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}
    (o_g : Fin r) (P_f P_g : RegProg R r) {g : R[X]}
    (hpg : P_g.IsPassive o_g) (hcg : P_g.CleanlyComputesPoly o_g g)
    (x : A) (st : Fin r → A) :
    (composeClean o_g P_f P_g).evalA x st = P_f.evalA (Polynomial.aeval x g) st := by
  induction P_f generalizing st with
  | nil => simp [composeClean]
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      simp only [composeClean, List.map_cons, List.flatten_cons, List.singleton_append,
        RegProg.evalA_cons, RegInstr.evalA_basic] at ih ⊢
      exact ih _
    | input i lam =>
      simp only [composeClean, List.map_cons, List.flatten_cons, RegProg.evalA_append,
        RegProg.evalA_cons, RegInstr.evalA_input] at ih ⊢
      have hsc := hcg.scaleOutput hpg lam
      have hstep := RegProg.evalA_reindex_clean (Equiv.swap o_g i) (Equiv.swap o_g i).injective
        hsc x st
      simp only [Equiv.swap_apply_left, map_mul, Polynomial.aeval_C] at hstep
      rw [hstep]
      exact ih _

private theorem composeClean_clean {R : Type*} [CommRing R] {r : ℕ}
    {o_f o_g : Fin r} {P_f P_g : RegProg R r} {f g : R[X]}
    (hcf : P_f.CleanlyComputesPoly o_f f)
    (hpg : P_g.IsPassive o_g) (hcg : P_g.CleanlyComputesPoly o_g g) :
    (composeClean o_g P_f P_g).CleanlyComputesPoly o_f (f.comp g) := by
  rw [RegProg.cleanlyComputesPoly_iff, RegProg.evalPoly_def, composeClean_evalA o_g P_f P_g hpg hcg,
    hcf.evalA_eq]
  have haev : ∀ p : R[X], Polynomial.aeval (MvPolynomial.C Polynomial.X :
      MvPolynomial (Fin r) R[X]) p = MvPolynomial.C p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      change MvPolynomial.C (Polynomial.C c) * MvPolynomial.C Polynomial.X ^ n =
        MvPolynomial.C (Polynomial.C c * Polynomial.X ^ n)
      rw [map_mul, map_pow]
  have haev_comp : ∀ q : R[X],
      Polynomial.aeval (MvPolynomial.C g : MvPolynomial (Fin r) R[X]) q =
        MvPolynomial.C (q.comp g) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.add_comp, ih₁, ih₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      change MvPolynomial.C (Polynomial.C c) * MvPolynomial.C g ^ n =
        MvPolynomial.C (Polynomial.C c * g ^ n)
      rw [map_mul, map_pow]
  rw [haev g, haev_comp f]

/-! ### Multivariate Cook–Mertz finite-difference product identity -/

/-- Multivariate finite-difference product identity (Cook–Mertz interpolation):
`∑_{S ⊆ {0, …, m-1}} (-1)^{m - |S|} (u + ∑_{i ∈ S} a_i)^m = m! * ∏_{i < m} a_i`. -/
private theorem finite_diff_product {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (a : ℕ → R) (u : R),
      ∑ S ∈ (Finset.range m).powerset,
          (-1 : R) ^ (m - S.card) * (u + ∑ i ∈ S, a i) ^ m =
        (m.factorial : R) * ∏ i ∈ Finset.range m, a i := by
  let diffOp : ℕ → (ℕ → R) → R[X] → R → R := fun m a f u =>
    ∑ S ∈ (Finset.range m).powerset,
      (-1 : R) ^ (m - S.card) * f.eval (u + ∑ i ∈ S, a i)
  have hlin_add : ∀ m a f₁ f₂ u, diffOp m a (f₁ + f₂) u = diffOp m a f₁ u + diffOp m a f₂ u := by
    intro m a f₁ f₂ u
    simp only [diffOp, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
  have hlin_C : ∀ m a c f u, diffOp m a (Polynomial.C c * f) u = c * diffOp m a f u := by
    intro m a c f u
    simp only [diffOp, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hlin_sum : ∀ (s : Finset ℕ) m a (F : ℕ → R[X]) u,
      diffOp m a (∑ k ∈ s, F k) u = ∑ k ∈ s, diffOp m a (F k) u := by
    intro s m a F u
    induction s using Finset.cons_induction with
    | empty => simp [diffOp]
    | cons k s hks ih => rw [Finset.sum_cons, hlin_add, ih, Finset.sum_cons]
  have hstep : ∀ m a f u,
      diffOp (m + 1) a f u = diffOp m a (f.comp (Polynomial.X + Polynomial.C (a m)) - f) u := by
    intro m a f u
    simp only [diffOp]
    rw [Finset.range_add_one, Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ (Finset.range m).powerset,
          (-1 : R) ^ (m + 1 - S.card) * f.eval (u + ∑ i ∈ S, a i) =
          -(∑ S ∈ (Finset.range m).powerset,
            (-1 : R) ^ (m - S.card) * f.eval (u + ∑ i ∈ S, a i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ m := by
          have := Finset.card_le_card (Finset.mem_powerset.mp hS)
          simpa using this
        rw [show m + 1 - S.card = (m - S.card) + 1 by omega, pow_succ]; ring
      have h2 : ∑ S ∈ (Finset.range m).powerset.image (insert m),
          (-1 : R) ^ (m + 1 - S.card) * f.eval (u + ∑ i ∈ S, a i) =
          ∑ S ∈ (Finset.range m).powerset,
            (-1 : R) ^ (m - S.card) * f.eval (u + ∑ i ∈ S, a i + a m) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hnm : m ∉ S := fun hm => by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hS hm); omega
          rw [Finset.card_insert_of_notMem hnm, Nat.add_sub_add_right,
            Finset.sum_insert hnm]
          congr 2; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1m : m ∉ S₁ := fun hm => by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hS₁ hm); omega
          have h2m : m ∉ S₂ := fun hm => by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hS₂ hm); omega
          have := congrArg (fun T => T.erase m) heq
          simpa [Finset.erase_insert h1m, Finset.erase_insert h2m] using this
      rw [h1, h2, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      have := Finset.mem_range.mp (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self m T))
      omega
  have hvan : ∀ m a d u, d < m → diffOp m a (Polynomial.X ^ d) u = 0 := by
    intro m
    induction m with
    | zero => intro _ d _ hd; omega
    | succ m ih =>
      intro a d u hd
      rw [hstep]
      have hexp : (Polynomial.X ^ d : R[X]).comp (Polynomial.X + Polynomial.C (a m)) -
          Polynomial.X ^ d =
          ∑ k ∈ Finset.range d,
            Polynomial.C ((d.choose k : R) * (a m) ^ (d - k)) * Polynomial.X ^ k := by
        rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
          add_sub_cancel_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_natCast, map_pow]; ring
      rw [hexp, hlin_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hlin_C, ih a k u (by have := Finset.mem_range.mp hk; omega), mul_zero]
  have hmain : ∀ m a u, diffOp m a (Polynomial.X ^ m) u =
      (m.factorial : R) * ∏ i ∈ Finset.range m, a i := by
    intro m
    induction m with
    | zero => intro a u; simp [diffOp]
    | succ m ih =>
      intro a u
      rw [hstep]
      have hexp : (Polynomial.X ^ (m + 1) : R[X]).comp (Polynomial.X + Polynomial.C (a m)) -
          Polynomial.X ^ (m + 1) =
          Polynomial.C (((m + 1 : ℕ) : R) * a m) * Polynomial.X ^ m +
          ∑ k ∈ Finset.range m,
            Polynomial.C (((m + 1).choose k : R) * (a m) ^ (m + 1 - k)) * Polynomial.X ^ k := by
        rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ,
          Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, add_sub_cancel_right]
        rw [add_comm]
        congr 1
        · rw [map_mul, map_natCast]; ring
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_natCast, map_pow]; ring
      rw [hexp, hlin_add, hlin_C, hlin_sum, ih a u]
      have hzero : ∑ k ∈ Finset.range m,
          diffOp m a (Polynomial.C (((m + 1).choose k : R) * (a m) ^ (m + 1 - k)) *
            Polynomial.X ^ k) u = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [hlin_C, hvan m a k u (Finset.mem_range.mp hk), mul_zero]
      rw [hzero, add_zero, Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ]
      ring
  intro m a u
  simpa [diffOp] using hmain m a u

/-- Base-`δ` digit expansion: `∑_{i < ℓ + 1} ((N / δ^i) % δ) * δ^i = N` for `ℓ = Nat.log δ N`,
`δ ≥ 2`. -/
theorem base_expansion_eq {δ N : ℕ} (hδ : 2 ≤ δ) :
    ∑ i ∈ Finset.range (Nat.log δ N + 1), (N / δ ^ i % δ) * δ ^ i = N := by
  have hgen : ∀ k M : ℕ, M < δ ^ k →
      ∑ i ∈ Finset.range k, (M / δ ^ i % δ) * δ ^ i = M := by
    intro k
    induction k with
    | zero => intro M hM; simp at hM; simp [hM]
    | succ k ih =>
      intro M hM
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, mul_one]
      have hdiv_lt : M / δ < δ ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']
        exact hM
      have hshift : ∑ i ∈ Finset.range k, (M / δ ^ (i + 1) % δ) * δ ^ (i + 1) =
          (∑ i ∈ Finset.range k, ((M / δ) / δ ^ i % δ) * δ ^ i) * δ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_assoc]
        ring
      rw [hshift, ih (M / δ) hdiv_lt]
      have hmod := Nat.div_add_mod M δ
      linarith
  exact hgen (Nat.log δ N + 1) N (Nat.lt_pow_succ_log_self (by omega) N)

/-- Recursive Cook–Mertz product accumulation program `P_k` on `r + 1` registers, adding
`(1 / m!) * ∑_{S ⊆ range k} (-1)^{m - |S|} (U + ∑_{i ∈ S} a_i)^m` to `O = Fin.last r`. -/
private noncomputable def prodAccumProg {K : Type*} [Field K] {r : ℕ}
    (oU : Fin r) (m : ℕ) (C : ℕ → RegProg K r) : ℕ → RegProg K (r + 1)
  | 0 =>
    [.basic (Fin.last r)
      (MvPolynomial.C (((-1 : K) ^ m) / (m.factorial : K)) *
        (MvPolynomial.X (Fin.castSucc oU)) ^ m) (by
        intro hm
        have h1 := MvPolynomial.vars_mul _ _ hm
        simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
        have h2 := MvPolynomial.vars_pow _ _ h1
        simp only [MvPolynomial.vars_X, Finset.mem_singleton] at h2
        exact Fin.castSucc_ne_last oU h2.symm)]
  | k + 1 =>
    let Pk := prodAccumProg oU m C k
    let Ck := (C k).reindex Fin.castSucc (Fin.castSucc_injective r)
    Pk ++ Ck ++ Pk.scaleOutput (Fin.last r) (-1) ++ Ck.inv

private theorem prodAccumProg_isPassive {K : Type*} [Field K] {r : ℕ}
    (oU : Fin r) (m : ℕ) (C : ℕ → RegProg K r) (k : ℕ) :
    (prodAccumProg oU m C k).IsPassive (Fin.last r) := by
  induction k with
  | zero =>
    intro instr hmem
    simp only [prodAccumProg, List.mem_singleton] at hmem
    subst hmem
    rw [RegInstr.isPassive_basic]
    intro hm
    have h1 := MvPolynomial.vars_mul _ _ hm
    simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
    have h2 := MvPolynomial.vars_pow _ _ h1
    simp only [MvPolynomial.vars_X, Finset.mem_singleton] at h2
    exact Fin.castSucc_ne_last oU h2.symm
  | succ k ih =>
    intro instr hmem
    have hCk_pass : ((C k).reindex Fin.castSucc (Fin.castSucc_injective r)).IsPassive
        (Fin.last r) := by
      intro i hi
      rcases RegProg.mem_reindex.mp hi with ⟨i₀, _, rfl⟩
      exact RegInstr.isPassive_reindex_disjoint Fin.castSucc (Fin.castSucc_injective r)
        Fin.castSucc_ne_last
    simp only [prodAccumProg, List.mem_append] at hmem
    rcases hmem with ((h1 | h2) | h3) | h4
    · exact ih instr h1
    · exact hCk_pass instr h2
    · exact RegProg.isPassive_scaleOutput (-1) ih instr h3
    · exact RegProg.isPassive_inv hCk_pass instr h4

private theorem prodAccumProg_inputCount {K : Type*} [Field K] {r : ℕ}
    (oU : Fin r) (m : ℕ) (C : ℕ → RegProg K r) (k : ℕ) :
    (prodAccumProg oU m C (k + 1)).inputCount =
      2 * (prodAccumProg oU m C k).inputCount + 2 * (C k).inputCount := by
  simp only [prodAccumProg, RegProg.inputCount_append, RegProg.inputCount_scaleOutput,
    RegProg.inputCount_inv, RegProg.inputCount_reindex]
  ring

private theorem prodAccumProg_evalA {K A : Type*} [Field K] [CommRing A] [Algebra K A] {r : ℕ}
    (oU : Fin r) (m : ℕ) (C : ℕ → RegProg K r) (a : ℕ → K[X])
    (hC : ∀ i, (C i).CleanlyComputesPoly oU (a i)) (k : ℕ) (hk : k ≤ m) (x : A)
    (s : Fin (r + 1) → A) :
    (prodAccumProg oU m C k).evalA x s =
      Function.update s (Fin.last r) (s (Fin.last r) +
        algebraMap K A (m.factorial : K)⁻¹ *
          ∑ S ∈ (Finset.range k).powerset,
            (-1 : A) ^ (m - S.card) *
              (s (Fin.castSucc oU) + ∑ i ∈ S, Polynomial.aeval x (a i)) ^ m) := by
  induction k generalizing s with
  | zero =>
    simp only [prodAccumProg, RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA_basic,
      Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      Nat.sub_zero, Finset.sum_empty, add_zero, map_mul, MvPolynomial.aeval_C, map_pow,
      MvPolynomial.aeval_X]
    congr 1
    rw [div_eq_inv_mul, map_mul, map_pow, map_neg, map_one]; ring
  | succ k ih =>
    have hkm : k ≤ m := by omega
    let Pk := prodAccumProg oU m C k
    let Ck := (C k).reindex Fin.castSucc (Fin.castSucc_injective r)
    have hPk_pass : Pk.IsPassive (Fin.last r) := prodAccumProg_isPassive oU m C k
    simp only [prodAccumProg, RegProg.evalA_append]
    change Ck.inv.evalA x
      ((Pk.scaleOutput (Fin.last r) (-1)).evalA x (Ck.evalA x (Pk.evalA x s))) = _
    let F : A → A := fun u =>
      algebraMap K A (m.factorial : K)⁻¹ *
        ∑ S ∈ (Finset.range k).powerset,
          (-1 : A) ^ (m - S.card) * (u + ∑ i ∈ S, Polynomial.aeval x (a i)) ^ m
    have h1 : Pk.evalA x s =
        Function.update s (Fin.last r) (s (Fin.last r) + F (s (Fin.castSucc oU))) :=
      ih hkm s
    let s1 : Fin (r + 1) → A :=
      Function.update s (Fin.last r) (s (Fin.last r) + F (s (Fin.castSucc oU)))
    have h2 : Ck.evalA x s1 =
        Function.update s1 (Fin.castSucc oU)
          (s1 (Fin.castSucc oU) + Polynomial.aeval x (a k)) :=
      RegProg.evalA_reindex_clean Fin.castSucc (Fin.castSucc_injective r) (hC k) x s1
    let s2 : Fin (r + 1) → A :=
      Function.update s1 (Fin.castSucc oU)
        (s1 (Fin.castSucc oU) + Polynomial.aeval x (a k))
    have h3 : (Pk.scaleOutput (Fin.last r) (-1)).evalA x s2 =
        Function.update s2 (Fin.last r) (s2 (Fin.last r) - F (s2 (Fin.castSucc oU))) := by
      rw [RegProg.evalA_scaleOutput hPk_pass, ih hkm s2]
      funext j
      by_cases hjl : j = Fin.last r
      · subst hjl
        simp only [Function.update_self, add_sub_cancel_left, map_neg, map_one]
        ring
      · simp [Function.update_of_ne hjl]
    have hCk_pass : Ck.IsPassive (Fin.last r) := by
      intro i hi
      rcases RegProg.mem_reindex.mp hi with ⟨i₀, _, rfl⟩
      exact RegInstr.isPassive_reindex_disjoint Fin.castSucc (Fin.castSucc_injective r)
        Fin.castSucc_ne_last
    have h4 : Ck.inv.evalA x
        (Function.update s2 (Fin.last r) (s2 (Fin.last r) - F (s2 (Fin.castSucc oU)))) =
        Function.update s1 (Fin.last r) (s1 (Fin.last r) - F (s2 (Fin.castSucc oU))) := by
      have hupd : Function.update s2 (Fin.last r) (s2 (Fin.last r) - F (s2 (Fin.castSucc oU))) =
          Function.update s2 (Fin.last r) (s2 (Fin.last r) + (-F (s2 (Fin.castSucc oU)))) := by
        rw [sub_eq_add_neg]
      rw [hupd, RegProg.evalA_passive_add (RegProg.isPassive_inv hCk_pass)]
      have hinv_s2 : Ck.inv.evalA x s2 = s1 := by
        dsimp only [s2]
        rw [← h2]
        exact RegProg.evalA_inv_left Ck x s1
      rw [hinv_s2]
      simp only [sub_eq_add_neg]
    rw [h1, h2]
    change Ck.inv.evalA x ((Pk.scaleOutput (Fin.last r) (-1)).evalA x s2) = _
    rw [h3, h4]
    have hs1_u : s1 (Fin.castSucc oU) = s (Fin.castSucc oU) :=
      Function.update_of_ne (Fin.castSucc_ne_last oU) _ _
    have hs2_u : s2 (Fin.castSucc oU) = s (Fin.castSucc oU) + Polynomial.aeval x (a k) := by
      simp [s2, hs1_u]
    have hsplit : F (s (Fin.castSucc oU)) - F (s (Fin.castSucc oU) + Polynomial.aeval x (a k)) =
        algebraMap K A (m.factorial : K)⁻¹ *
          ∑ S ∈ (Finset.range (k + 1)).powerset,
            (-1 : A) ^ (m - S.card) *
              (s (Fin.castSucc oU) + ∑ i ∈ S, Polynomial.aeval x (a i)) ^ m := by
      dsimp only [F]
      rw [← mul_sub]
      congr 1
      rw [Finset.range_add_one, Finset.powerset_insert, Finset.sum_union]
      · rw [sub_eq_add_neg]
        congr 1
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hnk : k ∉ S := fun hk' => by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hS hk'); omega
          have hle : S.card ≤ k := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hS); simpa using this
          rw [Finset.card_insert_of_notMem hnk, Finset.sum_insert hnk,
            show m - S.card = (m - (S.card + 1)) + 1 by omega, pow_succ]
          ring_nf
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1k : k ∉ S₁ := fun hk' => by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hS₁ hk'); omega
          have h2k : k ∉ S₂ := fun hk' => by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hS₂ hk'); omega
          have := congrArg (fun T => T.erase k) heq
          simpa [Finset.erase_insert h1k, Finset.erase_insert h2k] using this
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        have := Finset.mem_range.mp (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self k T))
        omega
    funext j
    by_cases hjl : j = Fin.last r
    · subst hjl
      simp only [Function.update_self, s1, hs2_u]
      rw [← hsplit]; ring
    · simp [s1, Function.update_of_ne hjl]

/-! ### **Corollary 4.3.1** (`cor:four-call-sequential-powering`) -/

/-- **Corollary 4.3.1** (`cor:four-call-sequential-powering` of `arXiv:2609.18692`, symbolic form):
for every `r ≥ 2`, `δ = 2 * r - 1`, `N ≥ 1`, and field `K` of characteristic `0` or
characteristic `> max δ (Nat.log δ N + 1)`, there exists a passive `(r + 1)`-register program
symbolically computing `X ^ N` using `q` input accesses with
`q ≤ 4 * δ * N ^ (Real.log 4 / Real.log δ)`. -/
theorem four_call_sequential_powering_poly {K : Type*} [Field K] {r N : ℕ}
    (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hchar : ringChar K = 0 ∨ max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < ringChar K) :
    ∃ q : ℕ,
      (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
        (N : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) ∧
      InRPPassPoly K (r + 1) q (Polynomial.X ^ N) := by
  let δ : ℕ := 2 * r - 1
  have hδ3 : 3 ≤ δ := by dsimp only [δ]; omega
  let ℓ : ℕ := Nat.log δ N
  let m : ℕ := ℓ + 1
  have hchar_δ : ringChar K = 0 ∨ δ < ringChar K := by
    rcases hchar with h0 | hgt
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) hgt)
  have hchar_m : ringChar K = 0 ∨ m < ringChar K := by
    rcases hchar with h0 | hgt
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) hgt)
  obtain ⟨oG, PG, hPG_pass, hPG_cnt, hPG_clean⟩ := uniform_four_call_power_poly (K := K) hr hchar_δ
  let b : ℕ → ℕ := fun i => N / δ ^ i % δ
  have hb_lt : ∀ i, b i < δ := fun i => Nat.mod_lt _ (by omega)
  let o0 : Fin r := ⟨0, by omega⟩
  have hC_exists : ∀ i : ℕ, ∃ P : RegProg K r,
      P.inputCount ≤ δ * 4 ^ i ∧
      P.CleanlyComputesPoly o0 (Polynomial.X ^ (b i * δ ^ i)) := by
    intro i
    have hbase : ∃ P₀ : RegProg K r,
        P₀.inputCount ≤ δ ∧ P₀.CleanlyComputesPoly o0 (Polynomial.X ^ (b i)) := by
      have hbi_char : ringChar K = 0 ∨ b i < ringChar K := by
        rcases hchar_δ with h0 | hgt
        · exact Or.inl h0
        · exact Or.inr (lt_trans (hb_lt i) hgt)
      obtain ⟨o₂, P₂, _, hcnt₂, hcl₂⟩ :=
        embedProg_inRPPassPoly (R := K) hr (finiteDiff_power_inRPPassPoly (K := K) hbi_char)
      let e : Fin r ≃ Fin r := Equiv.swap o₂ o0
      refine ⟨P₂.reindex e e.injective, ?_, ?_⟩
      · rw [RegProg.inputCount_reindex]; exact hcnt₂.trans (by have := hb_lt i; omega)
      · rw [RegProg.cleanlyComputesPoly_iff, RegProg.evalPoly_def,
          RegProg.evalA_reindex_clean e e.injective hcl₂]
        simp only [Equiv.swap_apply_left, e]
        have haev : Polynomial.aeval (MvPolynomial.C Polynomial.X : MvPolynomial (Fin r) K[X])
            (Polynomial.X ^ b i : K[X]) = MvPolynomial.C (Polynomial.X ^ b i) := by
          simp [map_pow]
        rw [haev]
    obtain ⟨P₀, hP₀_cnt, hP₀_clean⟩ := hbase
    have hiter : ∀ k : ℕ, ∃ P : RegProg K r,
        P.inputCount ≤ δ * 4 ^ k ∧
        P.CleanlyComputesPoly o0 (Polynomial.X ^ (b i * δ ^ k)) := by
      intro k
      induction k with
      | zero => exact ⟨P₀, by simpa using hP₀_cnt, by simpa using hP₀_clean⟩
      | succ k ih =>
        obtain ⟨Pk, hPk_cnt, hPk_clean⟩ := ih
        refine ⟨composeClean oG Pk PG, ?_, ?_⟩
        · rw [composeClean_inputCount]
          calc Pk.inputCount * PG.inputCount
              ≤ (δ * 4 ^ k) * 4 := Nat.mul_le_mul hPk_cnt hPG_cnt
            _ = δ * 4 ^ (k + 1) := by ring
        · have hc := composeClean_clean hPk_clean hPG_pass hPG_clean
          have hcomp : (Polynomial.X ^ (b i * δ ^ k) : K[X]).comp (Polynomial.X ^ δ) =
              Polynomial.X ^ (b i * δ ^ (k + 1)) := by
            rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, pow_succ]
            ring_nf
          rwa [hcomp] at hc
    exact hiter i
  choose C hC_cnt hC_clean using hC_exists
  let Pfinal : RegProg K (r + 1) := prodAccumProg o0 m C m
  have hT_bound : ∀ k : ℕ, (prodAccumProg o0 m C k).inputCount + δ * 2 ^ k ≤ δ * 4 ^ k := by
    intro k
    induction k with
    | zero => simp [prodAccumProg]
    | succ k ih =>
      rw [prodAccumProg_inputCount]
      have hck := hC_cnt k
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      nlinarith
  have hq_nat : Pfinal.inputCount ≤ 4 * δ * 4 ^ ℓ := by
    have hm_b := hT_bound m
    have h4m : δ * 4 ^ m = 4 * δ * 4 ^ ℓ := by dsimp only [m]; ring
    dsimp only [Pfinal]
    omega
  have hreal_bound : (Pfinal.inputCount : ℝ) ≤
      4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) := by
    have hq_r : (Pfinal.inputCount : ℝ) ≤ (4 * δ * 4 ^ ℓ : ℕ) := Nat.cast_le.mpr hq_nat
    push_cast at hq_r
    have hδ_pos : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast (show 1 < δ by omega)
    have hlogδ_pos : 0 < Real.log (δ : ℝ) := Real.log_pos hδ_pos
    have hlog4_pos : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have hpow_le : (4 : ℝ) ^ ℓ ≤ (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) := by
      have hδℓ_le : ((δ ^ ℓ : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self δ (by omega))
      have hδℓ_pos : (0 : ℝ) < ((δ ^ ℓ : ℕ) : ℝ) := by positivity
      have h4_eq : (4 : ℝ) ^ ℓ = (((δ ^ ℓ : ℕ) : ℝ)) ^ (Real.log 4 / Real.log (δ : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (δ : ℝ) ℓ, ← Real.rpow_mul (by positivity)]
        rw [show (ℓ : ℝ) * (Real.log 4 / Real.log (δ : ℝ)) =
            (Real.log 4 / Real.log (δ : ℝ)) * (ℓ : ℝ) by ring,
          Real.rpow_mul (by positivity)]
        have hbase_eq : (δ : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) = (4 : ℝ) := by
          rw [Real.rpow_def_of_pos (by positivity)]
          have hne : Real.log (δ : ℝ) ≠ 0 := ne_of_gt hlogδ_pos
          rw [mul_div_cancel₀ _ hne, Real.exp_log (by norm_num)]
        rw [hbase_eq, Real.rpow_natCast]
      rw [h4_eq]
      exact Real.rpow_le_rpow (le_of_lt hδℓ_pos) hδℓ_le
        (div_nonneg hlog4_pos (le_of_lt hlogδ_pos))
    calc (Pfinal.inputCount : ℝ)
        ≤ 4 * (δ : ℝ) * (4 : ℝ) ^ ℓ := hq_r
      _ ≤ 4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) := by gcongr
  refine ⟨Pfinal.inputCount, hreal_bound, Fin.last r, Pfinal,
    prodAccumProg_isPassive o0 m C m, le_rfl, ?_⟩
  rw [RegProg.cleanlyComputesPoly_iff, RegProg.evalPoly_def,
    prodAccumProg_evalA o0 m C (fun i => Polynomial.X ^ (b i * δ ^ i)) hC_clean m le_rfl]
  rw [finite_diff_product m (fun i => Polynomial.aeval (MvPolynomial.C Polynomial.X :
      MvPolynomial (Fin (r + 1)) K[X]) (Polynomial.X ^ (b i * δ ^ i)))
      (MvPolynomial.X (Fin.castSucc o0))]
  have hfac_ne : (m.factorial : K) ≠ 0 := factorial_ne_zero_of_char hchar_m
  have hinv : algebraMap K (MvPolynomial (Fin (r + 1)) K[X]) (m.factorial : K)⁻¹ *
      (m.factorial : MvPolynomial (Fin (r + 1)) K[X]) = 1 := by
    rw [← map_natCast (algebraMap K (MvPolynomial (Fin (r + 1)) K[X])), ← map_mul,
      inv_mul_cancel₀ hfac_ne, map_one]
  rw [← mul_assoc, hinv, one_mul]
  have hprod : ∏ i ∈ Finset.range m,
      Polynomial.aeval (MvPolynomial.C Polynomial.X : MvPolynomial (Fin (r + 1)) K[X])
        (Polynomial.X ^ (b i * δ ^ i) : K[X]) =
      MvPolynomial.C (Polynomial.X ^ N) := by
    have hterm : ∀ i, Polynomial.aeval (MvPolynomial.C Polynomial.X :
        MvPolynomial (Fin (r + 1)) K[X]) (Polynomial.X ^ (b i * δ ^ i) : K[X]) =
        (MvPolynomial.C Polynomial.X : MvPolynomial (Fin (r + 1)) K[X]) ^ (b i * δ ^ i) := by
      intro i; simp [map_pow]
    simp_rw [hterm]
    rw [Finset.prod_pow_eq_pow_sum, base_expansion_eq (by omega), map_pow]
  rw [hprod]

/-- **Corollary 4.3.1** (`cor:four-call-sequential-powering` of `arXiv:2609.18692`, pointwise form):
`X ^ N ∈ RP_K^pass(r + 1, q)` for `q ≤ 4 * δ * N ^ (log 4 / log δ)`. -/
theorem four_call_sequential_powering {K : Type*} [Field K] {r N : ℕ}
    (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hchar : ringChar K = 0 ∨ max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < ringChar K) :
    ∃ q : ℕ,
      (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
        (N : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) ∧
      InRPPass K (r + 1) q (Polynomial.X ^ N) := by
  obtain ⟨q, hq, hpoly⟩ := four_call_sequential_powering_poly (K := K) hr hN hchar
  exact ⟨q, hq, hpoly.inRPPass⟩

end Papers.arxiv_2609_18692
