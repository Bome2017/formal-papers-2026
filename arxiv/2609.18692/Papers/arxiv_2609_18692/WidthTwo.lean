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

public import Papers.arxiv_2609_18692.RegisterProgram
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Two-Register Frontier

This module formalizes Section 3.3 of Antoine Vinciguerra, *An Operator Approach to Register
Programs for Catalytic Computing* (`arXiv:2609.18692`), establishing the exact degree frontier for
passive two-register programs.

## Main results

* `Papers.arxiv_2609_18692.vandermonde_coefficient_bound` (`lem:vandermonde-coefficient-bound`):
  if `∑_{a ∈ A} H_a(τ + a x) = F(x)` with `deg F ≥ 2`, then `|A| ≥ deg F + 1`.
* `Papers.arxiv_2609_18692.width_two_frontier` (`thm:width-two-frontier`):
  `DPass K 2 t = t - 1` for every `t ≥ 2` over any field `K` of characteristic `0`.
-/

public section

namespace Papers.arxiv_2609_18692

open Polynomial MvPolynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **Lemma 3.4** (`lem:vandermonde-coefficient-bound` of `arXiv:2609.18692`):
if `A ⊂ K` is finite, `H_a ∈ K[z]` for each `a ∈ A`, and
`∑_{a ∈ A} H_a(τ + a x) = F(x)` in `K[τ, x]` where `deg F ≥ 2`, then `|A| ≥ deg F + 1`. -/
theorem vandermonde_coefficient_bound {A : Finset K} (H : K → K[X]) {F : K[X]}
    (hdeg : 2 ≤ F.natDegree)
    (heq : ∑ a ∈ A, Polynomial.aeval (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C a * MvPolynomial.X 1) (H a) =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) F) :
    F.natDegree + 1 ≤ A.card := by
  classical
  set M := A.sup fun a => (H a).natDegree
  have hcoeff_aeval : ∀ (p : K[X]) (a : K) (d i : ℕ), p.natDegree ≤ d → i ≤ d →
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) p).coeff
        (Finsupp.single 0 (d - i) + Finsupp.single 1 i) =
      (d.choose i : K) * p.coeff d * a ^ i := by
    intro p a d i hpd hid
    have hterm_aux : ∀ (c : K) (u v b : ℕ),
        MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ u *
          (MvPolynomial.C a * MvPolynomial.X 1) ^ v * (b : MvPolynomial (Fin 2) K)) =
        MvPolynomial.monomial (Finsupp.single 0 u + Finsupp.single 1 v)
          ((b : K) * c * a ^ v) := by
      intro c u v b
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_eq_natCast]
      calc
        MvPolynomial.C c * (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) u) 1 *
            (MvPolynomial.C (a ^ v) * MvPolynomial.monomial (Finsupp.single 1 v) 1) *
            MvPolynomial.C (b : K))
          = MvPolynomial.C ((b : K) * c * a ^ v) *
              (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) u) 1 *
                MvPolynomial.monomial (Finsupp.single 1 v) 1) := by
              simp only [map_mul]; ring
        _ = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) u + Finsupp.single 1 v)
              ((b : K) * c * a ^ v) := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hpd),
      MvPolynomial.coeff_sum]
    simp only [MvPolynomial.algebraMap_eq]
    rw [Finset.sum_eq_single d]
    · rw [add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single (d - i)]
      · have hsub : d - (d - i) = i := by omega
        rw [hsub, Nat.choose_symm hid, hterm_aux, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro k hk hkne
        rw [hterm_aux, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq'
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq'
        exact hkne (by simpa using h0)
      · intro hmem; simp only [Finset.mem_range, not_lt] at hmem; omega
    · intro k hk hkd
      have hklt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
      rw [add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hterm_aux, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq'
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq'
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq'
      simp at h0 h1
      omega
    · intro hmem; simp at hmem
  -- Step 1: `F.natDegree ≤ M`
  have hFM : F.natDegree ≤ M := by
    by_contra hlt
    push Not at hlt
    have hc := congrArg (fun q : MvPolynomial (Fin 2) K =>
      q.coeff (Finsupp.single 1 F.natDegree)) heq
    have hRHS : (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) F).coeff
        (Finsupp.single 1 F.natDegree) = F.leadingCoeff := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single F.natDegree]
      · rw [MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl, Polynomial.leadingCoeff]
      · intro k _ hkn
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
        intro h1
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
        exact hkn (by simpa using this)
      · intro hmem; simp at hmem
    have hLHS : (∑ a ∈ A, Polynomial.aeval (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C a * MvPolynomial.X 1) (H a)).coeff (Finsupp.single 1 F.natDegree) = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hdeg_a : (H a).natDegree ≤ M := Finset.le_sup (f := fun b => (H b).natDegree) ha
      have h0 := hcoeff_aeval (H a) a F.natDegree F.natDegree (by omega) le_rfl
      simp only [tsub_self, Finsupp.single_zero, zero_add] at h0
      rw [h0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (H a).natDegree < F.natDegree)]
      ring
    rw [hLHS, hRHS] at hc
    have hFne : F ≠ 0 := by intro h0; simp [h0] at hdeg
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne hc.symm
  -- Step 2: There exists `a₀ ∈ A` with `(H a₀).coeff M ≠ 0`
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hM0 : M = 0 := by simp [M, hemp]
    omega
  obtain ⟨a₀, ha₀, hMa₀⟩ := Finset.exists_mem_eq_sup A hAne (fun a => (H a).natDegree)
  have hlead_ne : (H a₀).coeff M ≠ 0 := by
    have hMeq : M = (H a₀).natDegree := hMa₀
    rw [hMeq]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h0
    have : M = 0 := by rw [hMeq, h0]; simp
    omega
  -- Step 3: For every `i < M`, `∑_{a ∈ A} (H a).coeff M * a^i = 0`
  have hvan : ∀ i : ℕ, i < M → ∑ a ∈ A, (H a).coeff M * a ^ i = 0 := by
    intro i hi
    have hc := congrArg (fun q : MvPolynomial (Fin 2) K =>
      q.coeff (Finsupp.single 0 (M - i) + Finsupp.single 1 i)) heq
    have hRHS : (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) F).coeff
        (Finsupp.single 0 (M - i) + Finsupp.single 1 i) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h1
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
      simp at h0
      omega
    have hLHS : (∑ a ∈ A, Polynomial.aeval (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C a * MvPolynomial.X 1) (H a)).coeff
          (Finsupp.single 0 (M - i) + Finsupp.single 1 i) =
        (M.choose i : K) * ∑ a ∈ A, (H a).coeff M * a ^ i := by
      rw [MvPolynomial.coeff_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdeg_a : (H a).natDegree ≤ M := Finset.le_sup (f := fun b => (H b).natDegree) ha
      rw [hcoeff_aeval (H a) a M i hdeg_a hi.le]
      ring
    rw [hLHS, hRHS] at hc
    have hcho_ne : (M.choose i : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hi.le).ne'
    exact (mul_eq_zero.mp hc).resolve_left hcho_ne
  -- Step 4: Lagrange annihilator polynomial forces `M + 1 ≤ A.card`
  by_contra hlt
  push Not at hlt
  have hcard_le : A.card ≤ M := by omega
  let P : K[X] := ∏ b ∈ A.erase a₀, (Polynomial.X - Polynomial.C b)
  have hPdeg : P.natDegree < M := by
    have hle : P.natDegree ≤ (A.erase a₀).card := by
      dsimp only [P]
      refine Finset.induction_on (A.erase a₀) (by simp) fun b s hbs ihs => ?_
      rw [Finset.prod_insert hbs, Finset.card_insert_of_notMem hbs]
      have h1 : (Polynomial.X - Polynomial.C b).natDegree = 1 := Polynomial.natDegree_X_sub_C b
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hcard_erase : (A.erase a₀).card = A.card - 1 := Finset.card_erase_of_mem ha₀
    have hpos : 0 < A.card := Finset.card_pos.mpr hAne
    omega
  have hsum_zero : ∑ a ∈ A, (H a).coeff M * P.eval a = 0 := by
    have hexpand : ∀ a ∈ A, (H a).coeff M * P.eval a =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((H a).coeff M * a ^ i) := by
      intro a _
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_sum, hvan i (by have := Finset.mem_range.mp hi; omega), mul_zero]
  have hsum_single : ∑ a ∈ A, (H a).coeff M * P.eval a = (H a₀).coeff M * P.eval a₀ := by
    rw [Finset.sum_eq_single a₀]
    · intro a ha hne
      have hev : P.eval a = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, ha⟩) (by simp)
      rw [hev, mul_zero]
    · intro h; exact absurd ha₀ h
  rw [hsum_single] at hsum_zero
  have hPa0_ne : P.eval a₀ ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
  exact hlead_ne ((mul_eq_zero.mp hsum_zero).resolve_right hPa0_ne)

omit [CharZero K] in
/-- Helper invariant for a passive 2-register program: tracks the final affine state
`τ + c₁ + a₁ x` of the work register `u`, the set `V` of all `a`-coefficients visited by `u`,
the finite set `A ⊆ V` where `o` was updated, the accumulated `H_a(τ + a x)` contributions, and
the linear contribution `l_o * x` from direct input accesses to `o`. -/
private theorem width_two_decomp {o u : Fin 2} (hou : u ≠ o) (P : RegProg K 2)
    (hp : P.IsPassive o) (c₀ a₀ : K) :
    ∃ (c₁ a₁ l_o : K) (V A : Finset K) (H : K → K[X]),
      let s_u := (P.filter fun instr => instr.isInput && decide (instr.target = u)).length
      a₀ ∈ V ∧ a₁ ∈ V ∧ A ⊆ V ∧ V.card ≤ s_u + 1 ∧
      (1 ≤ s_u → a₁ = a₀ → V.card ≤ s_u) ∧
      (let init : Fin 2 → MvPolynomial (Fin 2) K :=
        fun j => if j = u then MvPolynomial.X 0 + MvPolynomial.C c₀ +
          MvPolynomial.C a₀ * MvPolynomial.X 1 else 0
       P.evalA (MvPolynomial.X 1) init u =
         MvPolynomial.X 0 + MvPolynomial.C c₁ + MvPolynomial.C a₁ * MvPolynomial.X 1 ∧
       P.evalA (MvPolynomial.X 1) init o =
         MvPolynomial.C l_o * MvPolynomial.X 1 +
           ∑ a ∈ A, Polynomial.aeval
             (MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1) (H a)) := by
  classical
  induction P generalizing c₀ a₀ with
  | nil =>
    refine ⟨c₀, a₀, 0, {a₀}, ∅, fun _ => 0, by simp, by simp, Finset.empty_subset _, by simp,
      fun h => by simp at h, ?_, ?_⟩
    · simp
    · simp [hou.symm]
  | cons instr P ih =>
    have h1 : instr.IsPassive o := hp instr (List.mem_cons_self ..)
    have hP : RegProg.IsPassive o P := fun i hi => hp i (List.mem_cons_of_mem _ hi)
    have hfin2 : ∀ j : Fin 2, j = u ∨ j = o := by
      intro j; fin_cases j <;> fin_cases u <;> fin_cases o <;> simp_all
    cases instr with
    | basic i p hvar =>
      rcases hfin2 i with hi | hi
      · subst i
        have hpvars : p.vars = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
          rcases hfin2 j with hj' | hj'
          · subst j; exact hvar hj
          · subst j; exact (RegInstr.isPassive_basic o u p hvar).mp h1 hj
        set c_add := p.coeff 0
        have hpC : p = MvPolynomial.C c_add := MvPolynomial.vars_eq_empty_iff_eq_C.mp hpvars
        obtain ⟨c₁, a₁, l_o, V, A, H, ha₀V, ha₁V, hAV, hVcard, hVret, heval_u, heval_o⟩ :=
          ih hP (c₀ + c_add) a₀
        have hst : Function.update (fun j : Fin 2 =>
            if j = u then MvPolynomial.X 0 + MvPolynomial.C c₀ +
              MvPolynomial.C a₀ * MvPolynomial.X 1 else 0) u
            ((MvPolynomial.X 0 + MvPolynomial.C c₀ +
              MvPolynomial.C a₀ * MvPolynomial.X 1) +
              algebraMap K (MvPolynomial (Fin 2) K) c_add) =
          (fun j : Fin 2 =>
            if j = u then MvPolynomial.X 0 + MvPolynomial.C (c₀ + c_add) +
              MvPolynomial.C a₀ * MvPolynomial.X 1 else 0) := by
          funext j
          by_cases hju : j = u
          · subst hju
            simp only [Function.update_self, ↓reduceIte, map_add, MvPolynomial.algebraMap_eq]
            ring
          · simp [hju]
        refine ⟨c₁, a₁, l_o, V, A, H, ha₀V, ha₁V, hAV, ?_, ?_, ?_, ?_⟩
        · simpa using hVcard
        · simpa using hVret
        · simp only [RegProg.evalA_cons, RegInstr.evalA_basic, hpC, MvPolynomial.aeval_C,
            ↓reduceIte]
          rw [hst]; exact heval_u
        · simp only [RegProg.evalA_cons, RegInstr.evalA_basic, hpC, MvPolynomial.aeval_C,
            ↓reduceIte]
          rw [hst]; exact heval_o
      · subst i
        let q_poly : K[X] := MvPolynomial.aeval
          (fun j : Fin 2 => if j = u then Polynomial.X + Polynomial.C c₀ else 0) p
        have hp_eval : MvPolynomial.aeval (fun j : Fin 2 =>
            if j = u then MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c₀ +
              MvPolynomial.C a₀ * MvPolynomial.X 1 else 0) p =
          Polynomial.aeval (MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C a₀ * MvPolynomial.X 1) q_poly := by
          have hcomp : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C a₀ * MvPolynomial.X 1)).comp
              (MvPolynomial.aeval (fun j : Fin 2 =>
                if j = u then Polynomial.X + Polynomial.C c₀ else 0)) =
            MvPolynomial.aeval (fun j : Fin 2 =>
              if j = u then MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c₀ +
                MvPolynomial.C a₀ * MvPolynomial.X 1 else 0) := by
            ext j
            simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X]
            by_cases hju : j = u
            · simp only [hju, ↓reduceIte, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
                MvPolynomial.algebraMap_eq]
              exact add_right_comm _ _ _
            · simp [hju]
          exact (AlgHom.congr_fun hcomp p).symm
        obtain ⟨c₁, a₁, l_o, V, A, H, ha₀V, ha₁V, hAV, hVcard, hVret, heval_u, heval_o⟩ :=
          ih hP c₀ a₀
        let A' : Finset K := insert a₀ A
        let H' : K → K[X] := fun a =>
          (if a = a₀ then q_poly else 0) + (if a ∈ A then H a else 0)
        have hpass_add := RegProg.evalA_passive_add hP (MvPolynomial.X (1 : Fin 2))
          (fun j : Fin 2 => if j = u then MvPolynomial.X 0 + MvPolynomial.C c₀ +
            MvPolynomial.C a₀ * MvPolynomial.X 1 else 0)
          (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C a₀ * MvPolynomial.X 1) q_poly)
        refine ⟨c₁, a₁, l_o, V, A', H', ha₀V, ha₁V, Finset.insert_subset ha₀V hAV,
          by simpa using hVcard, by simpa using hVret, ?_, ?_⟩
        · simp only [RegProg.evalA_cons, RegInstr.evalA_basic]
          rw [hp_eval, hpass_add, Function.update_of_ne hou, heval_u]
        · simp only [RegProg.evalA_cons, RegInstr.evalA_basic]
          rw [hp_eval, hpass_add, Function.update_self, heval_o]
          have hsum :
              ∑ a ∈ A', Polynomial.aeval
                (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) (H' a) =
              Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C a₀ * MvPolynomial.X 1) q_poly +
              ∑ a ∈ A, Polynomial.aeval
                (MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1) (H a) := by
            have hsplit : ∀ a ∈ A',
                Polynomial.aeval
                  (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a * MvPolynomial.X 1) (H' a) =
                (if a = a₀ then
                  Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1) q_poly
                else 0) +
                (if a ∈ A then
                  Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1) (H a)
                else 0) := by
              intro a _
              simp only [H', map_add]
              congr 1 <;> split_ifs <;> simp
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single a₀]
              · simp
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_insert_self a₀ A) h
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.subset_insert a₀ A)]
          rw [hsum]
          ring
    | input i lam =>
      rcases hfin2 i with hi | hi
      · subst i
        obtain ⟨c₁, a₁, l_o, V, A, H, ha₀V, ha₁V, hAV, hVcard, _, heval_u, heval_o⟩ :=
          ih hP c₀ (a₀ + lam)
        have hst : Function.update (fun j : Fin 2 =>
            if j = u then MvPolynomial.X 0 + MvPolynomial.C c₀ +
              MvPolynomial.C a₀ * MvPolynomial.X 1 else 0) u
            ((MvPolynomial.X 0 + MvPolynomial.C c₀ +
              MvPolynomial.C a₀ * MvPolynomial.X 1) +
              algebraMap K (MvPolynomial (Fin 2) K) lam * MvPolynomial.X 1) =
          (fun j : Fin 2 =>
            if j = u then MvPolynomial.X 0 + MvPolynomial.C c₀ +
              MvPolynomial.C (a₀ + lam) * MvPolynomial.X 1 else 0) := by
          funext j
          by_cases hju : j = u
          · subst hju
            simp only [Function.update_self, ↓reduceIte, map_add, MvPolynomial.algebraMap_eq]
            ring
          · simp [hju]
        have hs : ((RegInstr.input u lam :: P).filter fun inst =>
            inst.isInput && decide (inst.target = u)).length =
            (P.filter fun inst => inst.isInput && decide (inst.target = u)).length + 1 := by
          simp
        refine ⟨c₁, a₁, l_o, insert a₀ V, A, H, Finset.mem_insert_self a₀ V,
          Finset.mem_insert_of_mem ha₁V, hAV.trans (Finset.subset_insert a₀ V), ?_, ?_, ?_, ?_⟩
        · rw [hs]
          exact (Finset.card_insert_le a₀ V).trans (Nat.succ_le_succ hVcard)
        · intro _ haeq
          rw [hs]
          have hmem : a₀ ∈ V := haeq ▸ ha₁V
          rw [Finset.insert_eq_of_mem hmem]
          exact hVcard
        · simp only [RegProg.evalA_cons, RegInstr.evalA_input, ↓reduceIte]
          rw [hst]; exact heval_u
        · simp only [RegProg.evalA_cons, RegInstr.evalA_input, ↓reduceIte]
          rw [hst]; exact heval_o
      · subst i
        obtain ⟨c₁, a₁, l_o, V, A, H, ha₀V, ha₁V, hAV, hVcard, hVret, heval_u, heval_o⟩ :=
          ih hP c₀ a₀
        have hs : ((RegInstr.input o lam :: P).filter fun inst =>
            inst.isInput && decide (inst.target = u)).length =
            (P.filter fun inst => inst.isInput && decide (inst.target = u)).length := by
          simp [hou.symm]
        have hpass_add := RegProg.evalA_passive_add hP (MvPolynomial.X (1 : Fin 2))
          (fun j : Fin 2 => if j = u then MvPolynomial.X 0 + MvPolynomial.C c₀ +
            MvPolynomial.C a₀ * MvPolynomial.X 1 else 0)
          (MvPolynomial.C lam * MvPolynomial.X 1)
        refine ⟨c₁, a₁, l_o + lam, V, A, H, ha₀V, ha₁V, hAV,
          by rw [hs]; exact hVcard, by rw [hs]; exact hVret, ?_, ?_⟩
        · simp only [RegProg.evalA_cons, RegInstr.evalA_input, MvPolynomial.algebraMap_eq]
          rw [hpass_add, Function.update_of_ne hou, heval_u]
        · simp only [RegProg.evalA_cons, RegInstr.evalA_input, MvPolynomial.algebraMap_eq]
          rw [hpass_add, Function.update_self, heval_o, map_add]
          ring

/-- **Theorem 3.5** (`thm:width-two-frontier` of `arXiv:2609.18692`):
over any field `K` of characteristic `0`, for every `t ≥ 2`, `D_{2,K}^pass(t) = t - 1`. -/
theorem width_two_frontier {t : ℕ} (ht : 2 ≤ t) : DPass K 2 t = (t - 1 : ℕ) := by
  apply le_antisymm
  · rw [DPass_le_iff]
    intro f _ hin
    rcases hin with ⟨o, P, hp, hcnt, hc⟩
    by_cases hdeg2 : 2 ≤ f.natDegree
    · have hcpoly := RegProg.cleanlyComputes_iff_cleanlyComputesPoly.mp hc
      let u : Fin 2 := if o = 0 then 1 else 0
      have hou : u ≠ o := by
        fin_cases o <;> simp [u]
      obtain ⟨c₁, a₁, l_o, V, A, H, _, _, hAV, hVcard, hVret, heval_u, heval_o⟩ :=
        width_two_decomp hou P hp 0 0
      let init : Fin 2 → MvPolynomial (Fin 2) K :=
        fun j => if j = u then MvPolynomial.X 0 + MvPolynomial.C 0 +
          MvPolynomial.C 0 * MvPolynomial.X 1 else 0
      have hclean := hcpoly.evalA_eq (A := MvPolynomial (Fin 2) K) (MvPolynomial.X 1) init
      have hclean_u := congr_fun hclean u
      have hclean_o := congr_fun hclean o
      rw [heval_u, Function.update_of_ne hou] at hclean_u
      rw [heval_o, Function.update_self] at hclean_o
      simp only [init, ↓reduceIte, hou.symm, map_zero, add_zero, zero_mul,
        zero_add] at hclean_u hclean_o
      have ha1 : a₁ = 0 := by
        have h00 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : K))) hclean_u
        have h01 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 1 then (1 : K) else 0))
          hclean_u
        simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          zero_add, mul_zero, add_zero, mul_one, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
          ↓reduceIte] at h00 h01
        rw [h00, zero_add] at h01
        exact h01
      let F : K[X] := f - Polynomial.C l_o * Polynomial.X
      have hFdeg : F.natDegree = f.natDegree := by
        have hdeg_lin : (Polynomial.C l_o * Polynomial.X).natDegree < f.natDegree := by
          have : (Polynomial.C l_o * Polynomial.X).natDegree ≤ 1 :=
            Polynomial.natDegree_mul_le.trans (by simp)
          omega
        exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lin
      have hF_eq : ∑ a ∈ A, Polynomial.aeval (MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C a * MvPolynomial.X 1) (H a) =
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) F := by
        simp only [F, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq]
        linear_combination hclean_o
      have hA_lb : f.natDegree + 1 ≤ A.card := by
        rw [← hFdeg]
        exact vandermonde_coefficient_bound H (by omega) hF_eq
      have hV_lb : f.natDegree + 1 ≤ V.card := hA_lb.trans (Finset.card_le_card hAV)
      set s_u := (P.filter fun instr => instr.isInput && decide (instr.target = u)).length
      have hsu_le : s_u ≤ P.inputCount := by
        have hgen : ∀ Q : RegProg K 2,
            (Q.filter fun instr => instr.isInput && decide (instr.target = u)).length ≤
              Q.inputCount := by
          intro Q
          induction Q with
          | nil => simp
          | cons inst Q ih =>
            cases inst with
            | basic _ _ _ => simpa using ih
            | input j _ =>
              by_cases hju : j = u <;> simp [hju] <;> omega
        exact hgen P
      have hsu_pos : 1 ≤ s_u := by omega
      have hV_ub : V.card ≤ s_u := hVret hsu_pos ha1
      exact_mod_cast (show f.natDegree ≤ t - 1 by omega)
    · exact_mod_cast (show f.natDegree ≤ t - 1 by omega)
  · have hpow := finiteDiff_power_inRPPassPoly (K := K) (d := t - 1)
      (Or.inl ringChar.eq_zero)
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1] at hpow
    have hne : (Polynomial.X ^ (t - 1) : K[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hge := le_DPass_of_inRPPass hne hpow.inRPPass
    simpa using hge

end Papers.arxiv_2609_18692
