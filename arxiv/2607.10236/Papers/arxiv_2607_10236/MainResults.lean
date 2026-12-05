module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10236.CircuitConversion
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Mobius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semiprime Constant-Degree Hypothesis Circuits, Periodic Symmetric Functions, and Witnesses

This module completes the formalization of Krishan and Sarma (`arXiv:2607.10236`) under standard
Lean axioms:

* **Section 4 (`\label{sec:cdhapproach}`, `main.tex:513-567`)**: `SemiprimeCDHCircuit`
  (`MOD_p ∘ MOD_{p * q} ∘ AND_{d₀}`), Theorem 4.1 (`semiprime_cdh_alpha_torus_approx`),
  Theorem 1.3 (`even_semiprime_cdh_torus_approx`), and conditional superpolynomial lower bounds
  from Conjectures 4.1 and 1.1 (`semiprime_cdh_superpoly_of_alpha_conjecture`,
  `even_semiprime_cdh_superpoly_of_conjecture`).
* **Section 5 (`\label{sec:periodub}`, `main.tex:569-623`)**: `HasWeightPeriod`, representation of
  periodic symmetric Boolean functions as `modSetFun m A n`, and Theorem 1.2
  (`periodic_sym_torus_approx` and `symTorusDegree_periodic_le`).
* **Intended-domain joint-hypothesis non-vacuity witnesses** on `n = 4`, `m = 6` (`p = 2, q = 3`).

## Main definitions

* `Papers.arxiv_2607_10236.SemiprimeCDHCircuit`: depth-3 `MOD_p ∘ MOD_{p * q} ∘ AND_{d₀}`
  circuits (`main.tex:135-137, 516-517, 536-539`).
* `Papers.arxiv_2607_10236.HasWeightPeriod`: Hamming-weight periodicity `f(i) = f(i + m)`
  (`main.tex:96, 107`).
* `Papers.arxiv_2607_10236.semiprimeCDHDegreeBound`,
  `Papers.arxiv_2607_10236.periodicTorusDegreeBound`: explicit degree bounds for Theorems 4.1,
  1.3, and 1.2.

## Main results

* `Papers.arxiv_2607_10236.semiprime_cdh_alpha_torus_approx`: Theorem 4.1.
* `Papers.arxiv_2607_10236.even_semiprime_cdh_torus_approx`: Theorem 1.3.
* `Papers.arxiv_2607_10236.semiprime_cdh_superpoly_of_alpha_conjecture`,
  `Papers.arxiv_2607_10236.even_semiprime_cdh_superpoly_of_conjecture`: conditional CDH lower
  bounds from Conjectures 4.1 and 1.1 (`main.tex:140-150, 561-567`).
* `Papers.arxiv_2607_10236.periodic_sym_torus_approx`,
  `Papers.arxiv_2607_10236.symTorusDegree_periodic_le`: Theorem 1.2.
* `Papers.arxiv_2607_10236.witness_pure_sym_and_nested_cc0`,
  `Papers.arxiv_2607_10236.witness_semiprime_cdh_and`,
  `Papers.arxiv_2607_10236.witness_periodic_sym_bool`: non-degenerate `n = 4` joint-hypothesis
  witnesses.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 1. Section 4: `MOD_p ∘ MOD_{pq} ∘ AND_{d₀}` circuits and Theorems 4.1 & 1.3 -/

/-- **Depth-3 `MOD_p ∘ MOD_{p * q} ∘ AND_{d₀}` circuit (`main.tex:135-137, 516-517, 536-539`)**:
- `numAnd` bottom `AND` gates of fan-in at most `d₀` over `x₁, ..., xₙ`,
- `numMid` middle zero-accepting `MOD_{p * q}` gates over subsets of bottom `AND` gates,
- a top zero-accepting `MOD_p` output gate over `topWires ⊆ Fin numMid`. -/
@[ext]
structure SemiprimeCDHCircuit (n p q d₀ : ℕ) where
  /-- Number of bottom-layer `AND` gates. -/
  numAnd : ℕ
  /-- Input wire set of each bottom `AND` gate. -/
  andWires : Fin numAnd → Finset (Fin n)
  /-- Fan-in bound `≤ d₀` on every bottom `AND` gate. -/
  card_andWires_le : ∀ i : Fin numAnd, #(andWires i) ≤ d₀
  /-- Number of middle-layer `MOD_{p * q}` gates. -/
  numMid : ℕ
  /-- Incoming wire set from bottom `AND` gates into each middle `MOD_{p * q}` gate. -/
  midWires : Fin numMid → Finset (Fin numAnd)
  /-- Incoming wire set from middle `MOD_{p * q}` gates into the top `MOD_p` gate. -/
  topWires : Finset (Fin numMid)

namespace SemiprimeCDHCircuit

variable {n p q d₀ : ℕ} (C : SemiprimeCDHCircuit n p q d₀)

/-- Total node count `n + numAnd + numMid + 1` (inputs + bottom `AND` + middle `MOD_{pq}` + top
`MOD_p`). -/
@[expose] def size (C : SemiprimeCDHCircuit n p q d₀) : ℕ :=
  n + C.numAnd + C.numMid + 1

/-- Evaluation of bottom `AND` gate `i` on `x ∈ {0, 1}^n`. -/
@[expose] def evalAnd (x : Cslib.BitString n) (i : Fin C.numAnd) : Bool :=
  decide (∀ k ∈ C.andWires i, x k = true)

/-- Evaluation of middle zero-accepting `MOD_{p * q}` gate `j` on `x ∈ {0, 1}^n`. -/
@[expose] def evalMid (x : Cslib.BitString n) (j : Fin C.numMid) : Bool :=
  decide (#((C.midWires j).filter fun i => C.evalAnd x i = true) % (p * q) = 0)

/-- Output of the top zero-accepting `MOD_p` gate on `x ∈ {0, 1}^n`. -/
@[expose] def eval (x : Cslib.BitString n) : Bool :=
  decide (#(C.topWires.filter fun j => C.evalMid x j = true) % p = 0)

/-- `C` computes Boolean function `f : {0, 1}^n → {0, 1}`. -/
@[expose] def Computes (f : Cslib.BooleanFunction n) : Prop :=
  ∀ x : Cslib.BitString n, C.eval x = f x

end SemiprimeCDHCircuit

/-- Constant factor `O_{p, q, d₀}(1)` in the `O(log(n + s))` degree bound of Theorem 4.1. -/
@[expose] def semiprimeCDHDegreeConst (p q d₀ : ℕ) : ℕ :=
  let eCoef := p ^ 2 + 2 * p + 6
  max 1 d₀ * p ^ 3 + max 1 (p * q * d₀) * (8 * eCoef * (Nat.log 2 p + 1) * q)

/-- Explicit `O_{p, q, d₀}(log(n + s))` total-degree bound for Theorem 4.1 and Theorem 1.3. -/
@[expose] def semiprimeCDHDegreeBound (p q d₀ n s : ℕ) : ℕ :=
  semiprimeCDHDegreeConst p q d₀ * (Nat.log 2 (n + s + 4) + 2)

private noncomputable def andMonomial {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) ℤ :=
  ∏ k ∈ S, MvPolynomial.X k

private theorem totalDegree_andMonomial_le {n : ℕ} (S : Finset (Fin n)) :
    (andMonomial S).totalDegree ≤ #S := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact (sum_le_card_nsmul S (fun k => (MvPolynomial.X k : MvPolynomial (Fin n) ℤ).totalDegree) 1
    fun k _ => by simp).trans_eq (by simp)

private theorem eval_andMonomial {n : ℕ} (S : Finset (Fin n)) (x : Cslib.BitString n) :
    MvPolynomial.eval (boolPoint ℤ x) (andMonomial S) =
      Cslib.BitString.bitVal ℤ (decide (∀ k ∈ S, x k = true)) := by
  unfold andMonomial
  rw [MvPolynomial.eval_prod]
  by_cases hall : ∀ k ∈ S, x k = true
  · rw [decide_eq_true hall, Cslib.BitString.bitVal_true]
    exact prod_eq_one fun k hk => by simp [hall k hk]
  · rw [decide_eq_false hall, Cslib.BitString.bitVal_false]
    simp only [not_forall] at hall
    obtain ⟨k, hkS, hxk⟩ := hall
    have hxk_false : x k = false := Bool.eq_false_iff.2 hxk
    exact prod_eq_zero hkS (by simp [hxk_false])

private theorem eval_aeval_eq {σ τ R : Type*} [CommSemiring R] (v : τ → R)
    (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval v (f j)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P₁ j h₁ => simp [h₁]

private theorem eval_aeval_andMonomial {n m : ℕ} (W : Fin m → Finset (Fin n))
    (P : MvPolynomial (Fin m) ℤ) (x : Cslib.BitString n) :
    MvPolynomial.eval (boolPoint ℤ x) (MvPolynomial.aeval (fun i => andMonomial (W i)) P) =
      MvPolynomial.eval (boolPoint ℤ fun i => decide (∀ k ∈ W i, x k = true)) P := by
  have hv : (fun j => MvPolynomial.eval (boolPoint ℤ x) (andMonomial (W j))) =
      boolPoint ℤ fun i => decide (∀ k ∈ W i, x k = true) :=
    funext fun i => eval_andMonomial (W i) x
  rw [eval_aeval_eq, hv]

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {M : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD M]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem int_modEq_prod {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {M : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD M]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [ZMOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem multiset_countP_eq_of_decidablePred {α : Type*} (p : α → Prop)
    (d₁ d₂ : DecidablePred p) (s : Multiset α) :
    @Multiset.countP α p d₁ s = @Multiset.countP α p d₂ s := by
  cases Subsingleton.elim d₁ d₂
  rfl

private theorem eval_modEq_of_pointwise {σ : Type*} {v w : σ → ℤ} {M : ℤ}
    (hvw : ∀ i : σ, v i ≡ w i [ZMOD M]) (P : MvPolynomial σ ℤ) :
    MvPolynomial.eval v P ≡ MvPolynomial.eval w P [ZMOD M] := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact Int.ModEq.rfl
  | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | mul_X _ i h₁ => simp only [map_mul, MvPolynomial.eval_X]; exact h₁.mul (hvw i)

private theorem totalDegree_C_mul_map_le {n : ℕ} (c : ℝ) (Q : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.C c * Q.map (Int.castRingHom ℝ)).totalDegree ≤ Q.totalDegree := by
  classical
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact Finset.sup_le fun d hd => MvPolynomial.le_totalDegree (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hd
    exact MvPolynomial.mem_support_iff.2 fun h0 => hd (by rw [h0, map_zero]))

private theorem eval_C_inv_mul_map_boolPoint {n : ℕ} (d : ℝ) (x : Cslib.BitString n)
    (Q : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.eval (boolPoint ℝ x) (MvPolynomial.C d⁻¹ * Q.map (Int.castRingHom ℝ)) =
      (MvPolynomial.eval (boolPoint ℤ x) Q : ℝ) / d := by
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, inv_mul_eq_div]
  congr 1
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P₁ i h₁ =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, h₁, boolPoint_apply, Int.cast_mul]
    congr 1
    cases x i <;> simp [Cslib.BitString.bitVal]

private theorem card_filter_fin_get_eq_multiset_countP {α : Type*} (p : α → Prop)
    [DecidablePred p] :
    ∀ L : List α,
      #((univ : Finset (Fin L.length)).filter fun t => p (L.get t)) =
        (L : Multiset α).countP p
  | [] => by simp
  | a :: L => by
      let f : Fin (L.length + 1) → ℕ := fun t => if p ((a :: L).get t) then 1 else 0
      have h1 : #((univ : Finset (Fin (a :: L).length)).filter fun t => p ((a :: L).get t)) =
          ∑ t : Fin (L.length + 1), f t := Finset.card_filter _ _
      have h2 : (∑ t : Fin (L.length + 1), f t) =
          (if p a then 1 else 0) +
            #((univ : Finset (Fin L.length)).filter fun t => p (L.get t)) := by
        rw [Fin.sum_univ_succ, Finset.card_filter]; rfl
      have h3 : ((a :: L : List α) : Multiset α).countP p =
          Multiset.countP p (L : Multiset α) + (if p a then 1 else 0) :=
        Multiset.countP_cons p a (L : Multiset α)
      rw [h1, h2, h3, card_filter_fin_get_eq_multiset_countP p L, add_comm]

private theorem polyNorm1_finsetPrimePowIndicator_le_two_mul {σ : Type*} {q s : ℕ}
    (hq : IsPrimePow q) {W : Finset σ} (hW : #W ≤ s) :
    polyNorm1 (finsetPrimePowIndicator q W) ≤ 2 * (s + 2) ^ q := by
  have hsub := polyNorm1_one_sub_finsetPrimePowIndicator_le hq hW
  have heq : finsetPrimePowIndicator q W = 1 - (1 - finsetPrimePowIndicator q W) := by ring
  rw [heq]
  have h1 : 1 ≤ (s + 2) ^ q := Nat.one_le_pow _ _ (by omega)
  calc polyNorm1 (1 - (1 - finsetPrimePowIndicator q W))
      ≤ polyNorm1 (1 : MvPolynomial σ ℤ) + polyNorm1 (1 - finsetPrimePowIndicator q W) :=
        polyNorm1_sub_le _ _
    _ ≤ 1 + (s + 2) ^ q := by rw [polyNorm1_one]; exact Nat.add_le_add_left hsub 1
    _ ≤ 2 * (s + 2) ^ q := by omega

private theorem card_support_le_totalDegree {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    #d.support ≤ P.totalDegree := by
  have hle : (d.sum fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
  refine (le_trans ?_ hle)
  rw [Finsupp.sum]
  calc #d.support = ∑ _i ∈ d.support, 1 := by simp
    _ ≤ ∑ i ∈ d.support, d i := Finset.sum_le_sum fun i hi =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)

/-- **Theorem 4.1 (`\label{thm:cdhapprox}`, `main.tex:536-539`)**: for any primes `p, q`, fan-in
`d₀`, `n ≥ 1`, and `MOD_p ∘ MOD_{p * q} ∘ AND_{d₀}` circuit `C : SemiprimeCDHCircuit n p q d₀`,
there exists a `(1 / p)`-torus polynomial approximating `C.eval` within `1 / (20 * n)` error of
degree at most `semiprimeCDHDegreeBound p q d₀ n C.size = O_{p, q, d₀}(log(n + C.size))`. -/
theorem semiprime_cdh_alpha_torus_approx {n p q d₀ : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hq : q.Prime) (C : SemiprimeCDHCircuit n p q d₀) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ semiprimeCDHDegreeBound p q d₀ n C.size ∧
      IsAlphaTorusApprox (1 / (p : ℝ)) P C.eval (1 / (20 * (n : ℝ))) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set L := Nat.log 2 (n + C.size + 4) + 2
  have hL2 : 2 ≤ L := by unfold L; omega
  by_cases hpq : p = q
  · -- Degenerate prime-square semiprime `p = q` (`p * q = p ^ 2`): exact `(1 / p)`-torus encoding
    -- of constant degree `≤ max 1 d₀ * p ^ 3` with zero error.
    subst hpq
    have hp_sq_pp : IsPrimePow (p ^ 2) := hp.isPrimePow.pow (by decide)
    have hp_sq_min : (p ^ 2).minFac = p := by
      have hmin : (p ^ 2).minFac.Prime := Nat.minFac_prime hp_sq_pp.ne_one
      exact ((hp.dvd_iff_eq hmin.ne_one).1 (hmin.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
    let Pmid : Fin C.numMid → MvPolynomial (Fin C.numAnd) ℤ :=
      fun j => finsetPrimePowIndicator (p ^ 2) (C.midWires j)
    let Py : MvPolynomial (Fin C.numAnd) ℤ :=
      MvPolynomial.aeval Pmid (finsetPrimePowIndicator p C.topWires)
    let Px : MvPolynomial (Fin n) ℤ :=
      MvPolynomial.aeval (fun i => andMonomial (C.andWires i)) Py
    let Preal : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C ((p : ℝ)⁻¹) * Px.map (Int.castRingHom ℝ)
    have hPx_deg : Preal.totalDegree ≤ semiprimeCDHDegreeBound p p d₀ n C.size := by
      have hPy : Py.totalDegree ≤ (p ^ 2 - 1) * (p - 1) :=
        (totalDegree_aeval_le_mul (b := p ^ 2 - 1)
          (fun j => totalDegree_finsetPrimePowIndicator_le hp_sq_pp _)
          (finsetPrimePowIndicator p C.topWires)).trans
          (Nat.mul_le_mul_left _ (totalDegree_finsetPrimePowIndicator_le hp.isPrimePow _))
      have hPx : Px.totalDegree ≤ max 1 d₀ * ((p ^ 2 - 1) * (p - 1)) :=
        (totalDegree_aeval_le_mul (b := max 1 d₀) (fun i =>
          (totalDegree_andMonomial_le _).trans ((C.card_andWires_le i).trans (le_max_right 1 d₀)))
          Py).trans (Nat.mul_le_mul_left _ hPy)
      have hPreal : Preal.totalDegree ≤ Px.totalDegree := totalDegree_C_mul_map_le _ Px
      have hbound : max 1 d₀ * ((p ^ 2 - 1) * (p - 1)) ≤
          semiprimeCDHDegreeBound p p d₀ n C.size := by
        have hp3 : (p ^ 2 - 1) * (p - 1) ≤ p ^ 3 :=
          (Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)).trans_eq (by ring)
        calc max 1 d₀ * ((p ^ 2 - 1) * (p - 1))
            ≤ max 1 d₀ * p ^ 3 := Nat.mul_le_mul_left _ hp3
          _ ≤ semiprimeCDHDegreeConst p p d₀ := Nat.le_add_right _ _
          _ ≤ semiprimeCDHDegreeConst p p d₀ * L := Nat.le_mul_of_pos_right _ (by omega)
      exact hPreal.trans (hPx.trans hbound)
    refine ⟨Preal, hPx_deg, ?_⟩
    have hdvd (x : Cslib.BitString n) :
        (p : ℤ) ∣ MvPolynomial.eval (boolPoint ℤ x) Px - Cslib.BitString.bitVal ℤ (C.eval x) := by
      have heval_x : MvPolynomial.eval (boolPoint ℤ x) Px =
          MvPolynomial.eval (boolPoint ℤ (C.evalAnd x)) Py :=
        eval_aeval_andMonomial C.andWires Py x
      have hmid_mod (j : Fin C.numMid) :
          MvPolynomial.eval (boolPoint ℤ (C.evalAnd x)) (Pmid j) ≡
            boolPoint ℤ (C.evalMid x) j [ZMOD (p : ℤ)] := by
        have h := eval_finsetPrimePowIndicator_modEq hp_sq_pp (C.midWires j) (C.evalAnd x)
        rw [hp_sq_min] at h
        have hrhs : boolPoint ℤ (C.evalMid x) j =
            Cslib.BitString.bitVal ℤ
              (decide (#((C.midWires j).filter fun i => C.evalAnd x i = true) % p ^ 2 = 0)) := by
          simp only [boolPoint_apply, SemiprimeCDHCircuit.evalMid, sq]
        rw [hrhs]
        exact h
      have hPy_mod : MvPolynomial.eval (boolPoint ℤ (C.evalAnd x)) Py ≡
          MvPolynomial.eval (boolPoint ℤ (C.evalMid x))
            (finsetPrimePowIndicator p C.topWires) [ZMOD (p : ℤ)] := by
        rw [eval_aeval_eq]
        exact eval_modEq_of_pointwise hmid_mod _
      have htop_mod : MvPolynomial.eval (boolPoint ℤ (C.evalMid x))
          (finsetPrimePowIndicator p C.topWires) ≡
          Cslib.BitString.bitVal ℤ (C.eval x) [ZMOD (p : ℤ)] := by
        have h := eval_finsetPrimePowIndicator_modEq hp.isPrimePow C.topWires (C.evalMid x)
        rwa [hp.minFac_eq] at h
      have htot := (heval_x ▸ hPy_mod).trans htop_mod
      simpa only [neg_sub] using (Int.modEq_iff_dvd.1 htot).neg_right
    choose Z hZ using hdvd
    refine ⟨by positivity, by rw [div_lt_one hp_pos]; linarith, by positivity, Z, fun x => ?_⟩
    have hevalR : MvPolynomial.eval (boolPoint ℝ x) Preal =
        (MvPolynomial.eval (boolPoint ℤ x) Px : ℝ) / (p : ℝ) :=
      eval_C_inv_mul_map_boolPoint (p : ℝ) x Px
    have hZx : (MvPolynomial.eval (boolPoint ℤ x) Px : ℝ) =
        (p : ℝ) * (Z x : ℝ) + Cslib.BitString.bitVal ℝ (C.eval x) := by
      have h1 := eq_add_of_sub_eq' (hZ x)
      have hcast : (MvPolynomial.eval (boolPoint ℤ x) Px : ℝ) =
          ((Cslib.BitString.bitVal ℤ (C.eval x) + (p : ℤ) * Z x : ℤ) : ℝ) := by rw [← h1]
      have hb : (Cslib.BitString.bitVal ℤ (C.eval x) : ℝ) = Cslib.BitString.bitVal ℝ (C.eval x) :=
        by cases C.eval x <;> simp [Cslib.BitString.bitVal]
      push_cast at hcast
      linarith
    rw [hevalR, hZx]
    have hzero : ((p : ℝ) * (Z x : ℝ) + Cslib.BitString.bitVal ℝ (C.eval x)) / (p : ℝ) -
        ((Z x : ℝ) + 1 / (p : ℝ) * Cslib.BitString.bitVal ℝ (C.eval x)) = 0 := by
      field_simp
      ring
    rw [hzero, abs_zero]
    positivity
  · -- Distinct primes `p ≠ q`: Chinese Remainder decomposition `MOD_{p * q} = MOD_p ∧ MOD_q`,
    -- Möbius collapse of `AND_{≤ p - 1} ∘ MOD_q ∘ AND_{≤ d₀}` to a single `MOD_q` gate, and
    -- Lemma 4.1 (`modGateBaseIntPoly`) at uniform scale `ℓ`.
    have hcop : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.2 fun hdvd => hpq ((hq.dvd_iff_eq hp.ne_one).1 hdvd).symm
    let midP (j : Fin C.numMid) (y : Cslib.BitString C.numAnd) : Bool :=
      decide (#((C.midWires j).filter fun i => y i = true) % p = 0)
    let midQ (j : Fin C.numMid) (y : Cslib.BitString C.numAnd) : Bool :=
      decide (#((C.midWires j).filter fun i => y i = true) % q = 0)
    have hevalMid_split (x : Cslib.BitString n) (j : Fin C.numMid) :
        C.evalMid x j = (midP j (C.evalAnd x) && midQ j (C.evalAnd x)) := by
      dsimp only [SemiprimeCDHCircuit.evalMid, midP, midQ]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero,
        ← Nat.dvd_iff_mod_eq_zero]
      exact ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨hp_d, hq_d⟩ => hcop.mul_dvd_of_dvd_of_dvd hp_d hq_d⟩
    let F : MvPolynomial (Fin C.numMid) ℤ := finsetPrimePowIndicator p C.topWires
    have hF_deg : F.totalDegree ≤ p - 1 :=
      totalDegree_finsetPrimePowIndicator_le hp.isPrimePow C.topWires
    have hF_norm : polyNorm1 F ≤ 2 * (C.size + 2) ^ p :=
      polyNorm1_finsetPrimePowIndicator_le_two_mul hp.isPrimePow
        ((card_le_univ C.topWires).trans (by simp [SemiprimeCDHCircuit.size]; omega))
    -- Precision `e = (p^2 + 2p + 6) * L = O_p(log(n + C.size))` and uniform `MOD_q` fan-in bound.
    let eCoef := p ^ 2 + 2 * p + 6
    let e := eCoef * L
    have he2 : 2 ≤ e := by dsimp only [e, eCoef]; nlinarith [hL2]
    have he1 : 1 ≤ e := by omega
    let Dq := (p - 1) * (q - 1)
    let Nmax := q * (C.numAnd + 1) ^ Dq
    let ℓ := modGateBaseScale p q e Nmax
    -- Construct for each `d ∈ F.support` the mod-`p` polynomial `AX d` and lifted `MOD_q`
    -- polynomial `QX d`.
    let Ad (d : Fin C.numMid →₀ ℕ) : MvPolynomial (Fin C.numAnd) ℤ :=
      ∏ j ∈ d.support, finsetPrimePowIndicator p (C.midWires j)
    let AX (d : Fin C.numMid →₀ ℕ) : MvPolynomial (Fin n) ℤ :=
      MvPolynomial.aeval (fun i => andMonomial (C.andWires i)) (Ad d)
    have hQX_exists (d : Fin C.numMid →₀ ℕ) (hd : d ∈ F.support) :
        ∃ QX : MvPolynomial (Fin n) ℤ,
          QX.totalDegree ≤ max 1 (p * q * d₀) * (2 * modGateAmpExp p e * q) ∧
          ∀ x : Cslib.BitString n, ∃ Ed : ℤ,
            0 ≤ Ed ∧ Ed ≤ (p : ℤ) ^ (ℓ - e) ∧
            MvPolynomial.eval (boolPoint ℤ x) QX ≡
              Cslib.BitString.bitVal ℤ (decide (∀ j ∈ d.support, midQ j (C.evalAnd x) = true)) *
                (p : ℤ) ^ ℓ + Ed [ZMOD (p : ℤ) ^ (ℓ + 1)] := by
      have hd_card : #d.support ≤ p - 1 := (card_support_le_totalDegree hd).trans hF_deg
      let Pq : MvPolynomial (Fin C.numAnd) ℤ :=
        1 - ∏ j ∈ d.support, finsetPrimePowIndicator q (C.midWires j)
      have hPq_deg : Pq.totalDegree ≤ Dq := by
        refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc (∑ j ∈ d.support, (finsetPrimePowIndicator q (C.midWires j)).totalDegree)
            ≤ ∑ _j ∈ d.support, (q - 1) :=
              Finset.sum_le_sum fun j _ =>
                totalDegree_finsetPrimePowIndicator_le hq.isPrimePow _
          _ = #d.support * (q - 1) := by simp
          _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ hd_card
      let cq : (Fin C.numAnd → Bool) → ℤ :=
        fun y => MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (y i)) Pq
      have hcq_low : cq ∈ Cslib.BitString.lowDegree ℤ (Fin C.numAnd) Dq :=
        Cslib.BitString.eval_mem_lowDegree Pq hPq_deg
      obtain ⟨G_ms, hG_fan, hG_card, hG_mod⟩ :=
        Cslib.Circuits.Boolean.SymAnd.exists_countP_modEq_of_mem_lowDegree hcq_low hq.pos
      -- Induct on `G_ms` to get an explicit `List (Finset (Fin C.numAnd))`.
      obtain ⟨Lg, rfl⟩ : ∃ Lg : List (Finset (Fin C.numAnd)), (Lg : Multiset _) = G_ms :=
        ⟨Quotient.out G_ms, Quotient.out_eq G_ms⟩
      let Nd := Lg.length
      have hNd_le : Nd ≤ Nmax := by
        simpa [Nd, Nmax] using hG_card
      let St (t : Fin Nd) : Finset (Fin n) := (Lg.get t).biUnion C.andWires
      have hSt_card (t : Fin Nd) : #(St t) ≤ p * q * d₀ := by
        have hmem : Lg.get t ∈ (Lg : Multiset _) := Multiset.mem_coe.2 (List.get_mem Lg t)
        have hfan : #(Lg.get t) ≤ Dq := hG_fan _ hmem
        calc #(St t) ≤ ∑ i ∈ Lg.get t, #(C.andWires i) := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Lg.get t, d₀ := Finset.sum_le_sum fun i _ => C.card_andWires_le i
          _ = #(Lg.get t) * d₀ := by simp
          _ ≤ Dq * d₀ := Nat.mul_le_mul_right d₀ hfan
          _ ≤ p * q * d₀ := Nat.mul_le_mul_right d₀
              (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1))
      let QX : MvPolynomial (Fin n) ℤ :=
        MvPolynomial.aeval (fun t : Fin Nd => andMonomial (St t))
          (modGateBaseIntPoly p q e Nmax Nd)
      have hQX_deg : QX.totalDegree ≤ max 1 (p * q * d₀) * (2 * modGateAmpExp p e * q) :=
        (totalDegree_aeval_le_mul (b := max 1 (p * q * d₀)) (fun t =>
          (totalDegree_andMonomial_le _).trans ((hSt_card t).trans (le_max_right 1 _)))
          (modGateBaseIntPoly p q e Nmax Nd)).trans
          (Nat.mul_le_mul_left _ (totalDegree_modGateBaseIntPoly_le hq.isPrimePow))
      have hbase := modGateBaseIntPoly_isIntBaseApprox (p := p) (q := q) (e := e) (N := Nmax)
        (n := Nd) hq.isPrimePow hp2 he1 hNd_le
      refine ⟨QX, hQX_deg, fun x => ?_⟩
      let wBool : Cslib.BitString Nd := fun t => decide (∀ k ∈ St t, x k = true)
      have hwBool_eq (t : Fin Nd) :
          wBool t = decide (∀ i ∈ Lg.get t, C.evalAnd x i = true) := by
        rw [Bool.eq_iff_iff]
        change decide (∀ k ∈ St t, x k = true) = true ↔
          decide (∀ i ∈ Lg.get t, C.evalAnd x i = true) = true
        rw [decide_eq_true_eq, decide_eq_true_eq]
        simp only [St, SemiprimeCDHCircuit.evalAnd, mem_biUnion, decide_eq_true_eq]
        exact ⟨fun h i hi k hk => h k ⟨i, hi, hk⟩,
          fun h k ⟨i, hi, hk⟩ => h i hi k hk⟩
      have hmodZero_eq : modZeroFun q Nd wBool =
          decide (∀ j ∈ d.support, midQ j (C.evalAnd x) = true) := by
        rw [Bool.eq_iff_iff, modZeroFun_eq_true_iff, decide_eq_true_eq]
        have hfilt_eq : Cslib.BitString.weight wBool =
            Multiset.countP (fun S => ∀ i ∈ S, C.evalAnd x i = true)
              (Lg : Multiset (Finset (Fin C.numAnd))) := by
          rw [Cslib.BitString.weight, ← card_filter_fin_get_eq_multiset_countP
            (fun S => ∀ i ∈ S, C.evalAnd x i = true) Lg]
          congr 1
          ext t
          simp [hwBool_eq t]
        rw [hfilt_eq]
        set cnt := Multiset.countP (fun S => ∀ i ∈ S, C.evalAnd x i = true)
          (Lg : Multiset (Finset (Fin C.numAnd)))
        have hcnt_cq : (cnt : ℤ) ≡ cq (C.evalAnd x) [ZMOD (q : ℤ)] := by
          refine Eq.subst (motive := fun n : ℕ => (n : ℤ) ≡ cq (C.evalAnd x) [ZMOD (q : ℤ)])
            ?_ (hG_mod (C.evalAnd x))
          exact multiset_countP_eq_of_decidablePred _ _ _ _
        -- Compare `cq (C.evalAnd x)` mod `q` with `1 - ∏ j ∈ d.support, bitVal ℤ (midQ j ...)`.
        have hcq_mod : cq (C.evalAnd x) ≡
            1 - ∏ j ∈ d.support, Cslib.BitString.bitVal ℤ (midQ j (C.evalAnd x))
              [ZMOD (q : ℤ)] := by
          dsimp only [cq, Pq]
          rw [map_sub, map_one, MvPolynomial.eval_prod]
          refine Int.ModEq.sub_left 1 (int_modEq_prod d.support fun j _ => ?_)
          have h := eval_finsetPrimePowIndicator_modEq hq.isPrimePow (C.midWires j) (C.evalAnd x)
          rwa [hq.minFac_eq] at h
        have hcomb := hcnt_cq.trans hcq_mod
        by_cases hall : ∀ j ∈ d.support, midQ j (C.evalAnd x) = true
        · have hprod1 : (∏ j ∈ d.support, Cslib.BitString.bitVal ℤ (midQ j (C.evalAnd x))) = 1 :=
            prod_eq_one fun j hj => by simp [hall j hj]
          rw [hprod1, sub_self] at hcomb
          have hdvd_nat : q ∣ cnt := by
            have := Int.dvd_of_emod_eq_zero hcomb
            exact_mod_cast this
          exact ⟨fun _ => hall, fun _ => Nat.mod_eq_zero_of_dvd hdvd_nat⟩
        · simp only [not_forall] at hall
          obtain ⟨j₀, hj₀, hmj₀⟩ := hall
          have hfalse : midQ j₀ (C.evalAnd x) = false := Bool.eq_false_iff.2 hmj₀
          have hprod0 : (∏ j ∈ d.support, Cslib.BitString.bitVal ℤ (midQ j (C.evalAnd x))) = 0 :=
            prod_eq_zero hj₀ (by simp [hfalse])
          rw [hprod0, sub_zero] at hcomb
          have hnot_zero : cnt % q ≠ 0 := by
            intro h0
            have hdvd1 : (q : ℤ) ∣ 1 := by
              have hcnt0 : (cnt : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
                exact_mod_cast h0
              have h01 : (0 : ℤ) ≡ 1 [ZMOD (q : ℤ)] := hcnt0.symm.trans hcomb
              simpa using Int.modEq_iff_dvd.1 h01
            have hq_le1 : (q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
            have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
            omega
          exact ⟨fun h0 => absurd h0 hnot_zero,
            fun h => absurd (h j₀ hj₀) (by simp [hfalse])⟩
      obtain ⟨Ed, hEd0, hEd_le, hEd_mod⟩ := hbase.2 wBool
      have heval_QX : MvPolynomial.eval (boolPoint ℤ x) QX =
          MvPolynomial.eval (boolPoint ℤ wBool) (modGateBaseIntPoly p q e Nmax Nd) :=
        eval_aeval_andMonomial St _ x
      have hdvd_p1 : ((p : ℤ) ^ (ℓ + 1)) ∣ ((p : ℤ) ^ (ℓ + e)) :=
        pow_dvd_pow (p : ℤ) (by omega)
      have hEd_mod1 : MvPolynomial.eval (boolPoint ℤ x) QX ≡
          Cslib.BitString.bitVal ℤ (decide (∀ j ∈ d.support, midQ j (C.evalAnd x) = true)) *
            (p : ℤ) ^ ℓ + Ed [ZMOD (p : ℤ) ^ (ℓ + 1)] := by
        rw [heval_QX, ← hmodZero_eq]
        exact Int.ModEq.of_dvd hdvd_p1 hEd_mod
      exact ⟨Ed, hEd0, hEd_le, hEd_mod1⟩
    choose QX hQX_deg hQX_spec using fun d : F.support => hQX_exists d.1 d.2
    let Qtotal : MvPolynomial (Fin n) ℤ :=
      ∑ d : F.support, MvPolynomial.C (F.coeff d.1) * AX d.1 * QX d
    let Preal : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C (((p : ℝ) ^ (ℓ + 1))⁻¹) * Qtotal.map (Int.castRingHom ℝ)
    -- Degree bound on `Preal`.
    have hPreal_deg : Preal.totalDegree ≤ semiprimeCDHDegreeBound p q d₀ n C.size := by
      refine (totalDegree_C_mul_map_le _ Qtotal).trans ?_
      have hQdeg : Qtotal.totalDegree ≤
          max 1 d₀ * p ^ 3 + max 1 (p * q * d₀) * (2 * modGateAmpExp p e * q) := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d _ => ?_)
        have hd_card : #d.1.support ≤ p - 1 := (card_support_le_totalDegree d.2).trans hF_deg
        have hAd_deg : (Ad d.1).totalDegree ≤ p ^ 2 := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc (∑ j ∈ d.1.support, (finsetPrimePowIndicator p (C.midWires j)).totalDegree)
              ≤ ∑ _j ∈ d.1.support, (p - 1) :=
                Finset.sum_le_sum fun j _ =>
                  totalDegree_finsetPrimePowIndicator_le hp.isPrimePow _
            _ = #d.1.support * (p - 1) := by simp
            _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hd_card
            _ ≤ p * p := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le p 1)
            _ = p ^ 2 := (sq p).symm
        have hAX_deg : (AX d.1).totalDegree ≤ max 1 d₀ * p ^ 3 := by
          have h1 : (AX d.1).totalDegree ≤ max 1 d₀ * p ^ 2 :=
            (totalDegree_aeval_le_mul (b := max 1 d₀) (fun i =>
              (totalDegree_andMonomial_le _).trans
                ((C.card_andWires_le i).trans (le_max_right 1 d₀)))
              (Ad d.1)).trans (Nat.mul_le_mul_left _ hAd_deg)
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by decide)))
        have hC_deg : (MvPolynomial.C (F.coeff d.1) : MvPolynomial (Fin n) ℤ).totalDegree = 0 :=
          MvPolynomial.totalDegree_C _
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        refine Nat.add_le_add ?_ (hQX_deg d)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC_deg, zero_add]; exact hAX_deg)
      have hamp : 2 * modGateAmpExp p e * q ≤ 8 * eCoef * (Nat.log 2 p + 1) * q * L := by
        calc 2 * modGateAmpExp p e * q
            ≤ 2 * (4 * e * (Nat.log 2 p + 1)) * q :=
              Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 (modGateAmpExp_le_four_mul he2))
          _ = 8 * eCoef * (Nat.log 2 p + 1) * q * L := by dsimp only [e]; ring
      calc Qtotal.totalDegree
          ≤ max 1 d₀ * p ^ 3 + max 1 (p * q * d₀) * (2 * modGateAmpExp p e * q) := hQdeg
        _ ≤ max 1 d₀ * p ^ 3 * L +
              max 1 (p * q * d₀) * (8 * eCoef * (Nat.log 2 p + 1) * q * L) :=
            Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
              (Nat.mul_le_mul_left _ hamp)
        _ = semiprimeCDHDegreeBound p q d₀ n C.size := by
            unfold semiprimeCDHDegreeBound semiprimeCDHDegreeConst
            dsimp only [L, eCoef]
            ring
    refine ⟨Preal, hPreal_deg, ?_⟩
    -- Pointwise `(1 / p)`-torus error analysis modulo `p ^ (ℓ + 1)`.
    have hB_Ad (d : F.support) (x : Cslib.BitString n) :
        (MvPolynomial.eval (boolPoint ℤ x) (AX d.1)).natAbs ≤
          2 ^ p * (C.size + 2) ^ (p ^ 2) := by
      have heval_eq : MvPolynomial.eval (boolPoint ℤ x) (AX d.1) =
          MvPolynomial.eval (boolPoint ℤ (C.evalAnd x)) (Ad d.1) :=
        eval_aeval_andMonomial C.andWires (Ad d.1) x
      rw [heval_eq]
      have hd_card : #d.1.support ≤ p :=
        ((card_support_le_totalDegree d.2).trans hF_deg).trans (Nat.sub_le p 1)
      have hnorm_Ad : polyNorm1 (Ad d.1) ≤ 2 ^ p * (C.size + 2) ^ (p ^ 2) := by
        refine (polyNorm1_prod_le _ _).trans ?_
        calc (∏ j ∈ d.1.support, polyNorm1 (finsetPrimePowIndicator p (C.midWires j)))
            ≤ ∏ _j ∈ d.1.support, (2 * (C.size + 2) ^ p) :=
              Finset.prod_le_prod fun j _ =>
                polyNorm1_finsetPrimePowIndicator_le_two_mul hp.isPrimePow
                  ((card_le_univ _).trans (by simp [SemiprimeCDHCircuit.size]; omega))
          _ = (2 * (C.size + 2) ^ p) ^ #d.1.support := by simp
          _ ≤ (2 * (C.size + 2) ^ p) ^ p :=
              Nat.pow_le_pow_right (by positivity) hd_card
          _ = 2 ^ p * (C.size + 2) ^ (p ^ 2) := by rw [mul_pow, ← pow_mul, sq]
      exact (natAbs_eval_le_polyNorm1_of_boolVal (Ad d.1) fun i => by
        cases C.evalAnd x i <;> simp [Cslib.BitString.bitVal]).trans hnorm_Ad
    let Btot : ℕ := (2 * (C.size + 2) ^ p) * (2 ^ p * (C.size + 2) ^ (p ^ 2))
    have hpoint (x : Cslib.BitString n) :
        ∃ Zx : ℤ,
          |MvPolynomial.eval (boolPoint ℝ x) Preal -
            ((Zx : ℝ) + 1 / (p : ℝ) * Cslib.BitString.bitVal ℝ (C.eval x))| ≤
            1 / (20 * (n : ℝ)) := by
      choose Ed hEd0 hEd_le hEd_mod using fun d : F.support => hQX_spec d x
      -- Congruence of `AX d` modulo `p`.
      have hAX_mod (d : F.support) :
          MvPolynomial.eval (boolPoint ℤ x) (AX d.1) ≡
            ∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midP j (C.evalAnd x)) [ZMOD (p : ℤ)] := by
        rw [eval_aeval_andMonomial C.andWires (Ad d.1) x]
        dsimp only [Ad]
        rw [MvPolynomial.eval_prod]
        refine int_modEq_prod d.1.support fun j _ => ?_
        have h := eval_finsetPrimePowIndicator_modEq hp.isPrimePow (C.midWires j) (C.evalAnd x)
        rwa [hp.minFac_eq] at h
      -- Termwise congruence modulo `p ^ (ℓ + 1)`.
      have hterm_mod (d : F.support) :
          F.coeff d.1 * MvPolynomial.eval (boolPoint ℤ x) (AX d.1) *
            MvPolynomial.eval (boolPoint ℤ x) (QX d) ≡
            (F.coeff d.1 *
              (∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midP j (C.evalAnd x))) *
              Cslib.BitString.bitVal ℤ (decide (∀ j ∈ d.1.support, midQ j (C.evalAnd x) = true))) *
              (p : ℤ) ^ ℓ +
              F.coeff d.1 * MvPolynomial.eval (boolPoint ℤ x) (AX d.1) * Ed d
            [ZMOD (p : ℤ) ^ (ℓ + 1)] := by
        obtain ⟨k₁, hk₁⟩ : (p : ℤ) ∣ MvPolynomial.eval (boolPoint ℤ x) (AX d.1) -
            ∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midP j (C.evalAnd x)) :=
          (Int.modEq_iff_dvd.1 (hAX_mod d)).neg_right |> fun h => by simpa [neg_sub] using h
        obtain ⟨k₂, hk₂⟩ : ((p : ℤ) ^ (ℓ + 1)) ∣ MvPolynomial.eval (boolPoint ℤ x) (QX d) -
            (Cslib.BitString.bitVal ℤ (decide (∀ j ∈ d.1.support, midQ j (C.evalAnd x) = true)) *
              (p : ℤ) ^ ℓ + Ed d) :=
          (Int.modEq_iff_dvd.1 (hEd_mod d)).neg_right |> fun h => by simpa [neg_sub] using h
        have ha_eq := eq_add_of_sub_eq' hk₁
        have hq_eq := eq_add_of_sub_eq' hk₂
        rw [Int.modEq_iff_dvd]
        set bp := ∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midP j (C.evalAnd x))
        set bq := Cslib.BitString.bitVal ℤ
          (decide (∀ j ∈ d.1.support, midQ j (C.evalAnd x) = true))
        refine ⟨-(F.coeff d.1 * k₁ * bq + F.coeff d.1 * (bp + (p : ℤ) * k₁) * k₂), ?_⟩
        rw [hq_eq, ha_eq, pow_succ']
        ring
      -- Sum congruence over `d : F.support`.
      let Etot : ℤ := ∑ d : F.support,
        F.coeff d.1 * MvPolynomial.eval (boolPoint ℤ x) (AX d.1) * Ed d
      have hmain_sum :
          (∑ d : F.support, F.coeff d.1 *
            (∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midP j (C.evalAnd x))) *
            Cslib.BitString.bitVal ℤ (decide (∀ j ∈ d.1.support, midQ j (C.evalAnd x) = true))) =
          MvPolynomial.eval (boolPoint ℤ (C.evalMid x)) F := by
        conv_rhs => rw [F.as_sum, MvPolynomial.eval_sum]
        rw [← Finset.sum_coe_sort F.support]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.eval_monomial, mul_assoc]
        congr 1
        rw [Finsupp.prod]
        have hbq : Cslib.BitString.bitVal ℤ
            (decide (∀ j ∈ d.1.support, midQ j (C.evalAnd x) = true)) =
            ∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midQ j (C.evalAnd x)) := by
          have := eval_andMonomial d.1.support (fun j => midQ j (C.evalAnd x))
          unfold andMonomial at this
          rw [MvPolynomial.eval_prod] at this
          simpa using this.symm
        rw [hbq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj_pos : d.1 j ≠ 0 := Finsupp.mem_support_iff.1 hj
        rw [boolPoint_apply, Cslib.BitString.bitVal_pow _ hj_pos, hevalMid_split x j]
        cases midP j (C.evalAnd x) <;> cases midQ j (C.evalAnd x) <;> rfl
      have hF_eval_mod : MvPolynomial.eval (boolPoint ℤ (C.evalMid x)) F ≡
          Cslib.BitString.bitVal ℤ (C.eval x) [ZMOD (p : ℤ)] := by
        have h := eval_finsetPrimePowIndicator_modEq hp.isPrimePow C.topWires (C.evalMid x)
        rwa [hp.minFac_eq] at h
      have hsum_mod : MvPolynomial.eval (boolPoint ℤ x) Qtotal ≡
          Cslib.BitString.bitVal ℤ (C.eval x) * (p : ℤ) ^ ℓ + Etot [ZMOD (p : ℤ) ^ (ℓ + 1)] := by
        have heval_Qtot : MvPolynomial.eval (boolPoint ℤ x) Qtotal =
            ∑ d : F.support, F.coeff d.1 * MvPolynomial.eval (boolPoint ℤ x) (AX d.1) *
              MvPolynomial.eval (boolPoint ℤ x) (QX d) := by
          dsimp only [Qtotal]
          rw [MvPolynomial.eval_sum]
          exact Finset.sum_congr rfl fun d _ => by
            rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
        rw [heval_Qtot]
        have h1 : (∑ d : F.support, F.coeff d.1 * MvPolynomial.eval (boolPoint ℤ x) (AX d.1) *
              MvPolynomial.eval (boolPoint ℤ x) (QX d)) ≡
            (∑ d : F.support, (F.coeff d.1 *
              (∏ j ∈ d.1.support, Cslib.BitString.bitVal ℤ (midP j (C.evalAnd x))) *
              Cslib.BitString.bitVal ℤ
                (decide (∀ j ∈ d.1.support, midQ j (C.evalAnd x) = true)))) * (p : ℤ) ^ ℓ +
              Etot [ZMOD (p : ℤ) ^ (ℓ + 1)] := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact int_modEq_sum univ fun d _ => hterm_mod d
        rw [hmain_sum] at h1
        refine h1.trans ?_
        obtain ⟨kF, hkF⟩ := Int.modEq_iff_dvd.1 hF_eval_mod
        rw [Int.modEq_iff_dvd]
        refine ⟨kF, ?_⟩
        calc (Cslib.BitString.bitVal ℤ (C.eval x) * (p : ℤ) ^ ℓ + Etot) -
              (MvPolynomial.eval (boolPoint ℤ (C.evalMid x)) F * (p : ℤ) ^ ℓ + Etot)
            = (Cslib.BitString.bitVal ℤ (C.eval x) -
                MvPolynomial.eval (boolPoint ℤ (C.evalMid x)) F) * (p : ℤ) ^ ℓ := by ring
          _ = ((p : ℤ) * kF) * (p : ℤ) ^ ℓ := by rw [hkF]
          _ = (p : ℤ) ^ (ℓ + 1) * kF := by rw [pow_succ']; ring
      obtain ⟨Zx, hZx⟩ : ((p : ℤ) ^ (ℓ + 1)) ∣
          MvPolynomial.eval (boolPoint ℤ x) Qtotal -
            (Cslib.BitString.bitVal ℤ (C.eval x) * (p : ℤ) ^ ℓ + Etot) :=
        (Int.modEq_iff_dvd.1 hsum_mod).neg_right |> fun h => by simpa [neg_sub] using h
      refine ⟨Zx, ?_⟩
      -- Bound `Etot.natAbs ≤ Btot * p ^ (ℓ - e)`.
      have hEtot_abs : Etot.natAbs ≤ Btot * p ^ (ℓ - e) := by
        dsimp only [Etot]
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc (∑ d : F.support,
                (F.coeff d.1 * MvPolynomial.eval (boolPoint ℤ x) (AX d.1) * Ed d).natAbs)
            ≤ ∑ d : F.support,
                (F.coeff d.1).natAbs * (2 ^ p * (C.size + 2) ^ (p ^ 2) * p ^ (ℓ - e)) := by
              refine Finset.sum_le_sum fun d _ => ?_
              rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
              have hEd_nat : (Ed d).natAbs ≤ p ^ (ℓ - e) := by
                have hcast : ((Ed d).natAbs : ℤ) = Ed d := Int.natAbs_of_nonneg (hEd0 d)
                have hleZ : ((Ed d).natAbs : ℤ) ≤ ((p ^ (ℓ - e) : ℕ) : ℤ) := by
                  rw [hcast]
                  simpa using hEd_le d
                exact_mod_cast hleZ
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hB_Ad d x) hEd_nat)
          _ = (∑ d : F.support, (F.coeff d.1).natAbs) *
                (2 ^ p * (C.size + 2) ^ (p ^ 2) * p ^ (ℓ - e)) :=
              (Finset.sum_mul _ _ _).symm
          _ = polyNorm1 F * (2 ^ p * (C.size + 2) ^ (p ^ 2)) * p ^ (ℓ - e) := by
              rw [sum_coe_support_natAbs_eq_polyNorm1]
              ring
          _ ≤ Btot * p ^ (ℓ - e) := Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ hF_norm)
      -- Divide by `p ^ (ℓ + 1)` and compare `20 * n * Btot ≤ p ^ (e + 1)`.
      have heval_Preal : MvPolynomial.eval (boolPoint ℝ x) Preal =
          (MvPolynomial.eval (boolPoint ℤ x) Qtotal : ℝ) / ((p : ℝ) ^ (ℓ + 1)) :=
        eval_C_inv_mul_map_boolPoint ((p : ℝ) ^ (ℓ + 1)) x Qtotal
      have hQtot_R : (MvPolynomial.eval (boolPoint ℤ x) Qtotal : ℝ) =
          (Zx : ℝ) * (p : ℝ) ^ (ℓ + 1) +
            Cslib.BitString.bitVal ℝ (C.eval x) * (p : ℝ) ^ ℓ + (Etot : ℝ) := by
        have h1 := eq_add_of_sub_eq' hZx
        have hcast : (MvPolynomial.eval (boolPoint ℤ x) Qtotal : ℝ) =
            ((Cslib.BitString.bitVal ℤ (C.eval x) * (p : ℤ) ^ ℓ + Etot +
              (p : ℤ) ^ (ℓ + 1) * Zx : ℤ) : ℝ) := by rw [← h1]
        have hb : (Cslib.BitString.bitVal ℤ (C.eval x) : ℝ) =
            Cslib.BitString.bitVal ℝ (C.eval x) := by
          cases C.eval x <;> simp [Cslib.BitString.bitVal]
        push_cast at hcast
        rw [hb] at hcast
        linarith
      have heℓ : e ≤ ℓ := (modGateBaseIntPoly_isIntBaseApprox (p := p) (q := q) (e := e)
        (N := Nmax) (n := 0) hq.isPrimePow hp2 he1 (Nat.zero_le _)).1
      have hdiff : ((Zx : ℝ) * (p : ℝ) ^ (ℓ + 1) +
            Cslib.BitString.bitVal ℝ (C.eval x) * (p : ℝ) ^ ℓ + (Etot : ℝ)) /
            ((p : ℝ) ^ (ℓ + 1)) -
          ((Zx : ℝ) + 1 / (p : ℝ) * Cslib.BitString.bitVal ℝ (C.eval x)) =
          (Etot : ℝ) / ((p : ℝ) ^ (ℓ + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [heval_Preal, hQtot_R, hdiff, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ (ℓ + 1))]
      have hEtot_R : |(Etot : ℝ)| ≤ (Btot : ℝ) * (p : ℝ) ^ (ℓ - e) := by
        have h1 : |(Etot : ℝ)| = ((Etot.natAbs : ℕ) : ℝ) := by simp
        rw [h1]
        exact_mod_cast hEtot_abs
      have hpow_split : (p : ℝ) ^ (ℓ + 1) = (p : ℝ) ^ (e + 1) * (p : ℝ) ^ (ℓ - e) := by
        rw [← pow_add, show e + 1 + (ℓ - e) = ℓ + 1 by omega]
      have h20_nat : 20 * n * Btot ≤ p ^ (e + 1) := by
        have hns : n + C.size + 2 ≤ 2 ^ (L - 1) := by
          have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + C.size + 4)
          have hL1 : Nat.log 2 (n + C.size + 4) + 1 = L - 1 := by dsimp only [L]; omega
          rw [← hL1]
          omega
        have hn_2L : n ≤ 2 ^ (L - 1) := (by omega : n ≤ n + C.size + 2).trans hns
        have hs_2L : C.size + 2 ≤ 2 ^ (L - 1) := (by omega : C.size + 2 ≤ n + C.size + 2).trans hns
        have hB_2L : Btot ≤ 2 ^ (p + 1 + (p ^ 2 + p) * (L - 1)) := by
          dsimp only [Btot]
          calc 2 * (C.size + 2) ^ p * (2 ^ p * (C.size + 2) ^ (p ^ 2))
              = (2 * 2 ^ p) * ((C.size + 2) ^ (p ^ 2) * (C.size + 2) ^ p) := by ring
            _ = 2 ^ (p + 1) * (C.size + 2) ^ (p ^ 2 + p) := by rw [← pow_succ', ← pow_add]
            _ ≤ 2 ^ (p + 1) * (2 ^ (L - 1)) ^ (p ^ 2 + p) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_2L _)
            _ = 2 ^ (p + 1 + (p ^ 2 + p) * (L - 1)) := by
                  rw [← pow_mul, mul_comm (L - 1), ← pow_add]
        calc 20 * n * Btot ≤ 32 * 2 ^ (L - 1) * 2 ^ (p + 1 + (p ^ 2 + p) * (L - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by decide) hn_2L) hB_2L
          _ = 2 ^ (5 + (L - 1) + (p + 1 + (p ^ 2 + p) * (L - 1))) := by
              rw [show 32 = 2 ^ 5 by decide, ← pow_add, ← pow_add]
          _ ≤ 2 ^ (e + 1) := by
              refine Nat.pow_le_pow_right (by decide) ?_
              have hsub1 : L - 1 ≤ L := Nat.sub_le L 1
              have hsub2 : (p ^ 2 + p) * (L - 1) ≤ (p ^ 2 + p) * L :=
                Nat.mul_le_mul_left _ hsub1
              dsimp only [e, eCoef]
              nlinarith
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_left hp2 (e + 1)
      have h20_R : 20 * (n : ℝ) * (Btot : ℝ) ≤ (p : ℝ) ^ (e + 1) := by exact_mod_cast h20_nat
      calc |(Etot : ℝ)| / (p : ℝ) ^ (ℓ + 1)
          ≤ ((Btot : ℝ) * (p : ℝ) ^ (ℓ - e)) / ((p : ℝ) ^ (e + 1) * (p : ℝ) ^ (ℓ - e)) := by
            rw [← hpow_split]
            exact div_le_div_of_nonneg_right hEtot_R (by positivity)
        _ = (Btot : ℝ) / (p : ℝ) ^ (e + 1) :=
            mul_div_mul_right (Btot : ℝ) ((p : ℝ) ^ (e + 1))
              (c := (p : ℝ) ^ (ℓ - e)) (by positivity)
        _ ≤ 1 / (20 * (n : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
            exact h20_R
    choose Z hZ using hpoint
    exact ⟨by positivity, by rw [div_lt_one hp_pos]; linarith, by positivity, Z, hZ⟩

/-- **Theorem 1.3 (`\label{thm:2cdhapprox}`, `main.tex:134-138`)**: for any even semiprime
`m = 2 * q` (`q` prime), `n ≥ 1`, and `MOD_2 ∘ MOD_{2 * q} ∘ AND_{d₀}` circuit `C`, there exists a
torus polynomial approximating `C.eval` within `1 / (20 * n)` error of degree at most
`semiprimeCDHDegreeBound 2 q d₀ n C.size = O_{q, d₀}(log(n + C.size))`. -/
theorem even_semiprime_cdh_torus_approx {n q d₀ : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (C : SemiprimeCDHCircuit n 2 q d₀) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ semiprimeCDHDegreeBound 2 q d₀ n C.size ∧
      IsTorusApprox P C.eval (1 / (20 * (n : ℝ))) := by
  obtain ⟨P, hdeg, happ⟩ := semiprime_cdh_alpha_torus_approx hn Nat.prime_two hq C
  have hhalf : (1 : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
  rw [hhalf] at happ
  exact ⟨P, hdeg, (isTorusApprox_iff_isAlphaTorusApprox_half P C.eval
    (one_div_twenty_mul_lt_quarter hn)).2 happ⟩

private theorem semiprimeCDHDegreeBound_lt_mul_log {p q d₀ c n s : ℕ} (hn4 : 4 ≤ n)
    (hsize : s ≤ n ^ c) :
    (semiprimeCDHDegreeBound p q d₀ n s : ℝ) <
      (((semiprimeCDHDegreeConst p q d₀ * (2 * c + 5) + 1 : ℕ) : ℝ) / Real.log 2) *
        Real.log (n : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let K := semiprimeCDHDegreeConst p q d₀ * (2 * c + 5)
  set L := Nat.log 2 n
  have hL2 : 2 ≤ L := by
    calc 2 = Nat.log 2 (2 ^ 2) := (Nat.log_pow (by decide) 2).symm
      _ ≤ Nat.log 2 n := Nat.log_mono_right hn4
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_le_2L : n ≤ 2 ^ (2 * L) :=
    hn_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have harg : n + s + 4 ≤ 2 ^ ((2 * c + 4) * L) := by
    have hnc : s ≤ 2 ^ (2 * c * L) := by
      calc s ≤ n ^ c := hsize
        _ ≤ (2 ^ (2 * L)) ^ c := Nat.pow_le_pow_left hn_le_2L c
        _ = 2 ^ (2 * c * L) := by rw [← pow_mul]; congr 1; ring
    have h1 : 1 ≤ 2 ^ (2 * c * L) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ _ (by decide)
    calc n + s + 4
        ≤ 2 ^ (2 * L) + 2 ^ (2 * c * L) + 4 :=
          Nat.add_le_add (Nat.add_le_add hn_le_2L hnc) le_rfl
      _ ≤ 8 * (2 ^ (2 * L) * 2 ^ (2 * c * L)) := by nlinarith
      _ = 2 ^ (3 + (2 * c + 2) * L) := by
          rw [show 8 = 2 ^ 3 by decide, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((2 * c + 4) * L) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hlog_le : Nat.log 2 (n + s + 4) + 2 ≤ (2 * c + 5) * L := by
    have h1 : Nat.log 2 (n + s + 4) ≤ (2 * c + 4) * L :=
      (Nat.log_mono_right harg).trans_eq (Nat.log_pow (by decide) _)
    nlinarith
  have hdeg_KL : semiprimeCDHDegreeBound p q d₀ n s ≤ K * L := by
    unfold semiprimeCDHDegreeBound
    calc semiprimeCDHDegreeConst p q d₀ * (Nat.log 2 (n + s + 4) + 2)
        ≤ semiprimeCDHDegreeConst p q d₀ * ((2 * c + 5) * L) :=
          Nat.mul_le_mul_left _ hlog_le
      _ = K * L := (mul_assoc _ _ _).symm
  have h2L_le_n : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hL_div : (L : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).2 (by
      have h := Real.log_le_log (by positivity) h2L_le_n
      rwa [Real.log_pow] at h)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiv_pos : (0 : ℝ) < Real.log (n : ℝ) / Real.log 2 := div_pos hlogn_pos hlog2_pos
  have hdegR : (semiprimeCDHDegreeBound p q d₀ n s : ℝ) ≤
      (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
    have h1 : (semiprimeCDHDegreeBound p q d₀ n s : ℝ) ≤ (K : ℝ) * (L : ℝ) := by
      exact_mod_cast hdeg_KL
    exact h1.trans (mul_le_mul_of_nonneg_left hL_div (Nat.cast_nonneg K))
  calc (semiprimeCDHDegreeBound p q d₀ n s : ℝ)
      ≤ (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) := hdegR
    _ < ((K : ℝ) + 1) * (Real.log (n : ℝ) / Real.log 2) :=
        mul_lt_mul_of_pos_right (by linarith) hdiv_pos
    _ = (((K + 1 : ℕ) : ℝ) / Real.log 2) * Real.log (n : ℝ) := by push_cast; ring

/-- **Conditional superpolynomial CDH lower bound (`main.tex:561-567`)**: under Conjecture 4.1
(`AlphaTorusAndSuperlogConjecture`), for any primes `p, q`, bottom fan-in `d₀`, and exponent `c`,
every sufficiently large `MOD_p ∘ MOD_{p * q} ∘ AND_{d₀}` circuit computing `AND_n` has size
`> n ^ c`. -/
theorem semiprime_cdh_superpoly_of_alpha_conjecture (hconj : AlphaTorusAndSuperlogConjecture)
    {p q d₀ c : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : SemiprimeCDHCircuit n p q d₀,
      C.Computes (andFun n) → n ^ c < C.size := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let C_target : ℝ :=
    ((semiprimeCDHDegreeConst p q d₀ * (2 * c + 5) + 1 : ℕ) : ℝ) / Real.log 2
  obtain ⟨N₀, hN₀⟩ := hconj (1 / (p : ℝ)) (by positivity) (by rw [div_lt_one hp_pos]; linarith)
    C_target
  refine ⟨max N₀ 4, fun n hn C hcomp => ?_⟩
  by_contra hsize
  push Not at hsize
  have hn4 : 4 ≤ n := le_of_max_le_right hn
  obtain ⟨P, hP_deg, hP_app⟩ := semiprime_cdh_alpha_torus_approx (by omega) hp hq C
  rw [funext hcomp] at hP_app
  have hlb := hN₀ n (le_of_max_le_left hn) P hP_app
  have hdegR : (P.totalDegree : ℝ) ≤ (semiprimeCDHDegreeBound p q d₀ n C.size : ℝ) := by
    exact_mod_cast hP_deg
  linarith [semiprimeCDHDegreeBound_lt_mul_log (p := p) (q := q) (d₀ := d₀) hn4 hsize]

/-- **Conditional superpolynomial even-semiprime CDH lower bound (`main.tex:140-150`)**: under
Conjecture 1.1 (`TorusAndSuperlogConjecture`), for any prime `q`, bottom fan-in `d₀`, and exponent
`c`, every sufficiently large `MOD_2 ∘ MOD_{2 * q} ∘ AND_{d₀}` circuit computing `AND_n` has size
`> n ^ c`. -/
theorem even_semiprime_cdh_superpoly_of_conjecture (hconj : TorusAndSuperlogConjecture)
    {q d₀ c : ℕ} (hq : q.Prime) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : SemiprimeCDHCircuit n 2 q d₀,
      C.Computes (andFun n) → n ^ c < C.size := by
  let C_target : ℝ :=
    ((semiprimeCDHDegreeConst 2 q d₀ * (2 * c + 5) + 1 : ℕ) : ℝ) / Real.log 2
  obtain ⟨N₀, hN₀⟩ := hconj C_target
  refine ⟨max N₀ 4, fun n hn C hcomp => ?_⟩
  by_contra hsize
  push Not at hsize
  have hn4 : 4 ≤ n := le_of_max_le_right hn
  obtain ⟨P, hP_deg, hP_app⟩ := even_semiprime_cdh_torus_approx (by omega) hq C
  rw [funext hcomp] at hP_app
  have hlb := hN₀ n (le_of_max_le_left hn) P hP_app
  have hdegR : (P.totalDegree : ℝ) ≤ (semiprimeCDHDegreeBound 2 q d₀ n C.size : ℝ) := by
    exact_mod_cast hP_deg
  linarith [semiprimeCDHDegreeBound_lt_mul_log (p := 2) (q := q) (d₀ := d₀) hn4 hsize]

/-! ### 2. Section 5: Periodic symmetric functions and Theorem 1.2 -/

/-- **Hamming-weight period `m` (`main.tex:96, 107`)**: `1 ≤ m` and `f(x) = f(y)` whenever
`weight(y) = weight(x) + m`. -/
@[expose] def HasWeightPeriod {n : ℕ} (m : ℕ) (f : Cslib.BooleanFunction n) : Prop :=
  1 ≤ m ∧ ∀ x y : Cslib.BitString n,
    Cslib.BitString.weight y = Cslib.BitString.weight x + m → f x = f y

/-- Residue set `A ⊆ {0, ..., m - 1}` of Hamming weights modulo `m` on which `f` evaluates to
`true` (`main.tex:603-611`). -/
def periodResidueSet {n : ℕ} (m : ℕ) (f : Cslib.BooleanFunction n) : Finset ℕ :=
  (range m).filter fun a =>
    ∃ x : Cslib.BitString n, Cslib.BitString.weight x % m = a ∧ f x = true

private theorem periodResidueSet_subset_range {n : ℕ} (m : ℕ) (f : Cslib.BooleanFunction n) :
    periodResidueSet m f ⊆ range m :=
  filter_subset _ (range m)

private theorem mem_periodResidueSet {n m a : ℕ} {f : Cslib.BooleanFunction n} :
    a ∈ periodResidueSet m f ↔
      a < m ∧ ∃ x : Cslib.BitString n, Cslib.BitString.weight x % m = a ∧ f x = true := by
  simp [periodResidueSet]

/-- Explicit `O_r(m * (log n)^{O_r(1)})` (`r = #m.primeFactors`) symmetric torus degree bound for
Theorem 1.2 (`main.tex:105-110, 596-623`). -/
@[expose] def periodicTorusDegreeBound (m n : ℕ) : ℕ :=
  let e := max 3 (Nat.log 2 (20 * n ^ 2) + 1)
  max m (cc0ModFactor m * (1 + e) *
    (256 * (Nat.log 2 (cc0LayeredSizeBound m (2 * n + 1) + 4) + 2)) ^ (#m.primeFactors + 2))

private theorem exists_bitString_of_weight {n k : ℕ} (hk : k ≤ n) :
    ∃ x : Cslib.BitString n, Cslib.BitString.weight x = k := by
  let x : Cslib.BitString n := fun i => decide (i.1 < k)
  refine ⟨x, ?_⟩
  let emb : Fin k ↪ Fin n := ⟨fun j => ⟨j.1, j.2.trans_le hk⟩,
    fun {_ _} h => Fin.ext (Fin.mk.inj h)⟩
  have hfilt : (univ.filter fun i : Fin n => x i = true) = (univ : Finset (Fin k)).map emb := by
    ext i
    simp only [x, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_map, emb]
    exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => by subst hj; exact j.2⟩
  simp [Cslib.BitString.weight, hfilt]

private theorem eq_of_weight_add_mul_period {n m : ℕ} {f : Cslib.BooleanFunction n}
    (hf_sym : Cslib.BooleanFunction.IsSymmetric f) (hf_per : HasWeightPeriod m f) :
    ∀ q r : ℕ, q * m + r ≤ n →
      ∀ x y : Cslib.BitString n,
        Cslib.BitString.weight x = r → Cslib.BitString.weight y = q * m + r → f y = f x
  | 0, r, _, x, y, hx, hy => by
      have hy' : Cslib.BitString.weight y = r := by simpa using hy
      exact hf_sym y x (hy'.trans hx.symm)
  | q + 1, r, hle, x, y, hx, hy => by
      have hsub : q * m + r ≤ n := by
        have : (q + 1) * m + r = q * m + r + m := by ring
        omega
      obtain ⟨z, hz⟩ := exists_bitString_of_weight hsub
      have hzy : f z = f y :=
        hf_per.2 z y (by rw [hy, hz]; ring)
      exact hzy.symm.trans (eq_of_weight_add_mul_period hf_sym hf_per q r hsub x z hx hz)

/-- Every symmetric Boolean function `f` with period `m` agrees with `modSetFun m A n` for
`A = periodResidueSet m f` (`main.tex:603-611`). -/
theorem periodic_sym_eq_modSetFun {n m : ℕ} {f : Cslib.BooleanFunction n}
    (hf_sym : Cslib.BooleanFunction.IsSymmetric f) (hf_per : HasWeightPeriod m f)
    (x : Cslib.BitString n) :
    f x = modSetFun m (periodResidueSet m f) n x := by
  have hm1 : 1 ≤ m := hf_per.1
  have hmod_eq (x₁ x₂ : Cslib.BitString n)
      (hmod : Cslib.BitString.weight x₁ % m = Cslib.BitString.weight x₂ % m) :
      f x₁ = f x₂ := by
    set r := Cslib.BitString.weight x₁ % m
    have hr_le : r ≤ n :=
      (Nat.mod_le _ _).trans (Cslib.BitString.weight_le_length x₁)
    obtain ⟨x₀, hx₀⟩ := exists_bitString_of_weight hr_le
    have hw₁ : (Cslib.BitString.weight x₁ / m) * m + r = Cslib.BitString.weight x₁ := by
      rw [mul_comm _ m]
      exact Nat.div_add_mod (Cslib.BitString.weight x₁) m
    have hw₂ : (Cslib.BitString.weight x₂ / m) * m + r = Cslib.BitString.weight x₂ := by
      rw [mul_comm _ m, hmod]
      exact Nat.div_add_mod (Cslib.BitString.weight x₂) m
    have h₁ := eq_of_weight_add_mul_period hf_sym hf_per (Cslib.BitString.weight x₁ / m) r
      (hw₁.trans_le (Cslib.BitString.weight_le_length x₁)) x₀ x₁ hx₀ hw₁.symm
    have h₂ := eq_of_weight_add_mul_period hf_sym hf_per (Cslib.BitString.weight x₂ / m) r
      (hw₂.trans_le (Cslib.BitString.weight_le_length x₂)) x₀ x₂ hx₀ hw₂.symm
    exact h₁.trans h₂.symm
  rw [Bool.eq_iff_iff, modSetFun_eq_true_iff, mem_periodResidueSet]
  refine ⟨fun hfx => ⟨Nat.mod_lt _ hm1, x, rfl, hfx⟩, fun ⟨_, x', hx'm, hx'f⟩ => ?_⟩
  rwa [hmod_eq x x' hx'm.symm]

/-- Padding restriction fixing the last `pad` coordinates of `Fin (n + pad)` to `1` and keeping the
first `n` coordinates free (`main.tex:613`). -/
def padRestriction (n pad : ℕ) : VarRestriction (n + pad) n where
  assign i := if hi : i.1 < n then some ⟨i.1, hi⟩ else none
  surj_some j := ⟨⟨j.1, by omega⟩, by simp⟩

private theorem collapsesToSym_padRestriction (n pad : ℕ) :
    CollapsesToSym ⊤ (padRestriction n pad) := by
  intro σ
  let π : Equiv.Perm (Fin (n + pad)) :=
    { toFun := fun i => if hi : i.1 < n then ⟨(σ ⟨i.1, hi⟩).1, by omega⟩ else i
      invFun := fun i => if hi : i.1 < n then ⟨(σ.symm ⟨i.1, hi⟩).1, by omega⟩ else i
      left_inv := fun i => by
        by_cases hi : i.1 < n
        · have hσ : (σ ⟨i.1, hi⟩).1 < n := (σ ⟨i.1, hi⟩).2
          simp [hi, hσ]
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i.1 < n
        · have hσ : (σ.symm ⟨i.1, hi⟩).1 < n := (σ.symm ⟨i.1, hi⟩).2
          simp [hi, hσ]
        · simp [hi] }
  refine ⟨π, Subgroup.mem_top π, fun i => ?_⟩
  by_cases hi : i.1 < n
  · have hσ : (σ ⟨i.1, hi⟩).1 < n := (σ ⟨i.1, hi⟩).2
    simp [padRestriction, π, hi, hσ]
  · simp [padRestriction, π, hi]

private theorem weight_liftInput_padRestriction (n pad : ℕ) (x : Cslib.BitString n) :
    Cslib.BitString.weight ((padRestriction n pad).liftInput x) =
      Cslib.BitString.weight x + pad := by
  simp only [Cslib.BitString.weight, Finset.card_filter]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(padRestriction n pad).liftInput_of_assign_eq_some x (j :=
      i) (by simp [padRestriction, i.2])]
  · calc (∑ j : Fin pad,
          if (padRestriction n pad).liftInput x (Fin.natAdd n j) = true then 1 else 0)
        = ∑ _j : Fin pad, 1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [(padRestriction n pad).liftInput_of_assign_eq_none x (by simp [padRestriction])]
            rfl
      _ = pad := by simp

private theorem add_pad_mod_eq_zero_iff {m a w : ℕ} (ha : a < m) :
    (w + (m - a) % m) % m = 0 ↔ w % m = a := by
  have hm1 : 1 ≤ m := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp
  · have hma_lt : m - a < m := by omega
    rw [Nat.mod_eq_of_lt hma_lt]
    refine ⟨fun h0 => ?_, fun hwa => ?_⟩
    · have hsum_mod : (w % m + (m - a)) % m = 0 := by
        rwa [Nat.add_mod, Nat.mod_eq_of_lt hma_lt] at h0
      have hlt2m : w % m + (m - a) < 2 * m := by
        have := Nat.mod_lt w hm1
        omega
      have hpos : 0 < w % m + (m - a) := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
      have hk1 : k = 1 := by nlinarith
      subst hk1
      omega
    · have hsum : w + (m - a) = m * (w / m + 1) := by
        have := Nat.div_add_mod w m
        rw [mul_add, mul_one]
        omega
      rw [hsum, Nat.mul_mod_right]

/-- **Theorem 1.2 (`\label{introthm:periodapprox}`, `main.tex:105-110, 596-623`)**: every periodic
symmetric Boolean function `f : {0, 1}^n → {0, 1}` (`1 ≤ n`) of period `m` admits a symmetric
torus polynomial approximating `f` within `1 / (20 * n)` error of degree at most
`periodicTorusDegreeBound m n = O_r(m * (log n)^{O_r(1)})` (`r = #m.primeFactors`). -/
theorem periodic_sym_torus_approx {n m : ℕ} (hn : 1 ≤ n) {f : Cslib.BooleanFunction n}
    (hf_sym : Cslib.BooleanFunction.IsSymmetric f) (hf_per : HasWeightPeriod m f) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.IsSymmetric ∧
      P.totalDegree ≤ periodicTorusDegreeBound m n ∧
      IsTorusApprox P f (1 / (20 * (n : ℝ))) := by
  classical
  have hm1 : 1 ≤ m := hf_per.1
  -- Case 1: `m = 1` (`f` is constant across all inputs).
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    let x₀ : Cslib.BitString n := fun _ => false
    have hconst (x : Cslib.BitString n) : f x = f x₀ := by
      have h := periodic_sym_eq_modSetFun hf_sym hf_per x
      have h₀ := periodic_sym_eq_modSetFun hf_sym hf_per x₀
      rw [h, h₀]
      exact modSetFun_congr_mod _ (by simp [Nat.mod_one])
    let P : MvPolynomial (Fin n) ℝ := MvPolynomial.C (Cslib.BitString.bitVal ℝ (f x₀) / 2)
    refine ⟨P, fun π => MvPolynomial.rename_C π _, by simp [P], ?_⟩
    refine ⟨by positivity, one_div_twenty_mul_lt_quarter hn, fun _ => 0, fun x => ?_⟩
    simp only [P, MvPolynomial.eval_C, hconst x, Int.cast_zero, zero_add, sub_self, abs_zero]
    positivity
  have hm2 : 2 ≤ m := by omega
  -- Case 2: `n < m` (`exactSymTorusPoly f` has degree `≤ n < m` and zero error).
  by_cases hnm : n < m
  · refine ⟨exactSymTorusPoly f, isSymmetric_exactSymTorusPoly f,
      (totalDegree_exactSymTorusPoly_le f).trans
        (hnm.le.trans (le_max_left m _)),
      isTorusApprox_exactSymTorusPoly hf_sym (by positivity) (one_div_twenty_mul_lt_quarter hn)⟩
  push Not at hnm
  -- Case 3: `2 ≤ m ≤ n` (`main.tex:603-622`).
  let A := periodResidueSet m f
  have hA_sub : A ⊆ range m := periodResidueSet_subset_range m f
  have hA_card : #A ≤ m := (card_le_card hA_sub).trans_eq (card_range m)
  let e := max 3 (Nat.log 2 (20 * n ^ 2) + 1)
  have he3 : 3 ≤ e := le_max_left 3 _
  let Dbound := cc0ModFactor m * (1 + e) *
    (256 * (Nat.log 2 (cc0LayeredSizeBound m (2 * n + 1) + 4) + 2)) ^ (#m.primeFactors + 2)
  -- Approximate each single-residue indicator `MOD_m^{{a}}` within `1 / (20 * n ^ 2)`.
  have hsingle (a : ℕ) (ha : a ∈ A) :
      ∃ Pa : MvPolynomial (Fin n) ℝ,
        Pa.IsSymmetric ∧
        Pa.totalDegree ≤ Dbound ∧
        ∃ Za : Cslib.BitString n → ℤ, ∀ x : Cslib.BitString n,
          |MvPolynomial.eval (boolPoint ℝ x) Pa -
            ((Za x : ℝ) + Cslib.BitString.bitVal ℝ
              (decide (Cslib.BitString.weight x % m = a)) / 2)| ≤
            1 / (20 * (n : ℝ) ^ 2) := by
    have ha_lt : a < m := mem_range.1 (hA_sub ha)
    let pad := (m - a) % m
    have hpad_lt : pad < m := Nat.mod_lt _ hm1
    have hpad_le_n : pad ≤ n := hpad_lt.le.trans hnm
    obtain ⟨Ga, _, _, Ca, hCa_fan, hCa_sz, hCa_mod, hCa_comp, hCa_sym⟩ :=
      modm_exists_sym_layered_circuit (n + pad) hm2
    obtain ⟨hdeg_raw, happ_raw⟩ := layered_linear_size_torus_approx Ca he3
    have hsym_raw : IsGroupSymmetricPoly ⊤ (layeredTorusPolyAtErr Ca e) :=
      layeredTorusPolyAtErr_isGroupSymmetric Ca hCa_sym e
    let ra := padRestriction n pad
    let Pa := ra.restrictPoly (layeredTorusPolyAtErr Ca e)
    have hPa_sym : Pa.IsSymmetric :=
      (collapsesToSym_padRestriction n pad).isSymmetric_restrictPoly hsym_raw
    have hPa_deg : Pa.totalDegree ≤ Dbound := by
      refine (ra.totalDegree_restrictPoly_le _).trans (hdeg_raw.trans ?_)
      rw [hCa_fan, max_self, one_mul]
      have hsz_mono : cc0LayeredSizeBound m (n + pad + 1) ≤ cc0LayeredSizeBound m (2 * n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hlog : 256 * (Nat.log 2 (Ca.size + 4) + 2) ≤
          256 * (Nat.log 2 (cc0LayeredSizeBound m (2 * n + 1) + 4) + 2) :=
        Nat.mul_le_mul_left 256 (Nat.add_le_add_right
          (Nat.log_mono_right (Nat.add_le_add_right (hCa_sz.trans hsz_mono) 4)) 2)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hCa_mod) (Nat.pow_le_pow_left hlog _)
    obtain ⟨_, _, Zraw, hZraw⟩ := happ_raw
    have herr_le : (1 : ℝ) / ((2 : ℝ) ^ e) ≤ 1 / (20 * (n : ℝ) ^ 2) := by
      have h20 : 20 * n ^ 2 < 2 ^ e := by
        calc 20 * n ^ 2 < 2 ^ (Nat.log 2 (20 * n ^ 2) + 1) :=
              Nat.lt_pow_succ_log_self (by decide) _
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (le_max_right 3 _)
      have h20R : 20 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ e := by exact_mod_cast h20.le
      exact one_div_le_one_div_of_le (by positivity) h20R
    refine ⟨Pa, hPa_sym, hPa_deg, fun x => Zraw (ra.liftInput x), fun x => ?_⟩
    rw [ra.eval_restrictPoly]
    have heval_Ca : Ca.eval (ra.liftInput x) = decide (Cslib.BitString.weight x % m = a) := by
      rw [hCa_comp (ra.liftInput x), Bool.eq_iff_iff, modZeroFun_eq_true_iff, decide_eq_true_eq,
        weight_liftInput_padRestriction]
      exact add_pad_mod_eq_zero_iff ha_lt
    rw [← heval_Ca]
    exact (hZraw (ra.liftInput x)).trans herr_le
  choose Pa hPa_sym hPa_deg Za hZa_err using fun a : A => hsingle a.1 a.2
  let Psum : MvPolynomial (Fin n) ℝ := ∑ a : A, Pa a
  have hPsum_sym : Psum.IsSymmetric := by
    rw [← isGroupSymmetricPoly_top_iff]
    exact IsGroupSymmetricPoly.sum _ fun a _ => (isGroupSymmetricPoly_top_iff _).2 (hPa_sym a)
  have hPsum_deg : Psum.totalDegree ≤ periodicTorusDegreeBound m n := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    exact (Finset.sup_le fun a _ => hPa_deg a).trans (le_max_right m Dbound)
  refine ⟨Psum, hPsum_sym, hPsum_deg, by positivity, one_div_twenty_mul_lt_quarter hn,
    fun x => ∑ a : A, Za a x, fun x => ?_⟩
  -- Disjoint OR identity: at most one `a ∈ A` matches `weight x % m`.
  have hdisj_sum : (∑ a : A, Cslib.BitString.bitVal ℝ
      (decide (Cslib.BitString.weight x % m = a.1)) / 2) =
      Cslib.BitString.bitVal ℝ (f x) / 2 := by
    rw [Finset.sum_coe_sort A
      (fun a => Cslib.BitString.bitVal ℝ (decide (Cslib.BitString.weight x % m = a)) / 2),
      periodic_sym_eq_modSetFun hf_sym hf_per x]
    by_cases hmem : Cslib.BitString.weight x % m ∈ A
    · have hm_true : modSetFun m A n x = true := (modSetFun_eq_true_iff m A n x).2 hmem
      rw [hm_true, Finset.sum_eq_single (Cslib.BitString.weight x % m)]
      · simp
      · intro b _ hne
        simp [hne.symm]
      · exact fun h => absurd hmem h
    · have hm_false : modSetFun m A n x = false :=
        Bool.eq_false_iff.2 (mt (modSetFun_eq_true_iff m A n x).1 hmem)
      rw [hm_false, Cslib.BitString.bitVal_false, zero_div]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : Cslib.BitString.weight x % m ≠ b := fun h => hmem (h ▸ hb)
      simp [hne]
  have hdiff_eq : MvPolynomial.eval (boolPoint ℝ x) Psum -
      (((∑ a : A, Za a x : ℤ) : ℝ) + Cslib.BitString.bitVal ℝ (f x) / 2) =
      ∑ a : A, (MvPolynomial.eval (boolPoint ℝ x) (Pa a) -
        ((Za a x : ℝ) + Cslib.BitString.bitVal ℝ
          (decide (Cslib.BitString.weight x % m = a.1)) / 2)) := by
    dsimp only [Psum]
    rw [MvPolynomial.eval_sum, ← hdisj_sum, Int.cast_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  rw [hdiff_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcard_le_n : (#A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_card.trans hnm
  calc |∑ a : A, (MvPolynomial.eval (boolPoint ℝ x) (Pa a) -
          ((Za a x : ℝ) + Cslib.BitString.bitVal ℝ
            (decide (Cslib.BitString.weight x % m = a.1)) / 2))|
      ≤ ∑ a : A, |MvPolynomial.eval (boolPoint ℝ x) (Pa a) -
          ((Za a x : ℝ) + Cslib.BitString.bitVal ℝ
            (decide (Cslib.BitString.weight x % m = a.1)) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, (1 / (20 * (n : ℝ) ^ 2)) := Finset.sum_le_sum fun a _ => hZa_err a x
    _ = (#A : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) := by simp
    _ ≤ (n : ℝ) * (1 / (20 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard_le_n (by positivity)
    _ = 1 / (20 * (n : ℝ)) := by field_simp

/-- Measure corollary of **Theorem 1.2 (`\label{introthm:periodapprox}`, `main.tex:109`)**:
`μ(f) ≤ periodicTorusDegreeBound m n = Õ(m)` for every symmetric Boolean function `f` (`1 ≤ n`) of
period `m`. -/
theorem symTorusDegree_periodic_le {n m : ℕ} (hn : 1 ≤ n) {f : Cslib.BooleanFunction n}
    (hf_sym : Cslib.BooleanFunction.IsSymmetric f) (hf_per : HasWeightPeriod m f) :
    symTorusDegree f ≤ periodicTorusDegreeBound m n := by
  obtain ⟨P, hsym, hdeg, happ⟩ := periodic_sym_torus_approx hn hf_sym hf_per
  exact symTorusDegree_le_of_exists hsym hdeg happ

/-! ### 3. Non-degenerate intended-domain joint-hypothesis non-vacuity witnesses (`n = 4`) -/

/-- Explicit depth-`2` regular binary nested block tree `𝒯^{(2, 2)}_4` on `n = 4` variables
(`Γ^{(2, 2)}_4 ≅ S_2 ≀ S_2 ≅ D_4`). -/
def binaryBlockTree4 : NestedBlockTree 4 where
  branching := [2, 2]
  branching_pos k hk := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide
  leafEquiv :=
    { toFun
        | ⟨0, _⟩ => (0, (0, ()))
        | ⟨1, _⟩ => (0, (1, ()))
        | ⟨2, _⟩ => (1, (0, ()))
        | ⟨3, _⟩ => (1, (1, ()))
      invFun
        | (⟨0, _⟩, (⟨0, _⟩, ())) => 0
        | (⟨0, _⟩, (⟨1, _⟩, ())) => 1
        | (⟨1, _⟩, (⟨0, _⟩, ())) => 2
        | (⟨1, _⟩, (⟨1, _⟩, ())) => 3
      left_inv := fun i => by revert i; decide
      right_inv := fun p => by revert p; decide }

/-- Explicit 7-node pure symmetric `CC^0[6]` circuit on `n = 4` inputs computing `AND_4` (using two
empty-wire `MOD_6` constant-`1` gates feeding a top `MOD_6` gate together with `x₁, x₂, x₃, x₄`).
-/
def pureSymAndCircuit4 : ModularCircuit 4 (Fin 4 ⊕ Fin 2 ⊕ Unit) where
  inputs := Function.Embedding.inl
  output := .inr (.inr ())
  op
    | .inl _ => .input
    | .inr (.inl _) => .modGate 6
    | .inr (.inr ()) => .modGate 6
  wires
    | .inl _ => ∅
    | .inr (.inl _) => ∅
    | .inr (.inr ()) => univ.erase (.inr (.inr ()))
  op_inputs _ := rfl
  inputs_of_op g hg :=
    match g with
    | .inl i => ⟨i, rfl⟩
    | .inr (.inl _) => absurd hg NodeOp.noConfusion
    | .inr (.inr ()) => absurd hg NodeOp.noConfusion
  wires_inputs _ := rfl
  level
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr ()) => 2
  level_inputs _ := rfl
  level_pos_of_ne_input g hg :=
    match g with
    | .inl _ => absurd rfl hg
    | .inr (.inl _) => le_rfl
    | .inr (.inr ()) => by decide
  level_lt_of_mem_wires {g g'} hg' :=
    match g with
    | .inl _ => absurd hg' (notMem_empty _)
    | .inr (.inl _) => absurd hg' (notMem_empty _)
    | .inr (.inr ()) => by
        have hne : g' ≠ .inr (.inr ()) := (mem_erase.1 hg').1
        rcases g' with _ | _ | ⟨⟩
        · exact Nat.zero_lt_succ 1
        · exact Nat.lt_succ_self 1
        · exact absurd rfl hne

/-- Non-vacuity witness jointly inhabiting all hypotheses of Theorem 1.1 (`sym_cc0_size_lb_and`,
`pure_sym_cc0_size_lb_and`) and Theorem 3.1 (`nested_block_sym_cc0_size_lb_and`) on `n = 4`,
`m = 6`, `𝒯^{(2, 2)}_4`. -/
theorem witness_pure_sym_and_nested_cc0 :
    pureSymAndCircuit4.IsPureModCircuit 6 ∧
    pureSymAndCircuit4.IsSymmetric ∧
    pureSymAndCircuit4.IsGroupSymmetric binaryBlockTree4.group ∧
    pureSymAndCircuit4.Computes (andFun 4) ∧
    binaryBlockTree4.maxBranching = 2 := by
  have hpure : pureSymAndCircuit4.IsPureModCircuit 6 := fun g => by
    rcases g with _ | _ | ⟨⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hsym : pureSymAndCircuit4.IsSymmetric := fun π _ =>
    ⟨{ perm := Equiv.sumCongr π (Equiv.refl (Fin 2 ⊕ Unit))
       map_inputs := fun _ => rfl
       map_output := rfl
       map_op := fun g => by rcases g with _ | _ | ⟨⟩ <;> rfl
       map_wires := fun g g' => by
         rcases g with _ | _ | ⟨⟩ <;> rcases g' with _ | _ | ⟨⟩ <;>
           simp [pureSymAndCircuit4] }⟩
  refine ⟨hpure, hsym, fun π _ => hsym π trivial, fun x => ?_, rfl⟩
  let C := pureSymAndCircuit4
  change C.evalNode x (.inr (.inr ())) = andFun 4 x
  have hc (c : Fin 2) : C.evalNode x (.inr (.inl c)) = true := by
    rw [C.evalNode_modGate x (m := 6) rfl]
    have hw : C.wires (.inr (.inl c)) = ∅ := rfl
    simp [hw]
  rw [C.evalNode_modGate x (m := 6) rfl]
  have hcard : #((C.wires (.inr (.inr ()))).filter fun g' => C.evalNode x g' = true) =
      Cslib.BitString.weight x + 2 := by
    have hw : C.wires (.inr (.inr ())) = univ.erase (.inr (.inr ())) := rfl
    rw [hw, Finset.card_filter, Cslib.BitString.weight, Finset.card_filter]
    have hsum : (∑ g' ∈ univ.erase (.inr (.inr ())),
          if C.evalNode x g' = true then 1 else 0) =
        ∑ g' : Fin 4 ⊕ Fin 2 ⊕ Unit,
          if g' = .inr (.inr ()) then 0 else if C.evalNode x g' = true then 1 else 0 := by
      have hsplit := Finset.sum_erase_add (s := (univ : Finset (Fin 4 ⊕ Fin 2 ⊕ Unit)))
        (f := fun g' : Fin 4 ⊕ Fin 2 ⊕ Unit =>
          if g' = .inr (.inr ()) then 0 else if C.evalNode x g' = true then 1 else 0)
        (mem_univ (.inr (.inr ())))
      rw [ite_eq_left rfl, add_zero] at hsplit
      rw [← hsplit]
      exact Finset.sum_congr rfl fun g' hg' => (ite_eq_right (mem_erase.1 hg').1).symm
    rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin 4,
          if (Sum.inl i : Fin 4 ⊕ Fin 2 ⊕ Unit) = .inr (.inr ()) then 0
          else if C.evalNode x (.inl i) = true then 1 else 0) =
        ∑ i : Fin 4, if x i = true then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by
        have hin : C.evalNode x (.inl i) = x i := C.evalNode_input x i
        simp [hin]
    have h2 : (∑ c : Fin 2,
          if (Sum.inr (Sum.inl c) : Fin 4 ⊕ Fin 2 ⊕ Unit) = .inr (.inr ()) then 0
          else if C.evalNode x (.inr (.inl c)) = true then 1 else 0) = 2 := by
      have hc1 : ∀ c ∈ (univ : Finset (Fin 2)),
          (if (Sum.inr (Sum.inl c) : Fin 4 ⊕ Fin 2 ⊕ Unit) = .inr (.inr ()) then 0
          else if C.evalNode x (.inr (.inl c)) = true then 1 else 0) = 1 :=
        fun c _ => by simp [hc c]
      rw [Finset.sum_congr rfl hc1]
      simp
    have h3 : (∑ u : Unit,
          if (Sum.inr (Sum.inr u) : Fin 4 ⊕ Fin 2 ⊕ Unit) = .inr (.inr ()) then 0
          else if C.evalNode x (.inr (.inr u)) = true then 1 else 0) = 0 := by simp
    rw [h1, h2, h3, add_zero]
  rw [hcard, Bool.eq_iff_iff, decide_eq_true_eq, andFun_eq_true_iff_weight]
  have hle : Cslib.BitString.weight x ≤ 4 := Cslib.BitString.weight_le_length x
  omega

/-- Explicit `MOD_2 ∘ MOD_6 ∘ AND_2` circuit (`p = 2, q = 3, d₀ = 2`) on `n = 4` inputs computing
`AND_4`. -/
abbrev semiprimeCDHAndCircuit4 : SemiprimeCDHCircuit 4 2 3 2 where
  numAnd := 6
  andWires
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {2, 3}
    | ⟨_ + 2, _⟩ => ∅
  card_andWires_le i := by
    match i with
    | ⟨0, _⟩ => change #({0, 1} : Finset (Fin 4)) ≤ 2; decide
    | ⟨1, _⟩ => change #({2, 3} : Finset (Fin 4)) ≤ 2; decide
    | ⟨_ + 2, _⟩ => simp
  numMid := 2
  midWires
    | ⟨0, _⟩ => univ
    | ⟨1, _⟩ => ∅
  topWires := univ

/-- Non-vacuity witness jointly inhabiting all hypotheses of Theorem 4.1
(`semiprime_cdh_alpha_torus_approx`) and Theorem 1.3 (`even_semiprime_cdh_torus_approx`) on
`n = 4, p = 2, q = 3, d₀ = 2` computing `AND_4`. -/
theorem witness_semiprime_cdh_and :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ semiprimeCDHAndCircuit4.Computes (andFun 4) := by
  refine ⟨Nat.prime_two, Nat.prime_three, fun x => ?_⟩
  have hand0 : semiprimeCDHAndCircuit4.evalAnd x 0 = (x 0 && x 1) := by
    change decide (∀ k ∈ ({0, 1} : Finset (Fin 4)), x k = true) = (x 0 && x 1)
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
    simp
  have hand1 : semiprimeCDHAndCircuit4.evalAnd x 1 = (x 2 && x 3) := by
    change decide (∀ k ∈ ({2, 3} : Finset (Fin 4)), x k = true) = (x 2 && x 3)
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
    simp
  have hand_rest (k : ℕ) (hk : k + 2 < 6) :
      semiprimeCDHAndCircuit4.evalAnd x ⟨k + 2, hk⟩ = true := by
    change decide (∀ j ∈ (∅ : Finset (Fin 4)), x j = true) = true
    simp
  have hmid0 : semiprimeCDHAndCircuit4.evalMid x 0 = andFun 4 x := by
    have hcnt : #((univ : Finset (Fin 6)).filter
        fun i => semiprimeCDHAndCircuit4.evalAnd x i = true) =
        (if x 0 && x 1 then 1 else 0) + (if x 2 && x 3 then 1 else 0) + 4 := by
      rw [Finset.card_filter]
      have huniv6 : (univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
      rw [huniv6]
      simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
        sum_singleton]
      have h2 : semiprimeCDHAndCircuit4.evalAnd x 2 = true := hand_rest 0 (by decide)
      have h3 : semiprimeCDHAndCircuit4.evalAnd x 3 = true := hand_rest 1 (by decide)
      have h4 : semiprimeCDHAndCircuit4.evalAnd x 4 = true := hand_rest 2 (by decide)
      have h5 : semiprimeCDHAndCircuit4.evalAnd x 5 = true := hand_rest 3 (by decide)
      rw [hand0, hand1, h2, h3, h4, h5]
      cases (x 0 && x 1) <;> cases (x 2 && x 3) <;> decide
    have hm0 : semiprimeCDHAndCircuit4.evalMid x 0 =
        decide (#((univ : Finset (Fin 6)).filter
          fun i => semiprimeCDHAndCircuit4.evalAnd x i = true) % 6 = 0) := rfl
    rw [hm0, hcnt, Bool.eq_iff_iff, decide_eq_true_eq, andFun_eq_true_iff]
    have huniv4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P =>
      ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2
        | ⟨3, _⟩ => exact h3
        | ⟨k + 4, hk⟩ => exact absurd hk (by omega)⟩
    rw [huniv4]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide
  have hmid1 : semiprimeCDHAndCircuit4.evalMid x 1 = true := by
    change decide (#((∅ : Finset (Fin 6)).filter
      fun i => semiprimeCDHAndCircuit4.evalAnd x i = true) % 6 = 0) = true
    simp
  have htop : semiprimeCDHAndCircuit4.eval x =
      decide (#((univ : Finset (Fin 2)).filter
        fun j => semiprimeCDHAndCircuit4.evalMid x j = true) % 2 = 0) := rfl
  rw [htop]
  have huniv2 : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Finset.card_filter, huniv2, sum_insert (by decide), sum_singleton, hmid0, hmid1]
  cases andFun 4 x <;> decide

/-- Non-vacuity witness for Theorem 1.2 (`periodic_sym_torus_approx`): `modZeroFun 2 4` is a
non-constant symmetric Boolean function on `n = 4` inputs with period `m = 2`. -/
theorem witness_periodic_sym_bool :
    Cslib.BooleanFunction.IsSymmetric (modZeroFun 2 4) ∧
    HasWeightPeriod 2 (modZeroFun 2 4) ∧
    modZeroFun 2 4 (fun _ => false) = true ∧
    modZeroFun 2 4 (fun i => decide (i = 0)) = false := by
  refine ⟨isSymmetric_modZeroFun 2 4, ⟨by decide, fun x y hxy => ?_⟩, ?_, ?_⟩
  · exact modZeroFun_congr_mod (by omega)
  · have hw0 : Cslib.BitString.weight (fun _ : Fin 4 => false) = 0 := by
      simp [Cslib.BitString.weight]
    exact (modZeroFun_eq_true_iff 2 4 _).2 (by rw [hw0])
  · have hw1 : Cslib.BitString.weight (fun i : Fin 4 => decide (i = 0)) = 1 := by
      have hfilt : (univ.filter fun i : Fin 4 => decide (i = 0) = true) = {0} := by decide
      simpa [Cslib.BitString.weight] using congr_arg Finset.card hfilt
    exact Bool.eq_false_iff.2 (mt (modZeroFun_eq_true_iff 2 4 _).1 (by rw [hw1]; decide))

end Papers.arxiv_2607_10236
