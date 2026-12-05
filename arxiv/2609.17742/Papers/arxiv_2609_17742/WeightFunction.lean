module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2609_17742.VermaRMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weight Functions, Binary Operator Factorization, and Binary R-Matrix Intertwining

This module formalizes Section 5.3 of Tarasov--Varchenko (`arXiv:2609.17742v2`) together with the
two-site intertwining machinery underlying Sections 4.3 and 5.4:

1. `$q$-integers`, `$q$-factorials`, and the Hall--Littlewood symmetrization identity.
2. The symmetrized weight function `W(t; z)` (eqs. `\eqref{WF}`--`\eqref{4.8}`), its equivalent
   partition-sum representation valid at roots of unity, and specializations to `r = 0, 1` and
   `n = 2, r = 1`.
3. Binary operator factorization `W^{(2)}(t; z₁, z₂) = q^{r(r-1)} B_X(t_r) ⋯ B_X(t_1)(v_0 ⊗ w_0)`
   and binary `R`-matrix intertwining.

Adjacent `n`-site `R`-matrix intertwining on `WeightSpace q μ r` and the Yang--Baxter equation
for `rMatrixOnWeight` (for arbitrary `n`, `r`, and distinct sites `a, b, c : Fin n`) are
developed downstream in `WeightIntertwining.lean` and `YangBaxter.lean`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open TensorProduct
open TauCeti.UqSl2 (VermaModule)
open TauCeti.UqSl2.VermaModule (vec)

/-! ### Part 1: q-Integers, q-Factorials, and Hall-Littlewood Symmetrization -/

/-- The `q`-integer `[a]_{q2} = ∑_{j=0}^{a-1} q2^j`, well-defined even at `q2 = 1`. -/
def qInt (q2 : ℂ) (a : ℕ) : ℂ := ∑ j ∈ Finset.range a, q2 ^ j
theorem qInt_def (q2 : ℂ) (a : ℕ) : qInt q2 a = ∑ j ∈ Finset.range a, q2 ^ j := by rfl
@[simp] theorem qInt_zero (q2 : ℂ) : qInt q2 0 = 0 := by simp [qInt]
@[simp] theorem qInt_one (q2 : ℂ) : qInt q2 1 = 1 := by simp [qInt]
theorem qInt_succ (q2 : ℂ) (a : ℕ) : qInt q2 (a + 1) = qInt q2 a + q2 ^ a := by
  simp [qInt, Finset.sum_range_succ]
theorem one_sub_mul_qInt (q2 : ℂ) (a : ℕ) : (1 - q2) * qInt q2 a = 1 - q2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [qInt_succ, mul_add, ih, pow_succ]; ring
theorem qInt_eq_div {q2 : ℂ} (hq : q2 ≠ 1) (a : ℕ) : qInt q2 a = (1 - q2 ^ a) / (1 - q2) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hq.symm) (by rw [mul_comm, one_sub_mul_qInt])
/-- The `q`-factorial `[a]_{q2}! = ∏_{j=1}^a [j]_{q2}`. -/
def qFact (q2 : ℂ) (a : ℕ) : ℂ := ∏ j ∈ Finset.range a, qInt q2 (j + 1)
theorem qFact_def (q2 : ℂ) (a : ℕ) : qFact q2 a = ∏ j ∈ Finset.range a, qInt q2 (j + 1) := by rfl
@[simp] theorem qFact_zero (q2 : ℂ) : qFact q2 0 = 1 := by simp [qFact]
@[simp] theorem qFact_one (q2 : ℂ) : qFact q2 1 = 1 := by simp [qFact]
theorem qFact_succ (q2 : ℂ) (a : ℕ) : qFact q2 (a + 1) = qFact q2 a * qInt q2 (a + 1) := by
  simp [qFact, Finset.prod_range_succ]
private noncomputable def linP (a b : ℂ) : Polynomial ℂ :=
  Polynomial.C a * Polynomial.X + Polynomial.C b
private theorem linP_deg (a b : ℂ) : (linP a b).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
private theorem linP_coeff_one (a b : ℂ) : (linP a b).coeff 1 = a := by simp [linP]
private theorem linP_eval (a b x : ℂ) : (linP a b).eval x = a * x + b := by simp [linP]
private theorem poly_coeff_mul_add {f g : Polynomial ℂ} {d₁ d₂ : ℕ}
    (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂) :
    (f * g).coeff (d₁ + d₂) = f.coeff d₁ * g.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : d₁ < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
    · have : p.1 ≠ d₁ ∨ p.2 ≠ d₂ := by
        by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg (by omega)), mul_zero]
  · simp
private theorem poly_natDegree_prod_linP_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ s, linP (a i) (b i)).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
    exact le_trans Polynomial.natDegree_mul_le
      ((Nat.add_le_add (linP_deg _ _) ih).trans (by omega))
private theorem poly_coeff_prod_linP {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ s, linP (a i) (b i)).coeff s.card = ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs, Finset.prod_insert hxs,
      Nat.add_comm s.card 1,
      poly_coeff_mul_add (linP_deg _ _) (poly_natDegree_prod_linP_le s a b), ih, linP_coeff_one]

private theorem poly_eq_zero_of_natDegree_le_of_coeff_zero_of_roots
    {P : Polynomial ℂ} {m : ℕ} (hdeg : P.natDegree ≤ m) (hlead : P.coeff m = 0)
    (S : Finset ℂ) (hcard : S.card = m) (hroots : ∀ r ∈ S, P.eval r = 0) : P = 0 := by
  by_contra hne
  have hlt : P.natDegree < m := lt_of_le_of_ne hdeg fun h ↦
    Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, h, hlead])
  have hle := Multiset.card_le_card
    (Finset.val_le_iff_val_subset.mpr fun r hr ↦ (Polynomial.mem_roots hne).mpr (hroots r hr))
  have hbound := Polynomial.card_roots' P
  simp only [Finset.card_def] at hcard; omega

private theorem vandermonde_perm {R : Type*} [CommRing R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (t : Fin m → R) :
    (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - t (σ a))) =
      (Equiv.Perm.sign σ : R) *
        ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a) := by
  have hf : ∀ i : Fin m, Finset.univ.filter (fun b ↦ i < b) = Finset.Ioi i := fun i ↦ by
    ext b; simp
  simp_rw [hf]
  have h1 := Matrix.det_vandermonde (t ∘ σ)
  have hsub : Matrix.vandermonde (t ∘ σ) = (Matrix.vandermonde t).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute, Matrix.det_vandermonde] at h1
  simpa [Function.comp_apply, Units.smul_def, zsmul_eq_mul] using h1.symm

private theorem hallLittlewood_poly_sum_eq_zero_of_not_inj (q2 : ℂ) {m : ℕ}
    {t : Fin m → ℂ} (hni : ¬ Function.Injective t) :
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
        ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - q2 * t (σ a)) = 0 := by
  simp only [Function.Injective, not_forall] at hni; obtain ⟨x, y, hxy, hne⟩ := hni
  let τ : Equiv.Perm (Fin m) := Equiv.swap x y
  have ht : ∀ z, t (τ z) = t z := fun z ↦ by
    by_cases h1 : z = x
    · subst h1; simp [τ, hxy]
    · by_cases h2 : z = y
      · subst h2; simp [τ, hxy]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsign : (Equiv.Perm.sign τ : ℂ) = -1 := by simp [τ, Equiv.Perm.sign_swap hne]
  let S := ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
    ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - q2 * t (σ a))
  have hneg : S = -S := by
    dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, ht, map_mul, Units.val_mul,
        Int.cast_mul, hsign]; ring
  exact (mul_eq_zero.mp (show (2 : ℂ) * S = 0 by linear_combination hneg)).resolve_left two_ne_zero

/-- Polynomial Hall--Littlewood symmetrization identity:
`∑ σ, sign(σ) ∏_{a < b} (t (σ b) - q2 * t (σ a)) = [m]_{q2}! ∏_{a < b} (t b - t a)`. -/
theorem hallLittlewood_poly_sum (q2 : ℂ) {m : ℕ} (t : Fin m → ℂ) :
    ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
        ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - q2 * t (σ a)) =
      qFact q2 m * ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      have h0 : ∀ a : Fin 1, Finset.univ.filter (fun b : Fin 1 ↦ a < b) = ∅ := fun a ↦ by
        fin_cases a; decide
      simp [h0]
    | succ m =>
      let t' : Fin (m + 1) → ℂ := fun i ↦ t i.succ
      by_cases hinj : Function.Injective t'
      · let eP : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) :=
          (Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
            (Equiv.Perm.decomposeFin'.symm.trans (Equiv.inv _))
        have hek : ∀ k σ', eP (k, σ') k = 0 := fun k σ' ↦ by
          simp [eP, Equiv.Perm.decomposeFin'Symm_symm_eq_zero]
        have hes : ∀ k σ' (i : Fin (m + 1)), eP (k, σ') (k.succAbove i) = (σ' i).succ :=
          fun k σ' i ↦ by
            simpa [eP, Equiv.Perm.inv_def] using
              Equiv.Perm.decomposeFin'Symm_symm_succAbove k σ'.symm (σ' i)
        have hesign : ∀ k σ', Equiv.Perm.sign (eP (k, σ')) =
            (-1 : ℤˣ) ^ k.1 * Equiv.Perm.sign σ' := fun k σ' ↦ by simp [eP]
        let A (k : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1))) : ℂ :=
          (Equiv.Perm.sign (eP (k, σ')) : ℂ) *
            ∏ a' : Fin (m + 1), ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'),
              (t' (σ' b') - q2 * t' (σ' a'))
        let P : Polynomial ℂ := ∑ k : Fin (m + 2), ∑ σ' : Equiv.Perm (Fin (m + 1)),
          Polynomial.C (A k σ') * ∏ i : Fin (m + 1),
            linP (if k.succAbove i < k then 1 else -q2)
              (if k.succAbove i < k then -q2 * t' (σ' i) else t' (σ' i))
        let V' := ∏ a' : Fin (m + 1), ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'), (t' b' - t' a')
        let Q : Polynomial ℂ := Polynomial.C (qFact q2 (m + 2) * V') *
          ∏ i : Fin (m + 1), linP (-1) (t' i)
        have hP_deg : P.natDegree ≤ m + 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ' _ ↦
              le_trans (Polynomial.natDegree_C_mul_le _ _) (by
                simpa using poly_natDegree_prod_linP_le (Finset.univ : Finset (Fin (m + 1))) _ _)
        have hQ_deg : Q.natDegree ≤ m + 1 := le_trans (Polynomial.natDegree_C_mul_le _ _) (by
          simpa using poly_natDegree_prod_linP_le (Finset.univ : Finset (Fin (m + 1))) _ _)
        have hlead : P.coeff (m + 1) = Q.coeff (m + 1) := by
          have hQc : Q.coeff (m + 1) = (-1 : ℂ) ^ (m + 1) * qFact q2 (m + 2) * V' := by
            rw [Polynomial.coeff_C_mul]; have hcm := poly_coeff_prod_linP
              (Finset.univ : Finset (Fin (m + 1))) (fun _ ↦ (-1 : ℂ)) t'
            simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const] at hcm; rw [hcm]; ring
          rw [hQc]; change Polynomial.lcoeff ℂ (m + 1) P = _; dsimp only [P]
          simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
          have hinner : ∀ k : Fin (m + 2), (∑ σ' : Equiv.Perm (Fin (m + 1)), A k σ' *
              (∏ i : Fin (m + 1), linP (if k.succAbove i < k then 1 else -q2)
                (if k.succAbove i < k then -q2 * t' (σ' i) else t' (σ' i))).coeff (m + 1)) =
              (-1 : ℂ) ^ (m + 1) * (q2 ^ (m + 1 - k.1) * (qFact q2 (m + 1) * V')) := fun k ↦ by
            have hcard : (Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ k.succAbove i < k)).card =
                m + 1 - k.1 := by
              have heq : Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ k.succAbove i < k) =
                  Finset.univ.filter (fun i : Fin (m + 1) ↦ k.1 ≤ i.1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hlt : i.1 < k.1
                · rw [Fin.succAbove_of_castSucc_lt k i (Fin.lt_def.mpr hlt)]
                  simp [show i.castSucc < k from Fin.lt_def.mpr hlt, not_le.mpr hlt]
                · have hge : k.1 ≤ i.1 := not_lt.mp hlt
                  rw [Fin.succAbove_of_le_castSucc k i (Fin.le_def.mpr hge)]
                  simp [hge, show ¬ i.succ < k from not_lt.mpr (Fin.le_def.mpr (by dsimp; omega))]
              rw [heq, show (Finset.univ.filter (fun i : Fin (m + 1) ↦ k.1 ≤ i.1)).card =
                  (Finset.Ico k.1 (m + 1)).card from Finset.card_bij (fun i _ ↦ i.1)
                    (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
                    (fun _ _ _ _ h ↦ Fin.ext h)
                    (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, by simp [(Finset.mem_Ico.mp hn).1],
                      rfl⟩), Nat.card_Ico]
            rw [← ih t', ← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ' _ ↦ ?_
            have hcm := poly_coeff_prod_linP (Finset.univ : Finset (Fin (m + 1)))
              (fun i ↦ if k.succAbove i < k then (1 : ℂ) else -q2)
              (fun i ↦ if k.succAbove i < k then -q2 * t' (σ' i) else t' (σ' i))
            simp only [Finset.card_univ, Fintype.card_fin] at hcm
            rw [hcm, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
            dsimp only [A]; rw [hesign]
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
              Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            have hp : (-1 : ℂ) ^ k.1 * (-q2) ^ (m + 1 - k.1) =
                (-1 : ℂ) ^ (m + 1) * q2 ^ (m + 1 - k.1) := by
              rw [show -q2 = (-1 : ℂ) * q2 by ring, mul_pow, ← mul_assoc, ← pow_add,
                Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)]
            linear_combination ((Equiv.Perm.sign σ' : ℂ) *
              ∏ a' : Fin (m + 1), ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'),
                (t' (σ' b') - q2 * t' (σ' a'))) * hp
          simp_rw [hinner]; rw [← Finset.mul_sum, ← Finset.sum_mul,
            show (∑ k : Fin (m + 2), q2 ^ (m + 1 - k.1)) = qInt q2 (m + 2) from
              Finset.sum_bij (fun k _ ↦ m + 1 - k.1) (fun k _ ↦ Finset.mem_range.mpr (by omega))
                (fun _ _ _ _ h ↦ Fin.ext (by omega))
                (fun j hj ↦ ⟨⟨m + 1 - j, by rw [Finset.mem_range] at hj; omega⟩, Finset.mem_univ _,
                  by rw [Finset.mem_range] at hj; dsimp; omega⟩) (fun _ _ ↦ rfl)]
          simp only [qFact_succ]; ring
        have hP_ev : ∀ x : ℂ, P.eval x = ∑ σ : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign σ : ℂ) *
            ∏ a : Fin (m + 2), ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
              (Fin.cases (motive := fun _ ↦ ℂ) x t' (σ b) -
                q2 * Fin.cases (motive := fun _ ↦ ℂ) x t' (σ a)) := fun x ↦ by
          change Polynomial.evalRingHom x P = _; dsimp only [P]
          simp only [map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            linP_eval]
          rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
          set σ := eP (k, σ'); set u : Fin (m + 2) → ℂ := Fin.cases x t'
          dsimp only [A]; rw [mul_assoc]; congr 1
          rw [Fin.prod_univ_succAbove _ k]
          have h1 : (∏ b ∈ Finset.univ.filter (fun b ↦ k < b), (u (σ b) - q2 * u (σ k))) =
              ∏ i : Fin (m + 1), if k < k.succAbove i then (t' (σ' i) - q2 * x) else 1 := by
            rw [Finset.prod_filter, Fin.prod_univ_succAbove _ k]
            simp only [lt_self_iff_false, ↓reduceIte, one_mul]
            exact Finset.prod_congr rfl fun i _ ↦ by simp [σ, hek, hes, u]
          have h2 : ∀ a' : Fin (m + 1),
              (∏ b ∈ Finset.univ.filter (fun b ↦ k.succAbove a' < b),
                (u (σ b) - q2 * u (σ (k.succAbove a')))) =
              (if k.succAbove a' < k then (x - q2 * t' (σ' a')) else 1) *
                ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'), (t' (σ' b') - q2 * t' (σ' a')) :=
            fun a' ↦ by
              rw [Finset.prod_filter, Fin.prod_univ_succAbove _ k, Finset.prod_filter]; congr 1
              · simp [σ, hek, hes, u]
              · exact Finset.prod_congr rfl fun b' _ ↦ by
                  simp [(Fin.strictMono_succAbove k).lt_iff_lt, σ, hes, u]
          rw [h1, Finset.prod_congr rfl (fun a' _ ↦ h2 a'), Finset.prod_mul_distrib]
          set P1 : ℂ := ∏ i : Fin (m + 1), if k < k.succAbove i then t' (σ' i) - q2 * x else 1
          set P2 : ℂ := ∏ i : Fin (m + 1), if k.succAbove i < k then x - q2 * t' (σ' i) else 1
          set P3 : ℂ := ∏ a' : Fin (m + 1), ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'),
            (t' (σ' b') - q2 * t' (σ' a'))
          rw [show P1 * (P2 * P3) = P3 * (P1 * P2) by ring]; congr 1
          dsimp only [P1, P2]; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rcases lt_or_gt_of_ne (Fin.succAbove_ne k i) with hlt | hgt
          · simp [hlt, not_lt.mpr (le_of_lt hlt)]; ring
          · simp [hgt, not_lt.mpr (le_of_lt hgt)]; ring
        have hQ_ev : ∀ x : ℂ, Q.eval x = qFact q2 (m + 2) * V' * ∏ i : Fin (m + 1), (t' i - x) :=
          fun x ↦ by
            change Polynomial.evalRingHom x Q = _
            simp only [Q, map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
              linP_eval]
            congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
        have hPQ : P = Q := sub_eq_zero.mp <| poly_eq_zero_of_natDegree_le_of_coeff_zero_of_roots
          (le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP_deg hQ_deg))
          (by rw [Polynomial.coeff_sub, hlead, sub_self]) (Finset.univ.image t')
          (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
          (fun r hr ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; rw [Polynomial.eval_sub, hP_ev, hQ_ev]
            have hni : ¬ Function.Injective (Fin.cases (motive := fun _ ↦ ℂ) (t' i) t') :=
              fun h ↦ (Fin.succ_pos i).ne' (h (by simp))
            rw [hallLittlewood_poly_sum_eq_zero_of_not_inj q2 hni,
              Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, sub_self])
        have hev0 := congrArg (Polynomial.eval (t 0)) hPQ; rw [hP_ev, hQ_ev] at hev0
        have h0eq : ∀ j : Fin (m + 2), Fin.cases (motive := fun _ ↦ ℂ) (t 0) t' j = t j :=
          fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp [t']) j
        simp only [h0eq] at hev0; rw [hev0, mul_assoc]; congr 1
        conv_rhs => rw [Fin.prod_univ_succ]
        rw [mul_comm]; congr 1
        · symm; rw [Finset.prod_filter, Fin.prod_univ_succ]
          simp only [lt_self_iff_false, ↓reduceIte, one_mul]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.succ_pos, t']
        · symm; refine Finset.prod_congr rfl fun a' _ ↦ ?_
          rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]
          simp only [not_lt.mpr (Fin.zero_le a'.succ), ↓reduceIte, one_mul]
          exact Finset.prod_congr rfl fun b' _ ↦ by simp [Fin.succ_lt_succ_iff, t']
      · have hni : ¬ Function.Injective t := fun h ↦
          hinj fun _ _ hij ↦ Fin.succ_injective _ (h hij)
        rw [hallLittlewood_poly_sum_eq_zero_of_not_inj q2 hni]
        simp only [Function.Injective, not_forall] at hni; obtain ⟨x, y, hxy, hne⟩ := hni
        have hz : ∏ a : Fin (m + 2), ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a) = 0 :=
          (lt_or_gt_of_ne hne).elim
            (fun hlt ↦ Finset.prod_eq_zero (Finset.mem_univ x)
              (Finset.prod_eq_zero (by simp [hlt]) (sub_eq_zero.mpr hxy.symm)))
            (fun hlt ↦ Finset.prod_eq_zero (Finset.mem_univ y)
              (Finset.prod_eq_zero (by simp [hlt]) (sub_eq_zero.mpr hxy)))
        rw [hz, mul_zero]

/-- Rational Hall--Littlewood symmetrization identity:
`∑ σ ∈ S_m, ∏_{a < b} (1 - q2 * t_{σ a} / t_{σ b}) / (1 - t_{σ a} / t_{σ b}) = [m]_{q2}!`. -/
theorem hallLittlewood_sym_sum (q2 : ℂ) {m : ℕ} {t : Fin m → ℂ}
    (ht0 : ∀ i, t i ≠ 0) (hinj : Function.Injective t) :
    ∑ σ : Equiv.Perm (Fin m),
        ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (1 - q2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b)) = qFact q2 m := by
  set V := ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a)
  have hVne : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr (hinj.ne (Finset.mem_filter.mp hb).2.ne')
  apply mul_right_cancel₀ hVne; rw [Finset.sum_mul, ← hallLittlewood_poly_sum q2 t]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
        (1 - q2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b))) =
      (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - q2 * t (σ a))) /
        (∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - t (σ a))) := by
    rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun b _ ↦ by have hb0 := ht0 (σ b); field_simp [hb0]
  rw [hprod, vandermonde_perm σ t]
  change ((∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t (σ b) - q2 * t (σ a))) /
      ((Equiv.Perm.sign σ : ℂ) * V)) * V = _
  cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
  | inl h => rw [h]; simp only [Units.val_one, Int.cast_one, one_mul]; exact div_mul_cancel₀ _ hVne
  | inr h =>
    rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    field_simp [hVne]

/-! ### Part 2: Weight Function (Section 5.3, Eqs. `\eqref{WF}`--`\eqref{4.8}`) -/

/-- Partial sums `r^{(i)} = ∑_{j < i} r_j` of a weight tuple `rv : Fin n → ℕ`. -/
def partialSum {n : ℕ} (rv : Fin n → ℕ) (i : ℕ) : ℕ := ∑ j : Fin n, if j.1 < i then rv j else 0

theorem partialSum_def {n : ℕ} (rv : Fin n → ℕ) (i : ℕ) :
    partialSum rv i = ∑ j : Fin n, if j.1 < i then rv j else 0 := by rfl
@[simp] theorem partialSum_zero {n : ℕ} (rv : Fin n → ℕ) : partialSum rv 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ {n : ℕ} (rv : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    partialSum rv (i + 1) = partialSum rv i + rv ⟨i, hi⟩ := by
  unfold partialSum
  have hs : ∀ j : Fin n, (if j.1 < i + 1 then rv j else 0) =
      (if j.1 < i then rv j else 0) + (if j = ⟨i, hi⟩ then rv j else 0) := fun j ↦ by
    by_cases hlt : j.1 < i
    · simp [hlt, Nat.lt_succ_of_lt hlt, show j ≠ ⟨i, hi⟩ from fun h ↦ by simp [h] at hlt]
    · by_cases heq : j = ⟨i, hi⟩
      · subst heq; simp
      · simp [hlt, heq, show ¬ j.1 < i + 1 from fun h ↦ heq (Fin.ext (by dsimp; omega))]
  rw [Finset.sum_congr rfl (fun j _ ↦ hs j), Finset.sum_add_distrib]; simp

theorem partialSum_mono {n : ℕ} (rv : Fin n → ℕ) {i j : ℕ} (hij : i ≤ j) :
    partialSum rv i ≤ partialSum rv j :=
  Finset.sum_le_sum fun k _ ↦ by
    by_cases h : k.1 < i
    · simp [h, lt_of_lt_of_le h hij]
    · simp [h]

theorem partialSum_eq_sum {n : ℕ} (rv : Fin n → ℕ) : partialSum rv n = ∑ j : Fin n, rv j :=
  Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

/-- The unique site `i : Fin n` whose block `[r^{(i)}, r^{(i+1)})` contains `j : Fin r`. -/
def siteOfIdx {n r : ℕ} (idx : WeightIdx n r) (j : Fin r) : Fin n :=
  (Finset.univ.filter (fun i : Fin n ↦ partialSum idx.1 i.1 ≤ j.1)).max' (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso; have hr : r = 0 := by simpa using idx.2.symm
      exact absurd j.2 (by omega)
    · exact ⟨⟨0, hn⟩, by simp⟩)

theorem siteOfIdx_bounds {n r : ℕ} (idx : WeightIdx n r) (j : Fin r) :
    partialSum idx.1 (siteOfIdx idx j).1 ≤ j.1 ∧
      j.1 < partialSum idx.1 ((siteOfIdx idx j).1 + 1) := by
  set S := Finset.univ.filter (fun i : Fin n ↦ partialSum idx.1 i.1 ≤ j.1)
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S _)).2, ?_⟩
  by_cases hlt : (siteOfIdx idx j).1 + 1 < n
  · have hnot : (⟨(siteOfIdx idx j).1 + 1, hlt⟩ : Fin n) ∉ S := fun hi' ↦
      not_lt_of_ge (Finset.le_max' S _ hi') (Nat.lt_succ_self (siteOfIdx idx j).1)
    simpa [S] using hnot
  · rw [show (siteOfIdx idx j).1 + 1 = n by omega, partialSum_eq_sum, idx.2]; exact j.2

theorem siteOfIdx_eq_iff {n r : ℕ} (idx : WeightIdx n r) (j : Fin r) (i : Fin n) :
    siteOfIdx idx j = i ↔ partialSum idx.1 i.1 ≤ j.1 ∧ j.1 < partialSum idx.1 (i.1 + 1) := by
  constructor
  · rintro rfl; exact siteOfIdx_bounds idx j
  · rintro ⟨hle, hlt⟩; obtain ⟨hle', hlt'⟩ := siteOfIdx_bounds idx j
    apply Fin.ext; by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · have := partialSum_mono idx.1 (show (siteOfIdx idx j).1 + 1 ≤ i.1 by omega); omega
    · have := partialSum_mono idx.1 (show i.1 + 1 ≤ (siteOfIdx idx j).1 by omega); omega

theorem siteOfIdx_mono {n r : ℕ} (idx : WeightIdx n r) {j₁ j₂ : Fin r} (h : j₁ ≤ j₂) :
    siteOfIdx idx j₁ ≤ siteOfIdx idx j₂ := by
  by_contra hlt; have hgt : siteOfIdx idx j₂ < siteOfIdx idx j₁ := not_le.mp hlt
  have := (siteOfIdx_bounds idx j₁).1; have := (siteOfIdx_bounds idx j₂).2
  have := partialSum_mono idx.1 (show (siteOfIdx idx j₂).1 + 1 ≤ (siteOfIdx idx j₁).1 from hgt)
  have : j₁.1 ≤ j₂.1 := h; omega

/-- Canonical order-preserving bijection between `Fin (idx.1 i)` and the `i`-th block in `Fin r`. -/
def blockEquiv {n r : ℕ} (idx : WeightIdx n r) (i : Fin n) :
    Fin (idx.1 i) ≃ { j : Fin r // siteOfIdx idx j = i } where
  toFun k :=
    have hlt : partialSum idx.1 i.1 + k.1 < r := by
      have hle := partialSum_mono idx.1 (show i.1 + 1 ≤ n from i.2)
      rw [partialSum_eq_sum, idx.2, partialSum_succ idx.1 i.2] at hle; simp only [Fin.eta] at hle
      omega
    ⟨⟨partialSum idx.1 i.1 + k.1, hlt⟩, (siteOfIdx_eq_iff idx _ i).mpr
      ⟨Nat.le_add_right _ _, by
        rw [partialSum_succ idx.1 i.2]; simp only [Fin.eta]; exact Nat.add_lt_add_left k.2 _⟩⟩
  invFun j := ⟨j.1.1 - partialSum idx.1 i.1, by
    have hb := (siteOfIdx_eq_iff idx j.1 i).mp j.2
    rw [partialSum_succ idx.1 i.2] at hb; simp only [Fin.eta] at hb; omega⟩
  left_inv k := Fin.ext (by dsimp; omega)
  right_inv j := Subtype.ext (Fin.ext (by
    have := (siteOfIdx_eq_iff idx j.1 i).mp j.2; dsimp; omega))

theorem card_filter_siteOfIdx {n r : ℕ} (idx : WeightIdx n r) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin r ↦ siteOfIdx idx j = i)).card = idx.1 i := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (blockEquiv idx i), Fintype.card_fin]

/-- Single-variable site factor
`(u / z_i) ∏_{i' < i} (1 - μ_{i'} u / z_{i'}) ∏_{i'' > i} (μ_{i''} - u / z_{i''})`. -/
noncomputable def weightSiteFactor {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) (u : ℂ) (z : Fin n → ℂ) :
    ℂ :=
  (u / z i) *
    (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), (1 - μ i' * (u / z i'))) *
    (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), (μ i'' - u / z i''))

theorem weightSiteFactor_def {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) (u : ℂ) (z : Fin n → ℂ) :
    weightSiteFactor μ i u z = (u / z i) *
      (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), (1 - μ i' * (u / z i'))) *
      (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), (μ i'' - u / z i'')) := by rfl

/-- Literal symmetrized weight function coordinate `W_{\vec r}(t; z)` from eq. `\eqref{4.8}`. -/
noncomputable def weightCoeffSym (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1)) / qFact (q ^ 2) (idx.1 i)) *
    ∑ σ : Equiv.Perm (Fin r),
      (∏ j : Fin r, weightSiteFactor μ (siteOfIdx idx j) (t (σ j)) z) *
        ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (1 - q ^ 2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b))

theorem weightCoeffSym_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    weightCoeffSym q μ idx t z =
      (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1)) / qFact (q ^ 2) (idx.1 i)) *
        ∑ σ : Equiv.Perm (Fin r),
          (∏ j : Fin r, weightSiteFactor μ (siteOfIdx idx j) (t (σ j)) z) *
            ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
              (1 - q ^ 2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b)) := by rfl

/-- Assignments of `r` integration variables to `n` sites with prescribed multiplicities `idx`. -/
abbrev WeightAssign {n r : ℕ} (idx : WeightIdx n r) : Type :=
  { f : Fin r → Fin n // ∀ i : Fin n, (Finset.univ.filter (fun j ↦ f j = i)).card = idx.1 i }

/-- Partition-sum weight coordinate `W_{\vec r}(t; z)`, valid also when `[r_i]_{q^2}! = 0`. -/
noncomputable def weightCoeffPart (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
    ∑ f : WeightAssign idx,
      (∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z) *
        ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)

theorem weightCoeffPart_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    weightCoeffPart q μ idx t z =
      (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
        ∑ f : WeightAssign idx,
          (∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z) *
            ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
              (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b) := by rfl

private def weightAssignPerm {n r : ℕ} {idx : WeightIdx n r} (τ : Equiv.Perm (Fin r)) :
    WeightAssign idx ≃ WeightAssign idx where
  toFun f := ⟨f.1 ∘ τ, fun i ↦ (Finset.card_bij (fun j _ ↦ τ j) (fun _ hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ τ.injective h) (fun j hj ↦ ⟨τ.symm j, by simpa using hj, by simp⟩)).trans
    (f.2 i)⟩
  invFun f := ⟨f.1 ∘ τ.symm, fun i ↦ (Finset.card_bij (fun j _ ↦ τ.symm j)
    (fun _ hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ τ.symm.injective h)
    (fun j hj ↦ ⟨τ j, by simpa using hj, by simp⟩)).trans (f.2 i)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)

/-- Symmetry of `weightCoeffPart` under arbitrary permutations of the `t` variables. -/
theorem weightCoeffPart_perm_t (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) (τ : Equiv.Perm (Fin r)) :
    weightCoeffPart q μ idx (t ∘ τ) z = weightCoeffPart q μ idx t z := by
  unfold weightCoeffPart; congr 1; rw [← Equiv.sum_comp (weightAssignPerm τ)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  dsimp only [weightAssignPerm, Function.comp_apply]; congr 1
  · exact Equiv.prod_comp τ (fun j ↦ weightSiteFactor μ (f.1 j) (t j) z)
  · rw [← Equiv.prod_comp τ (fun a ↦ ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
        (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b))]
    exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_bij (fun b _ ↦ τ b)
      (fun _ hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h ↦ τ.injective h)
      (fun b hb ↦ ⟨τ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change f.1 (τ a) < f.1 (τ (τ.symm b))
        rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2⟩,
        Equiv.apply_symm_apply τ b⟩) (fun _ _ ↦ rfl)

private def blockPerm {n r : ℕ} (idx : WeightIdx n r)
    (π : ∀ i : Fin n, Equiv.Perm (Fin (idx.1 i))) : Equiv.Perm (Fin r) :=
  (Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm.trans
    ((Equiv.sigmaCongrRight fun i ↦
      (blockEquiv idx i).symm.trans ((π i).trans (blockEquiv idx i))).trans
      (Equiv.sigmaFiberEquiv (siteOfIdx idx)))

private theorem blockPerm_site {n r : ℕ} (idx : WeightIdx n r)
    (π : ∀ i : Fin n, Equiv.Perm (Fin (idx.1 i))) (j : Fin r) :
    siteOfIdx idx (blockPerm idx π j) = siteOfIdx idx j :=
  ((blockEquiv idx (siteOfIdx idx j))
    (π (siteOfIdx idx j) ((blockEquiv idx (siteOfIdx idx j)).symm ⟨j, rfl⟩))).2

private theorem blockPerm_block {n r : ℕ} (idx : WeightIdx n r)
    (π : ∀ i : Fin n, Equiv.Perm (Fin (idx.1 i))) (i : Fin n) (k : Fin (idx.1 i)) :
    blockPerm idx π (blockEquiv idx i k).1 = (blockEquiv idx i (π i k)).1 := by
  have hsymm : (Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm (blockEquiv idx i k).1 =
      ⟨i, blockEquiv idx i k⟩ :=
    (Equiv.sigmaFiberEquiv (siteOfIdx idx)).injective (by simp [Equiv.sigmaFiberEquiv])
  change (Equiv.sigmaFiberEquiv (siteOfIdx idx))
    ((Equiv.sigmaCongrRight fun i ↦
      (blockEquiv idx i).symm.trans ((π i).trans (blockEquiv idx i)))
      ((Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm (blockEquiv idx i k).1)) = _
  rw [hsymm]; simp [Equiv.sigmaFiberEquiv]

private theorem weightCoeffSym_term_split (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    {t : Fin r → ℂ} (z : Fin n → ℂ) (f : WeightAssign idx) (σ₀ : Equiv.Perm (Fin r))
    (hσ₀ : ∀ j, f.1 (σ₀ j) = siteOfIdx idx j) (π : ∀ i : Fin n, Equiv.Perm (Fin (idx.1 i))) :
    let σ := σ₀ * blockPerm idx π
    (∏ j : Fin r, weightSiteFactor μ (siteOfIdx idx j) (t (σ j)) z) *
        (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (1 - q ^ 2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b))) =
      ((∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z) *
        (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b))) *
        ∏ i : Fin n, ∏ a' : Fin (idx.1 i), ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'),
          (1 - q ^ 2 * (t (σ₀ (blockEquiv idx i (π i a')).1) /
              t (σ₀ (blockEquiv idx i (π i b')).1))) /
            (1 - t (σ₀ (blockEquiv idx i (π i a')).1) /
              t (σ₀ (blockEquiv idx i (π i b')).1)) := by
  intro σ
  have hσs : ∀ j, f.1 (σ j) = siteOfIdx idx j := fun j ↦ by
    rw [Equiv.Perm.mul_apply, hσ₀, blockPerm_site]
  have hwf : (∏ j : Fin r, weightSiteFactor μ (siteOfIdx idx j) (t (σ j)) z) =
      ∏ u : Fin r, weightSiteFactor μ (f.1 u) (t u) z := by
    rw [← Equiv.prod_comp σ (fun u ↦ weightSiteFactor μ (f.1 u) (t u) z)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hσs]
  rw [hwf, mul_assoc]; congr 1
  let g : Fin r → Fin r → ℂ := fun a b ↦
    (1 - q ^ 2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b))
  have hsplit : ∀ a : Fin r, (∏ b ∈ Finset.univ.filter (fun b ↦ a < b), g a b) =
      (∏ b ∈ Finset.univ.filter (fun b ↦ siteOfIdx idx a < siteOfIdx idx b), g a b) *
        (∏ b ∈ Finset.univ.filter (fun b ↦ a < b ∧ siteOfIdx idx a = siteOfIdx idx b), g a b) :=
    fun a ↦ by
      rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2.2)]
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun hab ↦ (lt_or_eq_of_le (siteOfIdx_mono idx (le_of_lt hab))).imp_right (⟨hab, ·⟩),
        fun h ↦ h.elim (fun hlt ↦ by_contra fun hle ↦
          not_le_of_gt hlt (siteOfIdx_mono idx (not_lt.mp hle))) And.left⟩
  change (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), g a b) = _
  simp_rw [hsplit, Finset.prod_mul_distrib]; congr 1
  · rw [← Equiv.prod_comp σ (fun u ↦ ∏ v ∈ Finset.univ.filter (fun v ↦ f.1 u < f.1 v),
        (1 - q ^ 2 * (t u / t v)) / (1 - t u / t v))]
    exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_bij (fun b _ ↦ σ b)
      (fun _ hb ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hσs] using hb)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun v hv ↦ ⟨σ.symm v, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← hσs (σ.symm v), ← hσs a, Equiv.apply_symm_apply]; exact hv,
        Equiv.apply_symm_apply σ v⟩) (fun _ _ ↦ rfl)
  · rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv (siteOfIdx idx)), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Equiv.prod_comp (blockEquiv idx i)]
    refine Finset.prod_congr rfl fun a' _ ↦
      (Finset.prod_bij (fun b' _ ↦ (blockEquiv idx i b').1) (fun b' hb' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.sigmaFiberEquiv_apply] at hb' ⊢
          exact ⟨Nat.add_lt_add_left hb' _,
            by rw [(blockEquiv idx i a').2, (blockEquiv idx i b').2]⟩)
        (fun _ _ _ _ h ↦ (blockEquiv idx i).injective (Subtype.ext h)) (fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.sigmaFiberEquiv_apply] at hb
          have hbi : siteOfIdx idx b = i := hb.2.symm.trans (blockEquiv idx i a').2
          refine ⟨(blockEquiv idx i).symm ⟨b, hbi⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : partialSum idx.1 i.1 + a'.1 < b.1 := hb.1
          have hle := ((siteOfIdx_eq_iff idx b i).mp hbi).1
          change a'.1 < b.1 - partialSum idx.1 i.1; omega)
        (fun b' _ ↦ by
          simp only [g, σ, Equiv.Perm.mul_apply, Equiv.sigmaFiberEquiv_apply,
            blockPerm_block])).symm

private theorem blockPerm_fiber_bij {n r : ℕ} (idx : WeightIdx n r) (f : WeightAssign idx)
    (aOf : Equiv.Perm (Fin r) → WeightAssign idx)
    (haOf : ∀ σ u, (aOf σ).1 u = siteOfIdx idx (σ.symm u))
    (σ₀ : Equiv.Perm (Fin r)) (hσ₀ : ∀ j, f.1 (σ₀ j) = siteOfIdx idx j)
    (F : Equiv.Perm (Fin r) → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ ↦ aOf σ = f), F σ =
      ∑ π : (∀ i : Fin n, Equiv.Perm (Fin (idx.1 i))), F (σ₀ * blockPerm idx π) := by
  refine (Finset.sum_bij (fun π _ ↦ σ₀ * blockPerm idx π) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro π _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun u ↦ ?_)⟩
    have h1 : f.1 ((σ₀ * blockPerm idx π) ((σ₀ * blockPerm idx π).symm u)) =
        siteOfIdx idx ((σ₀ * blockPerm idx π).symm u) := by
      rw [Equiv.Perm.mul_apply, hσ₀, blockPerm_site]
    rw [haOf]; simpa only [Equiv.apply_symm_apply] using h1.symm
  · intro π₁ _ π₂ _ heq; have hbp := mul_left_cancel heq
    funext i; refine Equiv.ext fun k ↦ (blockEquiv idx i).injective (Subtype.ext ?_)
    have h1 := congrArg (fun e : Equiv.Perm (Fin r) ↦ e (blockEquiv idx i k).1) hbp
    rwa [blockPerm_block, blockPerm_block] at h1
  · intro σ hσ
    have hσs : ∀ j, f.1 (σ j) = siteOfIdx idx j := fun j ↦ by
      have h := congrFun (congrArg Subtype.val (Finset.mem_filter.mp hσ).2) (σ j)
      rw [haOf] at h; simpa using h.symm
    set τ := σ₀⁻¹ * σ
    have hτs : ∀ j, siteOfIdx idx (τ j) = siteOfIdx idx j := fun j ↦ by
      have h1 := hσ₀ (τ j); simp only [τ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply, hσs] at h1; exact h1.symm
    have hτsy : ∀ j, siteOfIdx idx (τ.symm j) = siteOfIdx idx j := fun j ↦ by
      simpa using (hτs (τ.symm j)).symm
    let π : ∀ i : Fin n, Equiv.Perm (Fin (idx.1 i)) := fun i ↦
      { toFun := fun k ↦ (blockEquiv idx i).symm ⟨τ (blockEquiv idx i k).1,
          (hτs _).trans (blockEquiv idx i k).2⟩
        invFun := fun k ↦ (blockEquiv idx i).symm ⟨τ.symm (blockEquiv idx i k).1,
          (hτsy _).trans (blockEquiv idx i k).2⟩
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
    refine ⟨π, Finset.mem_univ _, ?_⟩
    have hbp : blockPerm idx π = τ := Equiv.ext fun j ↦ by
      set i := siteOfIdx idx j; set c := (blockEquiv idx i).symm ⟨j, rfl⟩
      rw [show j = (blockEquiv idx i c).1 by simp [c], blockPerm_block]; simp [π]
    rw [hbp]; simp [τ]

/-- Denominator-free equivalence between symmetrized and partition-sum weight coefficients. -/
theorem prod_qFact_mul_weightCoeffPart (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    {t : Fin r → ℂ} (z : Fin n → ℂ) (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t) :
    (∏ i : Fin n, qFact (q ^ 2) (idx.1 i)) * weightCoeffPart q μ idx t z =
      (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
        ∑ σ : Equiv.Perm (Fin r),
          (∏ j : Fin r, weightSiteFactor μ (siteOfIdx idx j) (t (σ j)) z) *
            ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
              (1 - q ^ 2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b)) := by
  rw [weightCoeffPart_def, ← mul_assoc, mul_comm (∏ i : Fin n, qFact (q ^ 2) (idx.1 i)), mul_assoc]
  congr 1
  let aOf : Equiv.Perm (Fin r) → WeightAssign idx := fun σ ↦
    ⟨fun u ↦ siteOfIdx idx (σ.symm u), fun i ↦
      (Finset.card_bij (fun u _ ↦ σ.symm u) (fun _ hu ↦ by simpa using hu)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j, by simpa using hj, by simp⟩)).trans (card_filter_siteOfIdx idx i)⟩
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := aOf) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hfc : ∀ i : Fin n,
      Fintype.card { j : Fin r // siteOfIdx idx j = i } = Fintype.card { u : Fin r // f.1 u = i } :=
    fun i ↦ by rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_siteOfIdx, f.2 i]
  let σ₀ : Equiv.Perm (Fin r) := (Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm.trans
    ((Equiv.sigmaCongrRight fun i ↦ Fintype.equivOfCardEq (hfc i)).trans
      (Equiv.sigmaFiberEquiv f.1))
  have hσ₀ : ∀ j : Fin r, f.1 (σ₀ j) = siteOfIdx idx j := fun j ↦
    (Fintype.equivOfCardEq (hfc (siteOfIdx idx j)) ⟨j, rfl⟩).2
  rw [blockPerm_fiber_bij idx f aOf (fun _ _ ↦ rfl) σ₀ hσ₀
      (fun σ ↦ (∏ j : Fin r, weightSiteFactor μ (siteOfIdx idx j) (t (σ j)) z) *
        ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (1 - q ^ 2 * (t (σ a) / t (σ b))) / (1 - t (σ a) / t (σ b))),
    Finset.sum_congr rfl (fun π _ ↦ weightCoeffSym_term_split q μ idx z f σ₀ hσ₀ π),
    ← Finset.mul_sum, mul_comm (∏ i : Fin n, qFact (q ^ 2) (idx.1 i))]
  congr 1
  have hps := Fintype.prod_sum fun (i : Fin n) (πi : Equiv.Perm (Fin (idx.1 i))) ↦
    ∏ a' : Fin (idx.1 i), ∏ b' ∈ Finset.univ.filter (fun b' ↦ a' < b'),
      (1 - q ^ 2 * (t (σ₀ (blockEquiv idx i (πi a')).1) /
          t (σ₀ (blockEquiv idx i (πi b')).1))) /
        (1 - t (σ₀ (blockEquiv idx i (πi a')).1) / t (σ₀ (blockEquiv idx i (πi b')).1))
  rw [Finset.prod_congr rfl fun i _ ↦ (hallLittlewood_sym_sum (q ^ 2) (fun _ ↦ ht0 _)
    (fun _ _ h ↦ (blockEquiv idx i).injective (Subtype.ext (σ₀.injective (hinj h))))).symm]
  convert hps using 1

/-- Equality between symmetrized `weightCoeffSym` (eq. `\eqref{4.8}`) and partition-sum
`weightCoeffPart` whenever the `q`-factorials `[r_i]_{q^2}!` are nonzero. -/
theorem weightCoeffSym_eq_weightCoeffPart (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idx : WeightIdx n r)
    {t : Fin r → ℂ} (z : Fin n → ℂ) (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t)
    (hqf : ∀ i : Fin n, qFact (q ^ 2) (idx.1 i) ≠ 0) :
    weightCoeffSym q μ idx t z = weightCoeffPart q μ idx t z := by
  have hne : (∏ i : Fin n, qFact (q ^ 2) (idx.1 i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hqf i
  rw [weightCoeffSym_def, Finset.prod_div_distrib, div_mul_eq_mul_div,
    ← prod_qFact_mul_weightCoeffPart q μ idx z ht0 hinj, mul_div_cancel_left₀ _ hne]

/-- The `WeightSpace q μ r`-valued weight function `W(t; z)` (eq. `\eqref{WF}`). -/
noncomputable def weightVec (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    WeightSpace q μ r :=
  ∑ idx : WeightIdx n r,
    weightCoeffPart q μ idx t z •
      (⟨vermaTensorVec q μ idx.1, vermaTensorVec_mem_weightSpace idx.2⟩ : WeightSpace q μ r)

theorem weightVec_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    weightVec q μ t z = ∑ idx : WeightIdx n r, weightCoeffPart q μ idx t z •
      (⟨vermaTensorVec q μ idx.1, vermaTensorVec_mem_weightSpace idx.2⟩ : WeightSpace q μ r) := by
  rfl

theorem weightVec_coe (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    (weightVec q μ t z : VermaTensor q μ) =
      ∑ idx : WeightIdx n r, weightCoeffPart q μ idx t z • vermaTensorVec q μ idx.1 := by
  simp [weightVec]

theorem weightSpaceBasis_repr_weightVec {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (t : Fin r → ℂ) (z : Fin n → ℂ) (idx : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr (weightVec q μ t z) idx = weightCoeffPart q μ idx t z := by
  have hv : weightVec q μ t z =
      ∑ j : WeightIdx n r, weightCoeffPart q μ j t z • weightSpaceBasis hq hμ r j :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; apply Subtype.ext; simp
  rw [hv, map_sum, Finset.sum_apply', Finset.sum_eq_single idx]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Weight vector for `r = 0` equals the highest-weight vacuum vector `v_0 ⊗ ⋯ ⊗ v_0`. -/
theorem weightVec_r_eq_zero (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (t : Fin 0 → ℂ) (z : Fin n → ℂ) :
    (weightVec q μ t z : VermaTensor q μ) = vermaTensorVec q μ (fun _ ↦ 0) := by
  rw [weightVec_coe]; let idx0 : WeightIdx n 0 := ⟨fun _ ↦ 0, by simp⟩
  rw [Finset.sum_eq_single idx0]
  · have h1 : weightCoeffPart q μ idx0 t z = 1 := by
      rw [weightCoeffPart_def]; let f0 : WeightAssign idx0 := ⟨Fin.elim0, fun i ↦ by simp [idx0]⟩
      rw [Finset.sum_eq_single f0 (fun _ _ h ↦ absurd (Subtype.ext (funext fun x ↦ Fin.elim0 x)) h)
        (fun h ↦ absurd (Finset.mem_univ f0) h)]; simp [idx0]
    rw [h1, one_smul]
  · intro idx _ hne; exact absurd (Subtype.ext (funext fun i ↦
      (Finset.sum_eq_zero_iff.mp idx.2) i (Finset.mem_univ i))) hne
  · intro h; exact absurd (Finset.mem_univ idx0) h

/-- Explicit formula for `W_j(t; z)` at `r = 1` (eq. `\eqref{BW2}`). -/
theorem weightCoeffPart_one (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) (t : Fin 1 → ℂ)
    (z : Fin n → ℂ) :
    weightCoeffPart q μ (finEquivWeightIdxOne n i) t z = weightSiteFactor μ i (t 0) z := by
  rw [weightCoeffPart_def, Finset.prod_eq_one (fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]), one_mul]
  let f0 : WeightAssign (finEquivWeightIdxOne n i) := ⟨fun _ ↦ i, fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp
    · simp [Ne.symm hki]⟩
  rw [Finset.sum_eq_single f0]
  · simp [f0]
  · intro f _ hne; exfalso; apply hne; apply Subtype.ext; funext j; fin_cases j
    have hc := f.2 i; simp only [finEquivWeightIdxOne_apply, Pi.single_eq_same] at hc
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hc ▸ Nat.one_pos)
    fin_cases u; exact (Finset.mem_filter.mp hu).2
  · intro h; exact absurd (Finset.mem_univ f0) h

/-- Motivating Example (`n = 2, r = 1`, Sec. 1.1, L459--460): explicit weight coordinates. -/
theorem weightCoeffPart_n2_r1 (q μ₁ μ₂ u z₁ z₂ : ℂ) :
    weightCoeffPart q ![μ₁, μ₂] (finEquivWeightIdxOne 2 0) ![u] ![z₁, z₂] =
        (u / z₁) * (μ₂ - u / z₂) ∧
      weightCoeffPart q ![μ₁, μ₂] (finEquivWeightIdxOne 2 1) ![u] ![z₁, z₂] =
        (u / z₂) * (1 - μ₁ * (u / z₁)) := by
  rw [weightCoeffPart_one, weightCoeffPart_one, weightSiteFactor_def, weightSiteFactor_def]
  rw [show Finset.univ.filter (fun i' : Fin 2 ↦ i' < 0) = ∅ by decide,
    show Finset.univ.filter (fun i'' : Fin 2 ↦ (0 : Fin 2) < i'') = {1} by decide,
    show Finset.univ.filter (fun i' : Fin 2 ↦ i' < (1 : Fin 2)) = {0} by decide,
    show Finset.univ.filter (fun i'' : Fin 2 ↦ (1 : Fin 2) < i'') = ∅ by decide]; simp

/-! ### Part 3: Binary Operator Factorization and Binary `R`-Matrix Intertwining -/

/-- The binary `M_{μ₁} ⊗ M_{μ₂}`-valued weight vector `W^{(2)}(t; z₁, z₂)`. -/
noncomputable def weightVecPair (q μ₁ μ₂ : ℂ) {r : ℕ} (t : Fin r → ℂ) (z₁ z₂ : ℂ) :
    VermaPair q μ₁ μ₂ :=
  ∑ a : Fin (r + 1),
    weightCoeffPart q ![μ₁, μ₂]
        ⟨![a.1, r - a.1], by simp [Fin.sum_univ_two]; omega⟩ t ![z₁, z₂] •
      (vec q μ₁ a.1 ⊗ₜ[ℂ] vec q μ₂ (r - a.1))

theorem weightVecPair_def (q μ₁ μ₂ : ℂ) {r : ℕ} (t : Fin r → ℂ) (z₁ z₂ : ℂ) :
    weightVecPair q μ₁ μ₂ t z₁ z₂ = ∑ a : Fin (r + 1),
      weightCoeffPart q ![μ₁, μ₂]
          ⟨![a.1, r - a.1], by simp [Fin.sum_univ_two]; omega⟩ t ![z₁, z₂] •
        (vec q μ₁ a.1 ⊗ₜ[ℂ] vec q μ₂ (r - a.1)) := by rfl

theorem weightVecPair_mem_weightSubspace (q μ₁ μ₂ : ℂ) {r : ℕ} (t : Fin r → ℂ) (z₁ z₂ : ℂ) :
    weightVecPair q μ₁ μ₂ t z₁ z₂ ∈ vermaPairWeightSubspace q μ₁ μ₂ r :=
  Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (tmul_mem_vermaPairWeightSubspace (Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)))

theorem vermaPairBasis_repr_weightVecPair {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    {r : ℕ} (t : Fin r → ℂ) (z₁ z₂ : ℂ) {a b : ℕ} (hab : a + b = r) :
    (vermaPairBasis hq hμ₁ hμ₂).repr (weightVecPair q μ₁ μ₂ t z₁ z₂) (a, b) =
      weightCoeffPart q ![μ₁, μ₂] ⟨![a, b], by simp [Fin.sum_univ_two, hab]⟩ t ![z₁, z₂] := by
  rw [weightVecPair_def, map_sum, Finset.sum_apply']
  let aF : Fin (r + 1) := ⟨a, by omega⟩; rw [Finset.sum_eq_single aF]
  · have hb : r - a = b := by omega
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ← vermaPairBasis_apply hq hμ₁ hμ₂,
      Module.Basis.repr_self, Finsupp.single_apply, aF, hb, ↓reduceIte, mul_one]
  · intro c _ hca
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ← vermaPairBasis_apply hq hμ₁ hμ₂,
      Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
      show c.1 ≠ a from fun h ↦ hca (Fin.ext h), false_and, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ aF) h
/-- Left binary creation operator `B_X(u) = (u / z₁) (X_2(z₁ / z₂) - (u / z₂) X_1)`. -/
noncomputable def opBX (q μ₁ μ₂ z₁ z₂ u : ℂ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  (u / z₁) • (opX2 q μ₁ μ₂ (z₁ / z₂) - (u / z₂) • opX1 q μ₁ μ₂)
/-- Right binary creation operator `B_Y(u) = (u / z₁) (Y_2(z₁ / z₂) - (u / z₂) Y_1)`. -/
noncomputable def opBY (q μ₁ μ₂ z₁ z₂ u : ℂ) : Module.End ℂ (VermaPair q μ₁ μ₂) :=
  (u / z₁) • (opY2 q μ₁ μ₂ (z₁ / z₂) - (u / z₂) • opY1 q μ₁ μ₂)
theorem opBX_def (q μ₁ μ₂ z₁ z₂ u : ℂ) :
    opBX q μ₁ μ₂ z₁ z₂ u = (u / z₁) • (opX2 q μ₁ μ₂ (z₁ / z₂) - (u / z₂) • opX1 q μ₁ μ₂) := by rfl
theorem opBY_def (q μ₁ μ₂ z₁ z₂ u : ℂ) :
    opBY q μ₁ μ₂ z₁ z₂ u = (u / z₁) • (opY2 q μ₁ μ₂ (z₁ / z₂) - (u / z₂) • opY1 q μ₁ μ₂) := by rfl
theorem opBX_tmul {z₁ : ℂ} (hz₁ : z₁ ≠ 0) (q μ₁ μ₂ z₂ u : ℂ) (a b : ℕ) :
    opBX q μ₁ μ₂ z₁ z₂ u (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      ((u / z₁) * ((q⁻¹ ^ 2) ^ b * μ₂ - u / z₂)) • (vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b) +
        ((u / z₂) * (1 - (q⁻¹ ^ 2) ^ a * μ₁ * (u / z₁))) •
          (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) := by
  simp only [opBX, LinearMap.smul_apply, LinearMap.sub_apply, opX2_tmul, opX1_tmul, smul_add,
    smul_sub, smul_smul]
  rw [show u / z₂ * (1 - (q⁻¹ ^ 2) ^ a * μ₁ * (u / z₁)) =
      u / z₁ * (z₁ / z₂) - u / z₁ * (u / z₂ * ((q⁻¹ ^ 2) ^ a * μ₁)) by field_simp [hz₁]]
  module
theorem opBY_tmul (q μ₁ μ₂ z₁ z₂ u : ℂ) (a b : ℕ) :
    opBY q μ₁ μ₂ z₁ z₂ u (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ b) =
      ((u / z₁) * (1 - (q⁻¹ ^ 2) ^ b * μ₂ * (u / z₂))) • (vec q μ₁ (a + 1) ⊗ₜ[ℂ] vec q μ₂ b) +
        ((u / z₁) * ((z₁ / z₂) * ((q⁻¹ ^ 2) ^ a * μ₁) - u / z₂)) •
          (vec q μ₁ a ⊗ₜ[ℂ] vec q μ₂ (b + 1)) := by
  simp only [opBY, LinearMap.smul_apply, LinearMap.sub_apply, opY2_tmul, opY1_tmul, smul_add,
    smul_sub, smul_smul]; module
/-- Commutativity of the left binary creation operators `B_X(u)` and `B_X(v)`. -/
theorem opBX_comp_comm (q μ₁ μ₂ z₁ z₂ u v : ℂ) :
    opBX q μ₁ μ₂ z₁ z₂ u ∘ₗ opBX q μ₁ μ₂ z₁ z₂ v =
      opBX q μ₁ μ₂ z₁ z₂ v ∘ₗ opBX q μ₁ μ₂ z₁ z₂ u := by
  have hc := opX1_comp_opX2 q μ₁ μ₂ (z₁ / z₂)
  simp only [opBX, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp,
    LinearMap.comp_sub, smul_sub, smul_smul, hc]; module
/-- Commutativity of the right binary creation operators `B_Y(u)` and `B_Y(v)`. -/
theorem opBY_comp_comm (q μ₁ μ₂ z₁ z₂ u v : ℂ) :
    opBY q μ₁ μ₂ z₁ z₂ u ∘ₗ opBY q μ₁ μ₂ z₁ z₂ v =
      opBY q μ₁ μ₂ z₁ z₂ v ∘ₗ opBY q μ₁ μ₂ z₁ z₂ u := by
  have hc := opY1_comp_opY2 q μ₁ μ₂ (z₁ / z₂)
  simp only [opBY, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp,
    LinearMap.comp_sub, smul_sub, smul_smul, hc]; module
private theorem opBX_mem_weightSubspace {q μ₁ μ₂ z₁ z₂ u : ℂ} {d : ℕ}
    {v : VermaPair q μ₁ μ₂} (hv : v ∈ vermaPairWeightSubspace q μ₁ μ₂ d) :
    opBX q μ₁ μ₂ z₁ z₂ u v ∈ vermaPairWeightSubspace q μ₁ μ₂ (d + 1) := by
  rw [vermaPairWeightSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
  rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩; dsimp only at hab
  simp only [opBX, LinearMap.smul_apply, LinearMap.sub_apply, opX2_tmul, opX1_tmul]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (tmul_mem_vermaPairWeightSubspace (by omega)))
      (Submodule.smul_mem _ _ (tmul_mem_vermaPairWeightSubspace (by omega))))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (tmul_mem_vermaPairWeightSubspace (by omega))
      (Submodule.smul_mem _ _ (tmul_mem_vermaPairWeightSubspace (by omega))))))
private theorem comm_opBX_eq_opBY_comm {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (q μ₁ μ₂ u : ℂ) (v : VermaPair q μ₂ μ₁) :
    TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁) (opBX q μ₂ μ₁ z₂ z₁ u v) =
      opBY q μ₁ μ₂ z₁ z₂ u (TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁) v) := by
  suffices h : (TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)).toLinearMap ∘ₗ
        opBX q μ₂ μ₁ z₂ z₁ u =
      opBY q μ₁ μ₂ z₁ z₂ u ∘ₗ
        (TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)).toLinearMap from
    LinearMap.congr_fun h v
  apply vermaPair_linearMap_ext; intro b a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, opBX_tmul hz₂, opBY_tmul,
    TensorProduct.comm_tmul, map_add, map_smul]
  rw [add_comm]; congr 1; congr 1; field_simp [hz₁, hz₂]
/-- Ordered product `B_X(t_r) ⋯ B_X(t_1)` of left binary creation operators. -/
noncomputable def opBXProd (q μ₁ μ₂ z₁ z₂ : ℂ) :
    {r : ℕ} → (Fin r → ℂ) → Module.End ℂ (VermaPair q μ₁ μ₂)
  | 0, _ => 1
  | r + 1, t =>
      opBX q μ₁ μ₂ z₁ z₂ (t (Fin.last r)) ∘ₗ opBXProd q μ₁ μ₂ z₁ z₂ (fun i : Fin r ↦ t i.castSucc)
/-- Ordered product `B_Y(t_r) ⋯ B_Y(t_1)` of right binary creation operators. -/
noncomputable def opBYProd (q μ₁ μ₂ z₁ z₂ : ℂ) :
    {r : ℕ} → (Fin r → ℂ) → Module.End ℂ (VermaPair q μ₁ μ₂)
  | 0, _ => 1
  | r + 1, t =>
      opBY q μ₁ μ₂ z₁ z₂ (t (Fin.last r)) ∘ₗ opBYProd q μ₁ μ₂ z₁ z₂ (fun i : Fin r ↦ t i.castSucc)
private theorem opBXProd_mem_weightSubspace (q μ₁ μ₂ z₁ z₂ : ℂ) {r : ℕ} (t : Fin r → ℂ) :
    opBXProd q μ₁ μ₂ z₁ z₂ t (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) ∈
      vermaPairWeightSubspace q μ₁ μ₂ r := by
  induction r with
  | zero => exact tmul_mem_vermaPairWeightSubspace rfl
  | succ r ih => exact opBX_mem_weightSubspace (ih _)
private theorem rMatrix_opBXProd {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (z₁ z₂ : ℂ) {r : ℕ} (t : Fin r → ℂ) (hd : rMatrixDenom q μ₁ μ₂ (z₁ / z₂) r ≠ 0) :
    rMatrix hq hμ₁ hμ₂ (z₁ / z₂) (opBXProd q μ₁ μ₂ z₁ z₂ t (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0)) =
      opBYProd q μ₁ μ₂ z₁ z₂ t (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) := by
  induction r with
  | zero => simp [opBXProd, opBYProd]
  | succ r ih =>
    simp only [opBXProd, opBYProd, LinearMap.comp_apply]
    have hv := opBXProd_mem_weightSubspace q μ₁ μ₂ z₁ z₂ (fun i : Fin r ↦ t i.castSucc)
    have h1 := rMatrix_opX1_of_mem_weightSubspace hq hμ₁ hμ₂ (z₁ / z₂) (Nat.lt_succ_self r) hd hv
    have h2 := rMatrix_opX2_of_mem_weightSubspace hq hμ₁ hμ₂ (z₁ / z₂) (Nat.lt_succ_self r) hd hv
    simp only [opBX, opBY, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, h1, h2,
      ih _ (rMatrixDenom_ne_zero_of_le (Nat.le_succ r) hd)]
private theorem comm_opBXProd {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (q μ₁ μ₂ : ℂ)
    {r : ℕ} (t : Fin r → ℂ) :
    TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)
        (opBXProd q μ₂ μ₁ z₂ z₁ t (vec q μ₂ 0 ⊗ₜ[ℂ] vec q μ₁ 0)) =
      opBYProd q μ₁ μ₂ z₁ z₂ t (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) := by
  induction r with
  | zero => simp [opBXProd, opBYProd]
  | succ r ih =>
    simp only [opBXProd, opBYProd, LinearMap.comp_apply, comm_opBX_eq_opBY_comm hz₁ hz₂, ih]
private noncomputable def binTerm (q μ₁ μ₂ z₁ z₂ : ℂ) {r : ℕ} (t : Fin r → ℂ)
    (I : Finset (Fin r)) : ℂ :=
  (∏ i ∈ I, (t i / z₁) * (μ₂ - t i / z₂)) *
    (∏ j ∈ Iᶜ, (t j / z₂) * (1 - μ₁ * (t j / z₁))) *
    ∏ i ∈ I, ∏ j ∈ Iᶜ, (1 - q ^ 2 * (t i / t j)) / (1 - t i / t j)
private theorem weightCoeffPart_pair (q μ₁ μ₂ z₁ z₂ : ℂ) {r : ℕ} (t : Fin r → ℂ) {a b : ℕ}
    (hab : ∑ i : Fin 2, ![a, b] i = r) :
    weightCoeffPart q ![μ₁, μ₂] ⟨![a, b], hab⟩ t ![z₁, z₂] =
      q ^ (a * (a - 1) + b * (b - 1)) *
        ∑ I ∈ Finset.powersetCard a (Finset.univ : Finset (Fin r)), binTerm q μ₁ μ₂ z₁ z₂ t I := by
  have hab' : a + b = r := by simpa [Fin.sum_univ_two] using hab
  simp only [weightCoeffPart_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← pow_add]
  congr 1
  have hsf0 : ∀ u, weightSiteFactor ![μ₁, μ₂] 0 u ![z₁, z₂] = (u / z₁) * (μ₂ - u / z₂) := fun u ↦ by
    rw [weightSiteFactor_def, show Finset.univ.filter (fun i' : Fin 2 ↦ i' < 0) = ∅ by decide,
      show Finset.univ.filter (fun i'' : Fin 2 ↦ (0 : Fin 2) < i'') = {1} by decide]; simp
  have hsf1 : ∀ u, weightSiteFactor ![μ₁, μ₂] 1 u ![z₁, z₂] = (u / z₂) * (1 - μ₁ * (u / z₁)) :=
    fun u ↦ by
      rw [weightSiteFactor_def,
        show Finset.univ.filter (fun i' : Fin 2 ↦ i' < (1 : Fin 2)) = {0} by decide,
        show Finset.univ.filter (fun i'' : Fin 2 ↦ (1 : Fin 2) < i'') = ∅ by decide]; simp
  refine Finset.sum_bij (fun f _ ↦ Finset.univ.filter (fun j ↦ f.1 j = 0))
    (fun f _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2 0⟩)
    (fun f₁ _ f₂ _ hI ↦ Subtype.ext (funext fun j ↦ by
      have h0 : f₁.1 j = 0 ↔ f₂.1 j = 0 := by simpa using Finset.ext_iff.mp hI j
      rcases Fin.eq_zero_or_eq_succ (f₁.1 j) with h1 | ⟨i1, h1⟩
      · exact h1.trans (h0.mp h1).symm
      · rcases Fin.eq_zero_or_eq_succ (f₂.1 j) with h2 | ⟨i2, h2⟩
        · exact absurd (h0.mpr h2) (by rw [h1]; exact Fin.succ_ne_zero i1)
        · rw [h1, h2, Subsingleton.elim i1 i2]))
    (fun I hI ↦ ⟨⟨fun j ↦ if j ∈ I then 0 else 1, fun i ↦ by
      fin_cases i
      · simpa using (Finset.mem_powersetCard.mp hI).2
      · dsimp only
        have hflt : Finset.univ.filter (fun j : Fin r ↦ (if j ∈ I then (0 : Fin 2) else 1) = 1) =
            Iᶜ := by ext j; by_cases hj : j ∈ I <;> simp [hj]
        change (Finset.univ.filter
          (fun j : Fin r ↦ (if j ∈ I then (0 : Fin 2) else 1) = 1)).card = b
        rw [hflt, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hI).2]; omega⟩,
      Finset.mem_univ _, by ext j; simp⟩) fun f _ ↦ ?_
  set I := Finset.univ.filter (fun j ↦ f.1 j = 0)
  have hIc : Iᶜ = Finset.univ.filter (fun j ↦ f.1 j = 1) := by
    ext j; simp only [I, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    match f.1 j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
  dsimp only [binTerm]; congr 1
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ f.1 j = 0),
      show Finset.univ.filter (fun j ↦ ¬ f.1 j = 0) = Iᶜ by ext j; simp [I]]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, hsf0])
      (Finset.prod_congr rfl fun j hj ↦ by rw [hIc] at hj; rw [(Finset.mem_filter.mp hj).2, hsf1])
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ f.1 j = 0)]
    have h1 : ∏ x ∈ Finset.univ.filter (fun j ↦ ¬ f.1 j = 0),
        ∏ y ∈ Finset.univ.filter (fun y ↦ f.1 x < f.1 y),
          (1 - q ^ 2 * (t x / t y)) / (1 - t x / t y) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        have hx1 : f.1 x = 1 := by
          have hne := (Finset.mem_filter.mp hx).2
          match h : f.1 x with | ⟨0, _⟩ => exact absurd h hne | ⟨1, _⟩ => rfl
        rw [show Finset.univ.filter (fun y ↦ f.1 x < f.1 y) = ∅ by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hx1, Fin.lt_def, Fin.val_one]; omega, Finset.prod_empty]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    have hx0 : f.1 x = 0 := (Finset.mem_filter.mp hx).2
    rw [hIc]; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx0, Fin.lt_def,
      Fin.val_zero, Fin.ext_iff, Fin.val_one]; omega

private theorem binTerm_last_split {q μ₁ μ₂ z₁ z₂ : ℂ} {r : ℕ} {t : Fin (r + 1) → ℂ}
    (I' : Finset (Fin r)) :
    let t' : Fin r → ℂ := fun i ↦ t i.castSucc; let T := t (Fin.last r)
    binTerm q μ₁ μ₂ z₁ z₂ t (insert (Fin.last r) (I'.map Fin.castSuccEmb)) =
        binTerm q μ₁ μ₂ z₁ z₂ t' I' * ((T / z₁) * (μ₂ - T / z₂)) *
          ∏ j ∈ I'ᶜ, (1 - q ^ 2 * (T / t' j)) / (1 - T / t' j) ∧
      binTerm q μ₁ μ₂ z₁ z₂ t (I'.map Fin.castSuccEmb) =
        binTerm q μ₁ μ₂ z₁ z₂ t' I' * ((T / z₂) * (1 - μ₁ * (T / z₁))) *
          ∏ i ∈ I', (1 - q ^ 2 * (t' i / T)) / (1 - t' i / T) := by
  intro t' T
  have hnl : ∀ S : Finset (Fin r), Fin.last r ∉ S.map Fin.castSuccEmb := fun S ↦ by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply]; rintro ⟨i, _, h⟩
    exact Fin.castSucc_ne_last i h
  have hc1 : (insert (Fin.last r) (I'.map Fin.castSuccEmb))ᶜ = I'ᶜ.map Fin.castSuccEmb := by
    ext x; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_ne_last]) x
  have hc2 : (I'.map Fin.castSuccEmb)ᶜ = insert (Fin.last r) (I'ᶜ.map Fin.castSuccEmb) := by
    ext x; refine Fin.lastCases (by simp [Fin.castSucc_ne_last])
      (fun i ↦ by simp [Fin.castSucc_ne_last]) x
  constructor
  · simp only [binTerm, hc1, Finset.prod_insert (hnl I'), Finset.prod_map, Fin.castSuccEmb_apply]
    change (((T / z₁) * (μ₂ - T / z₂) * ∏ i ∈ I', (t' i / z₁) * (μ₂ - t' i / z₂)) *
        ∏ j ∈ I'ᶜ, (t' j / z₂) * (1 - μ₁ * (t' j / z₁))) *
        ((∏ j ∈ I'ᶜ, (1 - q ^ 2 * (T / t' j)) / (1 - T / t' j)) *
          ∏ i ∈ I', ∏ j ∈ I'ᶜ, (1 - q ^ 2 * (t' i / t' j)) / (1 - t' i / t' j)) = _; ring
  · have hsp : (∏ i ∈ I', ((1 - q ^ 2 * (t' i / T)) / (1 - t' i / T) *
        ∏ j ∈ I'ᶜ, (1 - q ^ 2 * (t' i / t' j)) / (1 - t' i / t' j))) =
        (∏ i ∈ I', (1 - q ^ 2 * (t' i / T)) / (1 - t' i / T)) *
          ∏ i ∈ I', ∏ j ∈ I'ᶜ, (1 - q ^ 2 * (t' i / t' j)) / (1 - t' i / t' j) :=
      Finset.prod_mul_distrib
    simp only [binTerm, hc2, Finset.prod_insert (hnl I'ᶜ), Finset.prod_map, Fin.castSuccEmb_apply]
    rw [show (∏ x ∈ I', ((1 - q ^ 2 * (t x.castSucc / t (Fin.last r))) /
          (1 - t x.castSucc / t (Fin.last r)) *
          ∏ y ∈ I'ᶜ, (1 - q ^ 2 * (t x.castSucc / t y.castSucc)) /
            (1 - t x.castSucc / t y.castSucc))) =
        (∏ i ∈ I', (1 - q ^ 2 * (t' i / T)) / (1 - t' i / T)) *
          ∏ i ∈ I', ∏ j ∈ I'ᶜ, (1 - q ^ 2 * (t' i / t' j)) / (1 - t' i / t' j) from hsp]
    change ((∏ i ∈ I', (t' i / z₁) * (μ₂ - t' i / z₂)) *
        ((T / z₂) * (1 - μ₁ * (T / z₁)) * ∏ j ∈ I'ᶜ, (t' j / z₂) * (1 - μ₁ * (t' j / z₁)))) *
        ((∏ i ∈ I', (1 - q ^ 2 * (t' i / T)) / (1 - t' i / T)) *
          ∏ i ∈ I', ∏ j ∈ I'ᶜ, (1 - q ^ 2 * (t' i / t' j)) / (1 - t' i / t' j)) = _; ring

private theorem powersetCard_split_last {r k : ℕ} (F : Finset (Fin (r + 1)) → ℂ) :
    ∑ I ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (r + 1))), F I =
      (∑ I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
          F (insert (Fin.last r) (I'.map Fin.castSuccEmb))) +
        ∑ I' ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin r)),
          F (I'.map Fin.castSuccEmb) := by
  have hnl : ∀ S : Finset (Fin r), Fin.last r ∉ S.map Fin.castSuccEmb := fun S ↦ by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply]; rintro ⟨i, _, h⟩
    exact Fin.castSucc_ne_last i h
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard (k + 1) Finset.univ)
    (Fin.last r ∈ ·)]
  congr 1
  · refine (Finset.sum_bij (fun I' _ ↦ insert (Fin.last r) (I'.map Fin.castSuccEmb))
      (fun I' hI' ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (hnl I'), Finset.card_map,
          (Finset.mem_powersetCard.mp hI').2]⟩, Finset.mem_insert_self _ _⟩)
      (fun _ _ _ _ heq ↦ by
        ext i; simpa [Fin.castSucc_ne_last] using Finset.ext_iff.mp heq i.castSucc)
      (fun I hI ↦ by
        obtain ⟨hIp, hlast⟩ := Finset.mem_filter.mp hI
        let I' := Finset.univ.filter (fun i : Fin r ↦ i.castSucc ∈ I)
        have hmap : I'.map Fin.castSuccEmb = I.erase (Fin.last r) := by
          ext x; refine Fin.lastCases (by simp [Fin.castSucc_ne_last])
            (fun i ↦ by simp [I', Fin.castSucc_ne_last]) x
        exact ⟨I', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [← Finset.card_map (f := Fin.castSuccEmb), hmap, Finset.card_erase_of_mem hlast,
            (Finset.mem_powersetCard.mp hIp).2]; omega⟩, by rw [hmap, Finset.insert_erase hlast]⟩)
      (fun _ _ ↦ rfl)).symm
  · refine (Finset.sum_bij (fun I' _ ↦ I'.map Fin.castSuccEmb)
      (fun I' hI' ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hI').2]⟩, hnl I'⟩)
      (fun _ _ _ _ heq ↦ by ext i; simpa using Finset.ext_iff.mp heq i.castSucc)
      (fun I hI ↦ by
        obtain ⟨hIp, hnot⟩ := Finset.mem_filter.mp hI
        let I' := Finset.univ.filter (fun i : Fin r ↦ i.castSucc ∈ I)
        have hmap : I'.map Fin.castSuccEmb = I := by
          ext x
          refine Fin.lastCases (by simp [hnot, Fin.castSucc_ne_last]) (fun i ↦ by simp [I']) x
        exact ⟨I', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [← Finset.card_map (f := Fin.castSuccEmb), hmap,
            (Finset.mem_powersetCard.mp hIp).2]⟩, hmap⟩)
      (fun _ _ ↦ rfl)).symm

private theorem poly_compl_linP_deg_coeff {r : ℕ} (I' : Finset (Fin r))
    (a₁ a₂ : ℂ) (b₁ b₂ : Fin r → ℂ) :
    let Q := (∏ i ∈ I', linP a₁ (b₁ i)) * (∏ j ∈ I'ᶜ, linP a₂ (b₂ j))
    Q.natDegree ≤ r ∧ Q.coeff r = a₁ ^ I'.card * a₂ ^ I'ᶜ.card := by
  have hc : I'.card + I'ᶜ.card = r := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  refine ⟨le_trans Polynomial.natDegree_mul_le ((Nat.add_le_add
      (poly_natDegree_prod_linP_le I' _ _) (poly_natDegree_prod_linP_le I'ᶜ _ _)).trans
      (by omega)), ?_⟩
  have h := poly_coeff_mul_add (poly_natDegree_prod_linP_le I' (fun _ ↦ a₁) b₁)
    (poly_natDegree_prod_linP_le I'ᶜ (fun _ ↦ a₂) b₂)
  rw [hc, poly_coeff_prod_linP, poly_coeff_prod_linP] at h; simpa using h

private theorem binCoeff_step_interior {q μ₁ μ₂ z₁ z₂ : ℂ} (hq : q ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) {r a' b' : ℕ} (hab : a' + b' + 1 = r) {t : Fin (r + 1) → ℂ} (ht0 : ∀ j, t j ≠ 0)
    (hinj : Function.Injective t) :
    let t' : Fin r → ℂ := fun i ↦ t i.castSucc; let T := t (Fin.last r)
    let S (m k : ℕ) (u : Fin m → ℂ) :=
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), binTerm q μ₁ μ₂ z₁ z₂ u I
    q ^ ((a' + 1) * a' + (b' + 1) * b') * S (r + 1) (a' + 1) t =
      q ^ (2 * r) * ((T / z₁) * ((q⁻¹ ^ 2) ^ (b' + 1) * μ₂ - T / z₂)) *
          (q ^ (a' * (a' - 1) + (b' + 1) * b') * S r a' t') +
        q ^ (2 * r) * ((T / z₂) * (1 - (q⁻¹ ^ 2) ^ (a' + 1) * μ₁ * (T / z₁))) *
          (q ^ ((a' + 1) * a' + b' * (b' - 1)) * S r (a' + 1) t') := by
  intro t' T S
  have ht'0 : ∀ j, t' j ≠ 0 := fun j ↦ ht0 j.castSucc
  have ht'inj : Function.Injective t' := fun _ _ h ↦ Fin.castSucc_injective r (hinj h)
  have hTne : ∀ j, T ≠ t' j := fun j h ↦ (Fin.castSucc_ne_last j).symm (hinj h)
  let Q1 (I' : Finset (Fin r)) := (∏ i ∈ I', linP 1 (-t' i)) * ∏ j ∈ I'ᶜ, linP (q ^ 2) (-t' j)
  let Q2 (I' : Finset (Fin r)) := (∏ i ∈ I', linP 1 (-q ^ 2 * t' i)) * ∏ j ∈ I'ᶜ, linP 1 (-t' j)
  let d0 := q ^ ((a' + 1) * a' + (b' + 1) * b')
  let c1 := q ^ (2 * r) * (q ^ (a' * (a' - 1) + (b' + 1) * b') * S r a' t')
  let c2 := q ^ (2 * r) * (q ^ ((a' + 1) * a' + b' * (b' - 1)) * S r (a' + 1) t')
  let PL : Polynomial ℂ := Polynomial.C d0 *
    (linP (-(1 / (z₁ * z₂))) (μ₂ / z₁) * (∑ I' ∈ Finset.powersetCard a' Finset.univ,
        Polynomial.C (binTerm q μ₁ μ₂ z₁ z₂ t' I') * Q1 I') +
      linP (-(μ₁ / (z₁ * z₂))) (1 / z₂) * (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
        Polynomial.C (binTerm q μ₁ μ₂ z₁ z₂ t' I') * Q2 I'))
  let Rlin : Polynomial ℂ := Polynomial.C c1 *
      linP (-(1 / (z₁ * z₂))) ((q⁻¹ ^ 2) ^ (b' + 1) * μ₂ / z₁) +
    Polynomial.C c2 * linP (-((q⁻¹ ^ 2) ^ (a' + 1) * μ₁ / (z₁ * z₂))) (1 / z₂)
  let prodX : Polynomial ℂ := ∏ j : Fin r, linP 1 (-t' j)
  let PR : Polynomial ℂ := Rlin * prodX
  have hPL_deg : PL.natDegree ≤ r + 1 :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans Polynomial.natDegree_mul_le ((Nat.add_le_add (linP_deg _ _)
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun I' _ ↦
          le_trans (Polynomial.natDegree_C_mul_le _ _)
            (poly_compl_linP_deg_coeff I' _ _ _ _).1)).trans (by omega)))
      (le_trans Polynomial.natDegree_mul_le ((Nat.add_le_add (linP_deg _ _)
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun I' _ ↦
          le_trans (Polynomial.natDegree_C_mul_le _ _)
            (poly_compl_linP_deg_coeff I' _ _ _ _).1)).trans (by omega)))))
  have hRlin_deg : Rlin.natDegree ≤ 1 := le_trans (Polynomial.natDegree_add_le _ _) (max_le
    (le_trans (Polynomial.natDegree_C_mul_le _ _) (linP_deg _ _))
    (le_trans (Polynomial.natDegree_C_mul_le _ _) (linP_deg _ _)))
  have hpx_deg : prodX.natDegree ≤ r := by
    simpa [prodX] using
      poly_natDegree_prod_linP_le (Finset.univ : Finset (Fin r)) (fun _ ↦ 1) (-t' ·)
  have hPR_deg : PR.natDegree ≤ r + 1 :=
    le_trans Polynomial.natDegree_mul_le ((Nat.add_le_add hRlin_deg hpx_deg).trans (by omega))
  have hps : ∀ m : ℕ, (m + 1) * m = m * (m - 1) + 2 * m := fun m ↦ by cases m <;> simp; ring
  have hqi : ∀ m k : ℕ, m ≤ k → q ^ (2 * k) * (q⁻¹ ^ 2) ^ m = q ^ (2 * (k - m)) := fun m k h ↦ by
    rw [show 2 * k = 2 * (k - m) + 2 * m by omega, pow_add, mul_assoc, pow_mul q 2 m, ← mul_pow,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_pow, mul_one]
  have hlead : PL.coeff (r + 1) = PR.coeff (r + 1) := by
    have hPLc : PL.coeff (r + 1) = d0 * (-(1 / (z₁ * z₂)) * (S r a' t' * (q ^ 2) ^ (b' + 1)) +
        -(μ₁ / (z₁ * z₂)) * S r (a' + 1) t') := by
      dsimp only [PL]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Nat.add_comm r 1,
        poly_coeff_mul_add (linP_deg _ _) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun I' _ ↦
          le_trans (Polynomial.natDegree_C_mul_le _ _) (poly_compl_linP_deg_coeff I' _ _ _ _).1),
        poly_coeff_mul_add (linP_deg _ _) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun I' _ ↦
          le_trans (Polynomial.natDegree_C_mul_le _ _) (poly_compl_linP_deg_coeff I' _ _ _ _).1),
        linP_coeff_one, linP_coeff_one]
      have hs1 : (∑ I' ∈ Finset.powersetCard a' Finset.univ,
            Polynomial.C (binTerm q μ₁ μ₂ z₁ z₂ t' I') * Q1 I').coeff r =
          S r a' t' * (q ^ 2) ^ (b' + 1) := by
        change Polynomial.lcoeff ℂ r _ = _; rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        rw [Finset.sum_congr rfl fun I' hI' ↦ by
          have hcI := (Finset.mem_powersetCard.mp hI').2
          have hcIc : I'ᶜ.card = b' + 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
          rw [(poly_compl_linP_deg_coeff I' _ _ _ _).2, hcIc, one_pow, one_mul], ← Finset.sum_mul]
      have hs2 : (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
            Polynomial.C (binTerm q μ₁ μ₂ z₁ z₂ t' I') * Q2 I').coeff r = S r (a' + 1) t' := by
        change Polynomial.lcoeff ℂ r _ = _; rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        exact Finset.sum_congr rfl fun I' _ ↦ by
          rw [(poly_compl_linP_deg_coeff I' _ _ _ _).2, one_pow, one_pow, mul_one, mul_one]
      rw [hs1, hs2]
    have hPRc : PR.coeff (r + 1) = c1 * (-(1 / (z₁ * z₂))) +
        c2 * (-((q⁻¹ ^ 2) ^ (a' + 1) * μ₁ / (z₁ * z₂))) := by
      have hpxc : prodX.coeff r = 1 := by
        simpa [prodX] using poly_coeff_prod_linP (Finset.univ : Finset (Fin r)) (fun _ ↦ (1 : ℂ))
          (-t' ·)
      dsimp only [PR]; rw [Nat.add_comm r 1, poly_coeff_mul_add hRlin_deg hpx_deg, hpxc, mul_one]
      simp [Rlin, linP]
    rw [hPLc, hPRc]
    have he1 : d0 * (q ^ 2) ^ (b' + 1) = q ^ (2 * r) * q ^ (a' * (a' - 1) + (b' + 1) * b') := by
      dsimp only [d0]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; have := hps a'; omega
    have he2 : q ^ (2 * r) * q ^ ((a' + 1) * a' + b' * (b' - 1)) * (q⁻¹ ^ 2) ^ (a' + 1) = d0 := by
      dsimp only [d0]; rw [mul_right_comm, hqi (a' + 1) r (by omega), ← pow_add]; congr 1
      have := hps b'; omega
    dsimp only [c1, c2]
    linear_combination (-(1 / (z₁ * z₂)) * S r a' t') * he1 +
      (μ₁ / (z₁ * z₂) * S r (a' + 1) t') * he2
  have hev_Q1 : ∀ x I', (Q1 I').eval x =
      (∏ i ∈ I', (x - t' i)) * ∏ j ∈ I'ᶜ, (q ^ 2 * x - t' j) := fun x I' ↦ by
    change Polynomial.evalRingHom x (Q1 I') = _
    simp only [Q1, map_mul, map_prod, Polynomial.coe_evalRingHom, linP_eval, one_mul,
      ← sub_eq_add_neg]
  have hev_Q2 : ∀ x I', (Q2 I').eval x =
      (∏ i ∈ I', (x - q ^ 2 * t' i)) * ∏ j ∈ I'ᶜ, (x - t' j) := fun x I' ↦ by
    change Polynomial.evalRingHom x (Q2 I') = _
    simp only [Q2, map_mul, map_prod, Polynomial.coe_evalRingHom, linP_eval, one_mul]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hev_PL : ∀ x, PL.eval x = d0 *
      ((μ₂ / z₁ - x / (z₁ * z₂)) * (∑ I' ∈ Finset.powersetCard a' Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q1 I').eval x) +
        (1 / z₂ - μ₁ * x / (z₁ * z₂)) * (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q2 I').eval x)) := fun x ↦ by
    change Polynomial.evalRingHom x PL = _
    simp only [PL, map_mul, map_add, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      linP_eval]
    congr 1; congr 1 <;> (congr 1; ring)
  have hev_PR : ∀ x, PR.eval x = (c1 * ((q⁻¹ ^ 2) ^ (b' + 1) * μ₂ / z₁ - x / (z₁ * z₂)) +
        c2 * (1 / z₂ - (q⁻¹ ^ 2) ^ (a' + 1) * μ₁ * x / (z₁ * z₂))) *
      ∏ j : Fin r, (x - t' j) := fun x ↦ by
    change Polynomial.evalRingHom x PR = _
    simp only [PR, Rlin, prodX, map_mul, map_add, map_prod, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, linP_eval, one_mul, ← sub_eq_add_neg]
    congr 1; congr 1 <;> (congr 1; ring)
  have hev0 : PL.eval 0 = PR.eval 0 := by
    rw [hev_PL, hev_PR]
    have hq1 : ∀ I' : Finset (Fin r), (Q1 I').eval 0 = ∏ j : Fin r, (0 - t' j) := fun I' ↦ by
      rw [hev_Q1]; simp only [mul_zero, zero_sub]
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    have hq2 : ∀ I' ∈ Finset.powersetCard (a' + 1) (Finset.univ : Finset (Fin r)),
        (Q2 I').eval 0 = (q ^ 2) ^ (a' + 1) * ∏ j : Fin r, (0 - t' j) := fun I' hI' ↦ by
      rw [hev_Q2]; simp only [zero_sub]
      rw [show (∏ i ∈ I', -(q ^ 2 * t' i)) = (q ^ 2) ^ (a' + 1) * ∏ i ∈ I', (-t' i) by
        rw [← (Finset.mem_powersetCard.mp hI').2, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring, mul_assoc,
        ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    have hs1 : (∑ I' ∈ Finset.powersetCard a' Finset.univ,
        binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q1 I').eval 0) = S r a' t' * ∏ j : Fin r, (0 - t' j) := by
      rw [Finset.sum_congr rfl fun I' _ ↦ by rw [hq1 I'], ← Finset.sum_mul]
    have hs2 : (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
        binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q2 I').eval 0) =
        S r (a' + 1) t' * (q ^ 2) ^ (a' + 1) * ∏ j : Fin r, (0 - t' j) := by
      rw [Finset.sum_congr rfl fun I' hI' ↦ by rw [hq2 I' hI', ← mul_assoc],
        ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hs1, hs2]
    have he1 : q ^ (2 * r) * q ^ (a' * (a' - 1) + (b' + 1) * b') * (q⁻¹ ^ 2) ^ (b' + 1) = d0 := by
      dsimp only [d0]; rw [mul_right_comm, hqi (b' + 1) r (by omega), ← pow_add]; congr 1
      have := hps a'; omega
    have he2 : d0 * (q ^ 2) ^ (a' + 1) = q ^ (2 * r) * q ^ ((a' + 1) * a' + b' * (b' - 1)) := by
      dsimp only [d0]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; have := hps b'; omega
    dsimp only [c1, c2]; simp only [zero_div, mul_zero, sub_zero]
    linear_combination (-(μ₂ / z₁) * S r a' t' * ∏ j : Fin r, (0 - t' j)) * he1 +
      ((1 / z₂) * S r (a' + 1) t' * ∏ j : Fin r, (0 - t' j)) * he2
  have hev_t : ∀ k : Fin r, PL.eval (t' k) = PR.eval (t' k) := fun k ↦ by
    rw [hev_PR, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero, hev_PL]
    suffices hsum : (μ₂ / z₁ - t' k / (z₁ * z₂)) * (∑ I' ∈ Finset.powersetCard a' Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q1 I').eval (t' k)) +
        (1 / z₂ - μ₁ * t' k / (z₁ * z₂)) * (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q2 I').eval (t' k)) = 0 by rw [hsum, mul_zero]
    have hs1 : (∑ I' ∈ Finset.powersetCard a' Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q1 I').eval (t' k)) =
        ∑ I₀ ∈ Finset.powersetCard a' (Finset.univ.erase k),
          binTerm q μ₁ μ₂ z₁ z₂ t' I₀ * (Q1 I₀).eval (t' k) :=
      (Finset.sum_subset (Finset.powersetCard_mono (Finset.erase_subset k _)) fun I' hI' hn ↦ by
        have hkI : k ∈ I' := by_contra fun hnk ↦ hn (Finset.mem_powersetCard.mpr
          ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnk⟩, (Finset.mem_powersetCard.mp hI').2⟩)
        rw [hev_Q1, Finset.prod_eq_zero hkI (sub_self _), zero_mul, mul_zero]).symm
    have hs2 : (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q2 I').eval (t' k)) =
        ∑ I₀ ∈ Finset.powersetCard a' (Finset.univ.erase k),
          binTerm q μ₁ μ₂ z₁ z₂ t' (insert k I₀) * (Q2 (insert k I₀)).eval (t' k) := by
      rw [← Finset.sum_subset (s₁ := (Finset.powersetCard (a' + 1) Finset.univ).filter (k ∈ ·))
          (Finset.filter_subset _ _) fun I' hI' hn ↦ by
        rw [hev_Q2, Finset.prod_eq_zero (Finset.mem_compl.mpr fun hk ↦
          hn (Finset.mem_filter.mpr ⟨hI', hk⟩)) (sub_self _), mul_zero, mul_zero]]
      refine (Finset.sum_bij (fun I₀ _ ↦ insert k I₀) (fun I₀ hI₀ ↦ by
          have hnk : k ∉ I₀ := fun hk ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI₀).1 hk)).1 rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem hnk, (Finset.mem_powersetCard.mp hI₀).2]⟩,
            Finset.mem_insert_self k I₀⟩)
        (fun I₁ hI₁ I₂ hI₂ heq ↦ by
          have hn1 : k ∉ I₁ := fun hk ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI₁).1 hk)).1 rfl
          have hn2 : k ∉ I₂ := fun hk ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI₂).1 hk)).1 rfl
          rw [← Finset.erase_insert hn1, heq, Finset.erase_insert hn2])
        (fun I' hI' ↦ by
          obtain ⟨hI'p, hkI'⟩ := Finset.mem_filter.mp hI'
          exact ⟨I'.erase k, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase k
            (Finset.subset_univ _), by rw [Finset.card_erase_of_mem hkI',
              (Finset.mem_powersetCard.mp hI'p).2]; omega⟩, Finset.insert_erase hkI'⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hs1, hs2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun I₀ hI₀ ↦ ?_
    have hnk : k ∉ I₀ := fun hk ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI₀).1 hk)).1 rfl
    set J₀ := (insert k I₀)ᶜ; have hnkJ : k ∉ J₀ := by simp [J₀]
    have hIc0 : I₀ᶜ = insert k J₀ := by ext x; by_cases hx : x = k <;> simp [J₀, hx, hnk]
    have hsp : (∏ x ∈ I₀, ((1 - q ^ 2 * (t' x / t' k)) / (1 - t' x / t' k) *
          ∏ y ∈ J₀, (1 - q ^ 2 * (t' x / t' y)) / (1 - t' x / t' y))) =
        (∏ x ∈ I₀, (1 - q ^ 2 * (t' x / t' k)) / (1 - t' x / t' k)) *
          ∏ x ∈ I₀, ∏ y ∈ J₀, (1 - q ^ 2 * (t' x / t' y)) / (1 - t' x / t' y) :=
      Finset.prod_mul_distrib
    have hp1 : (∏ i ∈ I₀, (1 - q ^ 2 * (t' i / t' k)) / (1 - t' i / t' k)) *
        (∏ i ∈ I₀, (t' k - t' i)) = ∏ i ∈ I₀, (t' k - q ^ 2 * t' i) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : t' k - t' i ≠ 0 := sub_ne_zero.mpr (ht'inj.ne (fun h ↦ hnk (h ▸ hi)))
      have hk0 := ht'0 k; field_simp [hk0, hne]
    have hp2 : (∏ j ∈ J₀, (1 - q ^ 2 * (t' k / t' j)) / (1 - t' k / t' j)) *
        (∏ j ∈ J₀, (t' k - t' j)) = ∏ j ∈ J₀, (q ^ 2 * t' k - t' j) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : t' j - t' k ≠ 0 := sub_ne_zero.mpr (ht'inj.ne (fun h ↦ hnkJ (h ▸ hj)))
      have hj0 := ht'0 j; field_simp [hj0, hne]; ring
    rw [hev_Q1, hev_Q2, hIc0]
    simp only [binTerm, hIc0, Finset.prod_insert hnk, Finset.prod_insert hnkJ, hsp]
    rw [show (insert k I₀)ᶜ = J₀ from rfl]
    set p0 := ∏ i ∈ I₀, (t' i / z₁) * (μ₂ - t' i / z₂)
    set p1 := ∏ j ∈ J₀, (t' j / z₂) * (1 - μ₁ * (t' j / z₁))
    set p01 := ∏ i ∈ I₀, ∏ j ∈ J₀, (1 - q ^ 2 * (t' i / t' j)) / (1 - t' i / t' j)
    set qi := ∏ i ∈ I₀, (t' k - q ^ 2 * t' i); set qj := ∏ j ∈ J₀, (q ^ 2 * t' k - t' j)
    have hzero : (μ₂ / z₁ - t' k / (z₁ * z₂)) * ((t' k / z₂) * (1 - μ₁ * (t' k / z₁))) *
          (q ^ 2 * t' k - t' k) +
        (1 / z₂ - μ₁ * t' k / (z₁ * z₂)) * ((t' k / z₁) * (μ₂ - t' k / z₂)) *
          (t' k - q ^ 2 * t' k) = 0 := by field_simp [hz₁, hz₂]; ring
    linear_combination (p0 * p1 * p01 * qj * (μ₂ / z₁ - t' k / (z₁ * z₂)) *
        ((t' k / z₂) * (1 - μ₁ * (t' k / z₁))) * (q ^ 2 * t' k - t' k)) * hp1 +
      (p0 * p1 * p01 * qi * (1 / z₂ - μ₁ * t' k / (z₁ * z₂)) *
        ((t' k / z₁) * (μ₂ - t' k / z₂)) * (t' k - q ^ 2 * t' k)) * hp2 +
      (p0 * p1 * p01 * qi * qj) * hzero
  have hnot0 : (0 : ℂ) ∉ Finset.univ.image t' := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact ht'0
  have hPLR : PL = PR := sub_eq_zero.mp <| poly_eq_zero_of_natDegree_le_of_coeff_zero_of_roots
    (le_trans (Polynomial.natDegree_sub_le PL PR) (max_le hPL_deg hPR_deg))
    (by rw [Polynomial.coeff_sub, hlead, sub_self]) (insert 0 (Finset.univ.image t'))
    (by rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ ht'inj,
      Finset.card_univ, Fintype.card_fin])
    (fun x hx ↦ by
      rw [Polynomial.eval_sub]; rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [hev0, sub_self]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'; rw [hev_t k, sub_self])
  have hprod_ne : (∏ j : Fin r, (T - t' j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hTne j)
  have hevT := congrArg (fun p : Polynomial ℂ ↦ T * p.eval T) hPLR
  rw [hev_PL, hev_PR] at hevT
  have hsplitS : S (r + 1) (a' + 1) t * ∏ j : Fin r, (T - t' j) =
      T * ((μ₂ / z₁ - T / (z₁ * z₂)) * (∑ I' ∈ Finset.powersetCard a' Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q1 I').eval T) +
        (1 / z₂ - μ₁ * T / (z₁ * z₂)) * (∑ I' ∈ Finset.powersetCard (a' + 1) Finset.univ,
          binTerm q μ₁ μ₂ z₁ z₂ t' I' * (Q2 I').eval T)) := by
    dsimp only [S]
    rw [powersetCard_split_last (binTerm q μ₁ μ₂ z₁ z₂ t), add_mul, mul_add,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun I' _ ↦ ?_) (Finset.sum_congr rfl fun I' _ ↦ ?_)
    · rw [(binTerm_last_split I').1, hev_Q1, show (∏ j : Fin r, (T - t' j)) =
        (∏ i ∈ I', (T - t' i)) * ∏ j ∈ I'ᶜ, (T - t' j) by
          rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]]
      have hfac : (∏ j ∈ I'ᶜ, (1 - q ^ 2 * (T / t' j)) / (1 - T / t' j)) *
          (∏ j ∈ I'ᶜ, (T - t' j)) = ∏ j ∈ I'ᶜ, (q ^ 2 * T - t' j) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne := sub_ne_zero.mpr (hTne j).symm; have hj0 := ht'0 j; field_simp [hj0, hne]; ring
      have hlin : T * (μ₂ / z₁ - T / (z₁ * z₂)) = (T / z₁) * (μ₂ - T / z₂) := by
        field_simp [hz₁, hz₂]
      linear_combination (binTerm q μ₁ μ₂ z₁ z₂ t' I' * (T / z₁ * (μ₂ - T / z₂)) *
        ∏ i ∈ I', (T - t' i)) * hfac - (binTerm q μ₁ μ₂ z₁ z₂ t' I' *
        ((∏ i ∈ I', (T - t' i)) * ∏ j ∈ I'ᶜ, (q ^ 2 * T - t' j))) * hlin
    · rw [(binTerm_last_split I').2, hev_Q2, show (∏ j : Fin r, (T - t' j)) =
        (∏ i ∈ I', (T - t' i)) * ∏ j ∈ I'ᶜ, (T - t' j) by
          rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]]
      have hfac : (∏ i ∈ I', (1 - q ^ 2 * (t' i / T)) / (1 - t' i / T)) *
          (∏ i ∈ I', (T - t' i)) = ∏ i ∈ I', (T - q ^ 2 * t' i) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hne := sub_ne_zero.mpr (hTne i); have hT0 : T ≠ 0 := ht0 (Fin.last r)
        field_simp [hT0, hne]
      have hlin : T * (1 / z₂ - μ₁ * T / (z₁ * z₂)) = (T / z₂) * (1 - μ₁ * (T / z₁)) := by
        field_simp [hz₁, hz₂]
      linear_combination (binTerm q μ₁ μ₂ z₁ z₂ t' I' * (T / z₂ * (1 - μ₁ * (T / z₁))) *
        ∏ j ∈ I'ᶜ, (T - t' j)) * hfac - (binTerm q μ₁ μ₂ z₁ z₂ t' I' *
        ((∏ i ∈ I', (T - q ^ 2 * t' i)) * ∏ j ∈ I'ᶜ, (T - t' j))) * hlin
  apply mul_right_cancel₀ hprod_ne
  rw [mul_assoc, hsplitS, ← mul_left_comm]; dsimp only [d0] at hevT
  rw [hevT]
  have h1 : T * ((q⁻¹ ^ 2) ^ (b' + 1) * μ₂ / z₁ - T / (z₁ * z₂)) =
      (T / z₁) * ((q⁻¹ ^ 2) ^ (b' + 1) * μ₂ - T / z₂) := by field_simp [hz₁, hz₂]
  have h2 : T * (1 / z₂ - (q⁻¹ ^ 2) ^ (a' + 1) * μ₁ * T / (z₁ * z₂)) =
      (T / z₂) * (1 - (q⁻¹ ^ 2) ^ (a' + 1) * μ₁ * (T / z₁)) := by field_simp [hz₁, hz₂]
  dsimp only [c1, c2]
  linear_combination (q ^ (2 * r) * (q ^ (a' * (a' - 1) + (b' + 1) * b') * S r a' t') *
      ∏ j : Fin r, (T - t' j)) * h1 +
    (q ^ (2 * r) * (q ^ ((a' + 1) * a' + b' * (b' - 1)) * S r (a' + 1) t') *
      ∏ j : Fin r, (T - t' j)) * h2

/-- Binary operator factorization of the two-site weight function:
`W^{(2)}(t; z₁, z₂) = q^{r(r-1)} B_X(t_r) ⋯ B_X(t_1)(v_0 ⊗ w_0)`. -/
theorem weightVecPair_eq_opBXProd {q μ₁ μ₂ z₁ z₂ : ℂ} (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {r : ℕ} {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t) :
    weightVecPair q μ₁ μ₂ t z₁ z₂ =
      (q ^ (r * (r - 1))) • opBXProd q μ₁ μ₂ z₁ z₂ t (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) := by
  induction r with
  | zero =>
    rw [weightVecPair_def, Fin.sum_univ_one]
    have h0 : weightCoeffPart q ![μ₁, μ₂] ⟨![0, 0], by simp⟩ t ![z₁, z₂] = 1 := by
      rw [weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t (a := 0) (b := 0) rfl]; simp [binTerm]
    simpa [opBXProd] using congrArg (· • (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0)) h0
  | succ r ih =>
    let t' : Fin r → ℂ := fun i ↦ t i.castSucc; let T := t (Fin.last r)
    have ht'0 : ∀ j, t' j ≠ 0 := fun j ↦ ht0 j.castSucc
    have ht'inj : Function.Injective t' := fun _ _ h ↦ Fin.castSucc_injective r (hinj h)
    have hr_exp : (r + 1) * r = 2 * r + r * (r - 1) := by cases r <;> simp; ring
    rw [opBXProd, LinearMap.comp_apply, Nat.add_sub_cancel, hr_exp, pow_add, ← smul_smul,
      ← map_smul, ← ih ht'0 ht'inj, weightVecPair_def, weightVecPair_def, map_sum, Finset.smul_sum]
    simp_rw [map_smul, smul_smul, opBX_tmul hz₁, smul_add, smul_smul, Finset.sum_add_distrib]
    have hsh1 : (∑ a : Fin (r + 1), (q ^ (2 * r) *
        weightCoeffPart q ![μ₁, μ₂] ⟨![a.1, r - a.1], by simp [Fin.sum_univ_two]; omega⟩ t'
            ![z₁, z₂] * ((T / z₁) * ((q⁻¹ ^ 2) ^ (r - a.1) * μ₂ - T / z₂))) •
        (vec q μ₁ (a.1 + 1) ⊗ₜ[ℂ] vec q μ₂ (r - a.1))) =
        ∑ a : Fin (r + 2), (if h : 1 ≤ a.1 then q ^ (2 * r) *
          (weightCoeffPart q ![μ₁, μ₂]
              ⟨![a.1 - 1, r - (a.1 - 1)], by simp [Fin.sum_univ_two]; omega⟩ t' ![z₁, z₂] *
            ((T / z₁) * ((q⁻¹ ^ 2) ^ (r + 1 - a.1) * μ₂ - T / z₂))) else 0) •
          (vec q μ₁ a.1 ⊗ₜ[ℂ] vec q μ₂ (r + 1 - a.1)) := by
      conv_rhs => rw [Fin.sum_univ_succ]
      simp [mul_assoc]
    have hsh2 : (∑ a : Fin (r + 1), (q ^ (2 * r) *
        weightCoeffPart q ![μ₁, μ₂] ⟨![a.1, r - a.1], by simp [Fin.sum_univ_two]; omega⟩ t'
            ![z₁, z₂] * ((T / z₂) * (1 - (q⁻¹ ^ 2) ^ a.1 * μ₁ * (T / z₁)))) •
        (vec q μ₁ a.1 ⊗ₜ[ℂ] vec q μ₂ (r - a.1 + 1))) =
        ∑ a : Fin (r + 2), (if h : a.1 ≤ r then q ^ (2 * r) *
          (weightCoeffPart q ![μ₁, μ₂] ⟨![a.1, r - a.1], by simp [Fin.sum_univ_two]; omega⟩ t'
              ![z₁, z₂] * ((T / z₂) * (1 - (q⁻¹ ^ 2) ^ a.1 * μ₁ * (T / z₁)))) else 0) •
          (vec q μ₁ a.1 ⊗ₜ[ℂ] vec q μ₂ (r + 1 - a.1)) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, show ¬ (r + 1 ≤ r) by omega, ↓reduceDIte, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp [Nat.lt_succ_iff.mp a.2, show r + 1 - a.1 = r - a.1 + 1 by omega, mul_assoc]
    rw [show t (Fin.last r) = T from rfl, hsh1, hsh2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← add_smul]; congr 1
    by_cases ha0 : a.1 = 0
    · simp only [ha0, show ¬ (1 ≤ 0) by omega, ↓reduceDIte, Nat.zero_le, zero_add, Nat.sub_zero]
      rw [weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t (a := 0) (b := r + 1),
        weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t' (a := 0) (b := r)]
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, binTerm, Finset.prod_empty,
        Finset.compl_empty, one_mul, mul_one, zero_mul, zero_add, pow_zero, Nat.add_sub_cancel]
      rw [Fin.prod_univ_castSucc, hr_exp, pow_add]; ring
    · by_cases har : a.1 = r + 1
      · simp only [har, show 1 ≤ r + 1 by omega, ↓reduceDIte, show ¬ (r + 1 ≤ r) by omega,
          add_zero, Nat.add_sub_cancel, Nat.sub_self]
        rw [weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t (a := r + 1) (b := 0),
          weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t' (a := r) (b := 0)]
        have hpc : ∀ m, Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} :=
          fun m ↦ by
            ext I; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
              Finset.mem_singleton]
            exact ⟨fun hc ↦ Finset.eq_univ_of_card I (by simpa using hc), fun h ↦ by simp [h]⟩
        rw [hpc, hpc]; simp only [Finset.sum_singleton, binTerm, Finset.compl_univ,
          Finset.prod_empty, Finset.prod_const_one, mul_one, zero_mul, add_zero, pow_zero, one_mul,
          Nat.add_sub_cancel]
        rw [Fin.prod_univ_castSucc, hr_exp, pow_add]; ring
      · obtain ⟨a', ha'⟩ : ∃ a', a.1 = a' + 1 := ⟨a.1 - 1, by omega⟩
        obtain ⟨b', hb'⟩ : ∃ b', r + 1 - a.1 = b' + 1 := ⟨r - a.1, by omega⟩
        simp only [ha', show 1 ≤ a' + 1 by omega, ↓reduceDIte, show a' + 1 ≤ r by omega,
          Nat.add_sub_cancel, show r + 1 - (a' + 1) = b' + 1 by omega,
          show r - a' = b' + 1 by omega, show r - (a' + 1) = b' by omega]
        rw [weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t (a := a' + 1) (b := b' + 1),
          weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t' (a := a') (b := b' + 1),
          weightCoeffPart_pair q μ₁ μ₂ z₁ z₂ t' (a := a' + 1) (b := b')]
        simp only [Nat.add_sub_cancel]
        have hstep := binCoeff_step_interior (μ₁ := μ₁) (μ₂ := μ₂) hq hz₁ hz₂
          (show a' + b' + 1 = r by omega) ht0 hinj
        dsimp only at hstep; rw [hstep]; ring

/-- Swapped binary operator factorization:
`comm (W^{(2)}_{μ₂, μ₁}(t; z₂, z₁)) = q^{r(r-1)} B_Y(t_r) ⋯ B_Y(t_1)(v_0 ⊗ w_0)`. -/
theorem weightVecPair_swap_eq_opBYProd {q μ₁ μ₂ z₁ z₂ : ℂ} (hq : q ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) {r : ℕ} {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t) :
    TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)
        (weightVecPair q μ₂ μ₁ t z₂ z₁) =
      (q ^ (r * (r - 1))) • opBYProd q μ₁ μ₂ z₁ z₂ t (vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 0) := by
  rw [weightVecPair_eq_opBXProd hq hz₂ hz₁ ht0 hinj, map_smul, comm_opBXProd hz₁ hz₂]

/-- Binary `R`-matrix intertwining of the two-site weight function:
`R_{μ₁, μ₂}(z₁ / z₂) W^{(2)}_{μ₁, μ₂}(t; z₁, z₂) = comm (W^{(2)}_{μ₂, μ₁}(t; z₂, z₁))`. -/
theorem rMatrix_weightVecPair {q μ₁ μ₂ z₁ z₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) {r : ℕ} {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0)
    (hinj : Function.Injective t) (hd : rMatrixDenom q μ₁ μ₂ (z₁ / z₂) r ≠ 0) :
    rMatrix hq hμ₁ hμ₂ (z₁ / z₂) (weightVecPair q μ₁ μ₂ t z₁ z₂) =
      TensorProduct.comm ℂ (VermaModule q μ₂) (VermaModule q μ₁)
        (weightVecPair q μ₂ μ₁ t z₂ z₁) := by
  rw [weightVecPair_eq_opBXProd hq hz₁ hz₂ ht0 hinj, map_smul,
    rMatrix_opBXProd hq hμ₁ hμ₂ z₁ z₂ t hd, weightVecPair_swap_eq_opBYProd hq hz₁ hz₂ ht0 hinj]

end

end Papers.arxiv_2609_17742
