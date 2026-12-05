module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_132.Basic
public import Papers.lipics_icalp_2026_132.PermUpperLower
public import Papers.lipics_icalp_2026_132.RectLowerBound

import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Arithmetic.VP
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise-Cut Dichotomy (`Theorem 1`) and Sub-exponential Bounds (`Remark 7`, `§3.2`)

This module formalizes the full complement-spectrum dichotomy (**Theorem 1**) and sub-exponential
separation bounds (**Remark 7**) of `lipics-icalp-2026-132` over `MinPlusReal` (`R`) and
`MinPlusNNReal` (`R⁺`):

* **Collapse half (`Theorem 1`)**: when `r(n) = O(log n)`, `VNPComp S r = VPFun S`.
* **Separation half (`Theorem 1`)**: when `r(n) = ω(log n)`, `VNPComp S r ≠ VPFun S`, witnessed
  by the pairwise-cut family `pairCutFamily` using `k(n) = min (r n) n` complemented hypercube
  variables and requiring `2 ^ (k n / 2)` gates.
* **Linear vs sublinear complementation (`Remark 7`)**: for `r(n) = Ω(n)` the separation is
  exponential (`2 ^ Ω(n)`), whereas for `r(n) = o(n)` every `f ∈ VNPComp S r` has `2 ^ o(n)`-size
  functional circuits.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

section PairCutDichotomy

private noncomputable def pairCutEquiv (m : ℕ) : (Fin m × Fin m × Bool × Bool) ≃ Fin (4 * m * m) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)

private noncomputable def pairCutSet (m : ℕ) (y : Fin m → Bool) : Finset (Fin (4 * m * m)) :=
  Finset.univ.image fun p : Fin m × Fin m => pairCutEquiv m (p.1, p.2, y p.1, y p.2)

private theorem pairCutSet_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (pairCutSet m) := by
  intro y₁ y₂ h
  ext i
  let z : Fin m := ⟨0, hm⟩
  have hmem : pairCutEquiv m (z, i, y₁ z, y₁ i) ∈ pairCutSet m y₂ := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (z, i))
  rw [pairCutSet, Finset.mem_image] at hmem
  rcases hmem with ⟨p, _, hp⟩
  have heq := (pairCutEquiv m).injective hp
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hp1, hp2, hy1, hy2⟩
  rw [hp2] at hy2
  exact hy2.symm

private theorem card_pairCutSet (m : ℕ) (y : Fin m → Bool) :
    (pairCutSet m y).card = m * m := by
  rw [pairCutSet, Finset.card_image_of_injective _ fun p₁ p₂ h => by
    have heq := (pairCutEquiv m).injective h
    exact Prod.ext (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1]
  simp [Fintype.card_prod]

private noncomputable def pairCutColl (m : ℕ) : Finset (Finset (Fin (4 * m * m))) :=
  Finset.univ.image (pairCutSet m)

/-- Unpadded pairwise-cut polynomial of order `m` in `4 * m * m` variables. -/
noncomputable def pairCutPoly (K : Type*) [CommSemiring K] (m : ℕ) :
    MvPolynomial (Fin (4 * m * m)) K :=
  subsetPoly K (pairCutColl m)

/-- Embedding of the unpadded `m × m` pairwise-cut variables into the padded `n × n` space. -/
@[expose] noncomputable def pairCutEmbed (n m : ℕ) (hm : m ≤ n) :
    Fin (4 * m * m) → Fin (4 * n * n) :=
  Fin.castLE (by nlinarith)

/-- Padded pairwise-cut polynomial family in `4 * n * n` variables with active instance size
`k n ≤ n` (`§3.2`). -/
@[expose] noncomputable def pairCutFamily (K : Type*) [CommSemiring K] (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n) : PolynomialFamily K where
  vars n := 4 * n * n
  poly n := MvPolynomial.rename (pairCutEmbed n (k n) (hk n)) (pairCutPoly K (k n))

private theorem totalDegree_pairCutPoly_le (K : Type*) [CommSemiring K] (m : ℕ) :
    (pairCutPoly K m).totalDegree ≤ m * m := by
  classical
  rw [pairCutPoly, subsetPoly_eq]
  refine totalDegree_finsetSum_le fun S hS => ?_
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hS
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i ∈ pairCutSet m y, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le _
    _ = (pairCutSet m y).card := by simp
    _ = m * m := card_pairCutSet m y

private theorem isPFamily_pairCutFamily (K : Type*) [CommSemiring K] (k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ n) : (pairCutFamily K k hk).IsPFamily := by
  refine ⟨((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id).mul PolynomiallyBounded.id,
    (PolynomiallyBounded.id.mul PolynomiallyBounded.id).mono_of_le fun n => ?_⟩
  refine (MvPolynomial.totalDegree_rename_le _ _).trans
    ((totalDegree_pairCutPoly_le K (k n)).trans ?_)
  exact Nat.mul_le_mul (hk n) (hk n)

private noncomputable def pairCutWitness (K : Type*) [CommSemiring K] (n m : ℕ) (hm : m ≤ n) :
    MvPolynomial (Fin (4 * n * n + m + m)) K :=
  if _h0 : 0 < m then
    ∏ p : Fin m × Fin m,
      let y₁ : MvPolynomial (Fin (4 * n * n + m + m)) K :=
        X (Fin.castAdd m (Fin.natAdd (4 * n * n) p.1))
      let y₂ : MvPolynomial (Fin (4 * n * n + m + m)) K :=
        X (Fin.castAdd m (Fin.natAdd (4 * n * n) p.2))
      let ny₁ : MvPolynomial (Fin (4 * n * n + m + m)) K :=
        X (Fin.natAdd (4 * n * n + m) p.1)
      let ny₂ : MvPolynomial (Fin (4 * n * n + m + m)) K :=
        X (Fin.natAdd (4 * n * n + m) p.2)
      let xv (a b : Bool) : MvPolynomial (Fin (4 * n * n + m + m)) K :=
        X (Fin.castAdd m (Fin.castAdd m
          (pairCutEmbed n m hm (pairCutEquiv m (p.1, p.2, a, b)))))
      y₁ * y₂ * xv true true + y₁ * ny₂ * xv true false +
        ny₁ * y₂ * xv false true + ny₁ * ny₂ * xv false false
  else
    1

private theorem pairCutFamily_mem_vnpComp (K : Type*) [CommSemiring K]
    (r k : ℕ → ℕ) (hk_n : ∀ n, k n ≤ n) (hk_r : ∀ n, k n ≤ r n) :
    pairCutFamily K k hk_n ∈ VNPComp K r := by
  classical
  refine ⟨isPFamily_pairCutFamily K k hk_n, k, k, fun _ => le_rfl, hk_r,
    fun n => pairCutWitness K n (k n) (hk_n n), ?_, fun n x => ?_⟩
  · have hvars : PolynomiallyBounded fun n => 4 * n * n + k n + k n :=
      ((((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id).mul PolynomiallyBounded.id).add
        (PolynomiallyBounded.id.mono_of_le hk_n)).add
        (PolynomiallyBounded.id.mono_of_le hk_n)
    have hdeg : PolynomiallyBounded fun n => (pairCutWitness K n (k n) (hk_n n)).totalDegree := by
      refine ((PolynomiallyBounded.const 3).mul
        (PolynomiallyBounded.id.mul PolynomiallyBounded.id)).mono_of_le fun n => ?_
      rw [pairCutWitness]
      split_ifs with h0
      · refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _p : Fin (k n) × Fin (k n), 3 := Finset.sum_le_sum fun p _ => by
                refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
                  (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)) ?_) <;>
                exact (totalDegree_mul _ _).trans (Nat.add_le_add
                  ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le _)
                    (totalDegree_X_le _)))
                  (totalDegree_X_le _))
          _ = 3 * (k n * k n) := by simp [Fintype.card_prod]; ring
          _ ≤ 3 * (n * n) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (hk_n n) (hk_n n))
      · simp
    have hcirc : ∀ n, ∃ c : Circuit (arithSignature K) (4 * n * n + k n + k n) 1,
        c.size ≤ 20 * (n + 1) ^ 2 + 5 ∧
          ComputesPolyFun c (pairCutWitness K n (k n) (hk_n n)) := by
      intro n
      let m := k n
      let hm := hk_n n
      let N := 4 * n * n + m + m
      let R := MvPolynomial (Fin N) K
      let s₀ : Set ((Fin N → R) → R) :=
        inputs N ∪ ({fun _ => (0 : R)} ∪ {fun _ => (1 : R)})
      have hx (v : Fin N) : (fun x => x v) ∈ s₀ := Or.inl ⟨v, rfl⟩
      have h1_mem : (fun _ => (1 : R)) ∈ s₀ := Or.inr (Or.inr rfl)
      have hc0 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
          {fun _ => (0 : R)} 1 := by
        simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : K)
      have hc1 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
          {fun _ => (1 : R)} 1 := by
        simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : K)
      by_cases h0 : 0 < m
      · let iy₁ : Fin m → Fin N := fun i => Fin.castAdd m (Fin.natAdd (4 * n * n) i)
        let iny₁ : Fin m → Fin N := fun i => Fin.natAdd (4 * n * n + m) i
        let ixv : Fin m → Fin m → Bool → Bool → Fin N := fun i j a b =>
          Fin.castAdd m (Fin.castAdd m (pairCutEmbed n m hm (pairCutEquiv m (i, j, a, b))))
        let factor : Fin m × Fin m → (Fin N → R) → R := fun p x =>
          x (iy₁ p.1) * x (iy₁ p.2) * x (ixv p.1 p.2 true true) +
            x (iy₁ p.1) * x (iny₁ p.2) * x (ixv p.1 p.2 true false) +
            x (iny₁ p.1) * x (iy₁ p.2) * x (ixv p.1 p.2 false true) +
            x (iny₁ p.1) * x (iny₁ p.2) * x (ixv p.1 p.2 false false)
        have hfac (p : Fin m × Fin m) :
            Synthesis (arithInterpretationWith K MvPolynomial.C) s₀ {factor p} 11 := by
          have ht (u₁ u₂ u₃ : Fin N) :
              Synthesis (arithInterpretationWith K MvPolynomial.C) s₀
                {fun x => x u₁ * x u₂ * x u₃} 2 :=
            (Synthesis.arith_mul (hx u₁) (hx u₂)).trans
              (Synthesis.arith_mul (Or.inr rfl) (Or.inl (hx u₃)))
          have ha1 := (ht (iy₁ p.1) (iy₁ p.2) (ixv p.1 p.2 true true)).combine
            (ht (iy₁ p.1) (iny₁ p.2) (ixv p.1 p.2 true false))
            (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
          have ha2 := ha1.combine (ht (iny₁ p.1) (iy₁ p.2) (ixv p.1 p.2 false true))
            (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
          have ha3 := ha2.combine (ht (iny₁ p.1) (iny₁ p.2) (ixv p.1 p.2 false false))
            (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
          exact ha3.mono Set.Subset.rfl Set.Subset.rfl (by omega)
        have hprod := synth_poly_prod Finset.univ factor (fun _ => 11) h1_mem fun p _ => hfac p
        obtain ⟨c, hcpoly, hcsz⟩ := ((hc0.union hc1).trans hprod).exists_circuit_polynomial
        refine ⟨c, ?_, fun x => ?_⟩
        · refine hcsz.trans ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          have hm_le : m ≤ n := hm
          nlinarith
        · rw [← Circuit.eval_polynomial, hcpoly]
          have hweq : pairCutWitness K n m hm = ∏ p : Fin m × Fin m, factor p MvPolynomial.X := by
            simp only [pairCutWitness, h0, ↓reduceDIte]
            rfl
          rw [hweq]
      · have hsynth : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
            {fun _ => (1 : R)} 1 := hc1
        obtain ⟨c, hcpoly, hcsz⟩ := hsynth.exists_circuit_polynomial
        refine ⟨c, hcsz.trans (by nlinarith [Nat.zero_le (n ^ 2)]), fun x => ?_⟩
        rw [← Circuit.eval_polynomial, hcpoly]
        dsimp only [m] at h0
        rw [pairCutWitness, dite_eq_right_iff.mpr (fun hp => absurd hp h0)]
    choose c hc_sz hc_ev using hcirc
    refine ⟨⟨hvars, hdeg⟩, c, ?_, hc_ev⟩
    exact (((PolynomiallyBounded.const 20).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow 2)).add
      (PolynomiallyBounded.const 5)).mono_of_le hc_sz
  · have hmain : ∀ x' : Fin (4 * n * n) → K,
        MvPolynomial.eval x' (MvPolynomial.rename (pairCutEmbed n (k n) (hk_n n))
          (pairCutPoly K (k n))) =
          hypercubeFunSum (k n) (k n) (le_refl _) (pairCutWitness K n (k n) (hk_n n)) x' := by
      intro x'
      rw [hypercubeFunSum_eq, MvPolynomial.eval_rename, pairCutPoly]
      by_cases h0 : 0 < k n
      · rw [subsetPoly_eq, map_sum]
        rw [pairCutColl, Finset.sum_image (fun y₁ _ y₂ _ h => pairCutSet_injective h0 h)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_prod, pairCutWitness, dite_eq_left_iff.mpr (fun hn => absurd h0 hn), map_prod]
        simp only [eval_X, Function.comp_apply]
        have hprod_eq : (∏ i ∈ pairCutSet (k n) y, x' (pairCutEmbed n (k n) (hk_n n) i)) =
            ∏ p : Fin (k n) × Fin (k n),
              x' (pairCutEmbed n (k n) (hk_n n)
                (pairCutEquiv (k n) (p.1, p.2, y p.1, y p.2))) := by
          rw [pairCutSet, Finset.prod_image fun p₁ _ p₂ _ h => by
            have heq := (pairCutEquiv (k n)).injective h
            exact Prod.ext (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1]
        rw [hprod_eq]
        refine Finset.prod_congr rfl fun p _ => ?_
        simp only [map_add, map_mul, eval_X, hypercubeInput_eq, Fin.append_left, Fin.append_right]
        cases hy1 : y p.1 <;> cases hy2 : y p.2 <;>
          simp
      · have hk0 : k n = 0 := Nat.eq_zero_of_not_pos h0
        have huniq : Unique (Fin (k n) → Bool) :=
          { default := fun i => absurd i.isLt (by omega)
            uniq := fun _ => funext fun i => absurd i.isLt (by omega) }
        rw [Fintype.sum_unique, pairCutWitness, dite_eq_right_iff.mpr (fun hp => absurd hp h0),
          map_one]
        have hcoll : pairCutColl (k n) = {∅} := by
          ext S
          simp only [pairCutColl, pairCutSet, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl⟩
            ext idx
            simp only [Finset.notMem_empty, iff_false, Finset.mem_image, Finset.mem_univ,
              true_and]
            rintro ⟨a, _⟩
            exact absurd a.1.isLt (by omega)
          · rintro rfl
            exact ⟨default, by
              ext idx
              simp only [Finset.notMem_empty, iff_false, Finset.mem_image, Finset.mem_univ,
                true_and]
              rintro ⟨a, _⟩
              exact absurd a.1.isLt (by omega)⟩
        simp [subsetPoly_eq, hcoll]
    exact hmain x

private theorem pairCut_rect_cover_bound {m Ssize : ℕ} (hm : 3 ≤ m)
    (g : Finset (Fin (4 * m * m)) → Fin Ssize)
    (A B : Finset (Fin (4 * m * m)) → Finset (Fin (4 * m * m)))
    (hcov : ∀ S ∈ pairCutColl m, A S ∩ B S = ∅ ∧ A S ∪ B S = S ∧
      (m * m) / 3 < (A S).card ∧ (A S).card ≤ 2 * ((m * m) / 3) ∧
      ∀ S₂ ∈ pairCutColl m, g S = g S₂ → ∃ S' ∈ pairCutColl m, S' ⊆ A S ∪ B S₂) :
    2 ^ (m / 2) ≤ Ssize := by
  classical
  let π : Fin (4 * m * m) → Fin m × Fin m := fun idx =>
    let q := (pairCutEquiv m).symm idx
    (q.1, q.2.1)
  have hgate : ∀ γ : Fin Ssize,
      (Finset.univ.filter fun y : Fin m → Bool => g (pairCutSet m y) = γ).card ≤
        2 ^ (m / 2) := by
    intro γ
    let fib := Finset.univ.filter fun y : Fin m → Bool => g (pairCutSet m y) = γ
    rcases fib.eq_empty_or_nonempty with hfe | ⟨y₁, hy₁⟩
    · change fib.card ≤ 2 ^ (m / 2)
      rw [hfe, Finset.card_empty]
      exact Nat.zero_le _
    · have hγ : g (pairCutSet m y₁) = γ := (Finset.mem_filter.mp hy₁).2
      have hm₁ : pairCutSet m y₁ ∈ pairCutColl m :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨hdisj₁, hun₁, hlt₁, hle₁, hsound₁⟩ := hcov (pairCutSet m y₁) hm₁
      let A₁ := A (pairCutSet m y₁)
      let πA₁ : Finset (Fin m × Fin m) := A₁.image π
      have hA₁_sub : A₁ ⊆ pairCutSet m y₁ := by rw [← hun₁]; exact Finset.subset_union_left
      have hπA₁_card : πA₁.card = A₁.card := by
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
        obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp (hA₁_sub hx₁)
        obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp (hA₁_sub hx₂)
        simp only [π, Equiv.symm_apply_apply] at heq
        have hij := Prod.ext_iff.mp heq
        have hi : i₁ = i₂ := hij.1
        have hj : j₁ = j₂ := hij.2
        subst hi; subst hj; rfl
      let S₁ : Finset (Fin m) := Finset.univ.filter fun i =>
        ∃ j : Fin m, (i, j) ∈ πA₁ ∨ (j, i) ∈ πA₁
      let T₁ : Finset (Fin m) := Finset.univ.filter fun i =>
        ∃ j : Fin m, (i, j) ∉ πA₁ ∨ (j, i) ∉ πA₁
      let fixed := S₁ ∩ T₁
      have hfix_eq : ∀ y₂ ∈ fib, ∀ i ∈ fixed, y₂ i = y₁ i := by
        intro y₂ hy₂ i hi
        have hy₂eq : g (pairCutSet m y₂) = γ := (Finset.mem_filter.mp hy₂).2
        have hm₂ : pairCutSet m y₂ ∈ pairCutColl m :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨hdisj₂, hun₂, _, _, hsound₂⟩ := hcov (pairCutSet m y₂) hm₂
        obtain ⟨S', hS', hS'sub⟩ := hsound₁ (pairCutSet m y₂) hm₂ (hγ.trans hy₂eq.symm)
        obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hS'
        obtain ⟨S'', hS'', hS''sub⟩ := hsound₂ (pairCutSet m y₁) hm₁ (hy₂eq.trans hγ.symm)
        obtain ⟨y'', _, rfl⟩ := Finset.mem_image.mp hS''
        have hB₂_card : (B (pairCutSet m y₂)).card + (A (pairCutSet m y₂)).card = m * m := by
          have hd2 : Disjoint (B (pairCutSet m y₂)) (A (pairCutSet m y₂)) :=
            Finset.disjoint_iff_inter_eq_empty.mpr (by rw [Finset.inter_comm]; exact hdisj₂)
          rw [← Finset.card_union_of_disjoint hd2, Finset.union_comm, hun₂, card_pairCutSet]
        have hB₁_card : (B (pairCutSet m y₁)).card + A₁.card = m * m := by
          have hd1 : Disjoint (B (pairCutSet m y₁)) A₁ :=
            Finset.disjoint_iff_inter_eq_empty.mpr (by rw [Finset.inter_comm]; exact hdisj₁)
          rw [← Finset.card_union_of_disjoint hd1, Finset.union_comm]
          change (A₁ ∪ B (pairCutSet m y₁)).card = m * m
          rw [show A₁ = A (pairCutSet m y₁) from rfl, hun₁, card_pairCutSet]
        have hc1 : m * m ≤ A₁.card + (B (pairCutSet m y₂)).card := by
          calc m * m = (pairCutSet m y').card := (card_pairCutSet m y').symm
            _ ≤ (A₁ ∪ B (pairCutSet m y₂)).card := Finset.card_le_card hS'sub
            _ ≤ A₁.card + (B (pairCutSet m y₂)).card := Finset.card_union_le _ _
        have hc2 : m * m ≤ (A (pairCutSet m y₂)).card + (B (pairCutSet m y₁)).card := by
          calc m * m = (pairCutSet m y'').card := (card_pairCutSet m y'').symm
            _ ≤ (A (pairCutSet m y₂) ∪ B (pairCutSet m y₁)).card := Finset.card_le_card hS''sub
            _ ≤ (A (pairCutSet m y₂)).card + (B (pairCutSet m y₁)).card := Finset.card_union_le _ _
        have hUcard : (A₁ ∪ B (pairCutSet m y₂)).card = A₁.card + (B (pairCutSet m y₂)).card := by
          have h1 := Finset.card_le_card hS'sub
          rw [card_pairCutSet] at h1
          have h2 := Finset.card_union_le A₁ (B (pairCutSet m y₂))
          change m * m ≤ (A₁ ∪ B (pairCutSet m y₂)).card at h1
          have hc1' : (B (pairCutSet m y₂)).card + A₁.card = m * m := by
            have hAeq : (A (pairCutSet m y₂)).card = A₁.card := by omega
            omega
          omega
        have hS'eq : pairCutSet m y' = A₁ ∪ B (pairCutSet m y₂) := by
          apply Finset.eq_of_subset_of_card_le hS'sub
          rw [hUcard, card_pairCutSet]
          omega
        have hB₂_sub : B (pairCutSet m y₂) ⊆ pairCutSet m y₂ := by
          conv_rhs => rw [← hun₂]
          exact Finset.subset_union_right
        have hπB₂ : (B (pairCutSet m y₂)).image π = Finset.univ \ πA₁ := by
          apply Finset.eq_of_subset_of_card_le
          · intro p hp
            rcases Finset.mem_image.mp hp with ⟨idx, hidxB, rfl⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmemA => ?_⟩
            rcases Finset.mem_image.mp hmemA with ⟨idxA, hidxA, heqπ⟩
            have h1 := hA₁_sub hidxA
            have h2 := hB₂_sub hidxB
            obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := Finset.mem_image.mp h2
            simp only [π, Equiv.symm_apply_apply] at heqπ
            have hij := Prod.ext_iff.mp heqπ
            have hmem1 : pairCutEquiv m (a₁, b₁, y₁ a₁, y₁ b₁) ∈ pairCutSet m y' :=
              hS'eq.symm ▸ Finset.mem_union_left _ hidxA
            have hmem2 : pairCutEquiv m (a₂, b₂, y₂ a₂, y₂ b₂) ∈ pairCutSet m y' :=
              hS'eq.symm ▸ Finset.mem_union_right _ hidxB
            obtain ⟨⟨c₁, d₁⟩, _, hcd1⟩ := Finset.mem_image.mp hmem1
            obtain ⟨⟨c₂, d₂⟩, _, hcd2⟩ := Finset.mem_image.mp hmem2
            have he1 := (pairCutEquiv m).injective hcd1
            have he2 := (pairCutEquiv m).injective hcd2
            simp only [Prod.mk.injEq] at he1 he2
            rcases he1 with ⟨rfl, rfl, hy'1a, hy'1b⟩
            rcases he2 with ⟨rfl, rfl, hy'2a, hy'2b⟩
            have hidx_eq : pairCutEquiv m (c₁, d₁, y₁ c₁, y₁ d₁) =
                pairCutEquiv m (c₂, d₂, y₂ c₂, y₂ d₂) := by
              dsimp only at hij
              rw [← hy'1a, ← hy'1b, hij.1, hij.2, hy'2a, hy'2b]
            have hdisj := Finset.card_union_eq_card_add_card.mp hUcard
            rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem] at hdisj
            exact hdisj _ (Finset.mem_inter.mpr ⟨hidxA, hidx_eq ▸ hidxB⟩)
          · have hπB₂_inj : Set.InjOn π (B (pairCutSet m y₂) : Set (Fin (4 * m * m))) := by
              intro x₁ hx₁ x₂ hx₂ heq
              obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := Finset.mem_image.mp (hB₂_sub hx₁)
              obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := Finset.mem_image.mp (hB₂_sub hx₂)
              simp only [π, Equiv.symm_apply_apply] at heq
              have hij := Prod.ext_iff.mp heq
              rw [hij.1, hij.2]
            rw [Finset.card_image_of_injOn hπB₂_inj,
              Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hπA₁_card]
            omega
        have hS₁i : i ∈ S₁ := (Finset.mem_inter.mp hi).1
        have hT₁i : i ∈ T₁ := (Finset.mem_inter.mp hi).2
        have hy₁_eq : y' i = y₁ i := by
          obtain ⟨j, hmem⟩ := (Finset.mem_filter.mp hS₁i).2
          rcases hmem with hmem | hmem
          · rcases Finset.mem_image.mp hmem with ⟨idxA, hidxA, hπ⟩
            obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp (hA₁_sub hidxA)
            simp only [π, Equiv.symm_apply_apply, Prod.mk.injEq] at hπ
            have hmem' : pairCutEquiv m (a, b, y₁ a, y₁ b) ∈ pairCutSet m y' :=
              hS'eq.symm ▸ Finset.mem_union_left _ hidxA
            obtain ⟨⟨c, d⟩, _, hcd⟩ := Finset.mem_image.mp hmem'
            have he := (pairCutEquiv m).injective hcd
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, hv1, _⟩
            rcases hπ with ⟨rfl, rfl⟩
            exact hv1
          · rcases Finset.mem_image.mp hmem with ⟨idxA, hidxA, hπ⟩
            obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp (hA₁_sub hidxA)
            simp only [π, Equiv.symm_apply_apply, Prod.mk.injEq] at hπ
            have hmem' : pairCutEquiv m (a, b, y₁ a, y₁ b) ∈ pairCutSet m y' :=
              hS'eq.symm ▸ Finset.mem_union_left _ hidxA
            obtain ⟨⟨c, d⟩, _, hcd⟩ := Finset.mem_image.mp hmem'
            have he := (pairCutEquiv m).injective hcd
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, _, hv2⟩
            rcases hπ with ⟨rfl, rfl⟩
            exact hv2
        have hy₂_eq : y' i = y₂ i := by
          obtain ⟨j, hnot⟩ := (Finset.mem_filter.mp hT₁i).2
          rcases hnot with hnot | hnot
          · have hmem : (i, j) ∈ (B (pairCutSet m y₂)).image π :=
              hπB₂ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rcases Finset.mem_image.mp hmem with ⟨idxB, hidxB, hπ⟩
            obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp (hB₂_sub hidxB)
            simp only [π, Equiv.symm_apply_apply, Prod.mk.injEq] at hπ
            have hmem' : pairCutEquiv m (a, b, y₂ a, y₂ b) ∈ pairCutSet m y' :=
              hS'eq.symm ▸ Finset.mem_union_right _ hidxB
            obtain ⟨⟨c, d⟩, _, hcd⟩ := Finset.mem_image.mp hmem'
            have he := (pairCutEquiv m).injective hcd
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, hv1, _⟩
            rcases hπ with ⟨rfl, rfl⟩
            exact hv1
          · have hmem : (j, i) ∈ (B (pairCutSet m y₂)).image π :=
              hπB₂ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rcases Finset.mem_image.mp hmem with ⟨idxB, hidxB, hπ⟩
            obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp (hB₂_sub hidxB)
            simp only [π, Equiv.symm_apply_apply, Prod.mk.injEq] at hπ
            have hmem' : pairCutEquiv m (a, b, y₂ a, y₂ b) ∈ pairCutSet m y' :=
              hS'eq.symm ▸ Finset.mem_union_right _ hidxB
            obtain ⟨⟨c, d⟩, _, hcd⟩ := Finset.mem_image.mp hmem'
            have he := (pairCutEquiv m).injective hcd
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, _, hv2⟩
            rcases hπ with ⟨rfl, rfl⟩
            exact hv2
        exact hy₂_eq.symm.trans hy₁_eq
      have hdisj_compl : S₁ = Finset.univ ∨ T₁ = Finset.univ := by
        by_contra hboth
        push Not at hboth
        have hS₁_ne : (Finset.univ \ S₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
          apply hboth.1
          ext i
          simp only [Finset.mem_univ, iff_true]
          by_contra hi
          have hmem : i ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          rw [h] at hmem
          exact Finset.notMem_empty _ hmem
        have hT₁_ne : (Finset.univ \ T₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
          apply hboth.2
          ext i
          simp only [Finset.mem_univ, iff_true]
          by_contra hi
          have hmem : i ∈ Finset.univ \ T₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          rw [h] at hmem
          exact Finset.notMem_empty _ hmem
        rcases hS₁_ne with ⟨i, hi⟩
        rcases hT₁_ne with ⟨j, hj⟩
        have hiS : i ∉ S₁ := (Finset.mem_sdiff.mp hi).2
        have hjT : j ∉ T₁ := (Finset.mem_sdiff.mp hj).2
        have hnotA : (i, j) ∉ πA₁ := fun hmem =>
          hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Or.inl hmem⟩⟩)
        have hinA : (i, j) ∈ πA₁ := by
          by_contra hnot
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Or.inr hnot⟩⟩)
        exact hnotA hinA
      have hfixed_half : m < 2 * fixed.card := by
        let mm := m * m
        have hmm : mm = m * m := rfl
        have hm2 : 3 ≤ mm := by rw [hmm]; nlinarith
        have hA₁_lt : mm / 3 < A₁.card := hlt₁
        have hA₁_le : A₁.card ≤ 2 * (mm / 3) := hle₁
        have hdiv : 3 * (mm / 3) ≤ mm ∧ mm ≤ 3 * (mm / 3) + 2 := by omega
        rcases hdisj_compl with hSu | hTu
        · have hfx : fixed = T₁ := by simp [fixed, hSu]
          rw [hfx]
          have hsub : (Finset.univ \ πA₁) ⊆ T₁ ×ˢ T₁ := by
            intro p hp
            have hnot := (Finset.mem_sdiff.mp hp).2
            rw [Finset.mem_product]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, Or.inl hnot⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, Or.inr hnot⟩⟩⟩
          have hcard_le : mm - A₁.card ≤ T₁.card * T₁.card := by
            have hc := Finset.card_le_card hsub
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin, hπA₁_card, Finset.card_product] at hc
            exact hc
          have h4T : m * m < 4 * (T₁.card * T₁.card) := by
            rw [← hmm]
            calc mm < 4 * (mm - A₁.card) := by omega
              _ ≤ 4 * (T₁.card * T₁.card) := Nat.mul_le_mul_left 4 hcard_le
          nlinarith
        · have hfx : fixed = S₁ := by simp [fixed, hTu]
          rw [hfx]
          have hsub : πA₁ ⊆ S₁ ×ˢ S₁ := by
            intro p hp
            rw [Finset.mem_product]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, Or.inl hp⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, Or.inr hp⟩⟩⟩
          have hcard_le : A₁.card ≤ S₁.card * S₁.card := by
            have hc := Finset.card_le_card hsub
            rw [hπA₁_card, Finset.card_product] at hc
            exact hc
          have h4S : m * m < 4 * (S₁.card * S₁.card) := by
            rw [← hmm]
            calc mm < 4 * A₁.card := by omega
              _ ≤ 4 * (S₁.card * S₁.card) := Nat.mul_le_mul_left 4 hcard_le
          nlinarith
      let rest := Finset.univ \ fixed
      have hrest_card : rest.card ≤ m / 2 := by
        have hadd : rest.card + fixed.card = m := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          have hfxle : fixed.card ≤ m := by simpa using fixed.card_le_univ
          omega
        omega
      have hinj_rest : Set.InjOn (fun y : Fin m → Bool => fun r : ↥rest => y r.1)
          (fib : Set (Fin m → Bool)) := by
        intro ya hya yb hyb heq
        ext i
        by_cases hi : i ∈ fixed
        · exact (hfix_eq ya hya i hi).trans (hfix_eq yb hyb i hi).symm
        · have hir : i ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          exact congrFun heq ⟨i, hir⟩
      calc fib.card ≤ (Finset.univ : Finset (↥rest → Bool)).card :=
            Finset.card_le_card_of_injOn (fun y r => y r.1) (fun _ _ => Finset.mem_univ _) hinj_rest
        _ = 2 ^ rest.card := by simp
        _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide) hrest_card
  have hsum : (Finset.univ : Finset (Fin m → Bool)).card =
      ∑ γ : Fin Ssize, (Finset.univ.filter fun y : Fin m → Bool => g (pairCutSet m y) = γ).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun y => g (pairCutSet m y))
      (fun _ _ => Finset.mem_univ _)
  have htot : 2 ^ m ≤ Ssize * 2 ^ (m / 2) := by
    calc 2 ^ m = (Finset.univ : Finset (Fin m → Bool)).card := by simp
      _ = ∑ γ : Fin Ssize,
            (Finset.univ.filter fun y : Fin m → Bool => g (pairCutSet m y) = γ).card := hsum
      _ ≤ ∑ _γ : Fin Ssize, 2 ^ (m / 2) := Finset.sum_le_sum fun γ _ => hgate γ
      _ = Ssize * 2 ^ (m / 2) := by simp
  have hmul_le : 2 ^ (m / 2) * 2 ^ (m / 2) ≤ Ssize * 2 ^ (m / 2) := by
    refine le_trans ?_ htot
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_mul_le_mul_right hmul_le (pow_pos (by decide) _)

private def padZeroCircuit (K : Type*) [Zero K] (N M : ℕ) :
    Circuit (arithSignature K) N M where
  size := 1
  program := (Program.empty : Program (arithSignature K) N 0).gate ⟨.const 0, Fin.elim0⟩
  outputs i := if hi : i.val < N then .input ⟨i.val, hi⟩ else .gate 0

private theorem eval_padZeroCircuit {K : Type*} [CommSemiring K] {N M : ℕ} (hNM : N ≤ M)
    (z : Fin N → K) (j : Fin N) :
    (padZeroCircuit K N M).eval (arithInterpretation K) z (Fin.castLE hNM j) = z j := by
  dsimp only [Circuit.eval, padZeroCircuit]
  rw [Function.comp_apply]
  split_ifs with hlt
  · rfl
  · exact absurd j.isLt hlt

private theorem computes_unpadded_of_padded {K : Type*} [CommSemiring K]
    {N M : ℕ} (hNM : N ≤ M) (P : MvPolynomial (Fin N) K)
    (C : Circuit (arithSignature K) M 1)
    (hC : ComputesPolyFun C (MvPolynomial.rename (Fin.castLE hNM) P)) :
    ComputesPolyFun (C.comp (padZeroCircuit K N M)) P := by
  intro z
  rw [Circuit.eval_comp, hC, MvPolynomial.eval_rename]
  refine congrArg (fun v => MvPolynomial.eval v P) (funext fun j => ?_)
  exact eval_padZeroCircuit hNM z j

/-- Any circuit over `MinPlusReal` computing the `n`-th member of `pairCutFamily MinPlusReal k hk`
has size `+ 1` at least `2 ^ (k n / 2)` whenever `3 ≤ k n` (`§3.2`). -/
theorem pairCut_circuit_lower_bound_real {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {n : ℕ} (hm : 3 ≤ k n)
    (C : Circuit (arithSignature MinPlusReal) (4 * n * n) 1)
    (hC : ComputesPolyFun C ((pairCutFamily MinPlusReal k hk).poly n)) :
    2 ^ (k n / 2) ≤ C.size + 1 := by
  have hNM : 4 * k n * k n ≤ 4 * n * n := by have := hk n; nlinarith
  dsimp only [pairCutFamily, pairCutEmbed] at hC
  have hcomp := computes_unpadded_of_padded hNM (pairCutPoly MinPlusReal (k n)) C hC
  have hunif : ∀ S ∈ pairCutColl (k n), S.card = k n * k n := fun S hS => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hS
    exact card_pairCutSet (k n) y
  have hD : 3 ≤ k n * k n := by nlinarith
  obtain ⟨g, A, B, hcov⟩ := circuit_rectangle_cover_real (pairCutColl (k n)) hunif hD
    (C.comp (padZeroCircuit MinPlusReal _ _)) hcomp
  have hbd := pairCut_rect_cover_bound hm g A B hcov
  simpa only [Circuit.size_comp, padZeroCircuit, Nat.add_comm 1] using hbd

/-- Any circuit over `MinPlusNNReal` computing the `n`-th member of
`pairCutFamily MinPlusNNReal k hk` has size `+ 1` at least `2 ^ (k n / 2)` whenever
`3 ≤ k n` (`§3.2`). -/
theorem pairCut_circuit_lower_bound_nnreal {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {n : ℕ} (hm : 3 ≤ k n)
    (C : Circuit (arithSignature MinPlusNNReal) (4 * n * n) 1)
    (hC : ComputesPolyFun C ((pairCutFamily MinPlusNNReal k hk).poly n)) :
    2 ^ (k n / 2) ≤ C.size + 1 := by
  have hNM : 4 * k n * k n ≤ 4 * n * n := by have := hk n; nlinarith
  dsimp only [pairCutFamily, pairCutEmbed] at hC
  have hcomp := computes_unpadded_of_padded hNM (pairCutPoly MinPlusNNReal (k n)) C hC
  have hunif : ∀ S ∈ pairCutColl (k n), S.card = k n * k n := fun S hS => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hS
    exact card_pairCutSet (k n) y
  have hD : 3 ≤ k n * k n := by nlinarith
  obtain ⟨g, A, B, hcov⟩ := circuit_rectangle_cover_nnreal (pairCutColl (k n)) hunif hD
    (C.comp (padZeroCircuit MinPlusNNReal _ _)) hcomp
  have hbd := pairCut_rect_cover_bound hm g A B hcov
  simpa only [Circuit.size_comp, padZeroCircuit, Nat.add_comm 1] using hbd

/-- Super-logarithmic growth predicate `r(n) = ω(log n)` for complement budgets `r : ℕ → ℕ`. -/
@[expose] def IsOmegaLog (r : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Nat.log 2 (n + 1) + C ≤ r n

private theorem min_id_isOmegaLog {r : ℕ → ℕ} (hr : IsOmegaLog r) :
    IsOmegaLog (fun n => min (r n) n) := by
  intro C
  obtain ⟨n₀, hn₀⟩ := hr C
  refine ⟨max n₀ (2 ^ (2 * C + 5)), fun n hn => ?_⟩
  have hr_bd := hn₀ n (le_trans (le_max_left _ _) hn)
  have hn_pow : 2 ^ (2 * C + 5) ≤ n := le_trans (le_max_right _ _) hn
  have hn_bd : C * Nat.log 2 (n + 1) + C ≤ n := by
    let t := Nat.log 2 (n + 1)
    have hpow_le : 2 ^ t ≤ n + 1 := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    have hpow2 : 2 * C + 5 ≤ t :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    have htsq : t ^ 2 < 2 ^ t := sq_lt_two_pow (by omega)
    have hCt : C * t + C < t ^ 2 := by nlinarith
    have hgoal : C * t + C ≤ n := by omega
    exact hgoal
  exact le_min hr_bd hn_bd

private theorem not_polyBounded_two_pow_div_two_of_isOmegaLog {k : ℕ → ℕ} (hk : IsOmegaLog k) :
    ¬ PolynomiallyBounded (fun n => 2 ^ (k n / 2)) := by
  intro hpb
  obtain ⟨A, d, hbd⟩ := polynomiallyBounded_iff_le.mp hpb
  have hpoly : ∀ n, 2 ^ (k n / 2) ≤ (A + 1) * (n + 1) ^ d := fun n =>
    (hbd n).trans (Nat.mul_le_mul_right _ (Nat.le_succ A))
  obtain ⟨n₀, hn₀⟩ := hk (2 * (d + A + 2) + 4)
  let n := max n₀ 2
  have hk_ge := hn₀ n (le_max_left _ _)
  have hpow_ge : (A + 1) * (n + 1) ^ d < 2 ^ (k n / 2) := by
    have hn_lt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (n + 1)
    have hexp : (A + 1) + d * (Nat.log 2 (n + 1) + 1) < k n / 2 := by
      have h1 : 1 ≤ Nat.log 2 (n + 1) := by
        rw [Nat.le_log_iff_pow_le (by decide) (by omega : n + 1 ≠ 0)]
        have : 2 ≤ n := le_max_right _ _
        omega
      have h2 : 2 * ((A + 1) + d * (Nat.log 2 (n + 1) + 1)) + 2 ≤ k n := by nlinarith
      omega
    calc (A + 1) * (n + 1) ^ d
        ≤ (A + 1) * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
          Nat.mul_le_mul_left (A + 1) (Nat.pow_le_pow_left hn_lt.le d)
      _ < 2 ^ (A + 1) * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by
          rw [← pow_mul, mul_comm d]
          exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (pow_pos (by decide) _)
      _ = 2 ^ ((A + 1) + d * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ (k n / 2) := Nat.pow_le_pow_right (by decide) (le_of_lt hexp)
  exact (not_le_of_gt hpow_ge) (hpoly n)

/-- **Theorem 1 (Collapse half, `§3.2`)**: when `r(n) = O(log n)`, `VNPComp S r = VPFun S` over
both `MinPlusReal` (`R`) and `MinPlusNNReal` (`R⁺`). -/
theorem thm1_collapse_real {r : ℕ → ℕ} {A B : ℕ} (hr : ∀ n, r n ≤ A * Nat.log 2 (n + 1) + B) :
    VNPComp MinPlusReal r = VPFun MinPlusReal :=
  vnpComp_eq_vpFun_of_log_bound hr

/-- **Theorem 1 (Collapse half over `R⁺`, `§3.2`)**: when `r(n) = O(log n)`,
`VNPComp MinPlusNNReal r = VPFun MinPlusNNReal`. -/
theorem thm1_collapse_nnreal {r : ℕ → ℕ} {A B : ℕ} (hr : ∀ n, r n ≤ A * Nat.log 2 (n + 1) + B) :
    VNPComp MinPlusNNReal r = VPFun MinPlusNNReal :=
  vnpComp_eq_vpFun_of_log_bound hr

/-- **Theorem 1 (Separation half over `R`, `§3.2`)**: when `r(n) = ω(log n)`,
`VNPComp MinPlusReal r ≠ VPFun MinPlusReal`. -/
theorem thm1_separation_real {r : ℕ → ℕ} (hr : IsOmegaLog r) :
    VNPComp MinPlusReal r ≠ VPFun MinPlusReal := by
  intro heq
  let k : ℕ → ℕ := fun n => min (r n) n
  have hk_n : ∀ n, k n ≤ n := fun n => min_le_right _ _
  have hk_r : ∀ n, k n ≤ r n := fun n => min_le_left _ _
  have hmem : pairCutFamily MinPlusReal k hk_n ∈ VNPComp MinPlusReal r :=
    pairCutFamily_mem_vnpComp MinPlusReal r k hk_n hk_r
  rw [heq] at hmem
  rcases hmem with ⟨_, c, hsz, hev⟩
  have hbd : PolynomiallyBounded (fun n => 2 ^ (k n / 2)) := by
    refine (hsz.add (PolynomiallyBounded.const 9)).mono_of_le fun n => ?_
    rcases lt_or_ge (k n) 3 with hlt | hge
    · have h0 : k n / 2 ≤ 1 := by omega
      have hpow : 2 ^ (k n / 2) ≤ 2 := Nat.pow_le_pow_right (by decide) h0
      exact hpow.trans ((by decide : 2 ≤ 9).trans (Nat.le_add_left 9 _))
    · exact (pairCut_circuit_lower_bound_real hk_n hge (c n) (hev n)).trans (by dsimp; omega)
  exact not_polyBounded_two_pow_div_two_of_isOmegaLog (min_id_isOmegaLog hr) hbd

/-- **Theorem 1 (Separation half over `R⁺`, `§3.2`)**: when `r(n) = ω(log n)`,
`VNPComp MinPlusNNReal r ≠ VPFun MinPlusNNReal`. -/
theorem thm1_separation_nnreal {r : ℕ → ℕ} (hr : IsOmegaLog r) :
    VNPComp MinPlusNNReal r ≠ VPFun MinPlusNNReal := by
  intro heq
  let k : ℕ → ℕ := fun n => min (r n) n
  have hk_n : ∀ n, k n ≤ n := fun n => min_le_right _ _
  have hk_r : ∀ n, k n ≤ r n := fun n => min_le_left _ _
  have hmem : pairCutFamily MinPlusNNReal k hk_n ∈ VNPComp MinPlusNNReal r :=
    pairCutFamily_mem_vnpComp MinPlusNNReal r k hk_n hk_r
  rw [heq] at hmem
  rcases hmem with ⟨_, c, hsz, hev⟩
  have hbd : PolynomiallyBounded (fun n => 2 ^ (k n / 2)) := by
    refine (hsz.add (PolynomiallyBounded.const 9)).mono_of_le fun n => ?_
    rcases lt_or_ge (k n) 3 with hlt | hge
    · have h0 : k n / 2 ≤ 1 := by omega
      have hpow : 2 ^ (k n / 2) ≤ 2 := Nat.pow_le_pow_right (by decide) h0
      exact hpow.trans ((by decide : 2 ≤ 9).trans (Nat.le_add_left 9 _))
    · exact (pairCut_circuit_lower_bound_nnreal hk_n hge (c n) (hev n)).trans (by dsimp; omega)
  exact not_polyBounded_two_pow_div_two_of_isOmegaLog (min_id_isOmegaLog hr) hbd

/-- **Remark 7 (Linear complementation gives exponential `2 ^ Ω(n)` separation over `R`, `§3.2`)**:
if `r(n) = Ω(n)` (`n ≤ C * r n + D` with `1 ≤ C`), there exists `f ∈ VNPComp MinPlusReal r` whose
functional circuits require `2 ^ (n / (4 * C))` gates for all sufficiently large `n`. -/
theorem remark7_linear_exp_separation_real {r : ℕ → ℕ} {C D : ℕ} (hC : 1 ≤ C)
    (hr : ∀ n, n ≤ C * r n + D) :
    ∃ f ∈ VNPComp MinPlusReal r, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ c : Circuit (arithSignature MinPlusReal) (f.vars n) 1,
        ComputesPolyFun c (f.poly n) → 2 ^ (n / (4 * C)) ≤ c.size + 1 := by
  let k : ℕ → ℕ := fun n => min (r n) n
  have hk_n : ∀ n, k n ≤ n := fun n => min_le_right _ _
  have hk_r : ∀ n, k n ≤ r n := fun n => min_le_left _ _
  refine ⟨pairCutFamily MinPlusReal k hk_n,
    pairCutFamily_mem_vnpComp MinPlusReal r k hk_n hk_r, 6 * C + 2 * D, fun n hn c hc => ?_⟩
  have hr_ge : n / (2 * C) ≤ r n := by
    have hn_bd := hr n
    have hge : n - D ≤ C * r n := by omega
    have hge2 : n / (2 * C) * C ≤ n - D := by
      have hdm : n / (2 * C) * (2 * C) ≤ n := Nat.div_mul_le_self n (2 * C)
      have h2 : 2 * (n / (2 * C) * C) ≤ n := by nlinarith
      omega
    exact Nat.le_of_mul_le_mul_left (le_trans (by rw [mul_comm]; exact hge2) hge) hC
  have hk_ge : n / (2 * C) ≤ k n := le_min hr_ge (Nat.div_le_self n (2 * C))
  have hm3 : 3 ≤ k n := by
    have : 3 ≤ n / (2 * C) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    omega
  have hdiv : n / (4 * C) ≤ k n / 2 := by
    have : n / (4 * C) ≤ (n / (2 * C)) / 2 := by
      rw [Nat.div_div_eq_div_mul, show 2 * C * 2 = 4 * C by ring]
    exact this.trans (Nat.div_le_div_right hk_ge)
  exact (Nat.pow_le_pow_right (by decide) hdiv).trans
    (pairCut_circuit_lower_bound_real hk_n hm3 c hc)

/-- **Remark 7 (Linear complementation gives exponential `2 ^ Ω(n)` separation over `R⁺`,
`§3.2`)**. -/
theorem remark7_linear_exp_separation_nnreal {r : ℕ → ℕ} {C D : ℕ} (hC : 1 ≤ C)
    (hr : ∀ n, n ≤ C * r n + D) :
    ∃ f ∈ VNPComp MinPlusNNReal r, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ c : Circuit (arithSignature MinPlusNNReal) (f.vars n) 1,
        ComputesPolyFun c (f.poly n) → 2 ^ (n / (4 * C)) ≤ c.size + 1 := by
  let k : ℕ → ℕ := fun n => min (r n) n
  have hk_n : ∀ n, k n ≤ n := fun n => min_le_right _ _
  have hk_r : ∀ n, k n ≤ r n := fun n => min_le_left _ _
  refine ⟨pairCutFamily MinPlusNNReal k hk_n,
    pairCutFamily_mem_vnpComp MinPlusNNReal r k hk_n hk_r, 6 * C + 2 * D, fun n hn c hc => ?_⟩
  have hr_ge : n / (2 * C) ≤ r n := by
    have hn_bd := hr n
    have hge : n - D ≤ C * r n := by omega
    have hge2 : n / (2 * C) * C ≤ n - D := by
      have hdm : n / (2 * C) * (2 * C) ≤ n := Nat.div_mul_le_self n (2 * C)
      have h2 : 2 * (n / (2 * C) * C) ≤ n := by nlinarith
      omega
    exact Nat.le_of_mul_le_mul_left (le_trans (by rw [mul_comm]; exact hge2) hge) hC
  have hk_ge : n / (2 * C) ≤ k n := le_min hr_ge (Nat.div_le_self n (2 * C))
  have hm3 : 3 ≤ k n := by
    have : 3 ≤ n / (2 * C) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    omega
  have hdiv : n / (4 * C) ≤ k n / 2 := by
    have : n / (4 * C) ≤ (n / (2 * C)) / 2 := by
      rw [Nat.div_div_eq_div_mul, show 2 * C * 2 = 4 * C by ring]
    exact this.trans (Nat.div_le_div_right hk_ge)
  exact (Nat.pow_le_pow_right (by decide) hdiv).trans
    (pairCut_circuit_lower_bound_nnreal hk_n hm3 c hc)

/-- **Remark 7 (Sublinear complementation precludes exponential separation over `R`, `§3.2`)**:
every `f ∈ VNPComp MinPlusReal r` admits circuits of size `≤ 2 ^ r'(n) * (s(n) + 3) + 1` with
`r' ≤ r` and `s` polynomially bounded (hence `2 ^ o(n)` when `r(n) = o(n)`). -/
theorem remark7_sublinear_no_exp_separation_real {r : ℕ → ℕ}
    {f : PolynomialFamily MinPlusReal} (hf : f ∈ VNPComp MinPlusReal r) :
    ∃ (r' s : ℕ → ℕ), (∀ n, r' n ≤ r n) ∧ PolynomiallyBounded s ∧
      ∀ n, ∃ c : Circuit (arithSignature MinPlusReal) (f.vars n) 1,
        c.size ≤ 2 ^ r' n * (s n + 3) + 1 ∧ ComputesPolyFun c (f.poly n) :=
  vnpComp_subexp_upper_bound hf

/-- **Remark 7 (Sublinear complementation precludes exponential separation over `R⁺`, `§3.2`)**. -/
theorem remark7_sublinear_no_exp_separation_nnreal {r : ℕ → ℕ}
    {f : PolynomialFamily MinPlusNNReal} (hf : f ∈ VNPComp MinPlusNNReal r) :
    ∃ (r' s : ℕ → ℕ), (∀ n, r' n ≤ r n) ∧ PolynomiallyBounded s ∧
      ∀ n, ∃ c : Circuit (arithSignature MinPlusNNReal) (f.vars n) 1,
        c.size ≤ 2 ^ r' n * (s n + 3) + 1 ∧ ComputesPolyFun c (f.poly n) :=
  vnpComp_subexp_upper_bound hf

end PairCutDichotomy

end Papers.lipics_icalp_2026_132
