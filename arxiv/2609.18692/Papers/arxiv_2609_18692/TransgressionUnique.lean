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

public import Papers.arxiv_2609_18692.TransgressionUniqueKernel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transgression Uniqueness (Lemma 4.3, Appendix A)

This module completes the **uniqueness** half of **Lemma 4.3** (`lem:transgression`, Appendix A) of
Antoine Vinciguerra, *An Operator Approach to Register Programs for Catalytic Computing*
(`arXiv:2609.18692`), proving full existence and uniqueness.

## Main results

* `Papers.arxiv_2609_18692.transgression_unique`: uniqueness in Lemma 4.3.
* `Papers.arxiv_2609_18692.transgression_exists_unique`: full existence and uniqueness of
  Lemma 4.3 (`lem:transgression`).
-/

public section

namespace Papers.arxiv_2609_18692

open scoped Polynomial

section TransgressionUnique

variable (K : Type*) [Field K] [CharZero K]

/-! ### Ruling out `β • y_a^2` and `κ • h^{2a}` -/

/-- Evaluating `K_op (y_a^2)` at `h = 0` and extracting the coefficient of `c_a` (even `a`) or
`c_{a-1}` (odd `a`) is nonzero! -/
private theorem K_op_ya_sq_has_nonzero_c_coeff {a : ℕ} (ha : 2 ≤ a) :
    ∃ (j : Fin a) (n : ℕ), 1 ≤ j.1 ∧
      (xCoeff K n (K_op K (by omega)
        ((centeredEquiv K a (by omega) (MvPolynomial.X ⟨a - 1, by omega⟩)) ^ 2))).coeff
          (Finsupp.single j 1) ≠ 0 := by
  have ha1 : 1 ≤ a := by omega
  -- Evaluate `K_op (y_a^2)` along the ring hom `ev : MvPolynomial (Fin a) K[X] →ₐ[K[X]] K[X][X]`
  -- sending `h ↦ 0`, `c_{a-q} ↦ (if q = q0 then Y else 0)` where `q0 = 0` (even `a`) or `1` (odd
  -- `a`).
  -- Even simpler: send `h ↦ 0`, `X j0 ↦ Polynomial.X` (inside `K[X][X]` — or use `MvPolynomial (Fin
  -- 2) K`!).
  -- Better yet: work in `Polynomial (K[X])` where outer `X` is `ε` (`c_{a-q0}`) and inner `X` is
  -- `x`!
  -- We only need the coefficient of `ε^1`!
  let q0 : ℕ := if Even a then 0 else 1
  have hq0_lt : q0 < a - 1 := by
    by_cases he : Even a
    · simp [q0, he]; omega
    · have ha3 : 3 ≤ a := by
        by_contra hlt
        rw [show a = 2 by omega] at he
        exact he even_two
      simp [q0, he]; omega
  let j0 : Fin a := ⟨a - 1 - q0, by omega⟩
  have hj0_pos : 1 ≤ j0.1 := by dsimp only [j0]; omega
  -- Evaluation map `ev : MvPolynomial (Fin a) K[X] →ₐ[K[X]] (K[X])[X]` sending `X j0 ↦
  -- Polynomial.X`, all other variables `↦ 0`.
  let ev : MvPolynomial (Fin a) K[X] →ₐ[K[X]] Polynomial K[X] :=
    MvPolynomial.aeval fun j : Fin a => if j = j0 then Polynomial.X else 0
  -- On any `F : MvPolynomial (Fin a) K[X]`, `((ev F).coeff 1).coeff n = (xCoeff n F).coeff (single
  -- j0 1)`!
  have hev_coeff : ∀ (F : MvPolynomial (Fin a) K[X]) (n : ℕ),
      ((ev F).coeff 1).coeff n = (xCoeff K n F).coeff (Finsupp.single j0 1) := by
    intro F n
    rw [coeff_xCoeff]
    have h1 : (ev F).coeff 1 = F.coeff (Finsupp.single j0 1) := by
      conv_lhs => rw [F.as_sum, map_sum, poly_coeff_sum]
      rw [Finset.sum_eq_single (Finsupp.single j0 1)]
      · by_cases hmem : Finsupp.single j0 1 ∈ F.support
        · rw [MvPolynomial.monomial_eq, map_mul, show ev (MvPolynomial.C (F.coeff
              (Finsupp.single j0 1))) = Polynomial.C (F.coeff (Finsupp.single j0 1)) from
              MvPolynomial.aeval_C _ _, map_finsuppProd]
          have hprod : (Finsupp.single j0 1).prod (fun j k => ev (MvPolynomial.X j ^ k)) =
              Polynomial.X := by
            rw [Finsupp.prod_single_index (by simp), pow_one]
            simp [ev]
          rw [hprod]
          simp
        · simp [MvPolynomial.notMem_support_iff.mp hmem]
      · intro m _ hmne
        rw [MvPolynomial.monomial_eq, map_mul, show ev (MvPolynomial.C (F.coeff m)) =
            Polynomial.C (F.coeff m) from MvPolynomial.aeval_C _ _, map_finsuppProd]
        by_cases hother : ∃ k : Fin a, k ≠ j0 ∧ m k ≠ 0
        · obtain ⟨k, hkj, hmk⟩ := hother
          have hprod0 : m.prod (fun j r => ev (MvPolynomial.X j ^ r)) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmk) ?_
            simp [ev, hkj, zero_pow hmk]
          rw [hprod0, mul_zero, Polynomial.coeff_zero]
        · push Not at hother
          have hm_single : m = Finsupp.single j0 (m j0) := by
            ext k; by_cases hkj : k = j0
            · subst hkj; simp
            · rw [hother k hkj, Finsupp.single_eq_of_ne hkj]
          have hmj_ne : m j0 ≠ 1 := fun h1 => hmne (by rw [hm_single, h1])
          rw [hm_single, Finsupp.prod_single_index (by simp), map_pow]
          simp only [ev, MvPolynomial.aeval_X, ↓reduceIte]
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hmj_ne)]
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [h1]
  -- Apply `ev` to `K_op (y_a^2)`:
  let ya_c : MvPolynomial (Fin a) K := centeredEquiv K a ha1 (MvPolynomial.X ⟨a - 1, by omega⟩)
  -- For any `Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X]))`,
  -- `evalAtMonicCentered (ya_c^2) Q = (Q.coeff 0)^2`!
  have hev_ya_sq : ∀ (Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X]))),
      evalAtMonicCentered K ha1 (ya_c ^ 2) Q = (Q.coeff 0) ^ 2 := by
    intro Q
    rw [evalAtMonicCentered_def, map_pow]
    dsimp only [ya_c]
    rw [AlgEquiv.symm_apply_apply, evalAtMonic_def, map_pow, MvPolynomial.aeval_X,
      show a - 1 - (a - 1) = 0 by omega]
  -- Map `K_op (ya_c^2)` by `ev` (which is a `ℚ`-algebra hom!).
  let evQ : MvPolynomial (Fin a) K[X] →ₐ[ℚ] Polynomial K[X] := ev.restrictScalars ℚ
  have hev_K : ev (K_op K ha1 (ya_c ^ 2)) =
      let x : Polynomial K[X] := Polynomial.C Polynomial.X
      let xhalf : Polynomial K[X] := Polynomial.C ((2 : K)⁻¹ • Polynomial.X)
      let P0' : Polynomial (Polynomial K[X]) :=
        Polynomial.X ^ a + Polynomial.C Polynomial.X * Polynomial.X ^ q0
      (-defInt (((branchState1 K a P0').coeff 0) ^ 2) 0 xhalf) +
        defInt (((branchState2 K a x P0').coeff 0) ^ 2) 0 x -
        defInt (((branchState3 K a x P0').coeff 0) ^ 2) 0 xhalf := by
    rw [K_op_def]
    dsimp only
    rw [hev_ya_sq, hev_ya_sq, hev_ya_sq]
    change evQ _ = _
    rw [map_sub, map_add, map_neg, map_defInt, map_defInt, map_defInt, map_zero evQ]
    have hev_x : evQ (MvPolynomial.C Polynomial.X) = Polynomial.C Polynomial.X := by
      exact ev.commutes Polynomial.X
    have hev_xhalf : evQ (((2 : K)⁻¹) • (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X])) =
        Polynomial.C ((2 : K)⁻¹ • Polynomial.X) := by
      have : ((2 : K)⁻¹) • (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X]) =
          MvPolynomial.C ((2 : K)⁻¹ • Polynomial.X) := by
        rw [Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin a) K[X]),
          MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul]
      rw [this]; exact ev.commutes _
    have hev_P0 : ((centeredToMonicPoly K a ha1).map (MvPolynomial.map Polynomial.C)).map
        evQ.toRingHom =
        Polynomial.X ^ a + Polynomial.C Polynomial.X * Polynomial.X ^ q0 := by
      rw [centeredToMonicPoly_def, Polynomial.map_map, Polynomial.map_comp]
      have hh0 : (evQ.toRingHom.comp (MvPolynomial.map Polynomial.C))
          (MvPolynomial.X ⟨0, by omega⟩) = 0 := by
        simp only [RingHom.comp_apply, MvPolynomial.map_X]
        change ev (MvPolynomial.X ⟨0, by omega⟩) = 0
        have hne : (⟨0, by omega⟩ : Fin a) ≠ j0 := by
          intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
        simp [ev, hne]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hh0, map_zero Polynomial.C,
        sub_zero, Polynomial.comp_X]
      refine poly_ext fun k => ?_
      rw [Polynomial.coeff_map, centeredStatePoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases hka : k = a
      · rw [hka]
        simp only [↓reduceIte, show ¬(a = q0) by omega]
        have : (∑ j : Fin a, if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
            else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).coeff a = 0 := by
          rw [poly_coeff_sum]; refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hj0
          · simp
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        rw [this, add_zero, add_zero, map_one]
      · simp only [ite_eq_right hka, zero_add]
        rw [poly_coeff_sum, map_sum]
        by_cases hkq : k = q0
        · rw [hkq, ite_eq_left rfl, Finset.sum_eq_single j0]
          · simp only [show j0.1 ≠ 0 by omega, ↓reduceIte, Polynomial.coeff_C_mul_X_pow,
              show q0 = a - 1 - j0.1 by dsimp [j0]; omega, ↓reduceIte, RingHom.comp_apply,
              MvPolynomial.map_X]
            change ev (MvPolynomial.X j0) = Polynomial.X
            simp [ev]
          · intro j _ hjj0
            by_cases hj0 : j.1 = 0
            · simp [hj0]
            · simp only [hj0, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
              rw [ite_eq_right (by intro h; apply hjj0; ext; dsimp [j0]; omega), map_zero]
          · intro h; exact absurd (Finset.mem_univ j0) h
        · rw [ite_eq_right hkq]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj0 : j.1 = 0
          · simp [hj0]
          · simp only [hj0, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
            split_ifs with hjk
            · simp only [RingHom.comp_apply, MvPolynomial.map_X]
              change ev (MvPolynomial.X j) = 0
              have hne : j ≠ j0 := by
                intro h; apply hkq; rw [hjk, h]; dsimp [j0]; omega
              simp [ev, hne]
            · simp
    -- Commute `evQ` with `branchState1/2/3` and `coeff 0`:
    have hmap_coeff0 : ∀ (Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X]))),
        ((Q.coeff 0) ^ 2).map evQ.toRingHom =
          (((Q.map (Polynomial.mapRingHom evQ.toRingHom)).coeff 0) ^ 2) := by
      intro Q; rw [Polynomial.map_pow, Polynomial.coeff_map]; rfl
    have hevQ_C2 : evQ (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) =
        algebraMap K (Polynomial K[X]) (2 : K)⁻¹ := by
      change ev (MvPolynomial.C (Polynomial.C (2 : K)⁻¹)) = _
      rw [MvPolynomial.aeval_C]; rfl
    have hmap_sA : ∀ (t : Polynomial (MvPolynomial (Fin a) K[X]))
        (Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X]))),
        (shiftAhalf K a t Q).map (Polynomial.mapRingHom evQ.toRingHom) =
          shiftAhalf K a (t.map evQ.toRingHom)
            (Q.map (Polynomial.mapRingHom evQ.toRingHom)) := by
      intro t Q
      simp only [shiftAhalf_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
        Polynomial.coe_mapRingHom]
      have : Polynomial.mapRingHom evQ.toRingHom
          (algebraMap K (Polynomial (MvPolynomial (Fin a) K[X])) (2 : K)⁻¹) =
          algebraMap K (Polynomial (Polynomial K[X])) (2 : K)⁻¹ := by
        change (Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹)).map
          evQ.toRingHom = _
        rw [Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hevQ_C2]; rfl
      rw [Polynomial.coe_mapRingHom] at this
      rw [this]
    have hmap_sB : ∀ (t : Polynomial (MvPolynomial (Fin a) K[X]))
        (Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X]))),
        (shiftB t Q).map (Polynomial.mapRingHom evQ.toRingHom) =
          shiftB (t.map evQ.toRingHom) (Q.map (Polynomial.mapRingHom evQ.toRingHom)) := by
      intro t Q
      simp only [shiftB_def, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_comp, Polynomial.coe_mapRingHom]
    have hmap_P0_C : ∀ Q : Polynomial (MvPolynomial (Fin a) K[X]),
        (Q.map Polynomial.C).map (Polynomial.mapRingHom evQ.toRingHom) =
          (Q.map evQ.toRingHom).map Polynomial.C := by
      intro Q
      rw [Polynomial.map_map, Polynomial.map_map]
      refine poly_ext fun k => ?_
      simp [Polynomial.coeff_map]
    have hmap_sA_base : ∀ (x : MvPolynomial (Fin a) K[X])
        (Q : Polynomial (MvPolynomial (Fin a) K[X])),
        (shiftAhalf K a x Q).map evQ.toRingHom =
          shiftAhalf K a (evQ x) (Q.map evQ.toRingHom) := by
      intro x Q
      simp only [shiftAhalf_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hevQ_C2]
    have hmap_sB_base : ∀ (x : MvPolynomial (Fin a) K[X])
        (Q : Polynomial (MvPolynomial (Fin a) K[X])),
        (shiftB x Q).map evQ.toRingHom = shiftB (evQ x) (Q.map evQ.toRingHom) := by
      intro x Q
      simp only [shiftB_def, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [hmap_coeff0, hmap_coeff0, hmap_coeff0, hev_x, hev_xhalf]
    simp only [branchState1_def, branchState2_def, branchState3_def, stateP1_def, stateP2_def,
      hmap_sA, hmap_sB, hmap_P0_C, hmap_sA_base, hmap_sB_base, hev_P0, hev_x]
    have h2X : (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X]))).map evQ.toRingHom =
        2 • (Polynomial.X : Polynomial (Polynomial K[X])) := by
      simp
    rw [h2X, Polynomial.map_X]
  -- Now compute `((ev (K_op (ya_c^2))).coeff 1)` explicitly as a single polynomial in `K[X]`!
  -- In `Polynomial (Polynomial K[X])`, evaluate `((branchState_i).coeff 0)^2` explicitly:
  -- For `P0'(u) = u^a + ε u^{q0}` (where `ε = Polynomial.X : Polynomial K[X]`):
  --   `b1(0) = (3/2)(2t)^a + ε (2t)^{q0}`
  --   `b2(0) = (3/2)(x - t)^a - (1/2)(-t)^a + ε (x - t)^{q0}`
  --   `b3(0) = 2(2t)^a - (1/2)(2t - x)^a + ε (2t)^{q0}`
  let xC : Polynomial K[X] := Polynomial.C Polynomial.X
  let xhC : Polynomial K[X] := Polynomial.C ((2 : K)⁻¹ • Polynomial.X)
  let P0' : Polynomial (Polynomial K[X]) :=
    Polynomial.X ^ a + Polynomial.C Polynomial.X * Polynomial.X ^ q0
  have halg_C : ∀ r : K, algebraMap K (Polynomial (Polynomial K[X])) r =
      Polynomial.C (algebraMap K (Polynomial K[X]) r) := fun _ => rfl
  have h32 : (1 : Polynomial (Polynomial K[X])) +
      Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)⁻¹) =
      Polynomial.C (algebraMap K (Polynomial K[X]) (3 / 2 : K)) := by
    rw [← halg_C, ← halg_C, ← map_one (algebraMap K (Polynomial (Polynomial K[X]))), ← map_add]
    congr 1; field_simp [show (2 : K) ≠ 0 by norm_num]; ring
  have hb1_0 : (branchState1 K a P0').coeff 0 =
      Polynomial.C (algebraMap K (Polynomial K[X]) (3 / 2 : K)) *
        (2 • (Polynomial.X : Polynomial (Polynomial K[X]))) ^ a +
      Polynomial.C Polynomial.X * (2 • Polynomial.X) ^ q0 := by
    rw [branchState1_def, shiftAhalf_def, Polynomial.coeff_zero_eq_eval_zero]
    simp only [P0', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, zero_add,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, zero_pow (by omega : a ≠ 0), sub_zero, halg_C]
    linear_combination (2 • (Polynomial.X : Polynomial (Polynomial K[X]))) ^ a * h32
  have hb2_0 : (branchState2 K a xC P0').coeff 0 =
      Polynomial.C (algebraMap K (Polynomial K[X]) (3 / 2 : K)) *
        (Polynomial.C xC - Polynomial.X) ^ a -
      Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)⁻¹) * (-Polynomial.X) ^ a +
      Polynomial.C Polynomial.X * (Polynomial.C xC - Polynomial.X) ^ q0 := by
    rw [branchState2_def, shiftB_def, stateP1_def, shiftAhalf_def,
      Polynomial.coeff_zero_eq_eval_zero]
    simp only [P0', Polynomial.map_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_comp, zero_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_sub]
    have hcomm : -Polynomial.X + Polynomial.C xC = Polynomial.C xC - Polynomial.X := by ring
    rw [hcomm]
    linear_combination (Polynomial.C xC - Polynomial.X) ^ a * h32
  have hb3_0 : (branchState3 K a xC P0').coeff 0 =
      Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)) *
        (2 • (Polynomial.X : Polynomial (Polynomial K[X]))) ^ a -
      Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)⁻¹) *
        (2 • Polynomial.X - Polynomial.C xC) ^ a +
      Polynomial.C Polynomial.X * (2 • Polynomial.X) ^ q0 := by
    rw [branchState3_def, shiftAhalf_def, stateP2_def, shiftB_def, stateP1_def, shiftAhalf_def,
      Polynomial.coeff_zero_eq_eval_zero]
    simp only [P0', Polynomial.map_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_comp, zero_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_sub, zero_pow (by omega : a ≠ 0),
      sub_zero, halg_C]
    have h2t : (2 • (Polynomial.X : Polynomial (Polynomial K[X]))) - Polynomial.C xC +
        Polynomial.C xC = 2 • Polynomial.X := by ring
    rw [h2t]
    have h2 : (1 : Polynomial (Polynomial K[X])) +
        Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)⁻¹) +
        Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)⁻¹) =
        Polynomial.C (algebraMap K (Polynomial K[X]) (2 : K)) := by
      rw [← halg_C, ← halg_C, ← map_one (algebraMap K (Polynomial (Polynomial K[X]))),
        ← map_add, ← map_add]
      congr 1; field_simp [show (2 : K) ≠ 0 by norm_num]; ring
    linear_combination (2 • (Polynomial.X : Polynomial (Polynomial K[X]))) ^ a * h2
  -- Extract `[ε^1]` of each definite integral using `defInt` over `K[X]` (i.e. `lcoeff 1` commutes
  -- with `defInt` when the endpoints `0, xC, xhC` are constant in `ε`!).
  have hcoeff1_defInt : ∀ (A B : Polynomial K[X]) (u : K[X]),
      (defInt ((A.map Polynomial.C + Polynomial.C Polynomial.X * B.map Polynomial.C) ^ 2)
          0 (Polynomial.C u)).coeff 1 =
        defInt (2 * A * B) 0 u := by
    intro A B u
    let φ : K[X] →ₐ[ℚ] Polynomial K[X] :=
      { toRingHom := Polynomial.C
        commutes' := fun _ => rfl }
    have hφ0 : (0 : Polynomial K[X]) = φ 0 := (map_zero φ).symm
    have hφu : Polynomial.C u = φ u := rfl
    have hφmap : ∀ P : Polynomial K[X], P.map Polynomial.C = P.map φ.toRingHom := fun _ => rfl
    rw [add_sq]
    have h1 : ∀ (P : Polynomial K[X]),
        (defInt (P.map Polynomial.C) 0 (Polynomial.C u)).coeff 1 = 0 := by
      intro P
      rw [hφmap P, hφ0, hφu, ← map_defInt φ P 0 u]
      change (Polynomial.C (defInt P 0 u)).coeff 1 = 0
      rw [Polynomial.coeff_C, ite_eq_right one_ne_zero]
    have h2 : ∀ (P : Polynomial K[X]),
        (defInt (Polynomial.C Polynomial.X * P.map Polynomial.C) 0 (Polynomial.C u)).coeff 1 =
          defInt P 0 u := by
      intro P
      rw [defInt_C_mul, hφmap P, hφ0, hφu, ← map_defInt φ P 0 u]
      change (Polynomial.X * Polynomial.C (defInt P 0 u)).coeff 1 = _
      simp
    have h3 : ∀ (P : Polynomial K[X]),
        (defInt ((Polynomial.C Polynomial.X * P.map Polynomial.C) ^ 2) 0 (Polynomial.C u)).coeff 1 =
          0 := by
      intro P
      rw [mul_pow, ← Polynomial.C_pow, defInt_C_mul, ← Polynomial.map_pow, hφmap (P ^ 2), hφ0,
        hφu, ← map_defInt φ (P ^ 2) 0 u]
      change (Polynomial.X ^ 2 * Polynomial.C (defInt (P ^ 2) 0 u)).coeff 1 = 0
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [defInt_add, defInt_add, Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.map_pow,
      h1 (A ^ 2), h3 B, zero_add, add_zero]
    rw [show 2 * A.map Polynomial.C * (Polynomial.C Polynomial.X * B.map Polynomial.C) =
        Polynomial.C Polynomial.X * (2 * A * B).map Polynomial.C by
          simp [Polynomial.map_mul]; ring]
    exact h2 (2 * A * B)
  -- Express `b1_0, b2_0, b3_0` in `A.map C + C X * B.map C` form!
  let A1 : Polynomial K[X] := Polynomial.C (Polynomial.C (3 / 2 : K)) * (2 • Polynomial.X) ^ a
  let B1 : Polynomial K[X] := (2 • Polynomial.X) ^ q0
  let A2 : Polynomial K[X] :=
    Polynomial.C (Polynomial.C (3 / 2 : K)) * (Polynomial.C Polynomial.X - Polynomial.X) ^ a -
    Polynomial.C (Polynomial.C (2 : K)⁻¹) * (-Polynomial.X) ^ a
  let B2 : Polynomial K[X] := (Polynomial.C Polynomial.X - Polynomial.X) ^ q0
  let A3 : Polynomial K[X] :=
    Polynomial.C (Polynomial.C (2 : K)) * (2 • Polynomial.X) ^ a -
    Polynomial.C (Polynomial.C (2 : K)⁻¹) * (2 • Polynomial.X - Polynomial.C Polynomial.X) ^ a
  let B3 : Polynomial K[X] := (2 • Polynomial.X) ^ q0
  have hmap_const : ∀ c : K,
      (Polynomial.C (Polynomial.C c : K[X])).map (Polynomial.C : K[X] →+* Polynomial K[X]) =
        Polynomial.C (algebraMap K (Polynomial K[X]) c) := fun c => by
    rw [Polynomial.map_C]; rfl
  have h1_form : (branchState1 K a P0').coeff 0 =
      A1.map Polynomial.C + Polynomial.C Polynomial.X * B1.map Polynomial.C := by
    rw [hb1_0]; simp [A1, B1, hmap_const]
  have h2_form : (branchState2 K a xC P0').coeff 0 =
      A2.map Polynomial.C + Polynomial.C Polynomial.X * B2.map Polynomial.C := by
    rw [hb2_0]; simp [A2, B2, xC, hmap_const]
  have h3_form : (branchState3 K a xC P0').coeff 0 =
      A3.map Polynomial.C + Polynomial.C Polynomial.X * B3.map Polynomial.C := by
    rw [hb3_0]; simp [A3, B3, xC, hmap_const]
  have hcoeff1_eq : (ev (K_op K ha1 (ya_c ^ 2))).coeff 1 =
      -defInt (2 * A1 * B1) 0 ((2 : K)⁻¹ • Polynomial.X) +
        defInt (2 * A2 * B2) 0 Polynomial.X -
        defInt (2 * A3 * B3) 0 ((2 : K)⁻¹ • Polynomial.X) := by
    rw [hev_K]
    dsimp only
    rw [show (Polynomial.X ^ a + Polynomial.C Polynomial.X * Polynomial.X ^ q0 :
          Polynomial (Polynomial K[X])) = P0' from rfl,
      show (Polynomial.C Polynomial.X : Polynomial K[X]) = xC from rfl,
      h1_form, h2_form, h3_form, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
      hcoeff1_defInt, hcoeff1_defInt, hcoeff1_defInt]
  -- Change of variables in `defInt` over `K[X]`:
  -- `defInt (P.comp (2 • X)) 0 ((1/2) • X) = (1/2) • defInt P 0 X`
  -- `defInt (P.comp (C X - X)) 0 X = defInt P 0 X`!
  have hsub2 : ∀ P : Polynomial K[X],
      defInt (P.comp (2 • Polynomial.X)) 0 ((2 : K)⁻¹ • Polynomial.X) =
        (2 : K)⁻¹ • defInt P 0 Polynomial.X := by
    intro P
    have haff := defInt_comp_affine P (2 : K[X]) 0 0 ((2 : K)⁻¹ • Polynomial.X)
    have hlin : Polynomial.C (2 : K[X]) * Polynomial.X + Polynomial.C 0 =
        2 • (Polynomial.X : Polynomial K[X]) := by
      rw [map_zero, add_zero, map_ofNat, two_mul, two_nsmul]
    have h2mul : (2 : K[X]) * ((2 : K)⁻¹ • Polynomial.X) + 0 = Polynomial.X := by
      rw [add_zero, show (2 : K[X]) = Polynomial.C (2 : K) by rw [map_ofNat],
        ← Polynomial.smul_eq_C_mul, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0),
        one_smul]
    rw [hlin, mul_zero, add_zero, h2mul] at haff
    have h2sm : (2 : K[X]) * defInt (P.comp (2 • Polynomial.X)) 0 ((2 : K)⁻¹ • Polynomial.X) =
        (2 : K) • defInt (P.comp (2 • Polynomial.X)) 0 ((2 : K)⁻¹ • Polynomial.X) := by
      rw [show (2 : K[X]) = Polynomial.C (2 : K) by rw [map_ofNat], ← Polynomial.smul_eq_C_mul]
    rw [h2sm] at haff
    calc defInt (P.comp (2 • Polynomial.X)) 0 ((2 : K)⁻¹ • Polynomial.X)
        = (2 : K)⁻¹ • ((2 : K) •
            defInt (P.comp (2 • Polynomial.X)) 0 ((2 : K)⁻¹ • Polynomial.X)) := by
          rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
      _ = (2 : K)⁻¹ • defInt P 0 Polynomial.X := by rw [haff]
  have hsub_rev : ∀ P : Polynomial K[X],
      defInt (P.comp (Polynomial.C Polynomial.X - Polynomial.X)) 0 Polynomial.X =
        defInt P 0 Polynomial.X := by
    intro P
    simpa [sub_self, sub_zero] using defInt_comp_neg_shift P Polynomial.X 0 Polynomial.X
  -- Rewrite all three integrals as `defInt` from `0` to `X`!
  let P1 : Polynomial K[X] := Polynomial.C (Polynomial.C (3 : K)) * Polynomial.X ^ (a + q0)
  let P2 : Polynomial K[X] :=
    Polynomial.C (Polynomial.C (3 : K)) * Polynomial.X ^ (a + q0) -
    (Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ q0
  let P3 : Polynomial K[X] :=
    Polynomial.C (Polynomial.C (4 : K)) * Polynomial.X ^ (a + q0) -
    (Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ q0
  have h2C : (2 : Polynomial K[X]) = Polynomial.C (Polynomial.C (2 : K)) := by
    rw [map_ofNat, map_ofNat]
  have h2A1B1 : 2 * A1 * B1 = P1.comp (2 • Polynomial.X) := by
    simp only [A1, B1, P1, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, pow_add]
    have h3 : (2 : Polynomial K[X]) * Polynomial.C (Polynomial.C (3 / 2 : K)) =
        Polynomial.C (Polynomial.C (3 : K)) := by
      rw [h2C, ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 2; field_simp [show (2 : K) ≠ 0 by norm_num]
    linear_combination (2 • Polynomial.X) ^ a * (2 • Polynomial.X) ^ q0 * h3
  have h2A2B2 : 2 * A2 * B2 = P2.comp (Polynomial.C Polynomial.X - Polynomial.X) := by
    simp only [A2, B2, P2, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, pow_add]
    have h3 : (2 : Polynomial K[X]) * Polynomial.C (Polynomial.C (3 / 2 : K)) =
        Polynomial.C (Polynomial.C (3 : K)) := by
      rw [h2C, ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 2; field_simp [show (2 : K) ≠ 0 by norm_num]
    have h1 : (2 : Polynomial K[X]) * Polynomial.C (Polynomial.C (2 : K)⁻¹) = 1 := by
      rw [h2C, ← Polynomial.C_mul, ← Polynomial.C_mul,
        mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one, map_one]
    have hneg : (Polynomial.C Polynomial.X - Polynomial.X - Polynomial.C Polynomial.X :
        Polynomial K[X]) = -Polynomial.X := by ring
    rw [hneg]
    linear_combination
      (Polynomial.C Polynomial.X - Polynomial.X) ^ a *
        (Polynomial.C Polynomial.X - Polynomial.X) ^ q0 * h3 -
      (-Polynomial.X) ^ a * (Polynomial.C Polynomial.X - Polynomial.X) ^ q0 * h1
  have h2A3B3 : 2 * A3 * B3 = P3.comp (2 • Polynomial.X) := by
    simp only [A3, B3, P3, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, pow_add]
    have h4 : (2 : Polynomial K[X]) * Polynomial.C (Polynomial.C (2 : K)) =
        Polynomial.C (Polynomial.C (4 : K)) := by
      rw [h2C, ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 2; norm_num
    have h1 : (2 : Polynomial K[X]) * Polynomial.C (Polynomial.C (2 : K)⁻¹) = 1 := by
      rw [h2C, ← Polynomial.C_mul, ← Polynomial.C_mul,
        mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one, map_one]
    linear_combination
      (2 • Polynomial.X) ^ a * (2 • Polynomial.X) ^ q0 * h4 -
      (2 • Polynomial.X - Polynomial.C Polynomial.X) ^ a * (2 • Polynomial.X) ^ q0 * h1
  rw [h2A1B1, h2A2B2, h2A3B3, hsub2, hsub_rev, hsub2] at hcoeff1_eq
  -- Combine all three integrals into `-(1/2) • defInt ((X^a + (X - C X)^a) * X^q0) 0 X`!
  have hcomb : -((2 : K)⁻¹ • defInt P1 0 Polynomial.X) + defInt P2 0 Polynomial.X -
      (2 : K)⁻¹ • defInt P3 0 Polynomial.X =
      -((2 : K)⁻¹) • defInt ((Polynomial.X ^ a + (Polynomial.X - Polynomial.C Polynomial.X) ^ a) *
        Polynomial.X ^ q0) 0 Polynomial.X := by
    have hlin : ∀ (c : K) (P : Polynomial K[X]),
        c • defInt P 0 Polynomial.X =
          defInt (Polynomial.C (Polynomial.C c) * P) 0 Polynomial.X := by
      intro c P; rw [defInt_C_mul]; simp [Algebra.smul_def]
    rw [hlin, hlin, hlin, ← defInt_neg, ← defInt_add, ← defInt_sub]
    congr 1
    simp only [P1, P2, P3, pow_add]
    have hc1 : -Polynomial.C (Polynomial.C (2 : K)⁻¹) * Polynomial.C (Polynomial.C (3 : K)) +
        Polynomial.C (Polynomial.C (3 : K)) -
        Polynomial.C (Polynomial.C (2 : K)⁻¹) * Polynomial.C (Polynomial.C (4 : K)) =
        Polynomial.C (Polynomial.C (-(2 : K)⁻¹)) := by
      simp only [← Polynomial.C_neg, ← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub]
      congr 2; field_simp [show (2 : K) ≠ 0 by norm_num]; ring
    have hc2 : -(1 : Polynomial K[X]) + Polynomial.C (Polynomial.C (2 : K)⁻¹) =
        Polynomial.C (Polynomial.C (-(2 : K)⁻¹)) := by
      rw [show (1 : Polynomial K[X]) = Polynomial.C (Polynomial.C 1) by simp]
      simp only [← Polynomial.C_neg, ← Polynomial.C_add]
      congr 2; field_simp [show (2 : K) ≠ 0 by norm_num]; ring
    linear_combination
      Polynomial.X ^ a * Polynomial.X ^ q0 * hc1 +
      (Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ q0 * hc2
  rw [hcomb] at hcoeff1_eq
  -- Evaluate `defInt ((X^a + (X - C X)^a) * X^q0) 0 X` explicitly in the two cases `Even a` vs
  -- `¬Even a`!
  refine ⟨j0, a + q0 + 1, hj0_pos, ?_⟩
  rw [← hev_coeff, hcoeff1_eq]
  have hX_pow : defInt (Polynomial.X ^ (a + q0) : Polynomial K[X]) 0 Polynomial.X =
      ((a + q0 + 1 : ℕ) : K)⁻¹ • Polynomial.X ^ (a + q0 + 1) := by
    rw [defInt_X_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [show algebraMap ℚ K[X] (((a + q0 : ℕ) : ℚ) + 1)⁻¹ =
        Polynomial.C (((a + q0 + 1 : ℕ) : K)⁻¹) by
          rw [IsScalarTower.algebraMap_apply ℚ K K[X]]; push_cast; simp,
      ← Polynomial.smul_eq_C_mul]
  have hshift_int : defInt ((Polynomial.X - Polynomial.C (Polynomial.X : K[X])) ^ a *
      Polynomial.X ^ q0) 0 Polynomial.X =
      (-1 : K) ^ a • defInt (Polynomial.X ^ a * (Polynomial.C (Polynomial.X : K[X]) -
        Polynomial.X) ^ q0) 0 Polynomial.X := by
    rw [← hsub_rev ((Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ q0)]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, show (Polynomial.C Polynomial.X - Polynomial.X -
        Polynomial.C Polynomial.X : Polynomial K[X]) = -Polynomial.X by ring]
    rw [show (-Polynomial.X : Polynomial K[X]) ^ a =
        (-1 : Polynomial K[X]) ^ a * Polynomial.X ^ a by rw [neg_eq_neg_one_mul, mul_pow]]
    rw [show (-1 : Polynomial K[X]) ^ a * Polynomial.X ^ a *
        (Polynomial.C Polynomial.X - Polynomial.X) ^ q0 =
      Polynomial.C (Polynomial.C ((-1 : K) ^ a)) *
        (Polynomial.X ^ a * (Polynomial.C Polynomial.X - Polynomial.X) ^ q0) by
        rw [map_pow, map_pow, map_neg, map_neg, map_one, map_one]; ring,
      defInt_C_mul, Polynomial.smul_eq_C_mul]
  rw [add_mul, defInt_add, ← pow_add, hX_pow, hshift_int]
  by_cases he : Even a
  · have hq0 : q0 = 0 := by simp [q0, he]
    rw [hq0, pow_zero, mul_one]
    simp only [add_zero]
    rw [defInt_X_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    have hsign : (-1 : K) ^ a = 1 := he.neg_one_pow
    rw [hsign, one_smul, show algebraMap ℚ K[X] ((a : ℚ) + 1)⁻¹ =
        Polynomial.C (((a + 1 : ℕ) : K)⁻¹) by
          rw [IsScalarTower.algebraMap_apply ℚ K K[X]]; push_cast; simp,
      ← Polynomial.smul_eq_C_mul, ← add_smul, smul_smul, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    have hne : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (2 : K) ≠ 0 := by norm_num
    intro hz
    have : -((a + 1 : ℕ) : K)⁻¹ = 0 := by
      have hcalc : -((2 : K)⁻¹) * (((a + 1 : ℕ) : K)⁻¹ + ((a + 1 : ℕ) : K)⁻¹) =
          -((a + 1 : ℕ) : K)⁻¹ := by field_simp [h2, hne]; ring
      rw [← hcalc]; exact hz
    exact neg_ne_zero.mpr (inv_ne_zero hne) this
  · have hq0 : q0 = 1 := by simp [q0, he]
    have hodd : Odd a := Nat.not_even_iff_odd.mp he
    have hsign : (-1 : K) ^ a = -1 := hodd.neg_one_pow
    rw [hq0, hsign, pow_one, mul_sub, defInt_sub,
      show Polynomial.X ^ a * Polynomial.C Polynomial.X =
        Polynomial.C Polynomial.X * Polynomial.X ^ a by ring,
      defInt_C_mul, defInt_X_pow, ← pow_succ, defInt_X_pow, zero_pow (Nat.succ_ne_zero a),
      zero_pow (Nat.succ_ne_zero (a + 1)), sub_zero, sub_zero]
    have hca1 : algebraMap ℚ K[X] ((a : ℚ) + 1)⁻¹ = Polynomial.C (((a + 1 : ℕ) : K)⁻¹) := by
      rw [IsScalarTower.algebraMap_apply ℚ K K[X]]; push_cast; simp
    have hca2 : algebraMap ℚ K[X] (((a + 1 : ℕ) : ℚ) + 1)⁻¹ =
        Polynomial.C (((a + 2 : ℕ) : K)⁻¹) := by
      rw [IsScalarTower.algebraMap_apply ℚ K K[X]]; push_cast; simp; ring
    rw [hca1, hca2]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    have hXmul : (Polynomial.X * (Polynomial.C (((a + 1 : ℕ) : K)⁻¹) * Polynomial.X ^ (a +
      1))).coeff
        (a + 1 + 1) = ((a + 1 : ℕ) : K)⁻¹ := by
      rw [show Polynomial.X * (Polynomial.C (((a + 1 : ℕ) : K)⁻¹) * Polynomial.X ^ (a + 1)) =
          Polynomial.C (((a + 1 : ℕ) : K)⁻¹) * Polynomial.X ^ (a + 1 + 1) by
            rw [pow_succ']; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    rw [hXmul]
    simp only [↓reduceIte, mul_one]
    have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha1_ne : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha2_ne : ((a + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (2 : K) ≠ 0 := by norm_num
    intro hz
    have hval : -((2 : K)⁻¹) * (((a + 1 + 1 : ℕ) : K)⁻¹ +
        -1 * (((a + 1 : ℕ) : K)⁻¹ - ((a + 2 : ℕ) : K)⁻¹)) =
        -((a : K) / (2 * ((a + 1 : ℕ) : K) * ((a + 2 : ℕ) : K))) := by
      rw [show a + 1 + 1 = a + 2 from rfl]
      have h1a : (a : K) + 1 ≠ 0 := by exact_mod_cast ha1_ne
      have h2a : (a : K) + 2 ≠ 0 := by exact_mod_cast ha2_ne
      push_cast; field_simp [h2, h1a, h2a]; ring
    rw [hval] at hz
    exact neg_ne_zero.mpr (div_ne_zero ha0 (mul_ne_zero (mul_ne_zero h2 ha1_ne) ha2_ne)) hz

/-! ### Main Uniqueness Theorem (Lemma 4.3, Appendix A) -/

/-- **Lemma 4.3** (`lem:transgression` of `arXiv:2609.18692`, uniqueness):
over any field `K` of characteristic `0` and any `a ≥ 2`, the pair
`(Phi_sol K a, Psi_sol K a)` is the **unique** pair `(Φ, Ψ)` in `potentialSpace K a ha`
satisfying `T_map K ha1 Φ Ψ = (MvPolynomial.C Polynomial.X) ^ (2 * a + 1)`. -/
theorem transgression_unique {a : ℕ} (ha : 2 ≤ a) {Φ Ψ : MvPolynomial (Fin a) K}
    (hΦ : Φ ∈ potentialSpace K a ha) (hΨ : Ψ ∈ potentialSpace K a ha)
    (hT : T_map K (by omega) Φ Ψ = (MvPolynomial.C Polynomial.X) ^ (2 * a + 1)) :
    Φ = Phi_sol K a (by omega) ∧ Ψ = Psi_sol K a (by omega) := by
  have ha1 : 1 ≤ a := by omega
  -- Step 1: Extract `[x^1]` to get `A_centered Φ + B_centered Ψ = 0`.
  have hAB0 : A_centered K a ha1 Φ + B_centered K a ha1 Ψ = 0 := by
    rw [← xCoeff_one_T_map K ha1 Φ Ψ, hT, xCoeff_C_X_pow, ite_eq_right (by omega)]
  let H : MvPolynomial (Fin a) K := B_centered K a ha1 Ψ
  have hBΨ : B_centered K a ha1 Ψ = H := rfl
  have hAΦ : A_centered K a ha1 Φ = -H := eq_neg_of_add_eq_zero_left hAB0
  have hK_H : K_op K ha1 H = (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
    rw [← T_map_eq_K_op K ha1 hBΨ hAΦ, hT]
  -- Step 2: Subtract `H_sol`, forming `Δ := H - H_sol` with `K_op Δ = 0` and `HasWtCDegLe (2a) 2
  -- Δ`.
  let Φ0 := Φ - Phi_sol K a ha1
  let Ψ0 := Ψ - Psi_sol K a ha1
  let Δ : MvPolynomial (Fin a) K := H - H_sol K a ha1
  have hBΨ0 : B_centered K a ha1 Ψ0 = Δ := by
    simp [Ψ0, Δ, map_sub, hBΨ, B_centered_Psi_sol]
  have hAΦ0 : A_centered K a ha1 Φ0 = -Δ := by
    simp [Φ0, Δ, map_sub, hAΦ, A_centered_Phi_sol]; ring
  have hH_deg : HasWtCDegLe (2 * a) 2 H :=
    hasWtCDegLe_B_centered K ha1 (hasWtCDegLe_of_mem_potentialSpace K ha hΨ)
  have hHsol_deg : HasWtCDegLe (2 * a) 2 (H_sol K a ha1) := by
    rw [H_sol_def]; exact hasWtCDegLe_smul _ (hasWtCDegLe_Q_centered K ha1)
  have hΔ_deg : HasWtCDegLe (2 * a) 2 Δ := hasWtCDegLe_sub hH_deg hHsol_deg
  have hK_lin_sub : ∀ F G : MvPolynomial (Fin a) K,
      K_op K ha1 (F - G) = K_op K ha1 F - K_op K ha1 G := by
    intro F G
    rw [K_op_def, K_op_def, K_op_def]
    have hsub : ∀ Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X])),
        evalAtMonicCentered K ha1 (F - G) Q =
          evalAtMonicCentered K ha1 F Q - evalAtMonicCentered K ha1 G Q := fun Q => by
      simp only [evalAtMonicCentered_def, evalAtMonic_def, map_sub]
    dsimp only
    rw [hsub, hsub, hsub, defInt_sub, defInt_sub, defInt_sub]
    ring
  have hK_lin_smul : ∀ (c : K) (F : MvPolynomial (Fin a) K),
      K_op K ha1 (c • F) = c • K_op K ha1 F := by
    intro c F
    rw [K_op_def, K_op_def]
    have hsm : ∀ Q : Polynomial (Polynomial (MvPolynomial (Fin a) K[X])),
        evalAtMonicCentered K ha1 (c • F) Q =
          Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) c) *
            evalAtMonicCentered K ha1 F Q := fun Q => by
      rw [evalAtMonicCentered_def, evalAtMonic_def, map_smul, map_smul, Algebra.smul_def,
        ← evalAtMonic_def, ← evalAtMonicCentered_def]
      rfl
    dsimp only
    rw [hsm, hsm, hsm, defInt_C_mul, defInt_C_mul, defInt_C_mul]
    simp only [Algebra.smul_def]; ring
  have hKΔ : K_op K ha1 Δ = 0 := by
    rw [hK_lin_sub, hK_H, K_op_H_sol, sub_self]
  -- Step 3: Extract `[x^3]` of `K_op Δ = 0`, getting `(A^2 + 3 B A + 2 B^2) Δ = 0`.
  have hx3_Δ : A_centered K a ha1 (A_centered K a ha1 Δ) +
      (3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ) +
      (2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ) = 0 := by
    have h3 := xCoeff_three_K_op_of_AB K ha1 hBΨ0 hAΦ0
    rw [hKΔ, xCoeff_zero] at h3
    exact (smul_eq_zero.mp h3.symm).resolve_left (by norm_num)
  -- Step 4: Quadratic part `cPart 2 Δ = γ • R(-h/2)^2 + β • R(-h)^2`.
  have hc2_ker : (A0_deriv K a ha1 + B_centered K a ha1)
      ((A0_deriv K a ha1 + (2 : K) • B_centered K a ha1) (cPart K 2 Δ)) = 0 := by
    rw [← cPart_two_x3_op K ha1 (by omega) hΔ_deg, hx3_Δ, cPart_zero]
  have hc2_deg : ∀ m ∈ (cPart K 2 Δ).support, wtDeg m = 2 * a ∧ cDeg m = 2 := by
    intro m hm
    have hmem := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_cPart] at hmem; split_ifs at hmem with h
    · exact ⟨(hasWtCDegLe_iff.mp hΔ_deg m (MvPolynomial.mem_support_iff.mpr hmem)).1, h⟩
    · exact absurd rfl hmem
  obtain ⟨γ, β, hβ2, hΔ2⟩ := quadratic_kernel_classification K ha hc2_deg hc2_ker
  -- Step 5: Subtract `(γ / gamma_a a) • H_sol` to eliminate `γ`.
  have hga_ne : (gamma_a a : K) ≠ 0 := by
    intro h0
    have hH0 : H_sol K a ha1 = 0 := by rw [H_sol_def, h0, zero_smul]
    have hK0 : K_op K ha1 (H_sol K a ha1) = 0 := by
      rw [hH0]
      have := hK_lin_smul 0 (0 : MvPolynomial (Fin a) K)
      simpa using this
    rw [K_op_H_sol] at hK0
    have h1 := congrArg (fun f => (xCoeff K (2 * a + 1) f).coeff 0) hK0
    rw [xCoeff_C_X_pow, ite_eq_left rfl, MvPolynomial.coeff_one, ite_eq_left rfl,
      xCoeff_zero, AddMonoidAlgebra.coeff_zero] at h1
    exact one_ne_zero h1
  let s : K := γ / (gamma_a a : K)
  let Δ' : MvPolynomial (Fin a) K := Δ - s • H_sol K a ha1
  have hKΔ' : K_op K ha1 Δ' = -s • (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
    rw [hK_lin_sub, hKΔ, hK_lin_smul, K_op_H_sol, zero_sub, neg_smul]
  have hx3_Hsol : A_centered K a ha1 (A_centered K a ha1 (H_sol K a ha1)) +
      (3 : K) • B_centered K a ha1 (A_centered K a ha1 (H_sol K a ha1)) +
      (2 : K) • B_centered K a ha1 (B_centered K a ha1 (H_sol K a ha1)) = 0 := by
    have h3 := xCoeff_three_K_op_of_AB K ha1 (B_centered_Psi_sol K ha1) (A_centered_Phi_sol K ha1)
    rw [K_op_H_sol, xCoeff_C_X_pow, ite_eq_right (by omega)] at h3
    exact (smul_eq_zero.mp h3.symm).resolve_left (by norm_num)
  have hx3_Δ' : A_centered K a ha1 (A_centered K a ha1 Δ') +
      (3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ') +
      (2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ') = 0 := by
    dsimp only [Δ']
    simp only [map_sub, Derivation.map_smul, smul_sub, smul_smul]
    calc (A_centered K a ha1 (A_centered K a ha1 Δ) -
            s • A_centered K a ha1 (A_centered K a ha1 (H_sol K a ha1))) +
          ((3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ) -
            ((3 : K) * s) • B_centered K a ha1 (A_centered K a ha1 (H_sol K a ha1))) +
          ((2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ) -
            ((2 : K) * s) • B_centered K a ha1 (B_centered K a ha1 (H_sol K a ha1)))
        = (A_centered K a ha1 (A_centered K a ha1 Δ) +
            (3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ) +
            (2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ)) -
          s • (A_centered K a ha1 (A_centered K a ha1 (H_sol K a ha1)) +
            (3 : K) • B_centered K a ha1 (A_centered K a ha1 (H_sol K a ha1)) +
            (2 : K) • B_centered K a ha1 (B_centered K a ha1 (H_sol K a ha1))) := by
          simp only [smul_add, smul_smul, mul_comm s]; abel
      _ = 0 := by rw [hx3_Δ, hx3_Hsol, smul_zero, sub_zero]
  have hΔ'_c2 : cPart K 2 Δ' = β • ((shiftR K a ha1 1).coeff 0) ^ 2 := by
    dsimp only [Δ']
    rw [cPart_sub, cPart_smul, hΔ2, H_sol_def, cPart_smul, cPart_two_Q_centered K ha, smul_smul,
      div_mul_cancel₀ γ hga_ne, add_sub_cancel_left]
  -- Step 6: Subtract `β • ya_c^2` so `Δ'' := Δ' - β • ya_c^2` has `HasWtCDegLe (2 * a) 1 Δ''`
  -- and `(A^2 + 3 B A + 2 B^2) Δ'' = 0`!
  let ya_c : MvPolynomial (Fin a) K := centeredEquiv K a ha1 (MvPolynomial.X ⟨a - 1, by omega⟩)
  let Δ'' : MvPolynomial (Fin a) K := Δ' - β • ya_c ^ 2
  have hya_c_deg : HasWtCDegLe (2 * a) 2 (ya_c ^ 2) := by
    have hya_eq := centeredEquiv_ya_eq K ha
    have hya1 : HasWtCDegLe a 1 ya_c := by
      change HasWtCDegLe a 1 (centeredEquiv K a ha1 (MvPolynomial.X ⟨a - 1, by omega⟩))
      rw [hya_eq]
      refine hasWtCDegLe_add ?_ ?_
      · have hX0 : HasWtCDegLe 1 0 (-(MvPolynomial.X ⟨0, by omega⟩ : MvPolynomial (Fin a) K)) :=
          hasWtCDegLe_neg (by simpa using hasWtCDegLe_X (R := K) (⟨0, by omega⟩ : Fin a))
        simpa using hasWtCDegLe_mono (by omega : 0 ≤ 1) (hasWtCDegLe_pow hX0 a)
      · rw [hasWtCDegLe_iff]
        intro m hm
        obtain ⟨hw, hc⟩ := shiftR_coeff_zero_wtCDeg K ha 1 m hm
        exact ⟨hw, le_of_eq hc⟩
    have h2 := hasWtCDegLe_pow hya1 2
    simpa [two_mul] using h2
  have hya_c2 : cPart K 2 (ya_c ^ 2) = ((shiftR K a ha1 1).coeff 0) ^ 2 := by
    have hya_eq := centeredEquiv_ya_eq K ha
    change cPart K 2 ((centeredEquiv K a ha1 (MvPolynomial.X ⟨a - 1, by omega⟩)) ^ 2) = _
    rw [hya_eq, add_sq, cPart_add, cPart_add]
    have hR0_c1 : ∀ m ∈ ((shiftR K a ha1 1).coeff 0).support, cDeg m = 1 :=
      fun m hm => (shiftR_coeff_zero_wtCDeg K ha 1 m hm).2
    have hha_c0 : ∀ m ∈ ((-MvPolynomial.X (⟨0,
      by omega⟩ : Fin a) : MvPolynomial (Fin a) K) ^ a).support,
        cDeg m = 0 := by
      intro m hm
      rw [show (-MvPolynomial.X (⟨0, by omega⟩ : Fin a) : MvPolynomial (Fin a) K) =
        (-1 : K) • MvPolynomial.X ⟨0, by omega⟩ by rw [neg_one_smul], smul_pow] at hm
      have hm' := MvPolynomial.support_smul hm
      rw [MvPolynomial.X_pow_eq_monomial] at hm'
      have hne := MvPolynomial.mem_support_iff.mp hm'
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · subst heq; rw [cDeg_single]; simp
      · exact absurd rfl hne
    have ht1 : cPart K 2 (((-MvPolynomial.X (⟨0,
      by omega⟩ : Fin a) : MvPolynomial (Fin a) K) ^ a) ^ 2) =
        0 := by
      ext m; rw [coeff_cPart, AddMonoidAlgebra.coeff_zero]; split_ifs with h
      · by_contra hne; rw [pow_two] at hne
        have hsup := MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne)
        rcases Finset.mem_add.mp hsup with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [cDeg_add, hha_c0 d₁ hd₁, hha_c0 d₂ hd₂] at h; omega
      · rfl
    have ht2 : cPart K 2 (2 * (-MvPolynomial.X (⟨0,
      by omega⟩ : Fin a) : MvPolynomial (Fin a) K) ^ a *
        (shiftR K a ha1 1).coeff 0) = 0 := by
      ext m; rw [coeff_cPart, AddMonoidAlgebra.coeff_zero]; split_ifs with h
      · by_contra hne
        rw [mul_assoc] at hne
        set prod : MvPolynomial (Fin a) K :=
          (-MvPolynomial.X (⟨0, by omega⟩ : Fin a) : MvPolynomial (Fin a) K) ^ a *
            (shiftR K a ha1 1).coeff 0
        have h2sm : (2 : MvPolynomial (Fin a) K) * prod = (2 : K) • prod := by
          rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, map_ofNat]
        rw [h2sm] at hne
        have hmem := MvPolynomial.support_smul (MvPolynomial.mem_support_iff.mpr hne)
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [cDeg_add, hha_c0 d₁ hd₁, hR0_c1 d₂ hd₂] at h; omega
      · rfl
    have ht3 : cPart K 2 (((shiftR K a ha1 1).coeff 0) ^ 2) = ((shiftR K a ha1 1).coeff 0) ^ 2 := by
      ext m; rw [coeff_cPart]; split_ifs with h
      · rfl
      · symm; by_contra hne; rw [pow_two] at hne
        have hsup := MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne)
        rcases Finset.mem_add.mp hsup with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [cDeg_add, hR0_c1 d₁ hd₁, hR0_c1 d₂ hd₂] at h; omega
    rw [ht1, ht2, ht3, zero_add, zero_add]
  have hΔ''_c2 : cPart K 2 Δ'' = 0 := by
    dsimp only [Δ'']; rw [cPart_sub, cPart_smul, hΔ'_c2, hya_c2, sub_self]
  have hΔ''_deg : HasWtCDegLe (2 * a) 1 Δ'' := by
    have hle2 : HasWtCDegLe (2 * a) 2 Δ'' :=
      hasWtCDegLe_sub (hasWtCDegLe_sub hΔ_deg (hasWtCDegLe_smul s hHsol_deg))
        (hasWtCDegLe_smul β hya_c_deg)
    rw [hasWtCDegLe_iff]
    intro m hm
    obtain ⟨hw, hc⟩ := hasWtCDegLe_iff.mp hle2 m hm
    refine ⟨hw, ?_⟩
    by_contra hgt
    have hc2 : cDeg m = 2 := by omega
    have h0 := congrArg (fun p => p.coeff m) hΔ''_c2
    rw [coeff_cPart, ite_eq_left hc2, AddMonoidAlgebra.coeff_zero] at h0
    exact MvPolynomial.mem_support_iff.mp hm h0
  have hx3_Δ'' : A_centered K a ha1 (A_centered K a ha1 Δ'') +
      (3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ'') +
      (2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ'') = 0 := by
    by_cases ha2 : a = 2
    · have hβ0 : β = 0 := hβ2 ha2
      simpa [Δ'', hβ0] using hx3_Δ'
    · have ha3 : 3 ≤ a := by omega
      have hya0 := x3_op_ya_sq_eq_zero K ha3
      dsimp only [Δ'']
      simp only [map_sub, Derivation.map_smul, smul_sub, smul_smul]
      calc (A_centered K a ha1 (A_centered K a ha1 Δ') -
              β • A_centered K a ha1 (A_centered K a ha1 (ya_c ^ 2))) +
            ((3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ') -
              ((3 : K) * β) • B_centered K a ha1 (A_centered K a ha1 (ya_c ^ 2))) +
            ((2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ') -
              ((2 : K) * β) • B_centered K a ha1 (B_centered K a ha1 (ya_c ^ 2)))
          = (A_centered K a ha1 (A_centered K a ha1 Δ') +
              (3 : K) • B_centered K a ha1 (A_centered K a ha1 Δ') +
              (2 : K) • B_centered K a ha1 (B_centered K a ha1 Δ')) -
            β • (A_centered K a ha1 (A_centered K a ha1 (ya_c ^ 2)) +
              (3 : K) • B_centered K a ha1 (A_centered K a ha1 (ya_c ^ 2)) +
              (2 : K) • B_centered K a ha1 (B_centered K a ha1 (ya_c ^ 2))) := by
            simp only [smul_add, smul_smul, mul_comm β]; abel
        _ = 0 := by rw [hx3_Δ', hya0, smul_zero, sub_zero]
  -- By `cPart_one_eq_zero_of_x3_zero`, `cPart 1 Δ'' = 0`, so `Δ'' = κ • h^{2a}`!
  have hΔ''_c1 : cPart K 1 Δ'' = 0 :=
    cPart_one_eq_zero_of_x3_zero K ha hΔ''_deg (by rw [hx3_Δ'', cPart_zero])
  let κ : K := Δ''.coeff (Finsupp.single ⟨0, by omega⟩ (2 * a))
  have hΔ''_eq : Δ'' = κ • (MvPolynomial.X ⟨0, by omega⟩) ^ (2 * a) := by
    ext m
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    by_cases hm : m = Finsupp.single ⟨0, by omega⟩ (2 * a)
    · subst hm; simp [κ]
    · rw [ite_eq_right (Ne.symm hm), mul_zero]
      by_contra hne
      have hmem := MvPolynomial.mem_support_iff.mpr hne
      obtain ⟨hw, hc⟩ := hasWtCDegLe_iff.mp hΔ''_deg m hmem
      have hc0 : cDeg m = 0 := by
        by_contra h1
        have hc1 : cDeg m = 1 := by omega
        have h0 := congrArg (fun p => p.coeff m) hΔ''_c1
        rw [coeff_cPart, ite_eq_left hc1, AddMonoidAlgebra.coeff_zero] at h0
        exact hne h0
      have hcw0 : cWt m = 0 := by
        have := cWt_le_a_mul_cDeg m; rw [hc0, mul_zero] at this; omega
      have hm0 : m ⟨0, by omega⟩ = 2 * a := by have := wtDeg_eq_h_add_cWt ha1 m; omega
      apply hm
      ext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; rw [hm0, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hj]
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hle := Finset.single_le_sum (f := fun k : Fin a => if k.1 = 0 then 0 else m k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [hj0, ↓reduceIte] at hle
        rw [cDeg_def] at hc0
        omega
  -- Step 7: Show `κ = 0` from `(A^2 + 3 B A + 2 B^2)(κ • h^{2a}) = 0`!
  have hκ0 : κ = 0 := by
    rw [hΔ''_eq] at hx3_Δ''
    have hA_h : ∀ n : ℕ, A_centered K a ha1 ((MvPolynomial.X ⟨0, by omega⟩) ^ n) =
        (-3 * (n : K)) • (MvPolynomial.X ⟨0, by omega⟩) ^ (n - 1) := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [Derivation.leibniz_pow, A_centered_h, Nat.add_sub_cancel, smul_eq_mul,
          ← Nat.cast_smul_eq_nsmul K, mul_comm _ (MvPolynomial.C (-3 : K)),
          ← MvPolynomial.smul_eq_C_mul, smul_smul, mul_comm ((n + 1 : ℕ) : K)]
    have hB_h : ∀ n : ℕ, B_centered K a ha1 ((MvPolynomial.X ⟨0, by omega⟩) ^ n) =
        (n : K) • (MvPolynomial.X ⟨0, by omega⟩) ^ (n - 1) := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [Derivation.leibniz_pow, B_centered_eq_pderiv, MvPolynomial.pderiv_X_self,
          Nat.add_sub_cancel, smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul K]
    simp only [Derivation.map_smul, hA_h, hB_h, smul_smul] at hx3_Δ''
    have hcoef_sum : (κ * (-3 * ((2 * a : ℕ) : K) * (-3 * ((2 * a - 1 : ℕ) : K))) +
        3 * (κ * (-3 * ((2 * a : ℕ) : K) * ((2 * a - 1 : ℕ) : K))) +
        2 * (κ * (((2 * a : ℕ) : K) * ((2 * a - 1 : ℕ) : K)))) •
        (MvPolynomial.X (⟨0, by omega⟩ : Fin a) : MvPolynomial (Fin a) K) ^ (2 * a - 1 - 1) =
          0 := by
      simpa only [add_smul, mul_assoc] using hx3_Δ''
    have hpow_ne : (MvPolynomial.X (⟨0, by omega⟩ : Fin a) : MvPolynomial (Fin a) K) ^
        (2 * a - 1 - 1) ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero _)
    have hscal : κ * (-3 * ((2 * a : ℕ) : K) * (-3 * ((2 * a - 1 : ℕ) : K))) +
        3 * (κ * (-3 * ((2 * a : ℕ) : K) * ((2 * a - 1 : ℕ) : K))) +
        2 * (κ * (((2 * a : ℕ) : K) * ((2 * a - 1 : ℕ) : K))) = 0 :=
      (smul_eq_zero.mp hcoef_sum).resolve_right hpow_ne
    have hfac : κ * (2 * ((2 * a : ℕ) : K) * ((2 * a - 1 : ℕ) : K)) = 0 := by
      linear_combination hscal
    have hne : (2 : K) * ((2 * a : ℕ) : K) * ((2 * a - 1 : ℕ) : K) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
      · exact Nat.cast_ne_zero.mpr (by omega)
      · exact Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hfac).resolve_right hne
  -- Therefore `Δ'' = 0`, i.e., `Δ' = β • ya_c^2`!
  have hΔ'_eq : Δ' = β • ya_c ^ 2 := by
    have h0 : Δ'' = 0 := by rw [hΔ''_eq, hκ0, zero_smul]
    exact sub_eq_zero.mp h0
  -- Step 8: Show `β = 0` from `K_op (β • ya_c^2) = -s • (C X)^(2a+1)`!
  have hβ0 : β = 0 := by
    obtain ⟨j, n, hjpos, hne⟩ := K_op_ya_sq_has_nonzero_c_coeff K ha
    have hK_eq : β • K_op K ha1 (ya_c ^ 2) = -s • (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
      rw [← hK_lin_smul, ← hΔ'_eq, hKΔ']
    have hx_eq := congrArg (fun f => (xCoeff K n f).coeff (Finsupp.single j 1)) hK_eq
    have hsm : ∀ (c : K) (f : MvPolynomial (Fin a) K[X]),
        xCoeff K n (c • f) = c • xCoeff K n f := fun c f => by
      ext m
      rw [coeff_xCoeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, coeff_xCoeff,
        Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, smul_eq_mul]
    rw [hsm, hsm, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul,
      xCoeff_C_X_pow] at hx_eq
    have h1_zero : (if n = 2 * a + 1 then (1 : MvPolynomial (Fin a) K) else 0).coeff
        (Finsupp.single j 1) = 0 := by
      split_ifs
      · rw [MvPolynomial.coeff_one, ite_eq_right]
        intro h; have := congrArg (fun f : Fin a →₀ ℕ => f j) h; simp at this
      · simp
    rw [h1_zero, mul_zero] at hx_eq
    exact (mul_eq_zero.mp hx_eq).resolve_right hne
  -- Step 9: Therefore `Δ' = 0`, so `0 = K_op Δ' = -s • (C X)^(2a+1)`, forcing `s = 0` and `Δ = 0`!
  have hΔ'_zero : Δ' = 0 := by rw [hΔ'_eq, hβ0, zero_smul]
  have hs0 : s = 0 := by
    have hK0 : K_op K ha1 (0 : MvPolynomial (Fin a) K) = 0 := by
      have := hK_lin_smul 0 (0 : MvPolynomial (Fin a) K)
      simpa using this
    rw [hΔ'_zero, hK0] at hKΔ'
    have h1 := congrArg (fun f => (xCoeff K (2 * a + 1) f).coeff 0) hKΔ'
    have hsm : xCoeff K (2 * a + 1) (-s • (MvPolynomial.C Polynomial.X :
        MvPolynomial (Fin a) K[X]) ^ (2 * a + 1)) =
        (-s) • xCoeff K (2 * a + 1) ((MvPolynomial.C Polynomial.X) ^ (2 * a + 1)) := by
      ext m
      rw [coeff_xCoeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, coeff_xCoeff,
        Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, smul_eq_mul]
    rw [xCoeff_zero, AddMonoidAlgebra.coeff_zero, hsm, xCoeff_C_X_pow, ite_eq_left rfl,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_one, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
    exact neg_eq_zero.mp h1.symm
  have hΔ_zero : Δ = 0 := by
    have h1 : Δ - s • H_sol K a ha1 = 0 := hΔ'_zero
    rw [hs0, zero_smul, sub_zero] at h1
    exact h1
  -- Step 10: Injectivity of `A_centered` and `B_centered` on `potentialSpace` gives `Φ = Phi_sol`
  -- and `Ψ = Psi_sol`!
  have hΦ0_mem : Φ0 ∈ potentialSpace K a ha :=
    Submodule.sub_mem _ hΦ (Phi_sol_mem_potentialSpace K ha)
  have hΨ0_mem : Ψ0 ∈ potentialSpace K a ha :=
    Submodule.sub_mem _ hΨ (Psi_sol_mem_potentialSpace K ha)
  have hΦ0_zero : Φ0 = 0 :=
    A_centered_injective_on_potentialSpace K ha hΦ0_mem (by rw [hAΦ0, hΔ_zero, neg_zero])
  have hΨ0_zero : Ψ0 = 0 :=
    B_centered_injective_on_potentialSpace K ha hΨ0_mem (by rw [hBΨ0, hΔ_zero])
  exact ⟨sub_eq_zero.mp hΦ0_zero, sub_eq_zero.mp hΨ0_zero⟩

/-- **Lemma 4.3** (`lem:transgression` of `arXiv:2609.18692`, existence and uniqueness):
over any field `K` of characteristic `0` and any `a ≥ 2`, there exists a **unique** pair
`(Φ, Ψ) ∈ potentialSpace K a ha × potentialSpace K a ha` such that
`T_map K ha1 Φ Ψ = (MvPolynomial.C Polynomial.X) ^ (2 * a + 1)`. -/
theorem transgression_exists_unique {a : ℕ} (ha : 2 ≤ a) :
    ∃! p : MvPolynomial (Fin a) K × MvPolynomial (Fin a) K,
      p.1 ∈ potentialSpace K a ha ∧ p.2 ∈ potentialSpace K a ha ∧
      T_map K (by omega) p.1 p.2 = (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
  refine ⟨(Phi_sol K a (by omega), Psi_sol K a (by omega)),
    ⟨Phi_sol_mem_potentialSpace K ha, Psi_sol_mem_potentialSpace K ha, T_map_sol K ha⟩, ?_⟩
  rintro ⟨Φ, Ψ⟩ ⟨hΦ, hΨ, hT⟩
  obtain ⟨h1, h2⟩ := transgression_unique K ha hΦ hΨ hT
  exact Prod.ext h1 h2


end TransgressionUnique

end Papers.arxiv_2609_18692
