module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24077.ConjecturesAndSplit
public import Papers.arxiv_2604_24077.PerronEstimates

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Asymptotic Gap Theorem, Gregory Weak-Bound Refutation, and Liu–Ning Disproof

This module formalizes the main asymptotic consequences of Chen–Li–Li–Liu–Ning
(`arXiv:2604.24077`, §1.1, §4.2 Remark, and §4.3) under standard Lean axioms:

1. **Main exponential gap theorem (`thm-main`, §4.3)**: `theorem_main_const` and `theorem_main`
   specialize `theorem_main_2_path` to `barbellPathGraph m t k` with `r := n - k`, `ε := r % 2`,
   `m := (r - ε) / 4`, and `t := r - 2 * m` for `n ≥ 240 * k + 1000`, proving
   `1 / 2 - G.perronMass S ≤ Real.exp (-(1 / 5) * n * Real.log n)`.
2. **Weak-bound refutation of Gregory's conjecture (§4.2 Remark)**:
   `barbellGraph_weak_gap_lt_gregory_bound` and `proposition_weak_refutes_gregory` deduce an
   independent refutation of `gregoryConjectureNumeric` from `proposition_weak_path` on
   `barbellGraph 2500 2 3`.
3. **No universal polynomial lower bound & Liu–Ning disproof (§1.1 Corollary, `conj-LN`)**:
   `corollary_no_polynomial_lower_bound`, `corollary_no_polynomial_lower_bound_all_k`, and
   `not_liuNingConjecture` rule out any universal polynomial gap lower bound `C * k ^ α / n ^ β`
   with `C, α, β > 0` and in particular refute the modified Liu–Ning conjecture (`k ^ 5 / n ^ 3`).
-/

public section

namespace Papers.arxiv_2604_24077

open SimpleGraph

/-! ### 1. Main Exponential Gap Theorem -/

section MainTheorem

private lemma barbellPathGraph_exists_fin {m t k n : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (hm : 2 * k ≤ m) (hn : 2 * m + t + k = n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (S : Set (Fin n)),
      G.Connected ∧ G.chromaticNumber = k ∧ G.IsIndepSet S ∧
        1 / 2 - G.perronMass S < 30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 3)) := by
  classical
  let G0 := barbellPathGraph m t k
  let S0 := barbellIndepSet m t k
  have hconn0 : G0.Connected :=
    barbellPathGraph_connected (m := m) (t := t) (k := k) (by omega) (by omega) (by omega)
  have hchi0 : G0.chromaticNumber = k := barbellPathGraph_chromaticNumber_eq hk
  have hind0 : G0.IsIndepSet S0 := barbellIndepSet_isIndepSet m t k
  have hgap0 : 1 / 2 - G0.perronMass S0 < 30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 3)) :=
    theorem_main_2_path hk ht hm
  let e : BarbellVert m t k ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [card_barbellVert]; exact hn)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ G0.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ G0.ne_of_adj h rfl⟩ }
  let d : DecidableRel G.Adj := Classical.decRel G.Adj
  let iso : G0 ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [G] }
  let S : Set (Fin n) := iso '' S0
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := Connected.mk fun u v ↦ by
    obtain ⟨w⟩ := hconn0 (e.symm u) (e.symm v)
    exact ⟨by simpa [iso] using w.map iso.toHom⟩
  have hchi : G.chromaticNumber = k := by
    have h1 : G0.chromaticNumber ≤ G.chromaticNumber := chromaticNumber_mono_of_hom iso.toHom
    have h2 : G.chromaticNumber ≤ G0.chromaticNumber :=
      chromaticNumber_mono_of_hom iso.symm.toHom
    exact (le_antisymm h2 h1).trans hchi0
  have hind : G.IsIndepSet S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
    exact hind0 hu hv (fun h ↦ huv (congrArg iso h)) (iso.map_rel_iff.mp hadj)
  have hmass : G.perronMass S = G0.perronMass S0 :=
    Connected.Iso.perronMass_image hconn0 iso S0
  refine ⟨G, d, S, hconn, hchi, hind, ?_⟩
  rwa [hmass]

/-- Explicit-constant exponential gap upper bound: for every `k ≥ 3` and every
`n ≥ 240 * k + 1000`, there exist a connected graph `G` on `Fin n` with `G.chromaticNumber = k`
and an independent set `S` satisfying `1 / 2 - G.perronMass S ≤ exp (-(1 / 5) * n * log n)`. -/
theorem theorem_main_const {k n : ℕ} (hk : 3 ≤ k) (hn : 240 * k + 1000 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (S : Set (Fin n)),
      G.Connected ∧ G.chromaticNumber = k ∧ G.IsIndepSet S ∧
        1 / 2 - G.perronMass S ≤ Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log n) := by
  let r : ℕ := n - k
  let ε : ℕ := r % 2
  let m : ℕ := (r - ε) / 4
  let t : ℕ := r - 2 * m
  have hε_le : ε ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt r (by decide))
  have hr_eq : r + k = n := Nat.sub_add_cancel (by omega)
  have h4m_le : 4 * m ≤ r := by
    have := Nat.mul_div_le (r - ε) 4
    omega
  have hr_le : r ≤ 4 * m + 4 := by
    have := Nat.div_add_mod (r - ε) 4
    have hmod : (r - ε) % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  have hcard : 2 * m + t + k = n := by omega
  have hm_ge_30k1 : 30 * k + 1 ≤ m :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)
  have hm_ge_2k : 2 * k ≤ m := by omega
  have ht_ge_2 : 2 ≤ t := by omega
  have hn_le_8m1 : n ≤ 8 * (m - 1) := by omega
  have hm1_ge_8 : 8 ≤ m - 1 := by omega
  have hn_le_sq : n ≤ (m - 1) ^ 2 := by
    calc n ≤ 8 * (m - 1) := hn_le_8m1
      _ ≤ (m - 1) * (m - 1) := Nat.mul_le_mul_right (m - 1) hm1_ge_8
      _ = (m - 1) ^ 2 := (sq (m - 1)).symm
  let q : ℕ := n / 4
  have hq_ge : 3 ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)
  have h2q_le : 2 * q ≤ 2 * t + 2 := by
    have h4q : 4 * q ≤ n := Nat.mul_div_le n 4
    omega
  have hn_le_5q : n ≤ 5 * q := by
    have := Nat.div_add_mod n 4
    have hmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  obtain ⟨G, d, S, hconn, hchi, hind, hgap⟩ :=
    barbellPathGraph_exists_fin hk ht_ge_2 hm_ge_2k hcard
  refine ⟨G, d, S, hconn, hchi, hind, hgap.le.trans ?_⟩
  have hm_ge_2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hm1_ge_1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h30k_le : 30 * (k : ℝ) ≤ (m : ℝ) - 1 := by
    have h : 30 * (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge_30k1
    linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hn_le_sq_real : (n : ℝ) ≤ ((m : ℝ) - 1) ^ 2 := by
    have h : (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn_le_sq
    rwa [hm1_cast] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hq_ge_real : (n : ℝ) / 5 ≤ (q : ℝ) := by
    have h : (n : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast hn_le_5q
    linarith
  have hstep1 :
      30 * (k : ℝ) / ((m - 1 : ℝ) ^ (2 * t + 3)) ≤ 1 / ((m - 1 : ℝ) ^ (2 * t + 2)) := by
    rw [show 2 * t + 3 = (2 * t + 2) + 1 by ring, pow_succ]
    have hpow_pos : 0 < ((m : ℝ) - 1) ^ (2 * t + 2) := pow_pos hm1_pos _
    rw [div_le_div_iff₀ (mul_pos hpow_pos hm1_pos) hpow_pos]
    nlinarith
  have hstep2 : 1 / ((m - 1 : ℝ) ^ (2 * t + 2)) ≤ 1 / (n : ℝ) ^ q := by
    have hpow_n_le : (n : ℝ) ^ q ≤ ((m : ℝ) - 1) ^ (2 * t + 2) :=
      calc (n : ℝ) ^ q
          ≤ (((m : ℝ) - 1) ^ 2) ^ q := pow_le_pow_left₀ hn_pos.le hn_le_sq_real q
        _ = ((m : ℝ) - 1) ^ (2 * q) := by rw [← pow_mul]
        _ ≤ ((m : ℝ) - 1) ^ (2 * t + 2) := pow_le_pow_right₀ hm1_ge_1 h2q_le
    exact one_div_le_one_div_of_le (pow_pos hn_pos q) hpow_n_le
  have hexp_eq : 1 / (n : ℝ) ^ q = Real.exp (-(q : ℝ) * Real.log n) := by
    rw [show -(q : ℝ) * Real.log (n : ℝ) = -((q : ℝ) * Real.log (n : ℝ)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  have hstep3 :
      Real.exp (-(q : ℝ) * Real.log n) ≤ Real.exp (-(1 / 5 : ℝ) * (n : ℝ) * Real.log n) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  exact hstep1.trans (hstep2.trans (hexp_eq ▸ hstep3))

/-- Main exponential gap theorem: for every integer `k ≥ 3` and all sufficiently large `n`, there
exist a connected graph `G` on `Fin n` with `G.chromaticNumber = k` and an independent set `S`
such that `1 / 2 - G.perronMass S ≤ exp (-c * n * log n)` for a constant `c > 0`. -/
theorem theorem_main :
    ∀ k : ℕ, 3 ≤ k →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (S : Set (Fin n)),
          G.Connected ∧ G.chromaticNumber = k ∧ G.IsIndepSet S ∧
            1 / 2 - G.perronMass S ≤ Real.exp (-c * (n : ℝ) * Real.log n) :=
  fun k hk ↦ ⟨1 / 5, by norm_num, 240 * k + 1000, fun _ hn ↦ theorem_main_const hk hn⟩

end MainTheorem

/-! ### 2. Independent Refutation of Gregory's Conjecture from the Weak Bound -/

section WeakBoundGregoryRefutation

/-- For `m ≥ 2500`, the weak bound `proposition_weak_path` on `barbellGraph m 2 3` yields
`1 / 2 - G.perronMass S < 6 / m < 1 / (2 * √(8 * n - 15))` where `n = 2 * m + 7` is the order of
`barbellGraph m 2 3`. -/
theorem barbellGraph_weak_gap_lt_gregory_bound {m : ℕ} (hm : 2500 ≤ m) :
    1 / 2 - (barbellGraph m 2 3).perronMass (barbellIndepSet m (2 * 2) 3) <
      ((3 : ℝ) - 2) / (2 * Real.sqrt (((3 : ℝ) - 2) ^ 2 +
        4 * ((3 : ℝ) - 1) * ((Fintype.card (BarbellVert m (2 * 2) 3) : ℝ) - 3 + 1))) := by
  have hweak :
      1 / 2 - (barbellGraph m 2 3).perronMass (barbellIndepSet m (2 * 2) 3) < 6 / (m : ℝ) :=
    proposition_weak_path (m := m) (t := 2 * 2) (k := 3) (le_refl 3) (by omega) (by omega)
  have hcard : (Fintype.card (BarbellVert m (2 * 2) 3) : ℝ) = 2 * (m : ℝ) + 7 := by
    rw [card_barbellVert]
    push_cast
    ring
  have hm_real : (2500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hrad_eq :
      ((3 : ℝ) - 2) ^ 2 + 4 * ((3 : ℝ) - 1) * ((2 * (m : ℝ) + 7) - 3 + 1) =
        16 * (m : ℝ) + 41 := by
    ring
  have hrad_pos : 0 < 16 * (m : ℝ) + 41 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (16 * (m : ℝ) + 41) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_lt : 12 * Real.sqrt (16 * (m : ℝ) + 41) < (m : ℝ) := by
    have hsq : 144 * (16 * (m : ℝ) + 41) < (m : ℝ) ^ 2 := by nlinarith
    have h1 : Real.sqrt (16 * (m : ℝ) + 41) < (m : ℝ) / 12 := by
      refine (Real.sqrt_lt' (by linarith)).mpr ?_
      linarith
    linarith
  have hbound : 6 / (m : ℝ) < 1 / (2 * Real.sqrt (16 * (m : ℝ) + 41)) := by
    rw [div_lt_div_iff₀ hm_pos (by positivity)]
    linarith
  rw [hcard, hrad_eq, show (3 : ℝ) - 2 = 1 by norm_num]
  exact hweak.trans hbound

/-- Independent refutation of Gregory's numerical conjecture `gregoryConjectureNumeric` deduced
from the weak bound `proposition_weak_path` on `barbellGraph 2500 2 3`. -/
theorem proposition_weak_refutes_gregory.{u} : ¬ gregoryConjectureNumeric.{u} := by
  classical
  intro hgre
  rw [gregoryConjectureNumeric_iff] at hgre
  let G0 := barbellGraph 2500 2 3
  let S0 := barbellIndepSet 2500 (2 * 2) 3
  let G : SimpleGraph (ULift.{u} (BarbellVert 2500 (2 * 2) 3)) := G0.comap ULift.down
  let e : G0 ≃g G :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  have : Nonempty (ULift.{u} (BarbellVert 2500 (2 * 2) 3)) := ⟨⟨.sa ⟨0, by decide⟩⟩⟩
  have hconn0 : G0.Connected :=
    barbellPathGraph_connected (m := 2500) (t := 2 * 2) (k := 3) (by omega) (by omega) (by omega)
  have hconn : G.Connected := Connected.mk fun x y ↦ by
    obtain ⟨w⟩ := hconn0 x.down y.down
    exact ⟨w.map e.toHom⟩
  have hch0 : G0.chromaticNumber = 3 :=
    barbellPathGraph_chromaticNumber_eq (m := 2500) (t := 2 * 2) (k := 3) (le_refl 3)
  have hch : G.chromaticNumber = 3 := (chromaticNumber_congr e.symm).trans hch0
  let S : Set (ULift.{u} (BarbellVert 2500 (2 * 2) 3)) := e '' S0
  have hS_indep : G.IsIndepSet S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact barbellIndepSet_isIndepSet 2500 (2 * 2) 3 ha hb
      (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hbound := hgre G hconn 3 (le_refl 3) hch S hS_indep
  have hmass : G.perronMass S = G0.perronMass S0 := Connected.Iso.perronMass_image hconn0 e S0
  have hcard :
      Fintype.card (ULift.{u} (BarbellVert 2500 (2 * 2) 3)) =
        Fintype.card (BarbellVert 2500 (2 * 2) 3) := by
    simp
  rw [hmass, hcard] at hbound
  have hlt := barbellGraph_weak_gap_lt_gregory_bound (m := 2500) (le_refl 2500)
  linarith

end WeakBoundGregoryRefutation

/-! ### 3. No Universal Polynomial Lower Bound & Refutation of Liu–Ning Conjecture -/

section PolynomialLowerBoundAndLiuNing

/-- Nonexistence of a universal polynomial lower bound for `k ≥ 3`: there do not exist positive
real numbers `C, α, β > 0` such that `C * k ^ α / n ^ β ≤ 1 / 2 - G.perronMass S` holds for all
connected finite graphs `G` of order `n` and chromatic number `k ≥ 3` and all independent sets
`S`. -/
theorem corollary_no_polynomial_lower_bound.{u} :
    ¬ ∃ C α β : ℝ, 0 < C ∧ 0 < α ∧ 0 < β ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
          ∀ S : Set V, G.IsIndepSet S →
            C * (k : ℝ) ^ α / (Fintype.card V : ℝ) ^ β ≤ 1 / 2 - G.perronMass S := by
  classical
  rintro ⟨C, α, β, hC, _, _, hbound⟩
  obtain ⟨c, hc, N, hN⟩ := theorem_main 3 (le_refl 3)
  have hA_pos : 0 < C * (3 : ℝ) ^ α := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) α)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((β + 1) / c)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / (C * (3 : ℝ) ^ α))
  let n : ℕ := max (max N 2) (max n₁ n₂)
  have hn_N : N ≤ n := le_trans (le_max_left N 2) (le_max_left _ _)
  have hn_2 : 2 ≤ n := le_trans (le_max_right N 2) (le_max_left _ _)
  have hn_1 : n₁ ≤ n := le_trans (le_max_left n₁ n₂) (le_max_right _ _)
  have hn_2' : n₂ ≤ n := le_trans (le_max_right n₁ n₂) (le_max_right _ _)
  obtain ⟨G0, _, S0, hconn0, hchi0, hind0, hgap0⟩ := hN n hn_N
  let G : SimpleGraph (ULift.{u} (Fin n)) := G0.comap ULift.down
  let e : G0 ≃g G :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  have : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0, by omega⟩⟩⟩
  have hconn : G.Connected := Connected.mk fun x y ↦ by
    obtain ⟨w⟩ := hconn0 x.down y.down
    exact ⟨w.map e.toHom⟩
  have hchi : G.chromaticNumber = 3 := (chromaticNumber_congr e.symm).trans hchi0
  let S : Set (ULift.{u} (Fin n)) := e '' S0
  have hS_indep : G.IsIndepSet S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hind0 ha hb (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hpoly := hbound G hconn 3 (le_refl 3) hchi S hS_indep
  have hmass : G.perronMass S = G0.perronMass S0 := Connected.Iso.perronMass_image hconn0 e S0
  have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
  rw [hmass, hcard] at hpoly
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hcn_ge : β + 1 ≤ c * (n : ℝ) := by
    have hn1_le : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
    have hlt : (β + 1) / c < (n : ℝ) := lt_of_lt_of_le hn₁ hn1_le
    linarith [(div_lt_iff₀ hc).mp hlt]
  have hinv_lt : 1 / (n : ℝ) < C * (3 : ℝ) ^ α := by
    have hn2_le : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2'
    have hlt : 1 / (C * (3 : ℝ) ^ α) < (n : ℝ) := lt_of_lt_of_le hn₂ hn2_le
    exact (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hA_pos).mp hlt])
  have hexp_le :
      Real.exp (-c * (n : ℝ) * Real.log n) ≤ Real.exp (-(β + 1) * Real.log n) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hexp_rpow :
      Real.exp (-(β + 1) * Real.log n) = (1 / (n : ℝ)) / (n : ℝ) ^ β := by
    rw [show -(β + 1) * Real.log (n : ℝ) = Real.log (n : ℝ) * (-(β + 1)) by ring,
      ← Real.rpow_def_of_pos hn_pos, show -(β + 1) = (-1 : ℝ) + (-β) by ring,
      Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le, Real.rpow_one,
      Real.rpow_neg hn_pos.le, one_div, div_eq_mul_inv]
  have hrpow_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hgap_lt : 1 / 2 - G0.perronMass S0 < C * (3 : ℝ) ^ α / (n : ℝ) ^ β :=
    calc 1 / 2 - G0.perronMass S0
        ≤ Real.exp (-c * (n : ℝ) * Real.log n) := hgap0
      _ ≤ Real.exp (-(β + 1) * Real.log n) := hexp_le
      _ = (1 / (n : ℝ)) / (n : ℝ) ^ β := hexp_rpow
      _ < (C * (3 : ℝ) ^ α) / (n : ℝ) ^ β := div_lt_div_of_pos_right hinv_lt hrpow_pos
  linarith

/-- Nonexistence of a universal polynomial lower bound across all chromatic numbers: there do not
exist `C, α, β > 0` such that `C * k ^ α / n ^ β ≤ 1 / 2 - G.perronMass S` holds for all
connected finite graphs `G` of order `n` and chromatic number `k` and all independent sets `S`. -/
theorem corollary_no_polynomial_lower_bound_all_k.{u} :
    ¬ ∃ C α β : ℝ, 0 < C ∧ 0 < α ∧ 0 < β ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ k : ℕ, G.chromaticNumber = k →
          ∀ S : Set V, G.IsIndepSet S →
            C * (k : ℝ) ^ α / (Fintype.card V : ℝ) ^ β ≤ 1 / 2 - G.perronMass S := by
  rintro ⟨C, α, β, hC, hα, hβ, hbound⟩
  exact corollary_no_polynomial_lower_bound.{u}
    ⟨C, α, β, hC, hα, hβ, fun {V} _ G _ hG k _ hchi S hS ↦ hbound G hG k hchi S hS⟩

/-- Refutation of the modified polynomial-gap conjecture `liuNingConjecture`. -/
theorem not_liuNingConjecture.{u} : ¬ liuNingConjecture.{u} := by
  rw [liuNingConjecture_iff]
  rintro ⟨c, hc, hbound⟩
  refine corollary_no_polynomial_lower_bound.{u} ⟨c, 5, 3, hc, by norm_num, by norm_num, ?_⟩
  intro V _ G _ hG k hk hchi S hS
  have h := hbound G hG k hk hchi S hS
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  exact h

end PolynomialLowerBoundAndLiuNing

end Papers.arxiv_2604_24077
