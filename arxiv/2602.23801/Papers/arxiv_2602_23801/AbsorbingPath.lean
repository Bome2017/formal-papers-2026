module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPathSplice
import PaperLib.Combinatorics.HypergraphRegularity.DisjointTupleSample
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_23801.AbsorbingTuple

/-!
# Absorbing Path Construction in Dirac Graphs

Chain-splicing helpers, parameter scale bounds, and the absorbing path lemma for Section 2.2 of
`arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions* by
Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Absorbing path existence**: `Papers.arxiv_2602_23801.exists_absorbing_path`.

## Source correspondence

- Section 2.2: `exists_absorbing_path`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph Finset

/-! ### 1. Absorbing-Chain Splicing and Scale Bounds -/

section AbsorbingPathHelpers

private lemma chain_slot_walks {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (A_tup : Fin r → Fin 4 → V) (z : Fin (r - 1) → V) (hz_inj : Function.Injective z)
    (hz_adj : ∀ t : Fin (r - 1), G.Adj (A_tup ⟨t.val, by omega⟩ 3) (z t) ∧
      G.Adj (z t) (A_tup ⟨t.val + 1, by omega⟩ 0))
    (P : ∀ j : Fin r, G.Walk (A_tup j 0) (A_tup j 3))
    (hP_path : ∀ j : Fin r, (P j).IsPath)
    (hP_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      Disjoint {x | x ∈ (P j₁).support} {x | x ∈ (P j₂).support})
    (hz_disj : ∀ (t : Fin (r - 1)) (j : Fin r), z t ∉ (P j).support) :
    ∃ W : G.Walk (A_tup ⟨0, by omega⟩ 0) (A_tup ⟨r - 1, by omega⟩ 3),
      W.IsPath ∧
      {x : V | x ∈ W.support} =
        (⋃ j : Fin r, {x | x ∈ (P j).support}) ∪ Set.range z := by
  suffices hrec : ∀ (k : ℕ) (hk : k < r),
      ∃ W : G.Walk (A_tup ⟨0, by omega⟩ 0) (A_tup ⟨k, hk⟩ 3),
        W.IsPath ∧ ∀ x : V, x ∈ W.support ↔
          (∃ j : Fin r, j.val ≤ k ∧ x ∈ (P j).support) ∨
            (∃ t : Fin (r - 1), t.val < k ∧ x = z t) by
    obtain ⟨W, hW_path, hW_supp⟩ := hrec (r - 1) (by omega)
    refine ⟨W, hW_path, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, hW_supp, Set.mem_union, Set.mem_iUnion, Set.mem_range]
    exact ⟨fun h ↦ h.elim (fun ⟨j, _, hj⟩ ↦ .inl ⟨j, hj⟩) (fun ⟨t, _, ht⟩ ↦ .inr ⟨t, ht.symm⟩),
      fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ .inl ⟨j, by omega, hj⟩)
        (fun ⟨t, ht⟩ ↦ .inr ⟨t, by omega, ht.symm⟩)⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨P ⟨0, hk⟩, hP_path ⟨0, hk⟩, fun x ↦ ⟨fun hx ↦ .inl ⟨⟨0, hk⟩, le_rfl, hx⟩, ?_⟩⟩
    rintro (⟨j, hj0, hx⟩ | ⟨t, ht0, -⟩)
    · have hjEq : j = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hj0)
      exact hjEq ▸ hx
    · omega
  | succ k ih =>
    obtain ⟨Wk, hWk_path, hWk_supp⟩ := ih (Nat.lt_of_succ_lt hk)
    let t₀ : Fin (r - 1) := ⟨k, by omega⟩
    let j₁ : Fin r := ⟨k + 1, hk⟩
    let step : G.Walk (A_tup ⟨k, Nat.lt_of_succ_lt hk⟩ 3) (A_tup j₁ 3) :=
      Walk.cons (hz_adj t₀).1 (Walk.cons (hz_adj t₀).2 (P j₁))
    have hTail : step.support.tail = z t₀ :: (P j₁).support := rfl
    refine ⟨Wk.append step, (Walk.isPath_def _).mpr ?_, fun x ↦ ?_⟩
    · rw [Walk.support_append, hTail, List.nodup_append]
      refine ⟨hWk_path.support_nodup,
        List.nodup_cons.mpr ⟨hz_disj t₀ j₁, (hP_path j₁).support_nodup⟩,
        fun x hxW y hyS hxy ↦ ?_⟩
      subst hxy
      rw [hWk_supp] at hxW
      rw [List.mem_cons] at hyS
      rcases hyS with rfl | hyP
      · rcases hxW with ⟨j, _, hj⟩ | ⟨t, ht, hEq⟩
        · exact hz_disj t₀ j hj
        · have : t.val = k := congrArg Fin.val (hz_inj hEq.symm)
          omega
      · rcases hxW with ⟨j, hjk, hj⟩ | ⟨t, _, rfl⟩
        · have hjne : j ≠ j₁ := fun hEq ↦ by have : j.val = k + 1 := congrArg Fin.val hEq; omega
          exact Set.disjoint_left.mp (hP_disj j j₁ hjne) hj hyP
        · exact hz_disj t j₁ hyP
    · rw [Walk.support_append, hTail, List.mem_append, List.mem_cons, hWk_supp]
      constructor
      · rintro ((⟨j, hjk, hx⟩ | ⟨t, htk, rfl⟩) | rfl | hx1)
        · exact .inl ⟨j, Nat.le_succ_of_le hjk, hx⟩
        · exact .inr ⟨t, Nat.lt_succ_of_lt htk, rfl⟩
        · exact .inr ⟨t₀, Nat.lt_succ_self k, rfl⟩
        · exact .inl ⟨j₁, le_rfl, hx1⟩
      · rintro (⟨j, hjle, hx⟩ | ⟨t, htlt, rfl⟩)
        · rcases Nat.lt_or_eq_of_le hjle with hjlt | hjeq
          · exact .inl (.inl ⟨j, Nat.lt_succ_iff.mp hjlt, hx⟩)
          · have hjEq : j = j₁ := Fin.ext hjeq
            exact .inr (.inr (hjEq ▸ hx))
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp htlt) with htk | hteq
          · exact .inl (.inr ⟨t, htk, rfl⟩)
          · have htEq : t = t₀ := Fin.ext hteq
            exact .inr (.inl (congrArg z htEq))

private lemma nat_mul_exp_neg_two_log_lt_half {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * Real.exp (- 2 * Real.log (n : ℝ)) < 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) * (n : ℝ) := by
    rw [two_mul, Real.exp_add, Real.exp_log hn_pos]
  rw [show - 2 * Real.log (n : ℝ) = - (2 * Real.log (n : ℝ)) by ring, Real.exp_neg, hexp,
    ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

private lemma splice_absorbing_chain {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (A_tup : Fin r → Fin 4 → V)
    (hA_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      Disjoint (Set.range (A_tup j₁)) (Set.range (A_tup j₂)))
    (z : Fin (r - 1) → V) (hz_inj : Function.Injective z)
    (hz_disjA : ∀ (t : Fin (r - 1)) (j : Fin r) (i : Fin 4), z t ≠ A_tup j i)
    (hz_adj : ∀ t : Fin (r - 1), G.Adj (A_tup ⟨t.val, by omega⟩ 3) (z t) ∧
      G.Adj (z t) (A_tup ⟨t.val + 1, by omega⟩ 0))
    (P₀ : ∀ j : Fin r, G.Walk (A_tup j 0) (A_tup j 3))
    (hP₀_spec : ∀ j : Fin r, (P₀ j).IsPath ∧
      {x : V | x ∈ (P₀ j).support} = Set.range (A_tup j))
    {A : G.Walk (A_tup ⟨0, by omega⟩ 0) (A_tup ⟨r - 1, by omega⟩ 3)}
    (hA_supp_eq : {x : V | x ∈ A.support} =
      (⋃ j : Fin r, Set.range (A_tup j)) ∪ Set.range z)
    {U : Set V} (U_fin : Finset V) (hU_mem : ∀ x : V, x ∈ U_fin ↔ x ∈ U)
    (hU_compl : U ⊆ {x : V | x ∈ A.support}ᶜ)
    (φ : U_fin → Fin r) (hφ_inj : Function.Injective φ)
    (hφ_abs : ∀ u : U_fin, IsAbsorberTuple G u.1 (A_tup (φ u))) :
    ∃ A_U : G.Walk (A_tup ⟨0, by omega⟩ 0) (A_tup ⟨r - 1, by omega⟩ 3),
      A_U.IsPath ∧ {x : V | x ∈ A_U.support} = {x : V | x ∈ A.support} ∪ U := by
  classical
  let P_U (j : Fin r) : G.Walk (A_tup j 0) (A_tup j 3) :=
    if h : ∃ u : U_fin, φ u = j then absorbedWalk (h.choose_spec ▸ hφ_abs h.choose)
    else P₀ j
  have hPU_spec (j : Fin r) : (P_U j).IsPath ∧
      {x : V | x ∈ (P_U j).support} =
        Set.range (A_tup j) ∪ {x : V | ∃ u : U_fin, φ u = j ∧ u.1 = x} := by
    dsimp [P_U]; split_ifs with h
    · obtain ⟨hp, hs⟩ := absorbedWalk_spec (h.choose_spec ▸ hφ_abs h.choose)
      refine ⟨hp, hs.trans ?_⟩
      congr 1; ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ ⟨h.choose, h.choose_spec, hx.symm⟩,
        fun ⟨u, hu, hux⟩ ↦ hux.symm.trans
          (congrArg Subtype.val (hφ_inj (hu.trans h.choose_spec.symm)))⟩
    · refine ⟨(hP₀_spec j).1, (hP₀_spec j).2.trans ?_⟩
      symm; rw [Set.union_eq_left]
      rintro x ⟨u, hu, _⟩; exact absurd ⟨u, hu⟩ h
  have hU_notA : ∀ u : U_fin, u.1 ∉ {x : V | x ∈ A.support} := fun u ↦
    hU_compl ((hU_mem u.1).mp u.2)
  obtain ⟨A_U, hAU_path, hAU_supp⟩ := chain_slot_walks hr A_tup z hz_inj hz_adj P_U
    (fun j ↦ (hPU_spec j).1)
    (fun j₁ j₂ hj ↦ by
      rw [(hPU_spec j₁).2, (hPU_spec j₂).2, Set.disjoint_left]
      rintro x (hx₁ | ⟨u₁, hu₁, rfl⟩) (hx₂ | ⟨u₂, hu₂, hEq⟩)
      · exact Set.disjoint_left.mp (hA_disj j₁ j₂ hj) hx₁ hx₂
      · exact hU_notA u₂ (hA_supp_eq ▸ .inl (Set.mem_iUnion.mpr ⟨j₁, hEq ▸ hx₁⟩))
      · exact hU_notA u₁ (hA_supp_eq ▸ .inl (Set.mem_iUnion.mpr ⟨j₂, hx₂⟩))
      · exact hj (hu₁.symm.trans ((congrArg φ (Subtype.ext hEq.symm)).trans hu₂)))
    (fun t j hmem ↦ by
      have hmem' : z t ∈ {x : V | x ∈ (P_U j).support} := hmem
      rw [(hPU_spec j).2] at hmem'
      rcases hmem' with ⟨i, hi⟩ | ⟨u, _, hu⟩
      · exact hz_disjA t j i hi.symm
      · exact hU_notA u (hA_supp_eq ▸ .inr ⟨t, hu.symm⟩))
  refine ⟨A_U, hAU_path, ?_⟩
  rw [hAU_supp, hA_supp_eq]
  ext x
  have hMemPU : ∀ j : Fin r, x ∈ (P_U j).support ↔
      (∃ i : Fin 4, A_tup j i = x) ∨ (∃ u : U_fin, φ u = j ∧ u.1 = x) := fun j ↦ by
    have hx_iff := Set.ext_iff.mp (hPU_spec j).2 x
    simpa only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range] using hx_iff
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  simp_rw [hMemPU]
  have hU_iff : (∃ (j : Fin r) (u : U_fin), φ u = j ∧ u.1 = x) ↔ x ∈ U :=
    ⟨fun ⟨_, u, _, hux⟩ ↦ hux ▸ (hU_mem u.1).mp u.2,
      fun hxU ↦ ⟨φ ⟨x, (hU_mem x).mpr hxU⟩, ⟨x, (hU_mem x).mpr hxU⟩, rfl, rfl⟩⟩
  constructor
  · rintro (⟨j, h1 | h2⟩ | hz)
    · exact .inl (.inl ⟨j, h1⟩)
    · exact .inr (hU_iff.mp ⟨j, h2⟩)
    · exact .inl (.inr hz)
  · rintro ((⟨j, h1⟩ | hz) | hxU)
    · exact .inl ⟨j, .inl h1⟩
    · exact .inr hz
    · obtain ⟨j, h2⟩ := hU_iff.mpr hxU
      exact .inl ⟨j, .inr h2⟩

private lemma absorber_param_bounds {ε d : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hd : 0 < d) (hd_lt : d < (2 : ℝ) ^ (-10 : ℤ) * ε) :
    let c₀ : ℝ := ε ^ 2 / 4
    let K : ℕ := ⌈16 * d / c₀⌉₊
    let C : ℝ := 1024 / ε ^ 3
    let ρ : ℝ := c₀ / 64
    1 ≤ K ∧ 2 * d ≤ (K : ℝ) * c₀ / 8 ∧ (K : ℝ) < 1 / ε ∧ 1 < C ∧ 5 * (K : ℝ) ≤ C ∧
      ∀ (n m : ℕ), 3 ≤ n → 8 / c₀ ≤ Real.log (n : ℝ) →
        (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) / C →
        1 ≤ K * m ∧ ((K * m : ℕ) : ℝ) ≤ ρ * (n : ℝ) / 4 ∧
          (n : ℝ) * Real.exp (- ((K * m : ℕ) : ℝ) * c₀ / 4) < 1 / 2 := by
  intro c₀ K C ρ
  have hc₀ : 0 < c₀ := by positivity
  have hK_pos : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  have hK_ge : 2 * d ≤ (K : ℝ) * c₀ / 8 := by
    have := (div_le_iff₀ hc₀).mp (Nat.le_ceil (16 * d / c₀)); linarith
  have hK_lt : (K : ℝ) < 1 / ε := by
    have hceil : (K : ℝ) < 16 * d / c₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hd1024 : d < ε / 1024 := by
      have hpow : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num
      rw [hpow] at hd_lt; linarith
    have hdiv : 16 * d / c₀ = 64 * d / ε ^ 2 := by dsimp [c₀]; ring
    rw [hdiv] at hceil; rw [lt_div_iff₀ hε]
    have hmul := mul_lt_mul_of_pos_right hceil (pow_pos hε 2)
    have hcancel : (64 * d / ε ^ 2 + 1) * ε ^ 2 = 64 * d + ε ^ 2 := by field_simp
    nlinarith
  have hC_gt : 1 < C := by
    dsimp [C]; rw [one_lt_div (pow_pos hε 3)]; nlinarith [sq_nonneg ε]
  have h5K_le_C : 5 * (K : ℝ) ≤ C := by
    dsimp [C]
    have h2 : 5 * (1 / ε) ≤ 1024 / ε ^ 3 := by
      rw [mul_one_div, div_le_div_iff₀ hε (pow_pos hε 3)]; nlinarith [sq_nonneg ε]
    linarith
  refine ⟨hK_pos, hK_ge, hK_lt, hC_gt, h5K_le_C, fun n m hn3 hlog hm_lo hm_hi ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlog
  have hm_pos : 1 ≤ m := by
    have hm_rpos : 0 < (m : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hlog_pos) hm_lo
    exact_mod_cast (Nat.pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hm_rpos)
  have hM_le : ((K * m : ℕ) : ℝ) ≤ ρ * (n : ℝ) / 4 := by
    push_cast
    have h1 : (K : ℝ) * (m : ℝ) ≤ (1 / ε) * ((n : ℝ) / C) :=
      mul_le_mul hK_lt.le hm_hi (Nat.cast_nonneg m) (by positivity)
    have h2 : (1 / ε) * ((n : ℝ) / C) = ρ * (n : ℝ) / 4 := by dsimp [C, ρ, c₀]; field_simp; ring
    linarith
  have hunion : (n : ℝ) * Real.exp (- ((K * m : ℕ) : ℝ) * c₀ / 4) < 1 / 2 := by
    have hm_le_M : (m : ℝ) ≤ ((K * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m hK_pos
    have hlog_sq : (8 / c₀) * Real.log (n : ℝ) ≤ ((K * m : ℕ) : ℝ) :=
      ((mul_le_mul_of_nonneg_right hlog hlog_pos.le).trans_eq (sq _).symm).trans
        (hm_lo.trans hm_le_M)
    have hexp_arg : 2 * Real.log (n : ℝ) ≤ ((K * m : ℕ) : ℝ) * c₀ / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hlog_sq (show 0 ≤ c₀ / 4 by positivity)
      have hsimp : (8 / c₀) * Real.log (n : ℝ) * (c₀ / 4) = 2 * Real.log (n : ℝ) := by
        field_simp; ring
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hn_pos.le).trans_lt
      (nat_mul_exp_neg_two_log_lt_half hn3)
  exact ⟨Nat.mul_le_mul hK_pos hm_pos, hM_le, hunion⟩

end AbsorbingPathHelpers

/-! ### 2. Absorbing Path Existence Theorem -/

/-- Absorbing-path existence in Dirac graphs: for every `0 < ε ≤ 1 / 2` and `0 < d < 2⁻¹⁰ * ε`,
there exist `C > 1` and `n₀` such that every `n`-vertex graph `G` (`n ≥ n₀`) with minimum degree at
least `(1 / 2 + ε) * n` and every integer `m` with `(log n) ^ 2 ≤ m ≤ n / C` admit a simple path
`A` between distinct endpoints `a ≠ b` on at most `C * m` vertices capable of absorbing any subset
`U` disjoint from `A` of size at most `d * m` into a simple `a`–`b` path `A_U` with vertex set
`V(A) ∪ U`. -/
theorem exists_absorbing_path {ε d : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hd : 0 < d) (hd_lt : d < (2 : ℝ) ^ (-10 : ℤ) * ε) :
    ∃ (C : ℝ) (n₀ : ℕ), 1 < C ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        ∀ m : ℕ, (Real.log (Fintype.card V : ℝ)) ^ 2 ≤ (m : ℝ) →
          (m : ℝ) ≤ (Fintype.card V : ℝ) / C →
          ∃ (a b : V) (A : G.Walk a b),
            a ≠ b ∧ A.IsPath ∧
            ({x : V | x ∈ A.support}.ncard : ℝ) ≤ C * (m : ℝ) ∧
            ∀ U : Set V, U ⊆ {x : V | x ∈ A.support}ᶜ →
              (U.ncard : ℝ) ≤ d * (m : ℝ) →
              ∃ A_U : G.Walk a b, A_U.IsPath ∧
                {x : V | x ∈ A_U.support} = {x : V | x ∈ A.support} ∪ U := by
  let c₀ : ℝ := ε ^ 2 / 4
  have hc₀ : 0 < c₀ := by positivity
  let K : ℕ := ⌈16 * d / c₀⌉₊
  let C : ℝ := 1024 / ε ^ 3
  let ρ : ℝ := c₀ / 64
  obtain ⟨hK_pos, hK_ge, _, hC_gt, h5K_le_C, hScale⟩ :=
    absorber_param_bounds hε hε_le hd hd_lt
  let n₀ : ℕ := max 3 (max (⌈2 / ε⌉₊ + 1) (⌈Real.exp (8 / c₀)⌉₊ + 1))
  refine ⟨C, n₀, hC_gt, fun {V} _ G _ hn₀ hdeg m hm_lo hm_hi ↦ ?_⟩
  classical
  let n := Fintype.card V
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn₀
  have h2ε : 2 ≤ ε * (n : ℝ) := by
    have hlt : ⌈2 / ε⌉₊ < n :=
      Nat.lt_of_succ_le ((le_max_left _ _).trans ((le_max_right _ _).trans hn₀))
    have hle : 2 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
    linarith [(div_le_iff₀ hε).mp hle]
  have hlog : 8 / c₀ ≤ Real.log (n : ℝ) := by
    have hlt : ⌈Real.exp (8 / c₀)⌉₊ < n :=
      Nat.lt_of_succ_le ((le_max_right _ _).trans ((le_max_right _ _).trans hn₀))
    have hexp_le : Real.exp (8 / c₀) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  let M : ℕ := K * m
  obtain ⟨hM_pos, hM_le, hunion⟩ := hScale n m hn3 hlog hm_lo hm_hi
  let Good (v : V) : Finset (Fin 4 → V) := univ.filter fun t ↦ IsAbsorberTuple G v t
  obtain ⟨T, I, hI_disj, hI_good, hI_hits⟩ :=
    TauCeti.UniformHypergraph.exists_disjoint_tuple_sample (V := V) (ι := V) (L := 4) (m := M)
      (by omega) hM_pos (by omega) Good (c := c₀) (ρ := ρ)
      (by dsimp [ρ]; linarith)
      (fun v ↦ card_absorberTuples_ge G hdeg h2ε v (Good v)
        (fun t ↦ by simp [Good]))
      hM_le hunion
  let r := #I
  have hr_pos : 1 ≤ r := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
    have hhit := hI_hits v₀
    have hpos : 0 < (#(I.filter fun i ↦ T i ∈ Good v₀) : ℝ) :=
      lt_of_lt_of_le (by positivity) hhit
    have hle : #(I.filter fun i ↦ T i ∈ Good v₀) ≤ r := card_filter_le _ _
    have hr_rpos : 0 < (r : ℝ) := hpos.trans_le (by exact_mod_cast hle)
    exact_mod_cast (Nat.pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hr_rpos)
  have hr_le_M : r ≤ M := (card_le_univ I).trans_eq (Fintype.card_fin M)
  let eI := I.equivFin.symm
  let A_tup (j : Fin r) : Fin 4 → V := T (eI j).1
  have hA_good : ∀ j : Fin r, ∃ v : V, IsAbsorberTuple G v (A_tup j) := fun j ↦ by
    obtain ⟨v, hv⟩ := hI_good (eI j).1 (eI j).2
    exact ⟨v, (mem_filter.mp hv).2⟩
  have hA_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      Disjoint (Set.range (A_tup j₁)) (Set.range (A_tup j₂)) := fun j₁ j₂ hj ↦ by
    have hd_fin := hI_disj (eI j₁).1 (eI j₁).2 (eI j₂).1 (eI j₂).2
      fun hEq ↦ hj (eI.injective (Subtype.ext hEq))
    rw [Set.disjoint_left]
    rintro x ⟨i₁, rfl⟩ ⟨i₂, hx⟩
    have hmem₁ : A_tup j₁ i₁ ∈ univ.image (T (eI j₁).1) :=
      mem_image.mpr ⟨i₁, mem_univ _, rfl⟩
    have hmem₂ : A_tup j₁ i₁ ∈ univ.image (T (eI j₂).1) :=
      mem_image.mpr ⟨i₂, mem_univ _, hx⟩
    exact Finset.disjoint_left.mp hd_fin hmem₁ hmem₂
  have h5r : 5 * (r : ℝ) ≤ 2 * ε * (n : ℝ) := by
    have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_le_M
    have hρ : 5 * (ρ * (n : ℝ) / 4) ≤ 2 * ε * (n : ℝ) := by
      dsimp [ρ, c₀]; nlinarith
    dsimp only [M, K, ρ, c₀] at hM_le hρ hrM
    linarith
  obtain ⟨z, hz_inj, hz_disjA, hz_adj⟩ := exists_distinct_connectors G hdeg A_tup h5r
  let P₀ (j : Fin r) : G.Walk (A_tup j 0) (A_tup j 3) :=
    let h := (hA_good j).choose_spec
    unabsorbedWalk h.adj_zero_one h.adj_one_two h.adj_two_three
  have hP₀_spec (j : Fin r) : (P₀ j).IsPath ∧
      {x : V | x ∈ (P₀ j).support} = Set.range (A_tup j) :=
    unabsorbedWalk_spec (hA_good j).choose_spec.injective _ _ _
  obtain ⟨A, hA_path, hA_supp⟩ := chain_slot_walks hr_pos A_tup z hz_inj hz_adj P₀
    (fun j ↦ (hP₀_spec j).1)
    (fun j₁ j₂ hj ↦ by rw [(hP₀_spec j₁).2, (hP₀_spec j₂).2]; exact hA_disj j₁ j₂ hj)
    (fun t j hmem ↦ by
      have hrng : z t ∈ Set.range (A_tup j) := (hP₀_spec j).2 ▸ hmem
      obtain ⟨i, hi⟩ := hrng; exact hz_disjA t j i hi.symm)
  have hA_supp_eq : {x : V | x ∈ A.support} =
      (⋃ j : Fin r, Set.range (A_tup j)) ∪ Set.range z := by
    rw [hA_supp]; simp_rw [(hP₀_spec _).2]
  let a := A_tup ⟨0, by omega⟩ 0
  let b := A_tup ⟨r - 1, by omega⟩ 3
  have hab : a ≠ b := by
    rcases eq_or_lt_of_le hr_pos with hr1 | hr_gt1
    · have h0 : (⟨0, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by omega)
      dsimp [a, b]; rw [← h0]
      exact (hA_good _).choose_spec.injective.ne (by decide)
    · have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ :=
        fun hEq ↦ by have : 0 = r - 1 := congrArg Fin.val hEq; omega
      exact fun hEq ↦ Set.disjoint_left.mp (hA_disj _ _ hne) ⟨0, rfl⟩ ⟨3, hEq.symm⟩
  have hA_card : ({x : V | x ∈ A.support}.ncard : ℝ) ≤ C * (m : ℝ) := by
    have hSubFin : {x : V | x ∈ A.support} ⊆
        ↑((univ.biUnion fun j : Fin r ↦ univ.image (A_tup j)) ∪ univ.image z) := by
      rw [hA_supp_eq]
      rintro x (hx | ⟨t, rfl⟩)
      · obtain ⟨j, ⟨i, rfl⟩⟩ := Set.mem_iUnion.mp hx
        exact mem_coe.mpr (mem_union_left _
          (mem_biUnion.mpr ⟨j, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))
      · exact mem_coe.mpr (mem_union_right _ (mem_image_of_mem _ (mem_univ t)))
    have hNat : {x : V | x ∈ A.support}.ncard ≤ 5 * r := by
      refine (Set.ncard_le_ncard hSubFin (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]
      have h1 : #(univ.biUnion fun j : Fin r ↦ univ.image (A_tup j)) ≤ 4 * r := by
        have hsum : #(univ.biUnion fun j : Fin r ↦ univ.image (A_tup j)) ≤ ∑ _j : Fin r, 4 :=
          card_biUnion_le.trans (sum_le_sum fun j _ ↦
            (card_image_le (f := A_tup j) (s := univ)).trans_eq (by simp))
        simpa [Nat.mul_comm] using hsum
      have h2 : #(univ.image z) ≤ r - 1 :=
        (card_image_le (f := z) (s := univ)).trans_eq (by simp)
      exact (card_union_le _ _).trans (by omega)
    have hReal : ({x : V | x ∈ A.support}.ncard : ℝ) ≤ 5 * (K : ℝ) * (m : ℝ) := by
      have hrM : (r : ℝ) ≤ (K : ℝ) * (m : ℝ) := by
        simpa [M] using (show (r : ℝ) ≤ (M : ℝ) by exact_mod_cast hr_le_M)
      have hN' : ({x : V | x ∈ A.support}.ncard : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast hNat
      linarith
    exact hReal.trans (mul_le_mul_of_nonneg_right h5K_le_C (Nat.cast_nonneg m))
  refine ⟨a, b, A, hab, hA_path, hA_card, fun U hU_compl hU_card ↦ ?_⟩
  let U_fin : Finset V := U.toFinset
  have hU_fin_card : (#U_fin : ℝ) ≤ d * (m : ℝ) := by
    have : #U_fin = U.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rwa [this]
  have hDegMatch : ∀ u ∈ U_fin,
      #U_fin ≤ #((univ : Finset (Fin r)).filter fun j ↦ IsAbsorberTuple G u (A_tup j)) := by
    intro u _
    have hBij : #((univ : Finset (Fin r)).filter fun j ↦ IsAbsorberTuple G u (A_tup j)) =
        #(I.filter fun i ↦ T i ∈ Good u) :=
      card_bij (fun j _ ↦ (eI j).1)
        (fun j hj ↦ mem_filter.mpr ⟨(eI j).2, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩⟩)
        (fun _ _ _ _ h ↦ eI.injective (Subtype.ext h))
        (fun i hi ↦ ⟨eI.symm ⟨i, (mem_filter.mp hi).1⟩,
          mem_filter.mpr ⟨mem_univ _, by
            simpa only [A_tup, Equiv.apply_symm_apply, Good, mem_filter, mem_univ, true_and] using
              (mem_filter.mp hi).2⟩,
          by simp⟩)
    rw [hBij]
    have h2dm : 2 * d * (m : ℝ) ≤ (#(I.filter fun i ↦ T i ∈ Good u) : ℝ) := by
      have h1 : 2 * d * (m : ℝ) ≤ ((K : ℝ) * c₀ / 8) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg m)
      have h2 : ((K : ℝ) * c₀ / 8) * (m : ℝ) = (M : ℝ) * c₀ / 8 := by simp [M]; ring
      exact (h1.trans_eq h2).trans (hI_hits u)
    exact_mod_cast (hU_fin_card.trans (by linarith : d * (m : ℝ) ≤ 2 * d * (m : ℝ))).trans h2dm
  obtain ⟨φ, hφ_inj, hφ_abs⟩ :=
    TauCeti.UniformHypergraph.exists_injective_matching_of_deg U_fin univ
      (fun u j ↦ IsAbsorberTuple G u (A_tup j)) hDegMatch
  exact splice_absorbing_chain hr_pos A_tup hA_disj z hz_inj hz_disjA hz_adj P₀
    hP₀_spec hA_supp_eq U_fin (fun _ ↦ Set.mem_toFinset) hU_compl φ hφ_inj
    (fun u ↦ (hφ_abs u).2)

end Papers.arxiv_2602_23801
