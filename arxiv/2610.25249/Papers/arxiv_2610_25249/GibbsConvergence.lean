module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.GibbsConvergenceBasic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# `(LI) → (CONV)`: Proposition 4.1

This module formalizes Section 4.3 of Henheik–Lemm–Wessel
(`arXiv:2610.25249v1`) under standard Lean axioms, building on `GibbsConvergenceBasic`:

- **`niceCONV_of_CLEDOS` (`\label{prop:niceCONV}` item `(i)`)**:
  uniform local indistinguishability `(LI)` combined with controlled low-energy density of states
  `(CLEDOS)` implies uniform low-temperature Gibbs convergence `(CONV)` with polynomial
  prefactor `2 (fLI(s) + C_m (1 + s^m))` for a constant `C_m > 0` depending only on `m`.
- **`niceCONV_of_UGGS` (`\label{prop:niceCONV}` item `(ii)`)**:
  uniform local indistinguishability `(LI)` combined with uniform subregion spectral gap `(UGGS)`
  implies uniform low-temperature Gibbs convergence `(CONV)` with stretched-exponential
  prefactor `2 (fLI(s) + \exp(\log(q) \alpha s^{1/\alpha}))` for every `α ∈ (0, 1)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Proposition 4.1: `(LI) → (CONV)` -/

section PropNiceConv

/-- Explicit geometric-series constant `c_m ≥ 2` depending only on `m` bounding
`∑_{k=1}^{K} (1 + k^m) q^k ≤ c_m q` for `0 ≤ q ≤ 1 / 2`. -/
private def cledosGeomConst (m : ℕ) : ℝ :=
  2 + 2 * ((m.factorial : ℝ) / ((Real.log 2 / 2) ^ m)) *
    ((Real.sqrt 2 / 2) / (1 - Real.sqrt 2 / 2))

private lemma cledosGeomConst_ge_two (m : ℕ) : 2 ≤ cledosGeomConst m := by
  have hlog : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := half_pos (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt_lt : Real.sqrt 2 / 2 < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hnonneg : 0 ≤ 2 * ((m.factorial : ℝ) / ((Real.log 2 / 2) ^ m)) *
      ((Real.sqrt 2 / 2) / (1 - Real.sqrt 2 / 2)) := by
    positivity
  unfold cledosGeomConst
  linarith

/-- Finite polynomial-geometric sum bound `∑_{k=1}^{K} (1 + k^m) q^k ≤ cledosGeomConst m * q`
for `0 ≤ q ≤ 1 / 2`. -/
private lemma sum_Icc_one_add_pow_mul_pow_le {m K : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (∑ k ∈ Finset.Icc 1 K, (1 + (k : ℝ) ^ m) * q ^ k) ≤ cledosGeomConst m * q := by
  let α : ℝ := Real.log 2 / 2
  have hα : 0 < α := half_pos (Real.log_pos (by norm_num))
  let r : ℝ := Real.sqrt 2 / 2
  have hr0 : 0 < r := half_pos (Real.sqrt_pos.mpr (by norm_num))
  have hr1 : r < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [r]
    linarith
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (1 + (k : ℝ) ^ m) * q ^ k ≤
        (2 * (1 / 2 : ℝ) ^ k +
          2 * ((m.factorial : ℝ) / (α ^ m)) * r ^ k) * q := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk : q ^ k ≤ 2 * (1 / 2 : ℝ) ^ k * q := by
      have hpow : q ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ hq0 hq1 (k - 1)
      have hsplit_q : q ^ k = q ^ (k - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have hsplit_half : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
        have h2 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        linarith
      rw [hsplit_q]
      calc q ^ (k - 1) * q ≤ (1 / 2 : ℝ) ^ (k - 1) * q :=
            mul_le_mul_of_nonneg_right hpow hq0
        _ = 2 * (1 / 2 : ℝ) ^ k * q := by rw [hsplit_half]
    have hkm : (k : ℝ) ^ m ≤ ((m.factorial : ℝ) / (α ^ m)) * (Real.sqrt 2) ^ k := by
      have hx : 0 ≤ (k : ℝ) * α := by positivity
      have hexp := Real.pow_div_factorial_le_exp ((k : ℝ) * α) hx m
      have hmul : ((k : ℝ) * α) ^ m ≤ (m.factorial : ℝ) * Real.exp ((k : ℝ) * α) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
        linarith
      have hexp_sqrt : Real.exp ((k : ℝ) * α) = (Real.sqrt 2) ^ k := by
        have hbase : Real.exp α = Real.sqrt 2 := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        rw [Real.exp_nat_mul, hbase]
      rw [mul_pow, hexp_sqrt] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα m)]
      linarith
    have hprod : (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k ≤ ((m.factorial : ℝ) / (α ^ m)) * r ^ k := by
      calc (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k
          ≤ (((m.factorial : ℝ) / (α ^ m)) * (Real.sqrt 2) ^ k) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hkm (by positivity)
        _ = ((m.factorial : ℝ) / (α ^ m)) * ((Real.sqrt 2 * (1 / 2 : ℝ)) ^ k) := by
            rw [mul_pow]; ring
        _ = ((m.factorial : ℝ) / (α ^ m)) * r ^ k := by
            congr 2; simp [r, div_eq_mul_inv]
    calc (1 + (k : ℝ) ^ m) * q ^ k
        ≤ (1 + (k : ℝ) ^ m) * (2 * (1 / 2 : ℝ) ^ k * q) :=
          mul_le_mul_of_nonneg_left hqk (by positivity)
      _ = (2 * (1 / 2 : ℝ) ^ k + 2 * ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k)) * q := by ring
      _ ≤ (2 * (1 / 2 : ℝ) ^ k + 2 * (((m.factorial : ℝ) / (α ^ m)) * r ^ k)) * q := by
          gcongr
      _ = (2 * (1 / 2 : ℝ) ^ k + 2 * ((m.factorial : ℝ) / (α ^ m)) * r ^ k) * q := by ring
  have hsum_half : (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) ≤ 1 := by
    have hrange : (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) + 1 =
        ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k := by
      rw [Finset.sum_range_succ', pow_zero]
      congr 1
      refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    have hgeom : (∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by ring
      linarith
    linarith
  have hsum_r : (∑ k ∈ Finset.Icc 1 K, r ^ k) ≤ r / (1 - r) := by
    have hrange : (∑ k ∈ Finset.Icc 1 K, r ^ k) + 1 =
        ∑ k ∈ Finset.range (K + 1), r ^ k := by
      rw [Finset.sum_range_succ', pow_zero]
      congr 1
      refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    have hgeom : (∑ k ∈ Finset.range (K + 1), r ^ k) ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have hnonneg : 0 ≤ r ^ (K + 1) := by positivity
      have hpos : 0 < 1 - r := by linarith
      have hrew : (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        have hne' : r - 1 ≠ 0 := by linarith
        field_simp [hne, hne']
        ring
      rw [hrew, div_le_div_iff_of_pos_right hpos]
      linarith
    have h1 : 1 / (1 - r) - 1 = r / (1 - r) := by
      have hne : 1 - r ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith
  calc ∑ k ∈ Finset.Icc 1 K, (1 + (k : ℝ) ^ m) * q ^ k
      ≤ ∑ k ∈ Finset.Icc 1 K,
          (2 * (1 / 2 : ℝ) ^ k + 2 * ((m.factorial : ℝ) / (α ^ m)) * r ^ k) * q :=
        Finset.sum_le_sum hterm
    _ = (2 * (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) +
          2 * ((m.factorial : ℝ) / (α ^ m)) * (∑ k ∈ Finset.Icc 1 K, r ^ k)) * q := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * 1 + 2 * ((m.factorial : ℝ) / (α ^ m)) * (r / (1 - r))) * q := by
        gcongr
    _ = cledosGeomConst m * q := by
        dsimp [cledosGeomConst]
        ring

/-- Partition-function bound under `(CLEDOS)` (`\eqref{eq:cledosest2}`):
for any connected `Λ'` containing `B_{R_0}(x)`,
`2 (Z_β^{Λ'} - 1) / Z_β^{Λ'} ≤ 2 * cledosGeomConst m * (1 + |Λ'|^m) * exp (-δ * β)`. -/
private lemma cledos_partition_ratio_le {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : SimpleGraph Λ) (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    {R₀ δ : ℝ} {m : ℕ}
    (hcledos : HasControlledLowEnergyDOS G Φ R₀ δ m)
    {Λ' : Finset Λ} (hΛ'conn : IsConnectedSubgraph G Λ')
    (hΛ'ball : ∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ')
    (hN' : 2 ≤ Fintype.card (↥Λ' → S))
    {β : ℝ} (hβ : 0 < β) :
    let hK := Φ.isHermitian_localHamiltonian Λ'
    let Z : ℝ := ∑ j : Λ' → S, Real.exp (-β * hK.eigenvalues j)
    2 * (Z - 1) / Z ≤
      2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
  intro hK Z
  obtain ⟨hδ, hm, hloc⟩ := hcledos
  obtain ⟨hmin0, hbins⟩ := hloc Λ' hΛ'conn hΛ'ball
  let N : ℕ := Fintype.card (↥Λ' → S)
  let e := Fintype.equivOfCardEq (Fintype.card_fin N)
  let j₀ : Fin N := ⟨N - 1, by omega⟩
  have hZ_eq : Z = ∑ j : Fin N, Real.exp (-β * hK.eigenvalues₀ j) := by
    have hcomp := Equiv.sum_comp e (fun j : Λ' → S => Real.exp (-β * hK.eigenvalues j))
    refine hcomp.symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hK.eigenvalues_apply_equivOfCardEq]
  have hZ_split : Z = 1 + ∑ j ∈ Finset.univ.erase j₀, Real.exp (-β * hK.eigenvalues₀ j) := by
    rw [hZ_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hmin0, mul_zero,
      Real.exp_zero]
  have hZ_ge_one : 1 ≤ Z := by
    rw [hZ_split]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase j₀)
      (fun j _ => (Real.exp_pos (-β * hK.eigenvalues₀ j)).le)]
  have hZ_pos : 0 < Z := by linarith
  have hgap_δ : ∀ j ∈ Finset.univ.erase j₀, δ ≤ hK.eigenvalues₀ j := by
    intro j hj
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hj_le : (j : ℕ) ≤ N - 2 := by
      have : (j : ℕ) < N := j.isLt
      have : (j : ℕ) ≠ N - 1 := fun h => hj_ne (Fin.ext h)
      omega
    have hanti : hK.eigenvalues₀ ⟨N - 2, by omega⟩ ≤ hK.eigenvalues₀ j :=
      hK.eigenvalues₀_antitone hj_le
    by_contra hlt
    push Not at hlt
    have hcard0 := hbins 0
    have hm0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    rw [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hm0, zero_mul, add_zero]
      at hcard0
    have hsub : ({j₀, ⟨N - 2, by omega⟩} : Finset (Fin N)) ⊆
        Finset.univ.filter fun i : Fin N =>
          0 ≤ hK.eigenvalues₀ i ∧ hK.eigenvalues₀ i < δ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl
      · exact ⟨by linarith [hmin0], by linarith [hmin0]⟩
      · have hge0 : hK.eigenvalues₀ j₀ ≤ hK.eigenvalues₀ ⟨N - 2, by omega⟩ :=
          hK.eigenvalues₀_antitone (by dsimp [j₀]; simp only [Fin.le_def]; omega)
        exact ⟨by linarith [hmin0], by linarith⟩
    have hpair : ({j₀, ⟨N - 2, by omega⟩} : Finset (Fin N)).card = 2 := by
      refine Finset.card_pair ?_
      intro h
      have : (N - 1 : ℕ) = N - 2 := congrArg Fin.val h
      omega
    have hle2 : (2 : ℝ) ≤ 1 := by
      have hcard_le : (2 : ℕ) ≤ (Finset.univ.filter fun i : Fin N =>
          0 ≤ hK.eigenvalues₀ i ∧ hK.eigenvalues₀ i < δ).card := by
        rw [← hpair]
        exact Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hcard_le).trans hcard0
    linarith
  let q : ℝ := ((Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)
  have hΛ'_card_ge1 : (1 : ℝ) ≤ (Λ'.card : ℝ) := by
    obtain ⟨x, hx, _⟩ := hΛ'ball
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  have hq_nonneg : 0 ≤ q := by positivity
  by_cases hlarge : 1 / 2 ≤ (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)
  · have hratio_le2 : 2 * (Z - 1) / Z ≤ 2 := by
      rw [div_le_iff₀ hZ_pos]
      linarith
    have hrhs_ge2 : 2 ≤ 2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
      have hc2 := cledosGeomConst_ge_two m
      calc (2 : ℝ) = 2 * 2 * (1 / 2) := by ring
        _ ≤ 2 * cledosGeomConst m * ((1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) := by
            gcongr
        _ = 2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by ring
    exact hratio_le2.trans hrhs_ge2
  · push Not at hlarge
    have hq_le_half : q ≤ 1 / 2 := by
      have hle : q ≤ (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
        dsimp [q]
        gcongr
        linarith
      exact hle.trans hlarge.le
    let bin : Fin N → ℕ := fun j => Nat.floor (hK.eigenvalues₀ j / δ)
    let Kmax : ℕ := (Finset.univ.erase j₀).sup bin
    have hbin_mem : ∀ j ∈ Finset.univ.erase j₀, bin j ∈ Finset.Icc 1 Kmax := by
      intro j hj
      rw [Finset.mem_Icc]
      refine ⟨?_, Finset.le_sup hj⟩
      have hge1 : (1 : ℝ) ≤ hK.eigenvalues₀ j / δ :=
        (one_le_div hδ).mpr (hgap_δ j hj)
      rw [Nat.le_floor_iff (by positivity), Nat.cast_one]
      exact hge1
    have hZ_sub : Z - 1 ≤ cledosGeomConst m * q := by
      have hsub_eq : Z - 1 =
          ∑ j ∈ Finset.univ.erase j₀, Real.exp (-β * hK.eigenvalues₀ j) := by
        linarith [hZ_split]
      rw [hsub_eq, ← Finset.sum_fiberwise_of_maps_to hbin_mem]
      calc ∑ k ∈ Finset.Icc 1 Kmax,
            ∑ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
              Real.exp (-β * hK.eigenvalues₀ j)
          ≤ ∑ k ∈ Finset.Icc 1 Kmax, (1 + (k : ℝ) ^ m) * q ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hbin_sub : (Finset.univ.erase j₀).filter (fun j => bin j = k) ⊆
                Finset.univ.filter fun j : Fin N =>
                  (k : ℝ) * δ ≤ hK.eigenvalues₀ j ∧
                    hK.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * δ := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hj ⊢
              have hj_er : j ∈ Finset.univ.erase j₀ :=
                Finset.mem_erase.mpr ⟨hj.1.1, Finset.mem_univ _⟩
              have hnonneg : 0 ≤ hK.eigenvalues₀ j / δ :=
                div_nonneg (by linarith [hgap_δ j hj_er]) hδ.le
              have hfl1 : (k : ℝ) ≤ hK.eigenvalues₀ j / δ := by
                rw [← hj.2]
                exact Nat.floor_le hnonneg
              have hfl2 : hK.eigenvalues₀ j / δ < (k + 1 : ℕ) := by
                rw [← hj.2]
                dsimp [bin]
                push_cast
                exact Nat.lt_floor_add_one (hK.eigenvalues₀ j / δ)
              exact ⟨(le_div_iff₀ hδ).mp hfl1, (div_lt_iff₀ hδ).mp hfl2⟩
            have hterm_le : ∀ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                Real.exp (-β * hK.eigenvalues₀ j) ≤ (Real.exp (-δ * β)) ^ k := by
              intro j hj
              have hge_kδ : (k : ℝ) * δ ≤ hK.eigenvalues₀ j :=
                (Finset.mem_filter.mp (hbin_sub hj)).2.1
              rw [← Real.exp_nat_mul, Real.exp_le_exp]
              nlinarith
            calc ∑ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                  Real.exp (-β * hK.eigenvalues₀ j)
                ≤ ∑ _j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                    (Real.exp (-δ * β)) ^ k := Finset.sum_le_sum hterm_le
              _ = (((Finset.univ.erase j₀).filter (fun j => bin j = k)).card : ℝ) *
                    (Real.exp (-δ * β)) ^ k := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (1 + ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k))) *
                    (Real.exp (-δ * β)) ^ k := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact (Nat.cast_le.mpr (Finset.card_le_card hbin_sub)).trans (hbins k)
              _ ≤ (1 + (k : ℝ) ^ m) * q ^ k := by
                  have hpow_mk : ((Λ'.card : ℝ) ^ (m * k)) * (Real.exp (-δ * β)) ^ k = q ^ k := by
                    dsimp [q]
                    rw [mul_pow, ← pow_mul]
                  have h1_le : (Real.exp (-δ * β)) ^ k ≤ q ^ k := by
                    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
                    have h1 : (1 : ℝ) ≤ (Λ'.card : ℝ) ^ m := one_le_pow₀ hΛ'_card_ge1
                    dsimp [q]
                    nlinarith [Real.exp_pos (-δ * β)]
                  calc (1 + ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k))) * (Real.exp (-δ * β)) ^ k
                      = (Real.exp (-δ * β)) ^ k +
                          (k : ℝ) ^ m * (((Λ'.card : ℝ) ^ (m * k)) * (Real.exp (-δ * β)) ^ k) := by
                        ring
                    _ = (Real.exp (-δ * β)) ^ k + (k : ℝ) ^ m * q ^ k := by rw [hpow_mk]
                    _ ≤ q ^ k + (k : ℝ) ^ m * q ^ k := by linarith
                    _ = (1 + (k : ℝ) ^ m) * q ^ k := by ring
        _ ≤ cledosGeomConst m * q := sum_Icc_one_add_pow_mul_pow_le hq_nonneg hq_le_half
    calc 2 * (Z - 1) / Z
        ≤ 2 * (Z - 1) / 1 := by
          gcongr
      _ = 2 * (Z - 1) := div_one _
      _ ≤ 2 * (cledosGeomConst m * q) := by linarith
      _ ≤ 2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
          have hc_pos : 0 < cledosGeomConst m := by linarith [cledosGeomConst_ge_two m]
          dsimp [q]
          have h1 : (Λ'.card : ℝ) ^ m ≤ 1 + (Λ'.card : ℝ) ^ m := by linarith
          have h2 : 2 * (cledosGeomConst m * ((Λ'.card : ℝ) ^ m * Real.exp (-δ * β))) ≤
              2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * cledosGeomConst m))
              (Real.exp_pos (-δ * β)).le
            linarith
          exact h2

private lemma trace_eq_of_finset_eq {Λ S : Type*} [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    {X Λ₁ Λ₂ : Finset Λ} (h : Λ₁ = Λ₂)
    (h₁ : X ⊆ Λ₁) (h₂ : X ⊆ Λ₂) (A : LocalAlg S X) (β : ℝ) :
    (gibbsDensityMatrix (Φ.localHamiltonian Λ₁) β * localEmbed h₁ A).trace =
      (gibbsDensityMatrix (Φ.localHamiltonian Λ₂) β * localEmbed h₂ A).trace ∧
    (groundStateProj (Φ.isHermitian_localHamiltonian Λ₁) * localEmbed h₁ A).trace =
      (groundStateProj (Φ.isHermitian_localHamiltonian Λ₂) * localEmbed h₂ A).trace := by
  subst h
  exact ⟨rfl, rfl⟩

private lemma gibbsDensityMatrix_eq_one_of_card_one {Λ S : Type*} [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S] {Y : Finset Λ}
    (hS : Fintype.card S = 1) {K : LocalAlg S Y} (hK : K.IsHermitian) (β : ℝ) :
    gibbsDensityMatrix K β = 1 := by
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS.le
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (↥Y → S))
  have huniv : (Finset.univ : Finset (↥Y → S)) = {i₀} := by
    ext x
    simp [Subsingleton.elim x i₀]
  let M : LocalAlg S Y := NormedSpace.exp (-(β • K))
  have htr : M.trace = M i₀ i₀ := by
    simp [Matrix.trace, Matrix.diag, huniv]
  have hmul : M * NormedSpace.exp (β • K) = 1 := Matrix.exp_neg_mul_exp (β • K)
  have hne : M i₀ i₀ ≠ 0 := by
    have h1 := congrFun (congrFun hmul i₀) i₀
    simp only [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.one_apply_eq] at h1
    exact left_ne_zero_of_mul_eq_one h1
  ext i j
  rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀,
    gibbsDensityMatrix_eq_trace_inv_smul_exp hK β]
  change (M.trace)⁻¹ * M i₀ i₀ = (1 : Matrix (Y → S) (Y → S) ℂ) i₀ i₀
  rw [htr, Matrix.one_apply_eq, inv_mul_cancel₀ hne]

private lemma groundStateProj_eq_one_of_card_one {Λ S : Type*} [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S] {Y : Finset Λ} {K : LocalAlg S Y}
    (hK : K.IsHermitian) (hS : Fintype.card S = 1) :
    groundStateProj hK = 1 := by
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS.le
  have hcard : Fintype.card (↥Y → S) = 1 := by
    rw [Fintype.card_fun, hS, one_pow]
  have : Subsingleton (Fin (Fintype.card (↥Y → S))) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin, hcard])
  let n : ℕ := Fintype.card (↥Y → S)
  have hn : 0 < n := @Fintype.card_pos (↥Y → S) inferInstance inferInstance
  let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let emin : ℝ := hK.eigenvalues₀ j₀
  have hfilter : (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin) = {j₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim j j₀, fun hj => by rw [hj]⟩
  have hmult : (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card = 1 := by
    rw [hfilter, Finset.card_singleton]
  let e := Fintype.equivOfCardEq (Fintype.card_fin n)
  have heig : ∀ i : Y → S, hK.eigenvalues i = emin := by
    intro i
    have h1 : hK.eigenvalues i = hK.eigenvalues₀ (e.symm i) := by
      have := hK.eigenvalues_apply_equivOfCardEq (e.symm i)
      simpa [e] using this
    rw [h1, Subsingleton.elim (e.symm i) j₀]
  have hdiag : Matrix.diagonal (fun i : Y → S =>
      if hK.eigenvalues i = emin then
        (((Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card : ℂ))⁻¹
      else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [heig i, hmult]
    · exact absurd (Subsingleton.elim i j) hij
  change QuantumSpin.groundStateProj hK = 1
  rw [QuantumSpin.groundStateProj_def]
  change (hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ) *
      Matrix.diagonal (fun i : Y → S =>
        if hK.eigenvalues i = emin then
          (((Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card : ℂ))⁻¹
        else 0) *
      (hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)ᴴ = 1
  rw [hdiag, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
    Unitary.coe_mul_star_self]

/-- Under uniform local indistinguishability `(LI)` and controlled low-energy density of states
`(CLEDOS)`, `H = H_\Phi(\Lambda)` satisfies `(CONV)` with polynomial prefactor
`fCONV(s) = 2 (fLI(s) + C_m (1 + s^m))` and decay rate
`zeCONV(\beta) = \inf_{r > R_0} (zeLI(r) + C_m (1 + (1 + C_{\mathrm{vol}} r^D)^m)`
`e^{-\delta \beta})`, where `C_m > 0` depends only on `m`. -/
theorem niceCONV_of_CLEDOS.{u, v} {m : ℕ} :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ {Λ : Type u} {S : Type v} [Fintype Λ] [DecidableEq Λ]
        [Fintype S] [DecidableEq S] [Nonempty S]
        (G : SimpleGraph Λ),
        G.Connected →
        ∀ (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
          {D : ℕ} {Cvol R₀ β₀ δ : ℝ} {fLI zeLI : ℝ → ℝ},
        IsVolumeGrowthGraph G D Cvol →
        0 ≤ Cvol →
        0 ≤ R₀ →
        HasUniformLocalIndistinguishability G Φ R₀ β₀ fLI zeLI →
        HasControlledLowEnergyDOS G Φ R₀ δ m →
        let fCONV : ℝ → ℝ := fun s => 2 * (fLI s + C_m * (1 + s ^ m))
        let zeCONV : ℝ → ℝ := fun β =>
          sInf {y : ℝ | ∃ r : ℝ, R₀ < r ∧
            y = zeLI r + C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β)}
        HasConvergingGibbsState G (Φ.localHamiltonian Finset.univ)
          (Φ.isHermitian_localHamiltonian Finset.univ) fCONV zeCONV β₀ := by
  let C_m : ℝ := cledosGeomConst m
  have hCm_ge2 : 2 ≤ C_m := cledosGeomConst_ge_two m
  have hCm_pos : 0 < C_m := by linarith
  refine ⟨C_m, hCm_pos, ?_⟩
  intro Λ S _ _ _ _ _ G hG Φ D Cvol R₀ β₀ δ fLI zeLI hvol hCvol hR₀ hLI hcledos
  dsimp only
  obtain ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, hβ₀_nonneg, hLI_all⟩ := hLI
  obtain ⟨hδ, hm, hcledos_loc⟩ := hcledos
  let fCONV : ℝ → ℝ := fun s => 2 * (fLI s + C_m * (1 + s ^ m))
  let B : ℝ → ℝ := fun r => C_m * (1 + (1 + Cvol * r ^ D) ^ m)
  let zeCONV : ℝ → ℝ := fun β =>
    sInf {y : ℝ | ∃ r : ℝ, R₀ < r ∧ y = zeLI r + B r * Real.exp (-δ * β)}
  have hB_nonneg : ∀ r : ℝ, R₀ < r → 0 ≤ B r := by
    intro r hr
    have : 0 ≤ r := by linarith
    dsimp [B]
    positivity
  obtain ⟨hze_nonneg, hze_le, hze_anti, hze_tend⟩ :=
    zeCONV_sInf_properties hR₀ hδ hzeLI_anti hzeLI_tend hB_nonneg
  have hf_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ fCONV s := by
    intro s hs
    have h1 : 0 ≤ fLI s := hfLI_nonneg s hs
    have h2 : 0 ≤ s := Set.mem_Ici.mp hs
    dsimp [fCONV]
    positivity
  have hf_mono : MonotoneOn fCONV (Set.Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    dsimp [fCONV]
    have h1 : fLI s₁ ≤ fLI s₂ := hfLI_mono hs₁ hs₂ hs₁₂
    have h2 : s₁ ^ m ≤ s₂ ^ m := pow_le_pow_left₀ hs₁ hs₁₂ m
    nlinarith
  refine ⟨hf_nonneg, hf_mono, hze_anti, hze_tend, hβ₀_nonneg, ?_⟩
  intro X hXsub hXconn A β hβ_gt_β₀
  have hβ_pos : 0 < β := lt_of_le_of_lt hβ₀_nonneg hβ_gt_β₀
  obtain ⟨x_base⟩ := hXconn.nonempty
  have hX_nonneg : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hfLI_X : 0 ≤ fLI (X.card : ℝ) := hfLI_nonneg (X.card : ℝ) (Set.mem_Ici.mpr hX_nonneg)
  by_cases hS : 2 ≤ Fintype.card S
  · have hsub_gap : ∀ (Λ' : Finset Λ), IsConnectedSubgraph G Λ' →
        (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') →
        2 ≤ Fintype.card (↥Λ' → S) ∧
        ∀ (hN : 2 ≤ Fintype.card (↥Λ' → S)),
          δ ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
                ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩ -
              (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
                ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩ := by
      intro Λ' hΛ'conn hΛ'ball
      rcases hΛ'ball with ⟨x₀, hx₀, hx₀_ball⟩
      have hΛ'_pos : 1 ≤ Λ'.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
      have hN' : 2 ≤ Fintype.card (↥Λ' → S) := by
        rw [Fintype.card_fun, Fintype.card_coe]
        calc 2 ≤ Fintype.card S := hS
          _ = (Fintype.card S) ^ 1 := (pow_one _).symm
          _ ≤ (Fintype.card S) ^ Λ'.card := Nat.pow_le_pow_right Fintype.card_pos hΛ'_pos
      refine ⟨hN', fun _ => ?_⟩
      obtain ⟨hmin0, hbins⟩ := hcledos_loc Λ' hΛ'conn ⟨x₀, hx₀, hx₀_ball⟩
      rw [hmin0, sub_zero]
      by_contra hlt
      push Not at hlt
      have hcard0 := hbins 0
      have hm0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
      rw [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hm0, zero_mul, add_zero]
        at hcard0
      let j₀ : Fin (Fintype.card (↥Λ' → S)) := ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩
      let j₁ : Fin (Fintype.card (↥Λ' → S)) := ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩
      have hsub : ({j₀, j₁} : Finset (Fin (Fintype.card (↥Λ' → S)))) ⊆
          Finset.univ.filter fun i =>
            0 ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i ∧
              (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i < δ := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · exact ⟨by linarith [hmin0], by linarith [hmin0]⟩
        · have hge0 : (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ j₀ ≤
              (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ j₁ :=
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀_antitone
              (by dsimp [j₀, j₁]; simp only [Fin.le_def]; omega)
          exact ⟨by linarith [hmin0], hlt⟩
      have hpair : ({j₀, j₁} : Finset (Fin (Fintype.card (↥Λ' → S)))).card = 2 := by
        refine Finset.card_pair ?_
        intro h
        have : (Fintype.card (↥Λ' → S) - 1 : ℕ) = Fintype.card (↥Λ' → S) - 2 :=
          congrArg Fin.val h
        omega
      have hle2 : (2 : ℝ) ≤ 1 := by
        have hcard_le : (2 : ℕ) ≤ (Finset.univ.filter fun i =>
            0 ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i ∧
              (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i < δ).card := by
          rw [← hpair]
          exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hcard_le).trans hcard0
      linarith
    have hA_le : ‖A‖ * fCONV (X.card : ℝ) * zeCONV β =
        sInf {z : ℝ | ∃ r : ℝ, R₀ < r ∧
          z = 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (zeLI r + B r * Real.exp (-δ * β)))} := by
      let c : ℝ := 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)))
      have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
      let S₀ : Set ℝ := {y : ℝ | ∃ r : ℝ, R₀ < r ∧ y = zeLI r + B r * Real.exp (-δ * β)}
      have hS₀_ne : S₀.Nonempty :=
        ⟨zeLI (R₀ + 1) + B (R₀ + 1) * Real.exp (-δ * β), R₀ + 1, by linarith, rfl⟩
      have hS₀_bdd : BddBelow S₀ := by
        refine ⟨0, ?_⟩
        rintro y ⟨r, hr, rfl⟩
        have h1 := nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend (by linarith : 0 ≤ r)
        have h2 := mul_nonneg (hB_nonneg r hr) (Real.exp_pos (-δ * β)).le
        linarith
      have hset_eq : {z : ℝ | ∃ r : ℝ, R₀ < r ∧
          z = 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (zeLI r + B r * Real.exp (-δ * β)))} =
          (fun y => c * y) '' S₀ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_image, S₀]
        constructor
        · rintro ⟨r, hr, rfl⟩
          refine ⟨zeLI r + B r * Real.exp (-δ * β), ⟨r, hr, rfl⟩, ?_⟩
          dsimp [c]; ring
        · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
          refine ⟨r, hr, ?_⟩
          dsimp [c]; ring
      have hgoal_c : ‖A‖ * fCONV (X.card : ℝ) * zeCONV β = c * zeCONV β := by
        dsimp [fCONV, c]; ring
      rw [hgoal_c, hset_eq, ← Monotone.map_csInf_of_continuousAt
        (f := fun y => c * y) (continuous_const.mul continuous_id).continuousAt
        (fun _ _ h => mul_le_mul_of_nonneg_left h hc_nonneg) hS₀_ne hS₀_bdd]
    rw [hA_le]
    let lhs : ℝ := ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
        localEmbed hXsub A).trace -
      (groundStateProj (Φ.isHermitian_localHamiltonian Finset.univ) *
        localEmbed hXsub A).trace‖
    have hmem_ne : (2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
        (zeLI (R₀ + 1) + B (R₀ + 1) * Real.exp (-δ * β)))) ∈
        {z : ℝ | ∃ r : ℝ, R₀ < r ∧
          z = 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (zeLI r + B r * Real.exp (-δ * β)))} :=
      ⟨R₀ + 1, by linarith, rfl⟩
    refine le_csInf ⟨_, hmem_ne⟩ ?_
    rintro z ⟨r, hr, rfl⟩
    have hr_pos : 0 < r := lt_of_le_of_lt hR₀ hr
    let Λ' : Finset Λ := fattening G X r
    have hΛ'sub : Λ' ⊆ Finset.univ := Finset.subset_univ _
    have hXΛ' : X ⊆ Λ' := QuantumSpin.subset_fattening G hr_pos.le
    have hΛ'conn : IsConnectedSubgraph G Λ' := connected_fattening G hG hXconn hr_pos.le
    have hΛ'ball : ∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ' :=
      ⟨x_base.1, hXΛ' x_base.2, graphBall_subset_fattening G x_base.2 hr⟩
    obtain ⟨hNΛ', hgapΛ'⟩ := hsub_gap Λ' hΛ'conn hΛ'ball
    let hH_univ := Φ.isHermitian_localHamiltonian Finset.univ
    let hH_Λ' := Φ.isHermitian_localHamiltonian Λ'
    have hembed_eq : localEmbed hXsub A = localEmbed (hXΛ'.trans hΛ'sub) A := rfl
    let T1 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
        localEmbed (hXΛ'.trans hΛ'sub) A).trace -
      (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace
    let T2 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace -
      (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace
    let T3 : ℂ := (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace -
      (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ'sub) A).trace
    have htri : lhs ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
      dsimp [lhs]
      rw [hembed_eq]
      calc ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
              localEmbed (hXΛ'.trans hΛ'sub) A).trace -
            (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ'sub) A).trace‖
          = ‖T1 + T2 + T3‖ := by
            congr 1
            dsimp [T1, T2, T3]
            ring
        _ ≤ ‖T1 + T2‖ + ‖T3‖ := norm_add_le _ _
        _ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
            gcongr
            exact norm_add_le _ _
    have hT13 : ‖T1‖ + ‖T3‖ ≤
        2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r) := by
      have hze_r_nonneg : 0 ≤ zeLI r :=
        nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend hr_pos.le
      by_cases hcompl : (Finset.univ \ Λ').Nonempty
      · have hdist : r ≤ setDist G X (Finset.univ \ Λ') :=
          QuantumSpin.le_setDist_sdiff_fattening G ⟨x_base.1, x_base.2⟩ hcompl
        have hze_le_r : zeLI (setDist G X (Finset.univ \ Λ')) ≤ zeLI r :=
          hzeLI_anti (Set.mem_Ici.mpr hr_pos.le)
            (Set.mem_Ici.mpr (hr_pos.le.trans hdist)) hdist
        have hze0 : 0 ≤ zeLI (setDist G X (Finset.univ \ Λ')) :=
          nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend (hr_pos.le.trans hdist)
        have h1 : ‖T1‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) :=
          hLI_all β hβ_gt_β₀ Λ' hΛ'sub hΛ'conn hΛ'ball X hXΛ' hXconn A
        have h3 : ‖T3‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) := by
          dsimp [T3]
          rw [norm_sub_rev]
          exact localIndistinguishability_groundState G hG Φ
            ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, hβ₀_nonneg, hLI_all⟩
            hδ hsub_gap hΛ'sub hΛ'conn hΛ'ball hXΛ' hXconn A
        have hstep1 : ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) ≤
            ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
              zeLI (setDist G X (Finset.univ \ Λ')) := by
          have hadd : fLI (X.card : ℝ) ≤ fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m) := by
            have : 0 ≤ C_m * (1 + (X.card : ℝ) ^ m) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hadd (norm_nonneg A)) hze0
        have hstep2 : ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
              zeLI (setDist G X (Finset.univ \ Λ')) ≤
            ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r :=
          mul_le_mul_of_nonneg_left hze_le_r (by positivity)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcompl
        have hΛ'_eq : Λ' = Finset.univ := Finset.Subset.antisymm hΛ'sub hcompl
        obtain ⟨h1_eq, h3_eq⟩ := trace_eq_of_finset_eq Φ hΛ'_eq.symm (hXΛ'.trans hΛ'sub) hXΛ' A β
        have hT1_0 : T1 = 0 := sub_eq_zero.mpr h1_eq
        have hT3_0 : T3 = 0 := sub_eq_zero.mpr h3_eq.symm
        rw [hT1_0, hT3_0, norm_zero, zero_add]
        have hnonneg : 0 ≤ ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r := by
          positivity
        linarith
    have hT2 : ‖T2‖ ≤
        2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
          (B r * Real.exp (-δ * β))) := by
      have hmin0_Λ' : hH_Λ'.eigenvalues₀ ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩ = 0 :=
        (hcledos_loc Λ' hΛ'conn hΛ'ball).1
      have hpart := norm_gibbsDensity_sub_groundStateProj_le_shifted hH_Λ' hδ hNΛ'
        (hgapΛ' hNΛ') β (localEmbed hXΛ' A)
      simp only [hmin0_Λ', sub_zero] at hpart
      have hratio := cledos_partition_ratio_le G Φ ⟨hδ, hm, hcledos_loc⟩
        hΛ'conn hΛ'ball hNΛ' hβ_pos
      have hZ_ge1 : 1 ≤ ∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j) := by
        have hcomp := Equiv.sum_comp (Fintype.equivOfCardEq
          (Fintype.card_fin (Fintype.card (↥Λ' → S))))
          (fun j : Λ' → S => Real.exp (-β * hH_Λ'.eigenvalues j))
        rw [← hcomp, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨Fintype.card (↥Λ' → S) - 1, by omega⟩ :
            Fin (Fintype.card (↥Λ' → S))))]
        have h0 : hH_Λ'.eigenvalues
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (↥Λ' → S))))
              ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩) = 0 := by
          rw [hH_Λ'.eigenvalues_apply_equivOfCardEq]
          exact hmin0_Λ'
        rw [h0, mul_zero, Real.exp_zero]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase
            (⟨Fintype.card (↥Λ' → S) - 1, by omega⟩ : Fin (Fintype.card (↥Λ' → S))),
            Real.exp (-β * hH_Λ'.eigenvalues
              ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (↥Λ' → S)))) j)) :=
          Finset.sum_nonneg fun j _ => Real.exp_nonneg _
        linarith
      have hT2_raw : ‖T2‖ ≤
          ‖A‖ * (2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) := by
        calc ‖T2‖
            ≤ ‖localEmbed hXΛ' A‖ *
                (2 * ((∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j)) - 1) /
                  ∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j)) := hpart
          _ ≤ ‖A‖ *
                (2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) :=
              mul_le_mul (norm_localEmbed_le hXΛ' A) hratio
                (div_nonneg (by linarith)
                  (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).le)
                (norm_nonneg A)
      have hvol_Λ' : (Λ'.card : ℝ) ≤ (X.card : ℝ) * (1 + Cvol * r ^ D) :=
        card_fattening_le G hvol X hr_pos
      have hpow_Λ' : 1 + (Λ'.card : ℝ) ^ m ≤
          (1 + (X.card : ℝ) ^ m) * (1 + (1 + Cvol * r ^ D) ^ m) := by
        have h1 : (Λ'.card : ℝ) ^ m ≤ ((X.card : ℝ) * (1 + Cvol * r ^ D)) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hvol_Λ' m
        rw [mul_pow] at h1
        have hnonneg1 : 0 ≤ (X.card : ℝ) ^ m := by positivity
        have hnonneg2 : 0 ≤ (1 + Cvol * r ^ D) ^ m := by positivity
        nlinarith
      have hCm_prod : cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) ≤
          (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (C_m * (1 + (1 + Cvol * r ^ D) ^ m)) := by
        have h1 : cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) ≤
            C_m * ((1 + (X.card : ℝ) ^ m) * (1 + (1 + Cvol * r ^ D) ^ m)) :=
          mul_le_mul le_rfl hpow_Λ' (by positivity) hCm_pos.le
        have hstep_a : C_m * (1 + (X.card : ℝ) ^ m) ≤
            (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * C_m := by
          have hpow_nonneg : 0 ≤ (X.card : ℝ) ^ m := by positivity
          calc C_m * (1 + (X.card : ℝ) ^ m)
              = (1 + (X.card : ℝ) ^ m) * C_m := by ring
            _ ≤ (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * C_m := by
                refine mul_le_mul_of_nonneg_right ?_ hCm_pos.le
                nlinarith
        calc cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m)
            ≤ (C_m * (1 + (X.card : ℝ) ^ m)) * (1 + (1 + Cvol * r ^ D) ^ m) := by linarith
          _ ≤ ((fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * C_m) *
                (1 + (1 + Cvol * r ^ D) ^ m) :=
              mul_le_mul_of_nonneg_right hstep_a (by positivity)
          _ = (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
                (C_m * (1 + (1 + Cvol * r ^ D) ^ m)) := by ring
      calc ‖T2‖
          ≤ ‖A‖ * (2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) :=
            hT2_raw
        _ = 2 * (‖A‖ * ((cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m)) * Real.exp (-δ * β))) := by
            ring
        _ ≤ 2 * (‖A‖ * (((fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
              (C_m * (1 + (1 + Cvol * r ^ D) ^ m))) * Real.exp (-δ * β))) := by
            gcongr
        _ = 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
              (B r * Real.exp (-δ * β))) := by
            dsimp [B]
            ring
    calc lhs
        ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := htri
      _ = (‖T1‖ + ‖T3‖) + ‖T2‖ := by ring
      _ ≤ 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r) +
            2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
              (B r * Real.exp (-δ * β))) := by linarith
      _ = 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (zeLI r + B r * Real.exp (-δ * β))) := by ring
  · have hS1 : Fintype.card S = 1 := by
      have : 0 < Fintype.card S := Fintype.card_pos
      omega
    rw [gibbsDensityMatrix_eq_one_of_card_one hS1 (Φ.isHermitian_localHamiltonian Finset.univ),
      groundStateProj_eq_one_of_card_one _ hS1, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg A) (by dsimp [fCONV]; positivity)) (hze_nonneg β)

/-- Under uniform local indistinguishability `(LI)` and uniform subregion spectral gap `(UGGS)`,
`H = H_\Phi(\Lambda)` satisfies `(CONV)` for every `α ∈ (0, 1)` with stretched-exponential
prefactor `fCONV(s) = 2 (fLI(s) + \exp(\log(q) \alpha s^{1/\alpha}))` and decay rate
`zeCONV(\beta) = \inf_{r > R_0} (zeLI(r) +`
`\exp(\log(q)(1-\alpha)(1 + C_{\mathrm{vol}} r^D)^{\frac{1}{1-\alpha}}) e^{-g \beta})`. -/
theorem niceCONV_of_UGGS {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : SimpleGraph Λ) (hG : G.Connected)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    {D : ℕ} {Cvol R₀ β₀ g α : ℝ} {fLI zeLI : ℝ → ℝ}
    (hvol : IsVolumeGrowthGraph G D Cvol)
    (hCvol : 0 ≤ Cvol) (hR₀ : 0 ≤ R₀)
    (hLI : HasUniformLocalIndistinguishability G Φ R₀ β₀ fLI zeLI)
    (hg : 0 < g)
    (hUGGS : HasUniformGappedGroundState G Φ g R₀)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let fCONV : ℝ → ℝ := fun s =>
      2 * (fLI s + Real.exp (Real.log (Fintype.card S : ℝ) * α * s ^ (1 / α)))
    let zeCONV : ℝ → ℝ := fun β =>
      sInf {y : ℝ | ∃ r : ℝ, R₀ < r ∧
        y = zeLI r +
          Real.exp (Real.log (Fintype.card S : ℝ) * (1 - α) *
            (1 + Cvol * r ^ D) ^ (1 / (1 - α))) * Real.exp (-g * β)}
    HasConvergingGibbsState G (Φ.localHamiltonian Finset.univ)
      (Φ.isHermitian_localHamiltonian Finset.univ) fCONV zeCONV β₀ := by
  intro fCONV zeCONV
  have hS : 2 ≤ Fintype.card S := by
    obtain ⟨x₀⟩ := hG.nonempty
    have hN_univ := (hUGGS Finset.univ (isConnectedSubgraph_univ G hG)
      ⟨x₀, Finset.mem_univ x₀, Finset.subset_univ _⟩).1
    by_contra hlt
    have hcardS : Fintype.card S = 1 := by
      have : 0 < Fintype.card S := Fintype.card_pos
      omega
    simp [hcardS] at hN_univ
  obtain ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, hβ₀_nonneg, hLI_all⟩ := hLI
  obtain ⟨hα0, hα1⟩ := hα
  have h1α0 : 0 < 1 - α := by linarith
  have hlogS : 0 < Real.log (Fintype.card S : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card S))
  let B : ℝ → ℝ := fun r =>
    Real.exp (Real.log (Fintype.card S : ℝ) * (1 - α) * (1 + Cvol * r ^ D) ^ (1 / (1 - α)))
  have hB_nonneg : ∀ r : ℝ, R₀ < r → 0 ≤ B r := fun r _ => (Real.exp_pos _).le
  obtain ⟨hze_nonneg, hze_le, hze_anti, hze_tend⟩ :=
    zeCONV_sInf_properties hR₀ hg hzeLI_anti hzeLI_tend hB_nonneg
  have hf_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ fCONV s := by
    intro s hs
    have h1 : 0 ≤ fLI s := hfLI_nonneg s hs
    dsimp [fCONV]
    positivity
  have hf_mono : MonotoneOn fCONV (Set.Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    dsimp [fCONV]
    have h1 : fLI s₁ ≤ fLI s₂ := hfLI_mono hs₁ hs₂ hs₁₂
    have h2 : s₁ ^ (1 / α) ≤ s₂ ^ (1 / α) :=
      Real.rpow_le_rpow hs₁ hs₁₂ (by positivity)
    have h3 : Real.exp (Real.log (Fintype.card S : ℝ) * α * s₁ ^ (1 / α)) ≤
        Real.exp (Real.log (Fintype.card S : ℝ) * α * s₂ ^ (1 / α)) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  refine ⟨hf_nonneg, hf_mono, hze_anti, hze_tend, hβ₀_nonneg, ?_⟩
  intro X hXsub hXconn A β hβ_gt_β₀
  have hβ_pos : 0 < β := lt_of_le_of_lt hβ₀_nonneg hβ_gt_β₀
  obtain ⟨x_base⟩ := hXconn.nonempty
  have hX_nonneg : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  let F_X : ℝ := Real.exp (Real.log (Fintype.card S : ℝ) * α * (X.card : ℝ) ^ (1 / α))
  have hFX_ge1 : 1 ≤ F_X := by
    dsimp [F_X]
    rw [Real.one_le_exp_iff]
    positivity
  have hfLI_X : 0 ≤ fLI (X.card : ℝ) := hfLI_nonneg (X.card : ℝ) (Set.mem_Ici.mpr hX_nonneg)
  let c : ℝ := ‖A‖ * (fLI (X.card : ℝ) + F_X)
  have hc_nonneg : 0 ≤ c := mul_nonneg (norm_nonneg A) (by linarith)
  have hA_le : ‖A‖ * fCONV (X.card : ℝ) * zeCONV β =
      sInf {z : ℝ | ∃ r : ℝ, R₀ < r ∧ z = 2 * (c * (zeLI r + B r * Real.exp (-g * β)))} := by
    let S₀ : Set ℝ := {y : ℝ | ∃ r : ℝ, R₀ < r ∧ y = zeLI r + B r * Real.exp (-g * β)}
    have hS₀_ne : S₀.Nonempty :=
      ⟨zeLI (R₀ + 1) + B (R₀ + 1) * Real.exp (-g * β), R₀ + 1, by linarith, rfl⟩
    have hS₀_bdd : BddBelow S₀ := by
      refine ⟨0, ?_⟩
      rintro y ⟨r, hr, rfl⟩
      have h1 := nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend (by linarith : 0 ≤ r)
      have h2 := mul_nonneg (hB_nonneg r hr) (Real.exp_pos (-g * β)).le
      linarith
    have hset_eq : {z : ℝ | ∃ r : ℝ, R₀ < r ∧
        z = 2 * (c * (zeLI r + B r * Real.exp (-g * β)))} =
        (fun y => (2 * c) * y) '' S₀ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_image, S₀]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨zeLI r + B r * Real.exp (-g * β), ⟨r, hr, rfl⟩, by ring⟩
      · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨r, hr, by ring⟩
    have hgoal_eq : ‖A‖ * fCONV (X.card : ℝ) * zeCONV β = (2 * c) * zeCONV β := by
      dsimp [fCONV, c, F_X]
      ring
    rw [hgoal_eq, hset_eq, ← Monotone.map_csInf_of_continuousAt
      (f := fun y => (2 * c) * y) (continuous_const.mul continuous_id).continuousAt
      (fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity)) hS₀_ne hS₀_bdd]
  rw [hA_le]
  let lhs : ℝ := ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
      localEmbed hXsub A).trace -
    (groundStateProj (Φ.isHermitian_localHamiltonian Finset.univ) *
      localEmbed hXsub A).trace‖
  have hmem_ne : (2 * (c * (zeLI (R₀ + 1) + B (R₀ + 1) * Real.exp (-g * β)))) ∈
      {z : ℝ | ∃ r : ℝ, R₀ < r ∧ z = 2 * (c * (zeLI r + B r * Real.exp (-g * β)))} :=
    ⟨R₀ + 1, by linarith, rfl⟩
  refine le_csInf ⟨_, hmem_ne⟩ ?_
  rintro z ⟨r, hr, rfl⟩
  have hr_pos : 0 < r := lt_of_le_of_lt hR₀ hr
  let Λ' : Finset Λ := fattening G X r
  have hΛ'sub : Λ' ⊆ Finset.univ := Finset.subset_univ _
  have hXΛ' : X ⊆ Λ' := QuantumSpin.subset_fattening G hr_pos.le
  have hΛ'conn : IsConnectedSubgraph G Λ' := connected_fattening G hG hXconn hr_pos.le
  have hΛ'ball : ∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ' :=
    ⟨x_base.1, hXΛ' x_base.2, graphBall_subset_fattening G x_base.2 hr⟩
  obtain ⟨hNΛ', hgapΛ'⟩ := hUGGS Λ' hΛ'conn hΛ'ball
  let hH_univ := Φ.isHermitian_localHamiltonian Finset.univ
  let hH_Λ' := Φ.isHermitian_localHamiltonian Λ'
  have hembed_eq : localEmbed hXsub A = localEmbed (hXΛ'.trans hΛ'sub) A := rfl
  let T1 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
      localEmbed (hXΛ'.trans hΛ'sub) A).trace -
    (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace
  let T2 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace -
    (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace
  let T3 : ℂ := (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace -
    (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ'sub) A).trace
  have htri : lhs ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    dsimp [lhs]
    rw [hembed_eq]
    calc ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
            localEmbed (hXΛ'.trans hΛ'sub) A).trace -
          (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ'sub) A).trace‖
        = ‖T1 + T2 + T3‖ := by
          congr 1
          dsimp [T1, T2, T3]
          ring
      _ ≤ ‖T1 + T2‖ + ‖T3‖ := norm_add_le _ _
      _ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
          gcongr
          exact norm_add_le _ _
  have hT13 : ‖T1‖ + ‖T3‖ ≤ 2 * (c * zeLI r) := by
    have hze_r_nonneg : 0 ≤ zeLI r :=
      nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend hr_pos.le
    by_cases hcompl : (Finset.univ \ Λ').Nonempty
    · have hdist : r ≤ setDist G X (Finset.univ \ Λ') :=
        QuantumSpin.le_setDist_sdiff_fattening G ⟨x_base.1, x_base.2⟩ hcompl
      have hze_le_r : zeLI (setDist G X (Finset.univ \ Λ')) ≤ zeLI r :=
        hzeLI_anti (Set.mem_Ici.mpr hr_pos.le)
          (Set.mem_Ici.mpr (hr_pos.le.trans hdist)) hdist
      have h1 : ‖T1‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) :=
        hLI_all β hβ_gt_β₀ Λ' hΛ'sub hΛ'conn hΛ'ball X hXΛ' hXconn A
      have h3 : ‖T3‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) := by
        dsimp [T3]
        rw [norm_sub_rev]
        exact localIndistinguishability_groundState G hG Φ
          ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, hβ₀_nonneg, hLI_all⟩
          hg hUGGS hΛ'sub hΛ'conn hΛ'ball hXΛ' hXconn A
      have hstep1 : ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) ≤
          ‖A‖ * fLI (X.card : ℝ) * zeLI r :=
        mul_le_mul_of_nonneg_left hze_le_r (mul_nonneg (norm_nonneg A) hfLI_X)
      have hstep2 : ‖A‖ * fLI (X.card : ℝ) * zeLI r ≤ c * zeLI r := by
        dsimp [c]
        have : fLI (X.card : ℝ) ≤ fLI (X.card : ℝ) + F_X := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left this (norm_nonneg A)) hze_r_nonneg
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcompl
      have hΛ'_eq : Λ' = Finset.univ := Finset.Subset.antisymm hΛ'sub hcompl
      obtain ⟨h1_eq, h3_eq⟩ := trace_eq_of_finset_eq Φ hΛ'_eq.symm (hXΛ'.trans hΛ'sub) hXΛ' A β
      have hT1_0 : T1 = 0 := sub_eq_zero.mpr h1_eq
      have hT3_0 : T3 = 0 := sub_eq_zero.mpr h3_eq.symm
      rw [hT1_0, hT3_0, norm_zero, zero_add]
      have hnonneg : 0 ≤ c * zeLI r := mul_nonneg hc_nonneg hze_r_nonneg
      linarith
  have hT2 : ‖T2‖ ≤ 2 * (c * (B r * Real.exp (-g * β))) := by
    have hcard_bound := norm_gibbsDensity_sub_groundStateProj_le_card hH_Λ' hg hNΛ'
      (hgapΛ' hNΛ') hβ_pos (localEmbed hXΛ' A)
    have hdim_eq : (Fintype.card (↥Λ' → S) : ℝ) =
        Real.exp (Real.log (Fintype.card S : ℝ) * (Λ'.card : ℝ)) := by
      have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card S)
      rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
        ← Real.rpow_natCast, Real.rpow_def_of_pos hS_pos]
    have hvol_Λ' : (Λ'.card : ℝ) ≤ (X.card : ℝ) * (1 + Cvol * r ^ D) :=
      card_fattening_le G hvol X hr_pos
    have hyoung : (X.card : ℝ) * (1 + Cvol * r ^ D) ≤
        α * (X.card : ℝ) ^ (1 / α) + (1 - α) * (1 + Cvol * r ^ D) ^ (1 / (1 - α)) := by
      have ha : 0 ≤ (X.card : ℝ) ^ (1 / α) := by positivity
      have hb : 0 ≤ (1 + Cvol * r ^ D) ^ (1 / (1 - α)) := by positivity
      have hw : α + (1 - α) = 1 := by ring
      have hym := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α0.le ha hb hw
      have hpow_a : ((X.card : ℝ) ^ (1 / α)) ^ α = (X.card : ℝ) := by
        rw [← Real.rpow_mul hX_nonneg, one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hpow_b : ((1 + Cvol * r ^ D) ^ (1 / (1 - α))) ^ (1 - α) = 1 + Cvol * r ^ D := by
        have hbase : 0 ≤ 1 + Cvol * r ^ D := by positivity
        rw [← Real.rpow_mul hbase, one_div_mul_cancel h1α0.ne', Real.rpow_one]
      rwa [hpow_a, hpow_b] at hym
    have hdim_le : (Fintype.card (↥Λ' → S) : ℝ) ≤ F_X * B r := by
      rw [hdim_eq]
      dsimp [F_X, B]
      rw [← Real.exp_add, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_left (hvol_Λ'.trans hyoung) hlogS.le
      linarith [show Real.log (Fintype.card S : ℝ) *
          (α * (X.card : ℝ) ^ (1 / α) + (1 - α) * (1 + Cvol * r ^ D) ^ (1 / (1 - α))) =
          Real.log (Fintype.card S : ℝ) * α * (X.card : ℝ) ^ (1 / α) +
            Real.log (Fintype.card S : ℝ) * (1 - α) *
              (1 + Cvol * r ^ D) ^ (1 / (1 - α)) by ring]
    have hFX_le_c : F_X ≤ fLI (X.card : ℝ) + F_X := by linarith
    calc ‖T2‖
        ≤ ‖localEmbed hXΛ' A‖ *
            (2 * (Fintype.card (↥Λ' → S) : ℝ) * Real.exp (-g * β)) := hcard_bound
      _ ≤ ‖A‖ * (2 * (F_X * B r) * Real.exp (-g * β)) := by
          gcongr
          exact norm_localEmbed_le hXΛ' A
      _ = 2 * ((‖A‖ * F_X) * (B r * Real.exp (-g * β))) := by ring
      _ ≤ 2 * (c * (B r * Real.exp (-g * β))) := by
          dsimp [c]
          gcongr
  calc lhs
      ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := htri
    _ = (‖T1‖ + ‖T3‖) + ‖T2‖ := by ring
    _ ≤ 2 * (c * zeLI r) + 2 * (c * (B r * Real.exp (-g * β))) := by linarith
    _ = 2 * (c * (zeLI r + B r * Real.exp (-g * β))) := by ring

end PropNiceConv

end Papers.arxiv_2610_25249
