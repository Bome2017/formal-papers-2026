module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.FractionalGraphs
public import Papers.arxiv_2602_11975.LineTreewidthCircuit
public import Papers.arxiv_2602_11975.MixedBounds
public import Papers.arxiv_2602_11975.RectMatMulBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Order Circuit Complexity Bounds (Section 6.3 and Theorem 1.7)

This module formalizes Section 6.3 (`Deriving Concrete Bounds`) and Theorem 1.7 (`thm:intro-45ub`):
- `asympCircuit_eq_of_isEquiv`, `circuitExponent_le_of_kronPow_restriction`, and
  `asympCircuit_le_rpow_of_circuitExponent_le`.
- `starSumGraph k d` (`S_d^k`), `eq_cat_res` (`T^{⊗ k} ≤ T_{S_d^k, n}`), and
  `card_mode_starSumGraph_ge`.
- `lem_compute_helper`: `C̃(T_{G, n}) ≤ n^{ω(ℋ) + |E(G₂)| + ltw(G₃) + 1}` for
  `G = G₁ + G₂ + G₃`.
- `thm_4_mode_exponent` (`thm:4-mode-exponent`: `η(T) ≤ 1/4 + ω(1/2) ≤ 2.296681`),
  `thm_5_mode_exponent` (`thm:5-mode-exponent`: `η(T) ≤ (3 + ω + ω(2))/3 ≤ 2.877389`), and
  `thm_intro_45ub` (Theorem 1.7: `2.2967` for `d = 4` and `2.8774` for `d = 5`).
- `witness_mixed_and_small_order`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset Filter SimpleGraph

/-! ### Equivalence Invariance and Kronecker-Power Circuit Reduction -/

/-- Equivalent tensors have equal asymptotic circuit complexity. -/
theorem asympCircuit_eq_of_isEquiv {F : Type*} [CommSemiring F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : ι → Type*} {Y : κ → Type*} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) :
    asympCircuit S = asympCircuit T := by
  have hcc : ∀ k : ℕ, circuitComplexity (S.kronPow k) = circuitComplexity (T.kronPow k) := by
    intro k
    rcases h with ⟨φ, eX, hval⟩
    refine circuitComplexity_eq_of_isEquiv ⟨φ, fun j =>
      { toFun := fun f t => eX j (f t)
        invFun := fun g t => (eX j).symm (g t)
        left_inv := fun f => by funext t; simp
        right_inv := fun g => by funext t; simp }, fun idx => ?_⟩
    simp only [Tensor.kronPow_apply]
    exact Finset.prod_congr rfl fun t _ => hval (fun i => idx i t)
  simp only [asympCircuit_eq_limsup, hcc]

/-- Naive single-layer linear DAG evaluating `∑ x : X, v a x * Z (y, x)` for all `y : Y` and
`a : Fin r`, with wire size `≤ |Y| * r * |X|`. -/
private theorem exists_naive_mode_dag {F X Y : Type*} [CommSemiring F]
    [Fintype X] [Fintype Y] {r : ℕ} (v : Fin r → X → F) :
    ∃ (D : ArithDAG F (Y × X)) (out : Y → Fin r → Fin D.numGates),
      D.size ≤ Fintype.card Y * r * Fintype.card X ∧
      ∀ (y : Y) (a : Fin r),
        D.evalGate (out y a) = ∑ x : X, MvPolynomial.C (v a x) * MvPolynomial.X (y, x) := by
  classical
  let eIn := Fintype.equivFin (Y × X)
  let eOut := Fintype.equivFin (Y × Fin r)
  let nIn := Fintype.card (Y × X)
  let nOut := Fintype.card (Y × Fin r)
  let D : ArithDAG F (Y × X) :=
    { numGates := nIn + nOut
      gates := fun g =>
        if h : g.1 < nIn then .input (eIn.symm ⟨g.1, h⟩)
        else
          let p := eOut.symm ⟨g.1 - nIn, by have := g.2; omega⟩
          .add ((Finset.univ : Finset X).toList.map fun x =>
            (⟨(eIn (p.1, x)).1, Nat.lt_of_lt_of_le (eIn (p.1, x)).2 (Nat.le_of_not_lt h)⟩,
              v p.2 x)) }
  refine ⟨D, fun y a => ⟨nIn + (eOut (y, a)).1, Nat.add_lt_add_left (eOut (y, a)).2 nIn⟩,
    ?_, ?_⟩
  · have hsz : D.size = nOut * Fintype.card X := by
      change (∑ g : Fin (nIn + nOut), (D.gates g).wireCount) = _
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin nIn, (D.gates (Fin.castAdd nOut i)).wireCount) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [D, i.2]
      have h2 : (∑ j : Fin nOut, (D.gates (Fin.natAdd nIn j)).wireCount) =
          nOut * Fintype.card X := by
        have ht : ∀ j : Fin nOut, (D.gates (Fin.natAdd nIn j)).wireCount = Fintype.card X := by
          intro j
          have hnot : ¬ nIn + j.1 < nIn := by omega
          simp [D, hnot]
        simp_rw [ht]; simp
      rw [h1, h2, zero_add]
    rw [hsz]; dsimp only [nOut]; rw [Fintype.card_prod, Fintype.card_fin]
  · intro y a
    let idx : Fin D.numGates := ⟨nIn + (eOut (y, a)).1, Nat.add_lt_add_left (eOut (y, a)).2 nIn⟩
    have hnot : ¬ nIn + (eOut (y, a)).1 < nIn := by omega
    have hsub : (⟨nIn + (eOut (y, a)).1 - nIn, by omega⟩ : Fin nOut) = eOut (y, a) :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    have hg : D.gates idx =
        .add ((Finset.univ : Finset X).toList.map fun x =>
          (⟨(eIn (y, x)).1, Nat.lt_of_lt_of_le (eIn (y, x)).2 (Nat.le_of_not_lt hnot)⟩,
            v a x)) := by
      simp only [D, idx, hnot, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
    rw [ArithDAG.evalGate_add D idx hg, List.map_map]
    have hsumToList : ∀ f : X → MvPolynomial (Y × X) F,
        ((Finset.univ : Finset X).toList.map f).sum = ∑ x : X, f x := fun f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hsumToList]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hlt : (eIn (y, x)).1 < nIn := (eIn (y, x)).2
    have hgi : D.gates ⟨(eIn (y, x)).1, Nat.lt_add_right nOut hlt⟩ = .input (y, x) := by
      simp only [D, hlt, ↓reduceDIte]
      have hfin : (⟨(eIn (y, x)).1, hlt⟩ : Fin nIn) = eIn (y, x) := Fin.ext rfl
      rw [hfin, Equiv.symm_apply_apply]
    rw [ArithDAG.evalGate_input D _ hgi]

private theorem circuitComplexity_kronPow_one_le {F : Type*} [CommSemiring F] {d : ℕ}
    (T : UniformTensor F d 1) (k : ℕ) :
    circuitComplexity (T.kronPow k) ≤ d + 1 := by
  let u0 : ∀ _ : Fin d, Fin k → Fin 1 := fun _ _ => 0
  let C : ArithCircuit F (Σ _ : Fin d, Fin k → Fin 1) :=
    { numGates := d + 2
      gates := fun g =>
        if h1 : g.1 < d then .input ⟨⟨g.1, h1⟩, fun _ => 0⟩
        else if h2 : g.1 = d then
          .mul ((List.finRange d).map fun i => (⟨i.1, by omega⟩, (1 : F)))
        else .add [(⟨d, by have := g.2; omega⟩, (T.kronPow k) u0)]
      output := ⟨d + 1, Nat.lt_succ_self _⟩ }
  have hCe : C.eval = (T.kronPow k).toMvPolynomial := by
    have hg_out : C.gates C.output =
        .add [(⟨d, by dsimp only [C]; omega⟩, (T.kronPow k) u0)] := by
      simp only [C, show ¬ d + 1 < d by omega, show ¬ d + 1 = d by omega, ↓reduceDIte]
    have hg_mul : C.gates ⟨d, by dsimp only [C]; omega⟩ =
        .mul ((List.finRange d).map fun i => (⟨i.1, by dsimp only [C]; omega⟩, (1 : F))) := by
      simp only [C, Nat.lt_irrefl, ↓reduceDIte]
    change C.evalGate C.output = _
    rw [ArithCircuit.evalGate_add C C.output hg_out]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ArithCircuit.evalGate_mul C ⟨d, by dsimp only [C]; omega⟩ hg_mul, List.map_map]
    dsimp only [Function.comp_def]
    rw [← Fin.prod_univ_def, Tensor.toMvPolynomial_eq_sum, Finset.sum_eq_single u0]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_one, one_mul]
      have hgi : C.gates ⟨i.1, by dsimp only [C]; have := i.2; omega⟩ =
          .input ⟨i, fun _ => 0⟩ := by simp [C, i.2]
      rw [ArithCircuit.evalGate_input C _ hgi]
    · intro u _ hne
      exact absurd (funext fun i => funext fun t => Subsingleton.elim (u i t) (u0 i t)) hne
    · intro hm'; exact absurd (Finset.mem_univ u0) hm'
  have hCsz : C.size = d + 1 := by
    simp only [ArithCircuit.size_eq_sum]
    change ∑ g : Fin (d + 2), (C.gates g).wireCount = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hs0 : (∑ g : Fin d, (C.gates g.castSucc.castSucc).wireCount) = 0 :=
      Finset.sum_eq_zero fun g _ => by simp [C, g.2]
    have hs1 : (C.gates (Fin.last d).castSucc).wireCount = d := by
      simp [C]
    have hs2 : (C.gates (Fin.last (d + 1))).wireCount = 1 := by
      simp [C, show ¬ d + 1 < d by omega]
    rw [hs0, hs1, hs2, zero_add]
  exact (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz

/-- Reduction from a Kronecker power restriction `T^{⊗ m} ≤ U` onto a concise tensor `U` with
`|Y i| ≥ n^m` and `C̃(U) ≤ n^α` to the circuit exponent bound `η(T) ≤ α / m` (for all `n : ℕ`). -/
theorem circuitExponent_le_of_kronPow_restriction {F : Type*} [Field F]
    {d m n : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {α : ℝ} (hα : 0 ≤ α)
    (T : UniformTensor F d n) {Y : Fin d → Type*} [∀ i, Fintype (Y i)]
    (U : Tensor F Y) (hU_conc : U.IsConcise)
    (hdim : ∀ i : Fin d, n ^ m ≤ Fintype.card (Y i))
    (hres : IsRestriction (T.kronPow m) U)
    (hU_le : asympCircuit U ≤ (n : ℝ) ^ α) :
    circuitExponent T ≤ α / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hβ0_nn : 0 ≤ α / (m : ℝ) := div_nonneg hα hm_pos.le
  by_cases hn2 : n < 2
  · have hmem0 : (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · refine ⟨le_rfl, 0, fun k hk => ?_⟩
        have hEmpty : IsEmpty (∀ _ : Fin d, Fin k → Fin 0) :=
          ⟨fun u => Fin.elim0 (u ⟨0, by omega⟩ ⟨0, hk⟩)⟩
        have h0 : (T.kronPow k).toMvPolynomial = 0 := by
          rw [Tensor.toMvPolynomial_eq_sum]
          exact Finset.sum_eq_zero fun u _ => hEmpty.elim u
        have hle := circuitComplexity_le_of_circuit (T := T.kronPow k)
          (ArithCircuit.const (0 : F)) (by rw [ArithCircuit.eval_const, h0, map_zero])
        simp only [ArithCircuit.size_const, Nat.le_zero] at hle
        simp [hle]
      · refine ⟨le_rfl, (d + 1 : ℝ), fun k _ => ?_⟩
        simp only [zero_mul, Nat.cast_one, Real.one_rpow, mul_one]
        exact_mod_cast circuitComplexity_kronPow_one_le T k
    have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} :=
      ⟨0, fun _ h => h.1⟩
    exact (csInf_le hbdd hmem0).trans hβ0_nn
  have hn_ge2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hTm_le : asympCircuit (T.kronPow m) ≤ (n : ℝ) ^ α := by
    have hcard : ∀ i : Fin d, Fintype.card (Fin m → Fin n) ≤ Fintype.card (Y i) := fun i => by
      simpa [Fintype.card_fun, Fintype.card_fin] using hdim i
    have h2 : 2 ≤ Fintype.card (Fin d) := by simpa using hd
    exact (fact_res_submult_circuit_of_isConcise h2 hU_conc hcard hres).trans hU_le
  have hm_le_α : (m : ℝ) ≤ α := by
    let i0 : Fin d := ⟨0, by omega⟩
    have hc1 : (n : ℝ) ^ m ≤ (Fintype.card (Y i0) : ℝ) := by exact_mod_cast hdim i0
    have hc2 : (Fintype.card (Y i0) : ℝ) ≤ asympCircuit U :=
      card_le_asympCircuit_of_isConcise (by simpa using hd) hU_conc i0
    have hpow : (n : ℝ) ^ (m : ℝ) ≤ (n : ℝ) ^ α := by
      rw [Real.rpow_natCast]; exact hc1.trans (hc2.trans hU_le)
    exact (Real.rpow_le_rpow_left_iff hn1).mp hpow
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let β : ℝ := α / (m : ℝ) + ε
  have hβ_nn : 0 ≤ β := by positivity
  have hlt : asympCircuit (T.kronPow m) < (n : ℝ) ^ (α + (m : ℝ) * ε) :=
    hTm_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn1 (by nlinarith))
  have hev := Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_asympCircuit (T.kronPow m))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK : ∀ q : ℕ, K ≤ q →
      (circuitComplexity ((T.kronPow m).kronPow q) : ℝ) ^ (q : ℝ)⁻¹ <
        (n : ℝ) ^ (α + (m : ℝ) * ε) :=
    fun q hq => hK₀ q ((le_max_left K₀ 1).trans hq)
  let R_max : ℕ := (Finset.range m).sup (fun r => tensorRank (T.kronPow r)) + 1
  let C_init : ℝ := (Finset.range (m * K + 1)).sup' ⟨0, by simp⟩
    (fun k => (circuitComplexity (T.kronPow k) : ℝ)) + 1
  let C_big : ℝ := max C_init ((R_max : ℝ) * (2 + (d : ℝ) * (n : ℝ) ^ m))
  have hmem : β ∈ {γ : ℝ | 0 ≤ γ ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (γ * (k : ℝ))} := by
    refine ⟨hβ_nn, C_big, fun k hk => ?_⟩
    by_cases hkK : m * K ≤ k
    · let q : ℕ := k / m
      let r : ℕ := k % m
      have hdecomp : m * q + r = k := Nat.div_add_mod k m
      have hqK : K ≤ q := by
        have h := Nat.div_le_div_right (c := m) hkK
        rwa [Nat.mul_div_right K (by omega)] at h
      have hq1 : 1 ≤ q := hK1.trans hqK
      have hr_lt : r < m := Nat.mod_lt k (by omega)
      have heq_cc : circuitComplexity (T.kronPow k) =
          circuitComplexity (((T.kronPow m).kronPow q).kron (T.kronPow r)) := by
        have hcomm : IsEquiv ((T.kronPow r).kron ((T.kronPow m).kronPow q))
            (((T.kronPow m).kronPow q).kron (T.kronPow r)) :=
          ⟨Equiv.refl (Fin d), fun _ => Equiv.prodComm _ _, fun idx => by
            simp only [Tensor.kron_apply, Equiv.refl_apply, Equiv.prodComm_symm,
              Equiv.prodComm_apply,
              Prod.fst_swap, Prod.snd_swap]
            exact mul_comm _ _⟩
        rw [← hdecomp]
        exact circuitComplexity_eq_of_isEquiv ((isEquiv_kronPow_mul_add T m q r).trans hcomm)
      obtain ⟨c, v, hTr⟩ := hasRankLe_tensorRank (T.kronPow r)
      have hD_ex : ∀ i : Fin d,
          ∃ (Di : ArithDAG F ((Fin q → Fin m → Fin n) × (Fin r → Fin n)))
            (outi : (Fin q → Fin m → Fin n) → Fin (tensorRank (T.kronPow r)) → Fin Di.numGates),
            Di.size ≤ n ^ (m * q) * tensorRank (T.kronPow r) * n ^ r ∧
            ∀ (y : Fin q → Fin m → Fin n) (a : Fin (tensorRank (T.kronPow r))),
              Di.evalGate (outi y a) =
                ∑ x : Fin r → Fin n, MvPolynomial.C (v a i x) * MvPolynomial.X (y, x) := by
        intro i
        obtain ⟨Di, outi, hsz, hev'⟩ := exists_naive_mode_dag
          (Y := Fin q → Fin m → Fin n) (fun a x => v a i x)
        refine ⟨Di, outi, ?_, hev'⟩
        have hY : Fintype.card (Fin q → Fin m → Fin n) = n ^ (m * q) := by
          simp [Fintype.card_fin, ← pow_mul]
        have hX : Fintype.card (Fin r → Fin n) = n ^ r := by simp
        rwa [hY, hX] at hsz
      choose D out hDsz hDev using hD_ex
      have hlem := lem_rank_and_circuit ((T.kronPow m).kronPow q) c v hTr D out hDev
      rw [← heq_cc] at hlem
      have hsumD : ∑ i : Fin d, (D i).size ≤
          d * (n ^ (m * q) * tensorRank (T.kronPow r) * n ^ r) := by
        calc ∑ i : Fin d, (D i).size
            ≤ ∑ _ : Fin d, n ^ (m * q) * tensorRank (T.kronPow r) * n ^ r :=
              Finset.sum_le_sum fun i _ => hDsz i
          _ = d * (n ^ (m * q) * tensorRank (T.kronPow r) * n ^ r) := by simp
      have hR_le : (tensorRank (T.kronPow r) : ℝ) ≤ (R_max : ℝ) := by
        exact_mod_cast (le_trans
          (Finset.le_sup (f := fun l => tensorRank (T.kronPow l)) (Finset.mem_range.mpr hr_lt))
          (Nat.le_succ _))
      have hnr_le : (n : ℝ) ^ r ≤ (n : ℝ) ^ m := pow_le_pow_right₀ hn1.le hr_lt.le
      have hpow_q : (n : ℝ) ^ ((α + (m : ℝ) * ε) * (q : ℝ)) ≤ (n : ℝ) ^ (β * (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1.le ?_
        have hmq_le : (m : ℝ) * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m * q ≤ k by omega)
        have h1 : (α + (m : ℝ) * ε) * (q : ℝ) = β * ((m : ℝ) * (q : ℝ)) := by
          dsimp only [β]; field_simp [hm_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hmq_le hβ_nn
      have hCCq : (circuitComplexity ((T.kronPow m).kronPow q) : ℝ) ≤
          (n : ℝ) ^ (β * (k : ℝ)) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hltq := hK q hqK
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hltq.le hqpos.le
        rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hqpos.ne', Real.rpow_one,
          ← Real.rpow_mul hn_pos.le] at h1
        exact h1.trans hpow_q
      have hnmq : (n : ℝ) ^ (m * q) ≤ (n : ℝ) ^ (β * (k : ℝ)) := by
        rw [← Real.rpow_natCast]
        refine (Real.rpow_le_rpow_of_exponent_le hn1.le ?_).trans hpow_q
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg q)
      have h1pow : (1 : ℝ) ≤ (n : ℝ) ^ (β * (k : ℝ)) :=
        Real.one_le_rpow hn1.le (mul_nonneg hβ_nn (Nat.cast_nonneg k))
      have hreal : (circuitComplexity (T.kronPow k) : ℝ) ≤
          (tensorRank (T.kronPow r) : ℝ) *
              ((circuitComplexity ((T.kronPow m).kronPow q) : ℝ) + 1) +
            (d : ℝ) * ((n : ℝ) ^ (m * q) * (tensorRank (T.kronPow r) : ℝ) * (n : ℝ) ^ r) := by
        exact_mod_cast hlem.trans (Nat.add_le_add_left hsumD _)
      have hA : (tensorRank (T.kronPow r) : ℝ) *
            ((circuitComplexity ((T.kronPow m).kronPow q) : ℝ) + 1) ≤
          (R_max : ℝ) * (2 * (n : ℝ) ^ (β * (k : ℝ))) :=
        mul_le_mul hR_le (by linarith) (by positivity) (by positivity)
      have hB : (d : ℝ) * ((n : ℝ) ^ (m * q) * (tensorRank (T.kronPow r) : ℝ) * (n : ℝ) ^ r) ≤
          (d : ℝ) * ((n : ℝ) ^ (β * (k : ℝ)) * (R_max : ℝ) * (n : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hnmq hR_le (Nat.cast_nonneg _) (by positivity)) hnr_le
            (by positivity) (by positivity)) (Nat.cast_nonneg d)
      have hC_le : (R_max : ℝ) * (2 + (d : ℝ) * (n : ℝ) ^ m) ≤ C_big := le_max_right _ _
      calc (circuitComplexity (T.kronPow k) : ℝ)
          ≤ (R_max : ℝ) * (2 * (n : ℝ) ^ (β * (k : ℝ))) +
              (d : ℝ) * ((n : ℝ) ^ (β * (k : ℝ)) * (R_max : ℝ) * (n : ℝ) ^ m) :=
            hreal.trans (add_le_add hA hB)
        _ = ((R_max : ℝ) * (2 + (d : ℝ) * (n : ℝ) ^ m)) * (n : ℝ) ^ (β * (k : ℝ)) := by ring
        _ ≤ C_big * (n : ℝ) ^ (β * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
    · have hklt : k < m * K + 1 := by omega
      have hleC : (circuitComplexity (T.kronPow k) : ℝ) ≤ C_init := by
        have := Finset.le_sup' (fun j => (circuitComplexity (T.kronPow j) : ℝ))
          (Finset.mem_range.mpr hklt)
        linarith
      have h1pow : (1 : ℝ) ≤ (n : ℝ) ^ (β * (k : ℝ)) :=
        Real.one_le_rpow hn1.le (mul_nonneg hβ_nn (Nat.cast_nonneg k))
      have hC0 : (0 : ℝ) ≤ C_big := le_trans (by positivity) (le_max_right C_init _)
      calc (circuitComplexity (T.kronPow k) : ℝ)
          ≤ C_init := hleC
        _ ≤ C_big := le_max_left _ _
        _ = C_big * 1 := (mul_one _).symm
        _ ≤ C_big * (n : ℝ) ^ (β * (k : ℝ)) := mul_le_mul_of_nonneg_left h1pow hC0
  exact csInf_le ⟨0, fun _ h => h.1⟩ hmem

/-- Converting an exponent bound `η(T) ≤ β` (`0 ≤ β`) to `C̃(T) ≤ n ^ β` for every `1 ≤ n`. -/
theorem asympCircuit_le_rpow_of_circuitExponent_le {F : Type*} [CommSemiring F] {d n : ℕ}
    (hn : 1 ≤ n) (T : UniformTensor F d n) {β : ℝ} (hβ : 0 ≤ β) (hle : circuitExponent T ≤ β) :
    asympCircuit T ≤ (n : ℝ) ^ β := by
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [Nat.cast_one, Real.one_rpow]
    refine limsup_rpow_inv_le_of_linear_mul_pow (C := 0) (D := (d + 1 : ℝ)) (M := 1)
      (fun _ => Nat.cast_nonneg _) zero_le_one fun k _ => ?_
    rw [zero_mul, zero_add, one_pow, mul_one]
    exact_mod_cast circuitComplexity_kronPow_one_le T k
  · have hn_ge2 : 2 ≤ n := by omega
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases h1 : 1 ≤ asympCircuit T
    · rw [asympCircuit_eq_rpow_circuitExponent hn_ge2 T h1]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hle
    · push Not at h1
      exact h1.le.trans (Real.one_le_rpow hn1 hβ)

/-! ### Sums of Stars (`S_d^k`) and Lemma 6.4 (`lem:compute_helper`) -/

/-- The overlay `S_d^k = ∑_{u : Fin k} S_d(u)` of `k` star graphs with distinct centers
(`k ≤ d`). -/
@[expose] def starSumGraph (k d : ℕ) (hk : k ≤ d) :
    FinMultigraph (Fin d) (Σ u : Fin k, {x : Fin d // x ≠ ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩}) :=
  FinMultigraph.sum fun u : Fin k =>
    FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩

/-- Equation (16) (`eq:cat-res`, `main.tex:1629-1631`): for every `d`-mode tensor `T ∈ (F^n)^{⊗ d}`
and `k ≤ d`, `T^{⊗ k} ≤ T_{S_d^k, n}`. -/
theorem eq_cat_res {F : Type*} [CommSemiring F] {d k n : ℕ} (hk : k ≤ d)
    (T : UniformTensor F d n) :
    IsRestriction (T.kronPow k) (graphTensor F (starSumGraph k d hk) n) := by
  classical
  have hstar : ∀ u : Fin k,
      IsRestriction T
        (graphTensor F (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩) n) :=
    fun u => isRestriction_starGraph T ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩
  choose M hM using hstar
  let sumS := starSumGraph k d hk
  refine ⟨fun i g f => ∏ u : Fin k, M u i (fun e => g ⟨⟨u, e.1⟩, e.2⟩) (f u), ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let eIdx : (∀ i : Fin d, sumS.Incident i → Fin n) ≃
      (∀ u : Fin k, ∀ i : Fin d,
        (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).Incident i → Fin n) :=
    { toFun := fun a u i e => a i ⟨⟨u, e.1⟩, e.2⟩
      invFun := fun b i e => b e.1.1 i ⟨e.1.2, e.2⟩
      left_inv := fun a => by funext i ⟨⟨u, e⟩, he⟩; rfl
      right_inv := fun b => by funext u i ⟨e, he⟩; rfl }
  have hprodG : ∀ a : (∀ i : Fin d, sumS.Incident i → Fin n),
      graphTensor F sumS n a =
        ∏ u : Fin k,
          graphTensor F (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩) n
            (eIdx a u) := by
    intro a
    simp only [graphTensor_apply]
    split_ifs with h
    · refine (Finset.prod_eq_one fun u _ => ?_).symm
      have hu : ∀ e : {x : Fin d // x ≠ ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩},
          eIdx a u ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).u e)
            ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).incU e) =
          eIdx a u ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).v e)
            ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).incV e) :=
        fun e => h ⟨u, e⟩
      exact ite_eq_left_iff.mpr fun hnot => absurd hu hnot
    · push Not at h
      rcases h with ⟨⟨u, e⟩, hue⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      have hnot : ¬ ∀ e' : {x : Fin d // x ≠ ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩},
          eIdx a u ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).u e')
            ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).incU e') =
          eIdx a u ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).v e')
            ((FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).incV e') :=
        fun hall => hue (hall e)
      exact ite_eq_right_iff.mpr fun hall => absurd hall hnot
  symm
  let g : (u : Fin k) →
      (∀ i : Fin d,
        (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).Incident i → Fin n) → F :=
    fun u bu => graphTensor F (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩) n bu *
      ∏ i : Fin d, M u i (bu i) (idx i u)
  have h1 : ∑ a, graphTensor F sumS n a *
        ∏ i : Fin d, ∏ u : Fin k, M u i (fun e => a i ⟨⟨u, e.1⟩, e.2⟩) (idx i u) =
      ∑ b : (∀ u : Fin k, ∀ i : Fin d,
          (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).Incident i → Fin n),
        ∏ u : Fin k, g u (b u) := by
    refine Fintype.sum_equiv eIdx _ _ fun a => ?_
    dsimp only [g, eIdx, Equiv.coe_fn_mk]
    rw [hprodG a, Finset.prod_comm, ← Finset.prod_mul_distrib]
    rfl
  have h2 : (∑ b : (∀ u : Fin k, ∀ i : Fin d,
          (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).Incident i → Fin n),
        ∏ u : Fin k, g u (b u)) =
      ∏ u : Fin k, ∑ bu : (∀ i : Fin d,
          (FinMultigraph.starGraph d ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩).Incident i → Fin n),
        g u bu :=
    (Fintype.prod_sum g).symm
  have h3 : (∏ u : Fin k, ∑ bu, g u bu) = T.kronPow k idx := by
    refine Finset.prod_congr rfl fun u _ => ?_
    have hu := (congrFun (hM u) (fun i => idx i u)).symm
    simp only [Tensor.restrict_apply] at hu
    refine (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl).trans hu
  exact h1.trans (h2.trans h3)

/-- Every vertex of `S_d^k` has degree at least `k` (when `2 ≤ d` and `k ≤ d`), so every mode
dimension of `T_{S_d^k, n}` is at least `n ^ k`. -/
theorem card_mode_starSumGraph_ge {d k n : ℕ} (hd : 2 ≤ d) (hk : k ≤ d) (hn : 1 ≤ n)
    (v : Fin d) : n ^ k ≤ Fintype.card ((starSumGraph k d hk).Incident v → Fin n) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  refine Nat.pow_le_pow_right hn ?_
  let f : Fin k → (starSumGraph k d hk).Incident v := fun u =>
    if h : (⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩ : Fin d) = v then
      let w : Fin d := ⟨(v.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
      have hw : w ≠ v := fun hw => by
        have hv := congrArg Fin.val hw
        dsimp only [w] at hv
        have := v.2
        have hlt : v.1 + 1 < d ∨ v.1 + 1 = d := by omega
        rcases hlt with h1 | h2
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [h2, Nat.mod_self] at hv; omega
      ⟨⟨u, ⟨w, h ▸ hw⟩⟩, Or.inl h⟩
    else
      ⟨⟨u, ⟨v, Ne.symm h⟩⟩, Or.inr rfl⟩
  have hfinj : Function.Injective f := fun u₁ u₂ heq => by
    have h1 := congrArg (fun x : (starSumGraph k d hk).Incident v => x.1.1) heq
    dsimp only [f] at h1
    split_ifs at h1 <;> exact h1
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hfinj

/-- Lemma 6.4 (`lem:compute_helper`, `main.tex:1713-1722`): given a multigraph `G = G₁ + G₂ + G₃`
on `|V| ≥ 2` vertices, where `G₁` admits a conic decomposition `ℋ` into fractional graphs,
`C̃(T_{G, n}) ≤ n^{ω(ℋ) + |E(G₂)| + ltw(G₃) + 1}` for every `n ≥ 1`. -/
theorem lem_compute_helper (F : Type*) [Field F] {V E E₁ E₂ E₃ : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype E₁] [Fintype E₂]
    [Fintype E₃] (hV : 2 ≤ Fintype.card V)
    (G : FinMultigraph V E) (G₁ : FinMultigraph V E₁) (G₂ : FinMultigraph V E₂)
    (G₃ : FinMultigraph V E₃) (ℋ : List (FracGraph V))
    (hsum : G.toFracGraph = G₁.toFracGraph + G₂.toFracGraph + G₃.toFracGraph)
    (hH : ℋ.sum = G₁.toFracGraph) {n : ℕ} (hn : 1 ≤ n) :
    asympCircuit (graphTensor F G n) ≤
      (n : ℝ) ^ (conicDecompExp F ℋ + (Fintype.card E₂ : ℝ) + (lineTreewidthInt G₃ : ℝ) + 1) := by
  classical
  have hiso : G.IsIso ((G₁.add G₂).add G₃) := by
    refine FinMultigraph.isIso_of_mult_eq _ _ fun e => ?_
    have he := congrArg (fun X : FracGraph V => X.weight e)
      (hsum.trans (by rw [← FinMultigraph.toFracGraph_add, ← FinMultigraph.toFracGraph_add]))
    simp only [FinMultigraph.toFracGraph_weight] at he
    exact_mod_cast he
  have heq : IsEquiv (graphTensor F G n)
      ((graphTensor F G₃ n).kron (graphTensor F (G₁.add G₂) n)) := by
    have hcomm : IsEquiv ((graphTensor F (G₁.add G₂) n).kron (graphTensor F G₃ n))
        ((graphTensor F G₃ n).kron (graphTensor F (G₁.add G₂) n)) :=
      ⟨Equiv.refl V, fun _ => Equiv.prodComm _ _, fun idx => by
        simp only [Tensor.kron_apply, Equiv.refl_apply, Equiv.prodComm_symm]
        exact mul_comm _ _⟩
    exact (lem_graph_tensor_iso F hiso n).trans ((lem_decomp F (G₁.add G₂) G₃ n).symm.trans hcomm)
  rw [asympCircuit_eq_of_isEquiv heq]
  have hT_conc : (graphTensor F (G₁.add G₂) n).IsConcise := graphTensor_isConcise _ hn
  have hU_conc : (graphTensor F G₃ n).IsConcise := graphTensor_isConcise _ hn
  have hT_card : ∀ v : V,
      (Fintype.card ((G₁.add G₂).Incident v → Fin n) : ℝ) ≤
        asympRank (graphTensor F (G₁.add G₂) n) :=
    fun v => card_le_asympRank_of_isConcise hT_conc v
  have hU_card : ∀ v : V,
      (Fintype.card (G₃.Incident v → Fin n) : ℝ) ≤ asympCircuit (graphTensor F G₃ n) :=
    fun v => card_le_asympCircuit_of_isConcise hV hU_conc v
  have hU1 : 1 ≤ asympCircuit (graphTensor F G₃ n) := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    have h1 : (1 : ℝ) ≤ (Fintype.card (G₃.Incident v₀ → Fin n) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast Nat.one_le_pow _ _ hn
    exact h1.trans (hU_card v₀)
  have hmix := thm_circuit_and_rank_asymp hT_card hU_card hU1
  have hR_le : asympRank (graphTensor F (G₁.add G₂) n) ≤
      (n : ℝ) ^ (conicDecompExp F ℋ + (Fintype.card E₂ : ℝ)) := by
    have h1 := asympRank_graphTensor_le F (G₁.add G₂) hn
    have h2 : graphExponent F (G₁.add G₂) ≤ conicDecompExp F ℋ + (Fintype.card E₂ : ℝ) := by
      have ha := graphExponent_add_le F G₁ G₂
      have hb : graphExponent F G₁ ≤ conicDecompExp F ℋ := by
        rw [← fracGraphExponent_toFracGraph F G₁, ← hH]
        exact fracGraphExponent_list_sum_le F ℋ
      have hc := graphExponent_le_card_edges F G₂
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h2)
  have hC_le : asympCircuit (graphTensor F G₃ n) ≤
      (n : ℝ) ^ ((lineTreewidthInt G₃ : ℝ) + 1) := by
    have hltw_nn : 0 ≤ lineTreewidthInt G₃ + 1 := by
      simp only [lineTreewidthInt_eq, treewidthInt_eq]
      split_ifs <;> omega
    have hnat : (((lineTreewidthInt G₃ + 1).toNat : ℕ) : ℝ) = (lineTreewidthInt G₃ : ℝ) + 1 := by
      have hz : ((lineTreewidthInt G₃ + 1).toNat : ℤ) = lineTreewidthInt G₃ + 1 :=
        Int.toNat_of_nonneg hltw_nn
      exact_mod_cast hz
    have h := eq_ltw_ac F G₃ hn
    rwa [← Real.rpow_natCast, hnat] at h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc asympCircuit ((graphTensor F G₃ n).kron (graphTensor F (G₁.add G₂) n))
      ≤ asympRank (graphTensor F (G₁.add G₂) n) * asympCircuit (graphTensor F G₃ n) := hmix
    _ ≤ (n : ℝ) ^ (conicDecompExp F ℋ + (Fintype.card E₂ : ℝ)) *
          (n : ℝ) ^ ((lineTreewidthInt G₃ : ℝ) + 1) :=
        mul_le_mul hR_le hC_le (asympCircuit_nonneg _) (by positivity)
    _ = (n : ℝ) ^ (conicDecompExp F ℋ + (Fintype.card E₂ : ℝ) +
          ((lineTreewidthInt G₃ : ℝ) + 1)) := (Real.rpow_add hnpos _ _).symm
    _ = (n : ℝ) ^ (conicDecompExp F ℋ + (Fintype.card E₂ : ℝ) +
          (lineTreewidthInt G₃ : ℝ) + 1) := by ring_nf

private theorem card_filter_fin_eq_list {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      ((List.finRange k).map fun i => if p i then (1 : ℕ) else 0).sum := by
  rw [Finset.card_filter, Fin.sum_univ_def]

private theorem card_filter_starSumGraph {k d : ℕ} (hk : k ≤ d) (a b : Fin d) :
    (Finset.univ.filter fun i : Σ u : Fin k,
        {x : Fin d // x ≠ ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩} =>
      s((starSumGraph k d hk).u i, (starSumGraph k d hk).v i) = s(a, b)).card =
      ((List.finRange k).map fun u =>
        ((List.finRange d).map fun x =>
          if x ≠ ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩ ∧
              s(⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩, x) = s(a, b) then (1 : ℕ) else 0).sum).sum := by
  rw [Finset.card_filter, Fintype.sum_sigma, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  let u' : Fin d := ⟨u.1, Nat.lt_of_lt_of_le u.2 hk⟩
  change (∑ x : {x : Fin d // x ≠ u'}, if s(u', x.1) = s(a, b) then (1 : ℕ) else 0) = _
  rw [← Fin.sum_univ_def]
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin d => x ≠ u')
    (fun x => by simp) (fun x => if s(u', x) = s(a, b) then (1 : ℕ) else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => by dsimp only [u']; split_ifs <;> simp_all

/-! ### Theorem 6.2 (`thm:4-mode-exponent`): 4-Mode Circuit Exponent Bound -/

private def fig4G1 : FinMultigraph (Fin 4) (Fin 10) where
  u e := ![0, 2, 0, 0, 0, 0, 1, 1, 1, 1] e
  v e := ![1, 3, 2, 2, 3, 3, 2, 2, 3, 3] e
  loopless e := by fin_cases e <;> decide

private def fig4G2 : FinMultigraph (Fin 4) Empty where
  u e := Empty.elim e
  v e := Empty.elim e
  loopless e := Empty.elim e

private def fig4G3 : FinMultigraph (Fin 4) (Fin 2) where
  u e := ![0, 2] e
  v e := ![1, 3] e
  loopless e := by fin_cases e <;> decide

private theorem lineTreewidthInt_fig4G3_le : lineTreewidthInt fig4G3 ≤ 0 := by
  have hne : ¬ IsEmpty (Fin 2) := not_isEmpty_of_nonempty _
  simp only [lineTreewidthInt_eq, treewidthInt_eq]
  simp only [hne, ↓reduceIte]
  suffices htw : fig4G3.lineGraph.treewidth ≤ 0 by exact_mod_cast htw
  refine (SimpleGraph.treewidth_le_iff_exists_rooted (G := fig4G3.lineGraph)).mpr ?_
  let R : fig4G3.lineGraph.RootedTreeDecomposition 1 :=
    { parent := fun _ => 0
      parent_zero := rfl
      parent_lt := fun i hi => by fin_cases i <;> simp_all
      bag := fun i => match i with | 0 => {0} | 1 => {1}
      exists_mem_bag := fun e => by
        fin_cases e
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
      exists_adj_mem_bag := fun a b hab => by
        exfalso
        fin_cases a <;> fin_cases b <;> simp [fig4G3, FinMultigraph.lineGraph_adj] at hab
      top_unique := fun e i j hi hit hj hjt => by
        fin_cases e <;> fin_cases i <;> fin_cases j <;> simp_all }
  refine ⟨1, R, ?_⟩
  rw [RootedTreeDecomposition.width_le_iff]
  intro i; fin_cases i <;> decide

private def fig4Triangles : List (FracGraph (Fin 4)) :=
  [ tTriangle 4 (1 / 2) (by norm_num) 2 0 1 (by decide) (by decide) (by decide),
    tTriangle 4 (1 / 2) (by norm_num) 3 0 1 (by decide) (by decide) (by decide),
    tTriangle 4 (1 / 2) (by norm_num) 0 2 3 (by decide) (by decide) (by decide),
    tTriangle 4 (1 / 2) (by norm_num) 1 2 3 (by decide) (by decide) (by decide) ]

private theorem fig4Triangles_sum : fig4Triangles.sum = fig4G1.toFracGraph := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [FracGraph.weight_list_sum, FinMultigraph.toFracGraph_weight]
    rw [card_filter_fin_eq_list]
    have hmul : (2 : ℚ) * (fig4Triangles.map fun H => H.weight s(a, b)).sum =
        ((2 * ((List.finRange 10).map fun i =>
          if s(fig4G1.u i, fig4G1.v i) = s(a, b) then (1 : ℕ) else 0).sum : ℕ) : ℚ) := by
      have hL : (2 : ℚ) * (fig4Triangles.map fun H => H.weight s(a, b)).sum =
          ((if s(a, b) = s(0, 1) then (1 : ℕ)
            else if s(a, b) = s(2, 0) ∨ s(a, b) = s(2, 1) then 2 else 0) +
           (if s(a, b) = s(0, 1) then (1 : ℕ)
            else if s(a, b) = s(3, 0) ∨ s(a, b) = s(3, 1) then 2 else 0) +
           (if s(a, b) = s(2, 3) then (1 : ℕ)
            else if s(a, b) = s(0, 2) ∨ s(a, b) = s(0, 3) then 2 else 0) +
           (if s(a, b) = s(2, 3) then (1 : ℕ)
            else if s(a, b) = s(1, 2) ∨ s(a, b) = s(1, 3) then 2 else 0) : ℕ) := by
        simp only [fig4Triangles, tTriangle_weight, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        split_ifs <;> norm_num
      rw [hL]
      exact_mod_cast (by fin_cases a <;> fin_cases b <;> decide :
        (if s(a, b) = s(0, 1) then (1 : ℕ)
          else if s(a, b) = s(2, 0) ∨ s(a, b) = s(2, 1) then 2 else 0) +
        (if s(a, b) = s(0, 1) then (1 : ℕ)
          else if s(a, b) = s(3, 0) ∨ s(a, b) = s(3, 1) then 2 else 0) +
        (if s(a, b) = s(2, 3) then (1 : ℕ)
          else if s(a, b) = s(0, 2) ∨ s(a, b) = s(0, 3) then 2 else 0) +
        (if s(a, b) = s(2, 3) then (1 : ℕ)
          else if s(a, b) = s(1, 2) ∨ s(a, b) = s(1, 3) then 2 else 0) =
        2 * ((List.finRange 10).map fun i =>
          if s(fig4G1.u i, fig4G1.v i) = s(a, b) then (1 : ℕ) else 0).sum)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
    linarith

private theorem fig4_graph_sum :
    (starSumGraph 4 4 le_rfl).toFracGraph =
      fig4G1.toFracGraph + fig4G2.toFracGraph + fig4G3.toFracGraph := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [FracGraph.weight_add, FinMultigraph.toFracGraph_weight]
    have hE2 : (Finset.univ.filter fun i : Empty => s(fig4G2.u i, fig4G2.v i) = s(a, b)).card = 0 :=
      by simp
    rw [card_filter_starSumGraph, card_filter_fin_eq_list, hE2, card_filter_fin_eq_list]
    exact_mod_cast (by fin_cases a <;> fin_cases b <;> decide :
      ((List.finRange 4).map fun u =>
        ((List.finRange 4).map fun x =>
          if x ≠ u ∧ s(u, x) = s(a, b) then (1 : ℕ) else 0).sum).sum =
      ((List.finRange 10).map fun i =>
        if s(fig4G1.u i, fig4G1.v i) = s(a, b) then (1 : ℕ) else 0).sum + 0 +
      ((List.finRange 2).map fun i =>
        if s(fig4G3.u i, fig4G3.v i) = s(a, b) then (1 : ℕ) else 0).sum)

/-- Theorem 6.2 (`thm:4-mode-exponent`, `main.tex:1817-1826`): every `4`-mode tensor
`T ∈ (F^n)^{⊗ 4}` over a field `F` satisfies
`η(T) ≤ 1/4 + ω(1/2) ≤ 2.296681`. -/
theorem thm_4_mode_exponent {F : Type*} [Field F] {n : ℕ} (T : UniformTensor F 4 n) :
    circuitExponent T ≤ (1 : ℝ) / 4 + rectMatMulExp F ((1 : ℝ) / 2) ∧
    circuitExponent T ≤ (2.296681 : ℝ) := by
  have hω_nn : 0 ≤ rectMatMulExp F ((1 : ℝ) / 2) := by
    have hg := graphExponent_nonneg F (rectTriangle 1 2)
    rw [graphExponent_rectTriangle F (by decide : 1 ≤ 2)] at hg
    have h2 : (0 : ℝ) ≤ (2 : ℝ) * rectMatMulExp F ((1 : ℝ) / 2) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using hg
    linarith
  have h1 : circuitExponent T ≤ (1 : ℝ) / 4 + rectMatMulExp F ((1 : ℝ) / 2) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hmem0 : (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
          (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (0 : ℝ) ^ (β * (k : ℝ))} := by
        refine ⟨le_rfl, 0, fun k hk => ?_⟩
        have hEmpty : IsEmpty (∀ _ : Fin 4, Fin k → Fin 0) :=
          ⟨fun u => Fin.elim0 (u 0 ⟨0, hk⟩)⟩
        have h0 : (T.kronPow k).toMvPolynomial = 0 := by
          rw [Tensor.toMvPolynomial_eq_sum]; exact Finset.sum_eq_zero fun u _ => hEmpty.elim u
        have hle := circuitComplexity_le_of_circuit (T := T.kronPow k) (ArithCircuit.const 0)
          (by rw [ArithCircuit.eval_const, h0, map_zero])
        simp only [ArithCircuit.size_const, Nat.le_zero] at hle; simp [hle]
      have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
          (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (0 : ℝ) ^ (β * (k : ℝ))} :=
        ⟨0, fun _ h => h.1⟩
      have hle0 : circuitExponent T ≤ 0 := by
        simp only [circuitExponent_eq_sInf]
        simpa using csInf_le hbdd hmem0
      linarith
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hH_val : conicDecompExp F fig4Triangles = 4 * rectMatMulExp F ((1 : ℝ) / 2) := by
      simp only [fig4Triangles, conicDecompExp_cons, conicDecompExp_nil, add_zero,
        fracGraphExponent_tTriangle]
      norm_num; ring
    have hU_bd : asympCircuit (graphTensor F (starSumGraph 4 4 le_rfl) n) ≤
        (n : ℝ) ^ (4 * rectMatMulExp F ((1 : ℝ) / 2) + 1) := by
      have hhelp := lem_compute_helper F (by decide : 2 ≤ Fintype.card (Fin 4))
        (starSumGraph 4 4 le_rfl) fig4G1 fig4G2 fig4G3 fig4Triangles
        fig4_graph_sum fig4Triangles_sum hn1
      rw [hH_val] at hhelp
      refine hhelp.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_)
      have hE2 : Fintype.card Empty = 0 := Fintype.card_empty
      have hltw : (lineTreewidthInt fig4G3 : ℝ) ≤ 0 := by exact_mod_cast lineTreewidthInt_fig4G3_le
      rw [hE2, Nat.cast_zero]; linarith
    have hce := circuitExponent_le_of_kronPow_restriction (by decide : 2 ≤ 4) (by decide : 1 ≤ 4)
      (by linarith) T (graphTensor F (starSumGraph 4 4 le_rfl) n)
      (graphTensor_isConcise _ hn1)
      (fun v => card_mode_starSumGraph_ge (by decide) le_rfl hn1 v)
      (eq_cat_res le_rfl T) hU_bd
    refine hce.trans (le_of_eq ?_)
    norm_num; ring
  have h2 : circuitExponent T ≤ (2.296681 : ℝ) := by
    have hhalf := rectMatMulExp_half_le F
    linarith
  exact ⟨h1, h2⟩

theorem thm_4_mode_exponent_asymp {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (T : UniformTensor F 4 n) :
    asympCircuit T ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + rectMatMulExp F ((1 : ℝ) / 2)) ∧
    asympCircuit T ≤ (n : ℝ) ^ (2.296681 : ℝ) := by
  have h := thm_4_mode_exponent T
  have hω_nn : 0 ≤ rectMatMulExp F ((1 : ℝ) / 2) := by
    have hg := graphExponent_nonneg F (rectTriangle 1 2)
    rw [graphExponent_rectTriangle F (by decide : 1 ≤ 2)] at hg
    have h2 : (0 : ℝ) ≤ (2 : ℝ) * rectMatMulExp F ((1 : ℝ) / 2) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using hg
    linarith
  exact ⟨asympCircuit_le_rpow_of_circuitExponent_le hn T (by linarith) h.1,
    asympCircuit_le_rpow_of_circuitExponent_le hn T (by norm_num) h.2⟩

/-! ### Theorem 6.3 (`thm:5-mode-exponent`): 5-Mode Circuit Exponent Bound -/

private def fig5G1 : FinMultigraph (Fin 5) (Fin 7) where
  u e := ![0, 0, 2, 0, 0, 1, 1] e
  v e := ![2, 4, 4, 1, 2, 2, 2] e
  loopless e := by fin_cases e <;> decide

private def fig5G2 : FinMultigraph (Fin 5) (Fin 1) where
  u _ := 1
  v _ := 3
  loopless _ := by decide

private def fig5G3 : FinMultigraph (Fin 5) (Fin 4) where
  u e := ![2, 3, 0, 1] e
  v e := ![3, 0, 1, 4] e
  loopless e := by fin_cases e <;> decide

private theorem lineTreewidthInt_fig5G3_le : lineTreewidthInt fig5G3 ≤ 1 := by
  have hne : ¬ IsEmpty (Fin 4) := not_isEmpty_of_nonempty _
  simp only [lineTreewidthInt_eq, treewidthInt_eq]
  simp only [hne, ↓reduceIte]
  suffices htw : fig5G3.lineGraph.treewidth ≤ 1 by exact_mod_cast htw
  refine (SimpleGraph.treewidth_le_iff_exists_rooted (G := fig5G3.lineGraph)).mpr ?_
  let R : fig5G3.lineGraph.RootedTreeDecomposition 2 :=
    { parent := fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
      parent_zero := rfl
      parent_lt := fun i hi => by fin_cases i <;> simp_all
      bag := fun i => match i with | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 3}
      exists_mem_bag := fun e => by
        fin_cases e
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
      exists_adj_mem_bag := fun a b hab => by
        fin_cases a <;> fin_cases b
        all_goals
          first
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
          | (exfalso; simp [fig5G3, FinMultigraph.lineGraph_adj] at hab)
      top_unique := fun e i j hi hit hj hjt => by
        fin_cases e <;> fin_cases i <;> fin_cases j <;> simp_all }
  refine ⟨2, R, ?_⟩
  rw [RootedTreeDecomposition.width_le_iff]
  intro i; fin_cases i <;> decide

private def fig5Triangles : List (FracGraph (Fin 5)) :=
  [ tTriangle 5 1 (by norm_num) 0 2 4 (by decide) (by decide) (by decide),
    tTriangle 5 2 (by norm_num) 0 1 2 (by decide) (by decide) (by decide) ]

private theorem fig5Triangles_sum : fig5Triangles.sum = fig5G1.toFracGraph := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [FracGraph.weight_list_sum, FinMultigraph.toFracGraph_weight]
    rw [card_filter_fin_eq_list]
    have hL : (fig5Triangles.map fun H => H.weight s(a, b)).sum =
        (((if s(a, b) = s(2, 4) then (1 : ℕ)
            else if s(a, b) = s(0, 2) ∨ s(a, b) = s(0, 4) then 1 else 0) +
          (if s(a, b) = s(1, 2) then (2 : ℕ)
            else if s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 2) then 1 else 0) : ℕ) : ℚ) := by
      simp only [fig5Triangles, tTriangle_weight, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      split_ifs <;> norm_num
    rw [hL]
    exact_mod_cast (by fin_cases a <;> fin_cases b <;> decide :
      (if s(a, b) = s(2, 4) then (1 : ℕ)
        else if s(a, b) = s(0, 2) ∨ s(a, b) = s(0, 4) then 1 else 0) +
      (if s(a, b) = s(1, 2) then (2 : ℕ)
        else if s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 2) then 1 else 0) =
      ((List.finRange 7).map fun i =>
        if s(fig5G1.u i, fig5G1.v i) = s(a, b) then (1 : ℕ) else 0).sum)

private theorem fig5_graph_sum :
    (starSumGraph 3 5 (by decide)).toFracGraph =
      fig5G1.toFracGraph + fig5G2.toFracGraph + fig5G3.toFracGraph := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [FracGraph.weight_add, FinMultigraph.toFracGraph_weight]
    rw [card_filter_starSumGraph, card_filter_fin_eq_list, card_filter_fin_eq_list,
      card_filter_fin_eq_list]
    exact_mod_cast (by fin_cases a <;> fin_cases b <;> decide :
      ((List.finRange 3).map fun u : Fin 3 =>
        ((List.finRange 5).map fun x : Fin 5 =>
          if x ≠ (⟨u.1, Nat.lt_of_lt_of_le u.2 (by decide)⟩ : Fin 5) ∧
            s((⟨u.1, Nat.lt_of_lt_of_le u.2 (by decide)⟩ : Fin 5), x) = s(a, b) then (1 : ℕ)
          else 0).sum).sum =
      ((List.finRange 7).map fun i =>
        if s(fig5G1.u i, fig5G1.v i) = s(a, b) then (1 : ℕ) else 0).sum +
      ((List.finRange 1).map fun i =>
        if s(fig5G2.u i, fig5G2.v i) = s(a, b) then (1 : ℕ) else 0).sum +
      ((List.finRange 4).map fun i =>
        if s(fig5G3.u i, fig5G3.v i) = s(a, b) then (1 : ℕ) else 0).sum)

/-- Theorem 6.3 (`thm:5-mode-exponent`, `main.tex:1827-1842`): every `5`-mode tensor
`T ∈ (F^n)^{⊗ 5}` over a field `F` satisfies
`η(T) ≤ (3 + ω + ω(2)) / 3 ≤ 2.877389`. -/
theorem thm_5_mode_exponent {F : Type*} [Field F] {n : ℕ} (T : UniformTensor F 5 n) :
    circuitExponent T ≤ (3 + matMulExp F + rectMatMulExp F 2) / 3 ∧
    circuitExponent T ≤ (2.877389 : ℝ) := by
  have hω1_nn : 0 ≤ matMulExp F := by
    have h := graphExponent_nonneg F (rectTriangle 1 1)
    rw [graphExponent_rectTriangle F le_rfl] at h
    simpa [matMulExp_eq_rectMatMulExp] using h
  have hω2_nn : 0 ≤ rectMatMulExp F 2 := by
    have h := graphExponent_nonneg F (rectTriangle 2 1)
    rw [graphExponent_rectTriangle F le_rfl] at h
    simpa using h
  have h1 : circuitExponent T ≤ (3 + matMulExp F + rectMatMulExp F 2) / 3 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hmem0 : (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
          (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (0 : ℝ) ^ (β * (k : ℝ))} := by
        refine ⟨le_rfl, 0, fun k hk => ?_⟩
        have hEmpty : IsEmpty (∀ _ : Fin 5, Fin k → Fin 0) :=
          ⟨fun u => Fin.elim0 (u 0 ⟨0, hk⟩)⟩
        have h0 : (T.kronPow k).toMvPolynomial = 0 := by
          rw [Tensor.toMvPolynomial_eq_sum]; exact Finset.sum_eq_zero fun u _ => hEmpty.elim u
        have hle := circuitComplexity_le_of_circuit (T := T.kronPow k) (ArithCircuit.const 0)
          (by rw [ArithCircuit.eval_const, h0, map_zero])
        simp only [ArithCircuit.size_const, Nat.le_zero] at hle; simp [hle]
      have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
          (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (0 : ℝ) ^ (β * (k : ℝ))} :=
        ⟨0, fun _ h => h.1⟩
      have hle0 : circuitExponent T ≤ 0 := by
        simp only [circuitExponent_eq_sInf]
        simpa using csInf_le hbdd hmem0
      linarith
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hH_val : conicDecompExp F fig5Triangles = matMulExp F + rectMatMulExp F 2 := by
      simp only [fig5Triangles, conicDecompExp_cons, conicDecompExp_nil, add_zero,
        fracGraphExponent_tTriangle, matMulExp_eq_rectMatMulExp]
      norm_num
    have hU_bd : asympCircuit (graphTensor F (starSumGraph 3 5 (by decide)) n) ≤
        (n : ℝ) ^ (3 + matMulExp F + rectMatMulExp F 2) := by
      have hhelp := lem_compute_helper F (by decide : 2 ≤ Fintype.card (Fin 5))
        (starSumGraph 3 5 (by decide)) fig5G1 fig5G2 fig5G3 fig5Triangles
        fig5_graph_sum fig5Triangles_sum hn1
      rw [hH_val] at hhelp
      refine hhelp.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_)
      have hE2 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
      have hltw : (lineTreewidthInt fig5G3 : ℝ) ≤ 1 := by exact_mod_cast lineTreewidthInt_fig5G3_le
      rw [hE2, Nat.cast_one]; linarith
    have hce := circuitExponent_le_of_kronPow_restriction (by decide : 2 ≤ 5) (by decide : 1 ≤ 3)
      (by linarith) T (graphTensor F (starSumGraph 3 5 (by decide)) n)
      (graphTensor_isConcise _ hn1)
      (fun v => card_mode_starSumGraph_ge (by decide) (by decide) hn1 v)
      (eq_cat_res (by decide) T) hU_bd
    exact hce.trans (by norm_num)
  have h2 : circuitExponent T ≤ (2.877389 : ℝ) := by
    have hω := matMulExp_le_2374 F
    have hω2 := rectMatMulExp_two_le F
    linarith
  exact ⟨h1, h2⟩

theorem thm_5_mode_exponent_asymp {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (T : UniformTensor F 5 n) :
    asympCircuit T ≤ (n : ℝ) ^ ((3 + matMulExp F + rectMatMulExp F 2) / 3) ∧
    asympCircuit T ≤ (n : ℝ) ^ (2.877389 : ℝ) := by
  have h := thm_5_mode_exponent T
  have hω1_nn : 0 ≤ matMulExp F := by
    have hg := graphExponent_nonneg F (rectTriangle 1 1)
    rw [graphExponent_rectTriangle F le_rfl] at hg; simpa [matMulExp_eq_rectMatMulExp] using hg
  have hω2_nn : 0 ≤ rectMatMulExp F 2 := by
    have hg := graphExponent_nonneg F (rectTriangle 2 1)
    rw [graphExponent_rectTriangle F le_rfl] at hg; simpa using hg
  exact ⟨asympCircuit_le_rpow_of_circuitExponent_le hn T (by linarith) h.1,
    asympCircuit_le_rpow_of_circuitExponent_le hn T (by norm_num) h.2⟩

/-! ### Theorem 1.7 (`thm:intro-45ub`): Small-Order Asymptotic Circuit Complexity Bounds -/

/-- Theorem 1.7 (`thm:intro-45ub`, `main.tex:335-338`): for every `4`-mode tensor `T`,
`η(T) ≤ 2.2967`, and for every `5`-mode tensor `T`, `η(T) ≤ 2.8774`. -/
theorem thm_intro_45ub (F : Type*) [Field F] :
    (∀ {n : ℕ} (T : UniformTensor F 4 n), circuitExponent T ≤ (2.2967 : ℝ)) ∧
    (∀ {n : ℕ} (T : UniformTensor F 5 n), circuitExponent T ≤ (2.8774 : ℝ)) :=
  ⟨fun T => (thm_4_mode_exponent T).2.trans (by norm_num),
   fun T => (thm_5_mode_exponent T).2.trans (by norm_num)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate intended-domain witness for `thm_circuit_and_rank` (Theorem 1.5), `thm_yates`
(Theorem 2.1), `thm_intro_cc_ltw` (Theorem 1.6), and `thm_intro_45ub` (Theorem 1.7): on `F = ℚ`,
`d = 4`, `n = 2`, the 2-matching tensor `T = T_{H_2, 2}` satisfies `T.IsConcise`, `1 ≤ R̃(T)`,
`1 ≤ C̃(T)`, `1 ≤ ω(T)`, `1 ≤ η(T)`, and the mixed and small-order conclusions. -/
theorem witness_mixed_and_small_order :
    ∃ (T : UniformTensor ℚ 4 2),
      T.IsConcise ∧ 1 ≤ asympRank T ∧ 1 ≤ asympCircuit T ∧
      1 ≤ rankExponent T ∧ 1 ≤ circuitExponent T ∧
      asympCircuit (T.kron T) ≤ (2 : ℝ) ^ (rankExponent T + circuitExponent T) ∧
      circuitExponent T ≤ (2.2967 : ℝ) := by
  let H := FinMultigraph.matchingGraph 2
  let toPair : Fin 4 → Fin 2 × Bool := fun i =>
    match i with
    | 0 => (0, false)
    | 1 => (0, true)
    | 2 => (1, false)
    | 3 => (1, true)
  let fromPair : Fin 2 × Bool → Fin 4 := fun p =>
    match p with
    | (0, false) => 0
    | (0, true) => 1
    | (1, false) => 2
    | (1, true) => 3
  let eV : Fin 4 ≃ (Fin 2 × Bool) :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨i, b⟩ => by fin_cases i <;> cases b <;> rfl }
  let incU : ∀ x : Fin 2 × Bool, Unique (H.Incident x) := fun ⟨i, b⟩ =>
    { default := ⟨i, by cases b <;> simp [H]⟩
      uniq := fun ⟨e, he⟩ =>
        Subtype.ext (by cases b <;> simpa [H] using he) }
  let T : UniformTensor ℚ 4 2 := fun idx => graphTensor ℚ H 2 fun x _ => idx (eV.symm x)
  have hconc : T.IsConcise := by
    intro i
    have hHconc := graphTensor_isConcise (F := ℚ) H (by decide : 1 ≤ 2) (eV i)
    rw [linearIndependent_iff'] at hHconc ⊢
    intro s w hw a ha
    let toF : Fin 2 → (H.Incident (eV i) → Fin 2) := fun b _ => b
    have hinj : Function.Injective toF := fun b₁ b₂ h => congrFun h (incU (eV i)).default
    let s' := s.image toF
    let w' : (H.Incident (eV i) → Fin 2) → ℚ := fun g => w (g (incU (eV i)).default)
    have hw' : ∑ g ∈ s', w' g • (graphTensor ℚ H 2).flattening (eV i) g = 0 := by
      funext rest
      have h0 := congrFun hw (fun j => rest ⟨eV j.1, fun h => j.2 (eV.injective h)⟩
        (incU (eV j.1)).default)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans h0
      simp only [w', toF, Tensor.flattening_apply, T]
      congr 1
      refine congrArg (graphTensor ℚ H 2) ?_
      funext x inc
      have hinc : inc = (incU x).default := (incU x).uniq inc
      subst hinc
      by_cases hx : x = eV i
      · subst hx
        have hsym : eV.symm (eV i) = i := eV.symm_apply_apply i
        simp [hsym]
      · have hsym : eV.symm x ≠ i := fun h => hx (by rw [← h, eV.apply_symm_apply])
        simp only [hsym, hx, ↓reduceDIte]
        have hsub : ∀ (y : Fin 2 × Bool) (hy : y = x) (h1 : y ≠ eV i) (h2 : x ≠ eV i),
            rest ⟨y, h1⟩ (incU y).default = rest ⟨x, h2⟩ (incU x).default := by
          rintro _ rfl _ _; rfl
        exact (hsub (eV (eV.symm x)) (eV.apply_symm_apply x) _ hx).symm
    exact hHconc s' w' hw' (toF a) (Finset.mem_image_of_mem toF ha)
  have hC2 : (2 : ℝ) ≤ asympCircuit T := by
    simpa [Fintype.card_fin] using
      card_le_asympCircuit_of_isConcise (by decide : 2 ≤ Fintype.card (Fin 4)) hconc 0
  have hR2 : (2 : ℝ) ≤ asympRank T := hC2.trans (asympCircuit_le_asympRank_of_isConcise hconc)
  have hC1 : (1 : ℝ) ≤ asympCircuit T := by linarith
  have hR1 : (1 : ℝ) ≤ asympRank T := by linarith
  have hη1 : (1 : ℝ) ≤ circuitExponent T := by
    rw [asympCircuit_eq_rpow_circuitExponent (by decide : 2 ≤ 2) T hC1] at hC2
    have hpow : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (circuitExponent T) := by simpa using hC2
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hω1 : (1 : ℝ) ≤ rankExponent T := by
    rw [asympRank_eq_rpow_rankExponent (by decide : 2 ≤ 2) T hR1] at hR2
    have hpow : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (rankExponent T) := by simpa using hR2
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  exact ⟨T, hconc, hR1, hC1, hω1, hη1,
    thm_circuit_and_rank (by decide) hR1 hC1 hω1 hη1,
    (thm_intro_45ub ℚ).1 T⟩

end Papers.arxiv_2602_11975
