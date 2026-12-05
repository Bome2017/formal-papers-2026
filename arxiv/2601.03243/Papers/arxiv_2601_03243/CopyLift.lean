module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.CopyCompose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Functions with Copies and Copy-Lifting in $\mathsf{QAC}^0$

This module proves Theorem `thm:qac0_copy_sym` and Lemma `lem:copy_lift` of `arXiv:2601.03243`:

* `Papers.arxiv_2601_03243.thm_qac0_copy_sym`: computing arbitrary symmetric functions on `n`
  bits with `m = r * (n + 1)^3` identical copies, completeness `1`, and soundness `≤ 4 * exp(-r)`.
* `Papers.arxiv_2601_03243.lem_copy_lift_exact`: exact completeness- and soundness-preserving
  copy-lifting circuit using parallel `flagAllEqCircuit` consistency checks.
* `Papers.arxiv_2601_03243.lem_copy_lift`: Lemma `lem:copy_lift` (`DecidesWithError` form).
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Geometric tail bound for `thm_qac0_copy_sym`: for any `n ≥ 1`, `r ≥ 1`, `S ⊆ Icc 0 n`, and
`w ≤ n` with `w ∉ S`, `∑ k ∈ S, (1 - ((k - w) / n)^2)^(r * n^2) ≤ 4 * exp (-r)`. -/
private theorem sum_w_test_soundness_le {n r w : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (S : Finset ℕ) (hS : ∀ k ∈ S, k ≤ n) (hw : w ≤ n) (hwNot : w ∉ S) :
    ∑ k ∈ S, (1 - (((k : ℝ) - (w : ℝ)) / (n : ℝ)) ^ 2) ^ (r * n ^ 2) ≤
      4 * Real.exp (-(r : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let dist (k : ℕ) : ℕ := if k ≤ w then w - k else k - w
  have hdist_pos : ∀ k ∈ S, 1 ≤ dist k := fun k hk => by
    have hne : k ≠ w := fun h => hwNot (h ▸ hk)
    dsimp only [dist]; split_ifs <;> omega
  have hdist_le : ∀ k ∈ S, dist k ≤ n := fun k hk => by
    have hk_le := hS k hk
    dsimp only [dist]; split_ifs <;> omega
  have hterm : ∀ k ∈ S,
      (1 - (((k : ℝ) - (w : ℝ)) / (n : ℝ)) ^ 2) ^ (r * n ^ 2) ≤
        (Real.exp (-(r : ℝ))) ^ (dist k) := fun k hk => by
    have hd_pos : 1 ≤ dist k := hdist_pos k hk
    have hd_le : dist k ≤ n := hdist_le k hk
    have hsq_eq : ((k : ℝ) - (w : ℝ)) ^ 2 = (dist k : ℝ) ^ 2 := by
      dsimp only [dist]
      split_ifs with hkw
      · rw [Nat.cast_sub hkw]; ring
      · rw [Nat.cast_sub (by omega : w ≤ k)]
    have hdiv_le : ((dist k : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := by
      have h1 : (dist k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hd_le)
      have h0 : 0 ≤ (dist k : ℝ) / (n : ℝ) := by positivity
      nlinarith
    have hbase_nn : 0 ≤ 1 - (((k : ℝ) - (w : ℝ)) / (n : ℝ)) ^ 2 := by
      rw [div_pow, hsq_eq, ← div_pow]; linarith
    have hbase_le : 1 - (((k : ℝ) - (w : ℝ)) / (n : ℝ)) ^ 2 ≤
        Real.exp (-(((dist k : ℝ) / (n : ℝ)) ^ 2)) := by
      rw [div_pow, hsq_eq, ← div_pow]
      linarith [Real.add_one_le_exp (-(((dist k : ℝ) / (n : ℝ)) ^ 2))]
    calc (1 - (((k : ℝ) - (w : ℝ)) / (n : ℝ)) ^ 2) ^ (r * n ^ 2)
        ≤ (Real.exp (-(((dist k : ℝ) / (n : ℝ)) ^ 2))) ^ (r * n ^ 2) :=
          pow_le_pow_left₀ hbase_nn hbase_le _
      _ = Real.exp (((r * n ^ 2 : ℕ) : ℝ) * (-(((dist k : ℝ) / (n : ℝ)) ^ 2))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-((r : ℝ) * ((dist k : ℝ) ^ 2))) := by
          congr 1; push_cast; field_simp [hn_pos.ne']
      _ ≤ Real.exp (-((r : ℝ) * (dist k : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have h1 : (dist k : ℝ) ≤ (dist k : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ dist k := by exact_mod_cast hd_pos
            nlinarith
          have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith
      _ = (Real.exp (-(r : ℝ))) ^ (dist k) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hgroup : ∑ k ∈ S, (Real.exp (-(r : ℝ))) ^ (dist k) ≤
      ∑ d ∈ Finset.Icc 1 n, 2 * (Real.exp (-(r : ℝ))) ^ d := by
    have hmaps : ∀ k ∈ S, dist k ∈ Finset.Icc 1 n := fun k hk =>
      Finset.mem_Icc.mpr ⟨hdist_pos k hk, hdist_le k hk⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun d _ => ?_
    have hconst : ∑ k ∈ S.filter (fun k => dist k = d), (Real.exp (-(r : ℝ))) ^ (dist k) =
        (#(S.filter (fun k => dist k = d)) : ℝ) * (Real.exp (-(r : ℝ))) ^ d := by
      rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard : #(S.filter (fun k => dist k = d)) ≤ 2 := by
      have hsub : S.filter (fun k => dist k = d) ⊆ {w + d, w - d} := by
        intro k hk
        have hd := (Finset.mem_filter.mp hk).2
        dsimp only [dist] at hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs at hd <;> omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  let q : ℝ := Real.exp (-(r : ℝ))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_half : q ≤ 1 / 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp only [q]
    calc Real.exp (-(r : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he1
      _ = 1 / 2 := by norm_num
  have hgeom : ∑ d ∈ Finset.Icc 1 n, q ^ d ≤ 2 * q := by
    have h1 : ∀ k : ℕ, (1 - q) * ∑ d ∈ Finset.Icc 1 k, q ^ d = q - q ^ (k + 1) := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
        ring
    have h1n := h1 n
    have h2 : (1 / 2 : ℝ) * ∑ d ∈ Finset.Icc 1 n, q ^ d ≤
        (1 - q) * ∑ d ∈ Finset.Icc 1 n, q ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => pow_nonneg hq_pos.le _)
    have h3 : 0 ≤ q ^ (n + 1) := pow_nonneg hq_pos.le _
    linarith
  calc ∑ k ∈ S, (1 - (((k : ℝ) - (w : ℝ)) / (n : ℝ)) ^ 2) ^ (r * n ^ 2)
      ≤ ∑ k ∈ S, (Real.exp (-(r : ℝ))) ^ (dist k) := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ Finset.Icc 1 n, 2 * q ^ d := hgroup
    _ = 2 * ∑ d ∈ Finset.Icc 1 n, q ^ d := by rw [← Finset.mul_sum]
    _ ≤ 4 * q := by linarith

private theorem copy_and_w_test {n t dW sWn aW : ℕ} (ht_pos : 1 ≤ t) (k : ℕ)
    (CW : LayeredCircuit (n + aW + 1)) (hCWB : CW.IsOver QACGateSet)
    (hCWd : CW.depth ≤ dW) (hCWs : CW.size ≤ sWn)
    (hCWex : ∀ x : BitString n, acceptProb CW x = 1 - (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) :
    ∃ (aB : ℕ) (CB : LayeredCircuit (t * n + aB + 1)),
      CB.IsOver QACGateSet ∧ CB.depth ≤ dW + 1 ∧
      aB ≤ t * sWn + t ∧ CB.gateCount ≤ t * sWn + 1 ∧
      ∀ x : BitString n,
        acceptProb CB (repeatCopies t x) =
          (1 - (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t := by
  let Qand : LayeredCircuit (t + 0 + 1) :=
    LayeredCircuit.ofGate (placedGenToffoli (k := t) (Function.Embedding.refl _))
  have hQandB : Qand.IsOver QACGateSet :=
    LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet ht_pos _)
  have hQandClean : CleanComputes (a := 0) Qand (fun y : BitString t => decide (∀ j : Fin t, y j =
    true)) := by
    rw [cleanComputes_iff]; intro y b
    rw [LayeredCircuit.run_eq_eval_ket]; dsimp only [Qand]
    change (LayeredCircuit.ofGate (placedGenToffoli (k := t) (Function.Embedding.refl _))).eval
        (ket (Function.update (initBasis (a := 0) y) (Fin.last t) b)) =
      ket (Function.update (initBasis (a := 0) y) (Fin.last t)
        (b ^^ decide (∀ j : Fin t, y j = true)))
    rw [LayeredCircuit.eval_ofGate, placedGenToffoli_eval_ket]
    congr 1; funext q
    refine Fin.lastCases ?_ (fun i => ?_) q
    · simp only [Function.Embedding.refl_apply, Function.update_self]
      congr 1
      refine decide_eq_decide.mpr (forall_congr' fun i => ?_)
      rw [Function.update_of_ne (Fin.castSucc_ne_last i), initBasis_apply,
        dite_eq_left (show (i.castSucc : ℕ) < t from i.2)]
      rfl
    · simp only [Function.Embedding.refl_apply, Function.update_of_ne (Fin.castSucc_ne_last i)]
  obtain ⟨Craw, hRawB, hRawD, hRawG, _, hRawExact⟩ :=
    compose_disjoint_children (K := t) (aQ := 0) (fun _ => n) (fun _ => aW)
      (fun _ => CW) (fun _ => hCWB) Qand hQandB
  have hinTot : (∑ _j : Fin t, n) = t * n := by simp
  have haTot : (∑ _j : Fin t, (aW + 1)) + 0 = t * (aW + 1) := by simp
  have hNeq : (∑ _j : Fin t, n) + ((∑ _j : Fin t, (aW + 1)) + 0) + 1 =
      t * n + t * (aW + 1) + 1 := by omega
  let eCast : Fin ((∑ _j : Fin t, n) + ((∑ _j : Fin t, (aW + 1)) + 0) + 1) ↪
      Fin (t * n + t * (aW + 1) + 1) := (finCongr hNeq).toEmbedding
  let CB : LayeredCircuit (t * n + t * (aW + 1) + 1) := Craw.mapWires eCast
  have hCWg : CW.gateCount ≤ sWn := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hCWs
  have hCWa : aW ≤ sWn := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hCWs
  refine ⟨t * (aW + 1), CB, LayeredCircuit.isOver_mapWires _ hRawB, ?_, ?_, ?_, ?_⟩
  · simp only [CB, LayeredCircuit.depth_mapWires]
    have hsup : (Finset.univ.sup fun _ : Fin t => CW.depth) ≤ dW := Finset.sup_le fun _ _ => hCWd
    have hQd : Qand.depth = 1 := by simp [Qand]
    omega
  · have := Nat.mul_le_mul_left t hCWa; nlinarith
  · simp only [CB, LayeredCircuit.gateCount_mapWires, hRawG, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hQg : Qand.gateCount = 1 := by simp [Qand]
    have := Nat.mul_le_mul_left t hCWg; nlinarith
  · intro x
    let xRaw : BitString (∑ _j : Fin t, n) := fun i => repeatCopies t x ⟨i.1, by omega⟩
    have hrun_cast : CB.run (initBasis (repeatCopies t x)) =
        embedState eCast (zeroStr _) (Craw.run (initBasis xRaw)) := by
      have hk : ket (initBasis (a := t * (aW + 1)) (repeatCopies t x)) =
          embedState eCast (zeroStr _) (ket (initBasis xRaw)) := by
        rw [embedState_ket]; congr 1; funext q
        obtain ⟨i, rfl⟩ : ∃ i, eCast i = q := ⟨(finCongr hNeq).symm q, by simp [eCast]⟩
        rw [glue_apply_emb]; simp only [initBasis_apply, eCast, Equiv.coe_toEmbedding,
          finCongr_apply, Fin.val_cast]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
        LayeredCircuit.run_eq_eval_ket]
    have hprob_eq : acceptProb CB (repeatCopies t x) =
        measureProb (Craw.run (initBasis xRaw))
          (lastQubitEvent (∑ _j : Fin t, n) ((∑ _j : Fin t, (aW + 1)) + 0) true) := by
      rw [acceptProb_eq_measureProb, hrun_cast, measureProb, measureProb]
      refine Finset.sum_bij (fun z _ => z ∘ eCast)
        (fun z hz => by
          simp only [mem_lastQubitEvent_iff] at hz ⊢
          have heL : eCast (Fin.last ((∑ _j : Fin t, n) + ((∑ _j : Fin t, (aW + 1)) + 0))) =
              Fin.last (t * n + t * (aW + 1)) := Fin.ext (by simp [eCast])
          rw [Function.comp_apply, heL]
          exact hz)
        (fun z₁ _ z₂ _ h => funext fun q => by
          have := congrFun h ((finCongr hNeq).symm q); simpa [eCast] using this)
        (fun w hw => ⟨w ∘ (finCongr hNeq).symm, by
            simp only [mem_lastQubitEvent_iff] at hw ⊢
            have heL : (finCongr hNeq).symm (Fin.last (t * n + t * (aW + 1))) =
                Fin.last ((∑ _j : Fin t, n) + ((∑ _j : Fin t, (aW + 1)) + 0)) :=
              Fin.ext (by simp)
            rw [Function.comp_apply, heL]; exact hw,
          funext fun i => by simp [eCast]⟩)
        (fun z _ => by
          have hag : AgreeOff eCast z (zeroStr _) := fun q hq =>
            absurd (by simp [eCast]) (hq ((finCongr hNeq).symm q))
          simp [embedState_apply, hag])
    rw [hprob_eq, hRawExact _ hQandClean xRaw true]
    have hfilt : (Finset.univ.filter fun y : BitString t =>
          decide (∀ j : Fin t, y j = true) = true) = {oneStr t} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, funext_iff, oneStr_apply]
    rw [hfilt, Finset.sum_singleton]
    have hprod : ∀ j : Fin t,
        measureProb (CW.run (initBasis fun i : Fin n => xRaw ⟨prefixSum (fun _ : Fin t => n) j.1 +
          i.1, by
            have h1 := prefixSum_mono (fun _ : Fin t => n) (show j.1 + 1 ≤ t from j.2)
            rw [prefixSum_succ, prefixSum_full] at h1; omega⟩))
          (lastQubitEvent n aW (oneStr t j)) =
        1 - (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2 := fun j => by
      have hpref : prefixSum (fun _ : Fin t => n) j.1 = j.1 * n := by
        have hgen : ∀ l ≤ t, prefixSum (fun _ : Fin t => n) l = l * n := fun l hl => by
          induction l with
          | zero => simp [prefixSum_zero]
          | succ l ih =>
            have hsucc := prefixSum_succ (fun _ : Fin t => n) ⟨l, by omega⟩
            rw [hsucc, ih (by omega)]; ring
        exact hgen j.1 j.2.le
      have hx_eq : (fun i : Fin n => xRaw ⟨prefixSum (fun _ : Fin t => n) j.1 + i.1, by
            have h1 := prefixSum_mono (fun _ : Fin t => n) (show j.1 + 1 ≤ t from j.2)
            rw [prefixSum_succ, prefixSum_full] at h1; omega⟩) = x := funext fun i => by
        dsimp only [xRaw]
        have h1 : (⟨prefixSum (fun _ : Fin t => n) j.1 + i.1, by
              rw [hpref]; have := j.2; nlinarith [i.2]⟩ : Fin (t * n)) =
            ⟨j.1 * n + i.1, by have := j.2; nlinarith [i.2]⟩ := Fin.ext (by dsimp; omega)
        rw [h1, repeatCopies_apply]
      rw [hx_eq, oneStr_apply]
      exact hCWex x
    rw [Finset.prod_congr rfl fun j _ => hprod j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- **Theorem `thm:qac0_copy_sym`** (`arXiv:2601.03243`, §4.2):
for every symmetric Boolean function `f : BitString n → Bool` and every integer `r ≥ 1`, there is
a constant-depth polynomial-size `QAC` circuit that, given `m = r * (n + 1)^3` identical copies of
`x`, decides `f x` with **completeness `1`** and **soundness `≤ 4 * exp (-r)`**. -/
theorem thm_qac0_copy_sym :
    ∃ (d : ℕ) (s : ℕ → ℕ → ℕ),
      (∀ r : ℕ, PolynomiallyBounded (fun n => s n r)) ∧
      (∃ c k : ℕ, ∀ n r, s n r ≤ c * ((n + 1) * (r + 1)) ^ k) ∧
      ∀ (n r : ℕ) (f : BitString n → Bool),
        BooleanFunction.IsSymmetric f → 1 ≤ r →
        let m := r * (n + 1) ^ 3
        ∃ (a : ℕ) (C : LayeredCircuit (m * n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ s n r ∧
          (∀ x : BitString n, f x = true → acceptProb C (repeatCopies m x) = 1) ∧
          (∀ x : BitString n, f x = false →
            acceptProb C (repeatCopies m x) ≤ 4 * Real.exp (-(r : ℝ))) := by
  obtain ⟨dW, sW, hsW_poly, hW⟩ := cor_general_w_test
  obtain ⟨cW, kW, hW_bd⟩ := polynomiallyBounded_iff_le.mp hsW_poly
  let s (n r : ℕ) : ℕ := 16 * r * (n + 1) ^ 4 * (sW n + n + 4) + 16
  have hs_poly_n : ∀ r : ℕ, PolynomiallyBounded (fun n => s n r) := fun r => by
    dsimp only [s]
    have h1 : PolynomiallyBounded (fun n => 16 * r * (n + 1) ^ 4) :=
      (PolynomiallyBounded.const (16 * r)).mul ((PolynomiallyBounded.id.add
        (PolynomiallyBounded.const 1)).pow 4)
    have h2 : PolynomiallyBounded (fun n => sW n + n + 4) :=
      (hsW_poly.add PolynomiallyBounded.id).add (PolynomiallyBounded.const 4)
    exact (h1.mul h2).add (PolynomiallyBounded.const 16)
  have hs_joint : ∃ c k : ℕ, ∀ n r, s n r ≤ c * ((n + 1) * (r + 1)) ^ k := by
    refine ⟨16 * (cW + 5) + 16, kW + 5, fun n r => ?_⟩
    have h1 : sW n + n + 4 ≤ (cW + 5) * (n + 1) ^ (kW + 1) := by
      have hsn := hW_bd n
      have hpow : (n + 1) ^ kW ≤ (n + 1) ^ (kW + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hlin : n + 4 ≤ 5 * (n + 1) ^ (kW + 1) := by
        have hge : n + 1 ≤ (n + 1) ^ (kW + 1) :=
          le_self_pow₀ (by omega) (by omega)
        omega
      nlinarith
    have h2 : r * (n + 1) ^ 4 * ((n + 1) ^ (kW + 1)) ≤ ((n + 1) * (r + 1)) ^ (kW + 5) := by
      rw [mul_pow, mul_assoc, ← pow_add, show 4 + (kW + 1) = kW + 5 by omega, mul_comm r]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.le_succ r)
        (le_self_pow₀ (by omega) (by omega)))
    have h3 : 1 ≤ ((n + 1) * (r + 1)) ^ (kW + 5) := Nat.one_le_pow _ _ (by positivity)
    dsimp only [s]
    have h4 : 16 * r * (n + 1) ^ 4 * (sW n + n + 4) ≤
        16 * (cW + 5) * (r * (n + 1) ^ 4 * (n + 1) ^ (kW + 1)) := by
      have := Nat.mul_le_mul_left (16 * r * (n + 1) ^ 4) h1
      linarith
    nlinarith
  refine ⟨dW + 4, s, hs_poly_n, hs_joint, fun n r f hsym hr => ?_⟩
  intro m
  -- Case `n = 0`: `BitString 0` is subsingleton.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hf0 : f (zeroStr 0) = true
    · let C0 : LayeredCircuit (m * 0 + 0 + 1) := LayeredCircuit.ofGate (placedNot 0)
      refine ⟨0, C0, LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet 0),
        by simp [C0], ?_, fun x _ => ?_, fun x hx => ?_⟩
      · simp only [LayeredCircuit.size_eq_gateCount_add, C0,
          LayeredCircuit.gateCount_ofGate, s]; omega
      · rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate,
          placedNot_eval_ket, measureProb_ket, ite_eq_left]
        simp
      · have : x = zeroStr 0 := Subsingleton.elim x _
        rw [this, hf0] at hx; simp at hx
    · let C0 : LayeredCircuit (m * 0 + 0 + 1) := LayeredCircuit.empty (m * 0 + 0 + 1)
      refine ⟨0, C0, LayeredCircuit.isOver_empty QACGateSet, by simp [C0], ?_,
        fun x hx => ?_, fun x _ => ?_⟩
      · simp only [LayeredCircuit.size_eq_gateCount_add, C0,
          LayeredCircuit.gateCount_empty, s]; omega
      · have : x = zeroStr 0 := Subsingleton.elim x _
        rw [this] at hx; exact absurd hx hf0
      · rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_empty,
          measureProb_ket, ite_eq_right (by simp)]
        positivity
  -- Case `n ≥ 1`: collect the set `S ⊆ Icc 0 n` of accepting Hamming weights.
  let stdStr (k : ℕ) : BitString n := fun i => decide (i.1 < k)
  have hwt_std : ∀ k ≤ n, weight (stdStr k) = k := fun k hk => by
    rw [weight]
    have hfilt : (Finset.univ.filter fun i : Fin n => stdStr k i = true) =
        Finset.univ.filter fun i : Fin n => i.1 < k := by ext i; simp [stdStr]
    rw [hfilt]
    exact (Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩)).trans (Fintype.card_fin k)
  let S : Finset ℕ := (Finset.Icc 0 n).filter fun k => f (stdStr k) = true
  have hS_iff : ∀ x : BitString n, f x = true ↔ weight x ∈ S := fun x => by
    have hsame : f x = f (stdStr (weight x)) := hsym x (stdStr (weight x))
      (hwt_std (weight x) (weight_le_length x)).symm
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, weight_le_length x, true_and,
      hsame]
  -- If `S = ∅`, `f` is identically `false`.
  by_cases hS_emp : S = ∅
  · let C0 : LayeredCircuit (m * n + 0 + 1) := LayeredCircuit.empty (m * n + 0 + 1)
    refine ⟨0, C0, LayeredCircuit.isOver_empty QACGateSet, by simp [C0], ?_,
      fun x hx => absurd ((hS_iff x).mp hx) (by rw [hS_emp]; simp), fun x _ => ?_⟩
    · simp only [LayeredCircuit.size_eq_gateCount_add, C0, LayeredCircuit.gateCount_empty, s, m]
      have h1 : r * (n + 1) ^ 3 * n ≤ r * (n + 1) ^ 4 := by
        rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left _ (by omega))
      have h2 : r * (n + 1) ^ 4 ≤ 16 * r * (n + 1) ^ 4 * (sW n + n + 4) := by
        have h3 : 1 ≤ 16 * (sW n + n + 4) := by omega
        calc r * (n + 1) ^ 4 = r * (n + 1) ^ 4 * 1 := (mul_one _).symm
          _ ≤ r * (n + 1) ^ 4 * (16 * (sW n + n + 4)) := Nat.mul_le_mul_left _ h3
          _ = 16 * r * (n + 1) ^ 4 * (sW n + n + 4) := by ring
      omega
    · rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_empty,
        measureProb_ket, ite_eq_right (by simp)]
      positivity
  -- Nonempty `S`: let `L := #S` (`1 ≤ L ≤ n + 1`) and `t := r * n ^ 2` (`1 ≤ t`).
  let sList : List ℕ := S.toList
  let L : ℕ := sList.length
  have hL_eq : L = #S := Finset.length_toList S
  have hL_pos : 1 ≤ L := by
    rw [hL_eq, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact Finset.nonempty_iff_ne_empty.mpr hS_emp
  have hL_le : L ≤ n + 1 := by
    rw [hL_eq]
    have hsub : S ⊆ Finset.Icc 0 n := Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (by simp)
  let kOf (idx : Fin L) : ℕ := sList[idx.1]'idx.2
  have hkOf_mem : ∀ idx : Fin L, kOf idx ∈ S := fun idx =>
    Finset.mem_toList.mp (List.getElem_mem idx.2)
  have hkOf_le : ∀ idx : Fin L, kOf idx ≤ n := fun idx =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hkOf_mem idx)).1).2
  let t : ℕ := r * n ^ 2
  have ht_pos : 1 ≤ t := Nat.mul_pos hr (pow_pos hn 2)
  -- For each `idx : Fin L`, build `C_and idx` taking `t * n` inputs (`t` copies of `x`) via
  -- `compose_disjoint_children` with `placedGenToffoli` (`AND_t`).
  have hBranch : ∀ idx : Fin L,
      ∃ (aB : ℕ) (CB : LayeredCircuit (t * n + aB + 1)),
        CB.IsOver QACGateSet ∧ CB.depth ≤ dW + 1 ∧
        aB ≤ t * sW n + t ∧ CB.gateCount ≤ t * sW n + 1 ∧
        ∀ x : BitString n,
          acceptProb CB (repeatCopies t x) =
            (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t := fun idx => by
    obtain ⟨aW, CW, hCWB, hCWd, hCWs, _, hCWex, _⟩ := hW n (kOf idx) hn (hkOf_le idx)
    exact copy_and_w_test ht_pos (kOf idx) CW hCWB hCWd hCWs hCWex
  choose aB CB hCBB hCBd hCBa hCBg hCBprob using hBranch
  -- Combine the `L` branches with `orCircuit L`!
  let Qor : LayeredCircuit (L + 0 + 1) := orCircuit L
  have hQorB : Qor.IsOver QACGateSet := orCircuit_isOver subset_rfl L
  have hQorClean : CleanComputes (a := 0) Qor (fun y : BitString L => decide (∃ idx : Fin L, y idx =
    true)) := by
    rw [cleanComputes_iff]; intro y b
    rw [LayeredCircuit.run_eq_eval_ket]
    change (orCircuit L).eval (ket (Function.update (initBasis (a := 0) y) (Fin.last L) b)) =
      ket (Function.update (initBasis (a := 0) y) (Fin.last L)
        (b ^^ decide (∃ idx : Fin L, y idx = true)))
    rw [orCircuit_eval_ket L]
    congr 1; funext q
    refine Fin.lastCases ?_ (fun i => ?_) q
    · simp only [Function.update_self]
      congr 1
      refine decide_eq_decide.mpr (exists_congr fun i => ?_)
      rw [Function.update_of_ne (Fin.castSucc_ne_last i), initBasis_apply,
        dite_eq_left (show (i.castSucc : ℕ) < L from i.2)]
      rfl
    · simp only [Function.update_of_ne (Fin.castSucc_ne_last i)]
  obtain ⟨CorRaw, hOrB, hOrD, hOrG, _, hOrExact⟩ :=
    compose_disjoint_children (K := L) (aQ := 0) (fun _ => t * n) aB CB hCBB Qor hQorB
  -- Embed the `L * (t * n)` used input wires into `m * n` (where `L * t ≤ m`), keeping unused
  -- input wires as passive spectators!
  have hLt_le_m : L * t ≤ m := by
    dsimp only [m, t]
    have h1 : L * (r * n ^ 2) = r * (L * n ^ 2) := by ring
    have h2 : L * n ^ 2 ≤ (n + 1) ^ 3 := by
      have : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : L * n ^ 2 ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul hL_le this
      linarith [show (n + 1) * (n + 1) ^ 2 = (n + 1) ^ 3 by ring]
    rw [h1]; exact Nat.mul_le_mul_left r h2
  have hinOr : (∑ _idx : Fin L, t * n) = L * (t * n) := by simp
  let aOr := (∑ idx : Fin L, (aB idx + 1)) + 0
  let Nraw := (∑ _idx : Fin L, t * n) + aOr + 1
  let Nfin := m * n + aOr + 1
  have hLtn_le : L * (t * n) ≤ m * n := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right n hLt_le_m
  let ePad : Fin Nraw ↪ Fin Nfin :=
    ⟨fun s =>
      if h1 : s.1 < ∑ _idx : Fin L, t * n then ⟨s.1, by dsimp only [Nfin]; omega⟩
      else ⟨m * n + (s.1 - ∑ _idx : Fin L, t * n), by dsimp only [Nraw, Nfin] at *; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : s₁.1 < ∑ _idx : Fin L, t * n <;> by_cases h2 : s₂.1 < ∑ _idx : Fin L, t * n <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  have hePad_apply : ∀ s : Fin Nraw, ePad s =
      if h1 : s.1 < ∑ _idx : Fin L, t * n then ⟨s.1, by dsimp only [Nfin]; omega⟩
      else ⟨m * n + (s.1 - ∑ _idx : Fin L, t * n), by dsimp only [Nraw, Nfin] at *; omega⟩ :=
    fun _ => rfl
  let Cfin : LayeredCircuit Nfin := CorRaw.mapWires ePad
  -- Compute exact rejection probability `1 - acceptProb Cfin (repeatCopies m x)` = `∏_{k ∈ S} (1 -
  -- p_k)`.
  have hrej_prod : ∀ x : BitString n,
      1 - acceptProb Cfin (repeatCopies m x) =
        ∏ idx : Fin L, (1 - (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t) := by
    intro x
    let xRaw : BitString (∑ _idx : Fin L, t * n) := fun i => repeatCopies m x ⟨i.1, by omega⟩
    have hcomp : initBasis (a := aOr) (repeatCopies m x) ∘ ePad = initBasis (a := aOr) xRaw := by
      funext s
      rw [Function.comp_apply, hePad_apply]
      by_cases hs : s.1 < ∑ _idx : Fin L, t * n
      · rw [dite_eq_left hs, initBasis_apply, initBasis_apply,
          dite_eq_left (by dsimp only; omega), dite_eq_left hs]
      · rw [dite_eq_right hs, initBasis_apply, initBasis_apply, dite_eq_right (by dsimp; omega),
          dite_eq_right hs]
    have hrun : Cfin.run (initBasis (repeatCopies m x)) =
        embedState ePad (initBasis (repeatCopies m x)) (CorRaw.run (initBasis xRaw)) := by
      have hk : ket (initBasis (a := aOr) (repeatCopies m x)) =
          embedState ePad (initBasis (repeatCopies m x)) (ket (initBasis xRaw)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl ePad _)]
      rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
        LayeredCircuit.run_eq_eval_ket]
    rw [← rejectProb_eq_one_sub_acceptProb, hrun, measureProb]
    have hsum_eq :
        ∑ z ∈ lastQubitEvent (m * n) aOr false,
          ‖(embedState ePad (initBasis (repeatCopies m x))
            (CorRaw.run (initBasis xRaw))).ofLp z‖ ^ 2 =
        measureProb (CorRaw.run (initBasis xRaw))
          (lastQubitEvent (∑ _idx : Fin L, t * n) aOr false) := by
      rw [measureProb]
      have hzero : ∀ z : Fin Nfin → Bool, ¬AgreeOff ePad z (initBasis (repeatCopies m x)) →
          ‖(embedState ePad (initBasis (repeatCopies m x))
            (CorRaw.run (initBasis xRaw))).ofLp z‖ ^ 2 = 0 :=
        fun z hz => by simp [embedState_apply, hz]
      have hsub : ∑ z ∈ lastQubitEvent (m * n) aOr false,
            ‖(embedState ePad (initBasis (repeatCopies m x))
              (CorRaw.run (initBasis xRaw))).ofLp z‖ ^ 2 =
          ∑ z ∈ (lastQubitEvent (m * n) aOr false).filter
            (fun z => AgreeOff ePad z (initBasis (repeatCopies m x))),
            ‖(embedState ePad (initBasis (repeatCopies m x))
              (CorRaw.run (initBasis xRaw))).ofLp z‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.filter_subset
          (fun z => AgreeOff ePad z (initBasis (repeatCopies m x)))
          (lastQubitEvent (m * n) aOr false))]
        intro z hz hnot; exact hzero z fun hag => hnot (Finset.mem_filter.mpr ⟨hz, hag⟩)
      rw [hsub]
      have heL : ePad (Fin.last ((∑ _idx : Fin L, t * n) + aOr)) = Fin.last (m * n + aOr) := by
        rw [hePad_apply, dite_eq_right (by simp)]
        exact Fin.ext (by simp)
      refine Finset.sum_bij (fun z _ => z ∘ ePad)
        (fun z hz => by
          have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Function.comp_apply, heL]; exact hz1⟩)
        (fun z₁ hz₁ z₂ hz₂ h => funext fun q => by
          by_cases hmem : ∃ s, ePad s = q
          · obtain ⟨s, rfl⟩ := hmem; exact congrFun h s
          · rw [(Finset.mem_filter.mp hz₁).2 q (forall_not_of_not_exists hmem),
              (Finset.mem_filter.mp hz₂).2 q (forall_not_of_not_exists hmem)])
        (fun w hw => ⟨glue ePad w (initBasis (repeatCopies m x)),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← heL, glue_apply_emb]; exact (Finset.mem_filter.mp hw).2⟩,
            agreeOff_glue ePad w _⟩,
          funext fun s => by rw [Function.comp_apply, glue_apply_emb]⟩)
        (fun z hz => by simp [embedState_apply, (Finset.mem_filter.mp hz).2])
    rw [hsum_eq, hOrExact _ hQorClean xRaw false]
    have hfilt : (Finset.univ.filter fun y : BitString L =>
          decide (∃ idx : Fin L, y idx = true) = false) = {zeroStr L} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        not_exists, Finset.mem_singleton, funext_iff, zeroStr_apply]
      exact ⟨fun h idx => Bool.eq_false_iff.mpr (h idx), fun h idx => by simp [h idx]⟩
    rw [hfilt, Finset.sum_singleton]
    refine Finset.prod_congr rfl fun idx _ => ?_
    have hpref : prefixSum (fun _ : Fin L => t * n) idx.1 = idx.1 * (t * n) := by
      have hgen : ∀ k ≤ L, prefixSum (fun _ : Fin L => t * n) k = k * (t * n) := fun k hk => by
        induction k with
        | zero => simp [prefixSum_zero]
        | succ k ih =>
          have hsucc := prefixSum_succ (fun _ : Fin L => t * n) ⟨k, by omega⟩
          rw [hsucc, ih (by omega)]; ring
      exact hgen idx.1 idx.2.le
    have hblk_eq : (fun i : Fin (t * n) => xRaw ⟨prefixSum (fun _ : Fin L => t * n) idx.1 + i.1, by
          have h1 := prefixSum_mono (fun _ : Fin L => t * n) (show idx.1 + 1 ≤ L from idx.2)
          rw [prefixSum_succ, prefixSum_full] at h1; omega⟩) = repeatCopies t x :=
            funext fun i => by
      dsimp only [xRaw]
      have hlt_mn : idx.1 * (t * n) + i.1 < m * n := by
        have h2 : (idx.1 + 1) * (t * n) ≤ L * (t * n) := Nat.mul_le_mul_right _ idx.2
        rw [add_mul, one_mul] at h2; omega
      have h1 : (⟨prefixSum (fun _ : Fin L => t * n) idx.1 + i.1, by rw [hpref]; exact hlt_mn⟩ :
            Fin (m * n)) =
          ⟨(idx.1 * t) * n + i.1, by rw [mul_assoc]; exact hlt_mn⟩ :=
        Fin.ext (by dsimp; rw [hpref]; ring)
      rw [h1, repeatCopies_block]
    rw [hblk_eq, zeroStr_apply, rejectProb_eq_one_sub_acceptProb, hCBprob idx x]
  -- Assemble bounds and completeness/soundness!
  refine ⟨aOr, Cfin, LayeredCircuit.isOver_mapWires _ hOrB, ?_, ?_, ?_, ?_⟩
  · simp only [Cfin, LayeredCircuit.depth_mapWires]
    have hsup : (Finset.univ.sup fun idx : Fin L => (CB idx).depth) ≤ dW + 1 :=
      Finset.sup_le fun idx _ => hCBd idx
    have hQd : Qor.depth ≤ 3 := orCircuit_depth_le L
    omega
  · rw [LayeredCircuit.size_eq_gateCount_add]
    simp only [Cfin, LayeredCircuit.gateCount_mapWires, hOrG]
    have hsumG : ∑ idx : Fin L, (CB idx).gateCount ≤ L * (t * sW n + 1) := by
      calc ∑ idx : Fin L, (CB idx).gateCount
          ≤ ∑ _idx : Fin L, (t * sW n + 1) := Finset.sum_le_sum fun idx _ => hCBg idx
        _ = L * (t * sW n + 1) := by simp
    have hsumA : aOr ≤ L * (t * sW n + t + 1) := by
      dsimp only [aOr]
      calc (∑ idx : Fin L, (aB idx + 1)) + 0
          ≤ ∑ _idx : Fin L, (t * sW n + t + 1) := by
            rw [add_zero]; exact Finset.sum_le_sum fun idx _ => by have := hCBa idx; omega
        _ = L * (t * sW n + t + 1) := by simp
    have hQg : Qor.gateCount ≤ 2 * L + 3 := orCircuit_gateCount_le L
    have hL_le_m : L ≤ m := le_trans (Nat.le_mul_of_pos_right L ht_pos) hLt_le_m
    have h1 : L * (t * sW n + 1) ≤ m * (sW n + 1) := by
      calc L * (t * sW n + 1) = (L * t) * sW n + L := by ring
        _ ≤ m * sW n + m := Nat.add_le_add (Nat.mul_le_mul_right _ hLt_le_m) hL_le_m
        _ = m * (sW n + 1) := by ring
    have h2 : L * (t * sW n + t + 1) ≤ m * (sW n + 2) := by
      calc L * (t * sW n + t + 1) = (L * t) * (sW n + 1) + L := by ring
        _ ≤ m * (sW n + 1) + m := Nat.add_le_add (Nat.mul_le_mul_right _ hLt_le_m) hL_le_m
        _ = m * (sW n + 2) := by ring
    have hmn : m * n ≤ r * (n + 1) ^ 4 := by
      dsimp only [m]; rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left _ (by omega))
    have hm_le : m ≤ r * (n + 1) ^ 4 := by
      dsimp only [m]; rw [pow_succ]
      exact Nat.mul_le_mul_left r (Nat.le_mul_of_pos_right _ (by omega))
    have htot1 : m * (sW n + 1) + m * (sW n + 2) + (2 * L + 3) + (m * n + 1) ≤
        m * (2 * sW n + 5) + r * (n + 1) ^ 4 + 4 := by
      have hexp : m * (sW n + 1) + m * (sW n + 2) + 2 * m = m * (2 * sW n + 5) := by ring
      omega
    have htot2 : m * (2 * sW n + 5) + r * (n + 1) ^ 4 + 4 ≤
        16 * r * (n + 1) ^ 4 * (sW n + n + 4) + 16 := by
      have hmul := Nat.mul_le_mul hm_le (show 2 * sW n + 5 ≤ 15 * (sW n + n + 4) by omega)
      have hmul2 : r * (n + 1) ^ 4 ≤ r * (n + 1) ^ 4 * (sW n + n + 4) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hexp : r * (n + 1) ^ 4 * (15 * (sW n + n + 4)) + r * (n + 1) ^ 4 * (sW n + n + 4) =
          16 * r * (n + 1) ^ 4 * (sW n + n + 4) := by ring
      omega
    dsimp only [s]; omega
  · -- Completeness `1`: if `f x = true`, some `idx` has `kOf idx = weight x`, so prod is `0`.
    intro x hx
    have hmem : weight x ∈ S := (hS_iff x).mp hx
    have hmemL : weight x ∈ sList := Finset.mem_toList.mpr hmem
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp hmemL
    have hprod0 : ∏ j : Fin L,
        (1 - (1 - (((kOf j : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨idx, hidx.1⟩) ?_
      change 1 - (1 - (((sList[idx]'hidx.1 : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t = 0
      rw [hidx.2]; simp
    have hr := hrej_prod x
    rw [hprod0] at hr
    linarith
  · -- Soundness `≤ 4 * exp (-r)` via `one_sub_sum_le_prod` + `sum_w_test_soundness_le`!
    intro x hx
    have hnot : weight x ∉ S := fun hm => by rw [(hS_iff x).mpr hm] at hx; simp at hx
    have hprob_bd : ∀ idx : Fin L,
        0 ≤ (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t ∧
        (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t ≤ 1 := fun idx => by
      have h1 := hCBprob idx x
      rw [← h1]
      exact ⟨acceptProb_nonneg _ _, acceptProb_le_one _ _⟩
    have hprod_ge : 1 - ∑ idx : Fin L,
          (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t ≤
        ∏ idx : Fin L,
          (1 - (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t) :=
      one_sub_sum_le_prod Finset.univ
        (fun idx => 1 - (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t)
        (fun idx => (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t)
        (fun idx _ => by linarith [(hprob_bd idx).2])
        (fun idx _ => by linarith [(hprob_bd idx).1])
        (fun idx _ => (hprob_bd idx).1)
        (fun _ _ => le_rfl)
    have hsum_S : ∑ idx : Fin L,
          (1 - (((kOf idx : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t =
        ∑ k ∈ S, (1 - (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ t := by
      have hnd : sList.Nodup := Finset.nodup_toList S
      refine Finset.sum_bij (fun idx _ => kOf idx)
        (fun idx _ => hkOf_mem idx)
        (fun i₁ _ i₂ _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
        (fun k hk => by
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hk)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, hget⟩)
        (fun _ _ => rfl)
    have htail := sum_w_test_soundness_le hn hr S
      (fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2) (weight_le_length x) hnot
    linarith [hrej_prod x]

/-! ### Part 3: Compiling $\mathsf{TC}^0$ into Copy-Input $\mathsf{QAC}^0$ -/


/-! ### Part 4: Lifting Copy-Input Circuits to Total Functions (`lem:copy_lift`,
  `cor:tc_0_copy_in_qac0`) -/

/-- Exact completeness/soundness-preserving copy-lift construction (`arXiv:2601.03243`, Lemma
`lem:copy_lift`): given any `QAC` circuit `Q` on `m * n` input qubits (`m ≥ 1`), builds a `QAC`
circuit `C` on `m * n` input qubits of depth `≤ Q.depth + 8` such that on every input `z`:
* if all `m` blocks of `z` are equal, `acceptProb C z = acceptProb Q z`;
* otherwise, `acceptProb C z = 0`. -/
theorem lem_copy_lift_exact {n m aQ : ℕ} (hm : 1 ≤ m)
    (Q : LayeredCircuit (m * n + aQ + 1)) (hQB : Q.IsOver QACGateSet) :
    ∃ (a : ℕ) (C : LayeredCircuit (m * n + a + 1)),
      C.IsOver QACGateSet ∧
      C.depth ≤ Q.depth + 8 ∧
      a ≤ aQ + n + 2 ∧
      C.gateCount ≤ Q.gateCount + n * (2 * m + 6) + 2 ∧
      ∀ z : BitString (m * n),
        let block (r : Fin m) : BitString n := fun i => z ⟨r.1 * n + i.1, by
          have hr : r.1 + 1 ≤ m := r.2; nlinarith [i.2]⟩
        (if ∀ r : Fin m, block r = block ⟨0, hm⟩ then acceptProb Q z else 0) = acceptProb C z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨aQ, Q, hQB, by omega, by omega, by omega, fun z => ?_⟩
    have hall : ∀ r : Fin m, (fun i : Fin 0 => z ⟨r.1 * 0 + i.1, by omega⟩) =
        (fun i : Fin 0 => z ⟨0 * 0 + i.1, by omega⟩) := fun _ => funext fun i => Fin.elim0 i
    dsimp only; rw [ite_eq_left hall]
  let aTot : ℕ := n + 1 + aQ + 1
  let N : ℕ := m * n + aTot + 1
  let eqWire : Fin N := ⟨m * n + n, by dsimp only [N, aTot]; omega⟩
  let qOutWire : Fin N := ⟨m * n + n + 1 + aQ, by dsimp only [N, aTot]; omega⟩
  let finalWire : Fin N := Fin.last (m * n + aTot)
  -- Coordinate equality check `flagAllEqCircuit m` on each `i : Fin n`:
  let eFlag (i : Fin n) : Fin (m + 1) ↪ Fin N :=
    ⟨fun s =>
      if hs : s.1 < m then ⟨s.1 * n + i.1, by
        have : s.1 + 1 ≤ m := hs; dsimp only [N, aTot]; nlinarith [i.2]⟩
      else ⟨m * n + i.1, by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : s₁.1 < m <;> by_cases h2 : s₂.1 < m
      · simp only [h1, h2, ↓reduceDIte] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn (by omega))
      · simp only [h1, h2, ↓reduceDIte] at hv
        have : (s₁.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
        rw [add_mul, one_mul] at this; omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        have : (s₂.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h2
        rw [add_mul, one_mul] at this; omega
      · exact Fin.ext (by omega)⟩
  have heFlag_apply : ∀ (i : Fin n) (s : Fin (m + 1)), eFlag i s =
      if hs : s.1 < m then ⟨s.1 * n + i.1, by
        have : s.1 + 1 ≤ m := hs; dsimp only [N, aTot]; nlinarith [i.2]⟩
      else ⟨m * n + i.1, by dsimp only [N, aTot]; omega⟩ := fun _ _ => rfl
  have hFlag_disj :
      ((List.finRange n).map fun i => (flagAllEqCircuit m).mapWires (eFlag i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun s₁ s₂ h => by
        have hv := congrArg Fin.val h
        rw [heFlag_apply, heFlag_apply] at hv
        by_cases h1 : s₁.1 < m <;> by_cases h2 : s₂.1 < m
        · simp only [h1, h2, ↓reduceDIte] at hv
          have hmod := congrArg (· % n) hv
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
          exact hi (Fin.ext hmod)
        · simp only [h1, h2, ↓reduceDIte] at hv
          have : (s₁.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
          rw [add_mul, one_mul] at this; omega
        · simp only [h1, h2, ↓reduceDIte] at hv
          have : (s₂.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h2
          rw [add_mul, one_mul] at this; omega
        · simp only [h1, h2, ↓reduceDIte] at hv
          exact hi (Fin.ext (by omega))) _ _
  let CFlag : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i =>
      (flagAllEqCircuit m).mapWires (eFlag i)) hFlag_disj
  let eNotFlags : Fin n ↪ Fin N :=
    ⟨fun i => ⟨m * n + i.1, by dsimp only [N, aTot]; omega⟩,
     fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have heNotFlags_apply : ∀ i : Fin n,
      eNotFlags i = ⟨m * n + i.1, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  let eEqTof : Fin (n + 1) ↪ Fin N :=
    ⟨fun s => if hs : s.1 < n then ⟨m * n + s.1, by dsimp only [N, aTot]; omega⟩ else eqWire,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only [eqWire] at hv
      by_cases h1 : s₁.1 < n <;> by_cases h2 : s₂.1 < n <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  have heEqTof_apply : ∀ s : Fin (n + 1), eEqTof s =
      if hs : s.1 < n then ⟨m * n + s.1, by dsimp only [N, aTot]; omega⟩ else eqWire := fun _ => rfl
  let CEq : LayeredCircuit N :=
    ((notAllLayer n).mapWires eNotFlags).comp
      (LayeredCircuit.ofGate (placedGenToffoli eEqTof))
  let eQ : Fin (m * n + aQ + 1) ↪ Fin N :=
    ⟨fun s =>
      if hs : s.1 < m * n then ⟨s.1, by dsimp only [N, aTot]; omega⟩
      else ⟨m * n + n + 1 + (s.1 - m * n), by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : s₁.1 < m * n <;> by_cases h2 : s₂.1 < m * n <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  have heQ_apply : ∀ s : Fin (m * n + aQ + 1), eQ s =
      if hs : s.1 < m * n then ⟨s.1, by dsimp only [N, aTot]; omega⟩
      else ⟨m * n + n + 1 + (s.1 - m * n), by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  let eAnd : Fin 3 ↪ Fin N :=
    ⟨fun s => if s = 0 then eqWire else if s = 1 then qOutWire else finalWire,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h
      fin_cases s₁ <;> fin_cases s₂ <;> simp [eqWire, qOutWire, finalWire, aTot] at hv ⊢ <;> omega⟩
  have heAnd_apply : ∀ s : Fin 3, eAnd s =
      if s = 0 then eqWire else if s = 1 then qOutWire else finalWire := fun _ => rfl
  let C : LayeredCircuit N := ((CFlag.comp CEq).comp (Q.mapWires eQ)).comp
    (LayeredCircuit.ofGate (placedGenToffoli eAnd))
  refine ⟨aTot, C, ?_, ?_, by dsimp only [aTot]; omega, ?_, ?_⟩
  · exact LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_parallel _ hFlag_disj fun D hD => by
            rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
            exact LayeredCircuit.isOver_mapWires _ (flagAllEqCircuit_isOver subset_rfl m))
          (LayeredCircuit.isOver_comp
            (LayeredCircuit.isOver_mapWires _ (notAllLayer_isOver subset_rfl n))
            (LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet hn _))))
        (LayeredCircuit.isOver_mapWires _ hQB))
      (LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet (by norm_num) _))
  · have hFd : CFlag.depth ≤ 5 :=
      LayeredCircuit.depth_parallel_le _ hFlag_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact flagAllEqCircuit_depth_le m
    simp only [C, CEq, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_ofGate, notAllLayer_depth]
    omega
  · have hFg : CFlag.gateCount ≤ n * (2 * m + 5) := by
      dsimp only [CFlag]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap : ((List.finRange n).map (LayeredCircuit.gateCount ∘ fun i =>
            (flagAllEqCircuit m).mapWires (eFlag i))) =
          (List.finRange n).map fun _ => (flagAllEqCircuit m).gateCount :=
        List.map_congr_left fun _ _ => by simp [LayeredCircuit.gateCount_mapWires]
      rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      exact Nat.mul_le_mul_left n (flagAllEqCircuit_gateCount_le m)
    simp only [C, CEq, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_mapWires,
      LayeredCircuit.gateCount_ofGate, notAllLayer_gateCount]
    nlinarith
  · intro z
    let block (r : Fin m) : BitString n := fun i => z ⟨r.1 * n + i.1, by
      have hr : r.1 + 1 ≤ m := r.2; nlinarith [i.2]⟩
    let col (i : Fin n) : BitString m := fun r => block r i
    let neFlag (i : Fin n) : Bool := decide (col i ≠ zeroStr m ∧ col i ≠ oneStr m)
    let allEq : Bool := decide (∀ r : Fin m, block r = block ⟨0, hm⟩)
    have hallEq_iff : (∀ i : Fin n, !neFlag i = true) ↔ (∀ r : Fin m, block r = block ⟨0, hm⟩) := by
      constructor
      · intro h r; funext i
        have hi := h i
        simp only [neFlag, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
          not_and_or, not_not] at hi
        rcases hi with h0 | h1
        · have h1' := congrFun h0 r; have h2' := congrFun h0 ⟨0, hm⟩
          simpa [col] using h1'.trans h2'.symm
        · have h1' := congrFun h1 r; have h2' := congrFun h1 ⟨0, hm⟩
          simpa [col] using h1'.trans h2'.symm
      · intro h i
        simp only [neFlag, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
          not_and_or, not_not]
        cases h0 : block ⟨0, hm⟩ i with
        | false =>
          left; funext r; dsimp only [col]; rw [congrFun (h r) i, h0]; rfl
        | true =>
          right; funext r; dsimp only [col]; rw [congrFun (h r) i, h0]; rfl
    -- Step 1: `CFlag` computes `neFlag i` on `m * n + i`, preserving `z` on `0..m*n-1`!
    let st1 : Fin N → Bool := fun q =>
      if h1 : q.1 < m * n then z ⟨q.1, h1⟩
      else if h2 : q.1 < m * n + n then neFlag ⟨q.1 - m * n, by omega⟩
      else false
    have hFlag_eval : CFlag.eval (ket (initBasis (a := aTot) z)) = ket st1 := by
      have heFlag_disj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∀ s₁ s₂, eFlag i₁ s₁ ≠ eFlag i₂ s₂ := by
        intro i₁ i₂ hi s₁ s₂ h
        have hv := congrArg Fin.val h; rw [heFlag_apply, heFlag_apply] at hv
        by_cases h1 : s₁.1 < m <;> by_cases h2 : s₂.1 < m
        · simp only [h1, h2, ↓reduceDIte] at hv
          have hmod := congrArg (· % n) hv
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
          exact hi (Fin.ext hmod)
        · simp only [h1, h2, ↓reduceDIte] at hv
          have : (s₁.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
          rw [add_mul, one_mul] at this; omega
        · simp only [h1, h2, ↓reduceDIte] at hv
          have : (s₂.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h2
          rw [add_mul, one_mul] at this; omega
        · simp only [h1, h2, ↓reduceDIte] at hv; exact hi (Fin.ext (by omega))
      rw [parallel_disjoint_eval_ket (fun _ => flagAllEqCircuit m) eFlag heFlag_disj hFlag_disj]
      have hcomp_i : ∀ i : Fin n, initBasis (a := aTot) z ∘ eFlag i =
          joinBits (col i) (fun _ : Fin 1 => false) := fun i => by
        funext s; rw [Function.comp_apply, heFlag_apply]
        refine Fin.lastCases ?_ (fun r => ?_) s
        · rw [dite_eq_right (by simp), initBasis_apply, dite_eq_right (by simp),
            show Fin.last m = Fin.natAdd m 0 from rfl, joinBits_natAdd]
        · rw [dite_eq_left (show (r.castSucc : ℕ) < m from r.2), initBasis_apply,
            dite_eq_left (by simp only [Fin.val_castSucc]; have := r.2; nlinarith [i.2])]
          conv_rhs => rw [show r.castSucc = Fin.castAdd 1 r from rfl, joinBits_castAdd]
          rfl
      ext w
      simp only [ket_apply]
      have heach : ∀ i : Fin n,
          ((flagAllEqCircuit m).eval (ket (initBasis (a := aTot) z ∘ eFlag i))).ofLp (w ∘ eFlag i) =
            if w ∘ eFlag i = joinBits (col i) (fun _ : Fin 1 => neFlag i) then (1 : ℂ) else 0 :=
        fun i => by
          rw [hcomp_i i, flagAllEqCircuit_eval_ket hm (col i) false]
          simp only [Bool.false_xor, ket_apply]; rfl
      simp_rw [heach]
      by_cases hw : w = st1
      · subst hw
        rw [ite_eq_left rfl]
        have hoff : ∀ q : Fin N, (∀ i : Fin n, ∀ s, eFlag i s ≠ q) → st1 q = initBasis z q := by
          intro q hq
          have hge1 : ¬(q.1 < m * n) := fun hlt => by
            let r : Fin m := (finProdFinEquiv.symm ⟨q.1, hlt⟩).1
            let i : Fin n := (finProdFinEquiv.symm ⟨q.1, hlt⟩).2
            have heq : eFlag i r.castSucc = q := by
              rw [heFlag_apply, dite_eq_left (show (r.castSucc : ℕ) < m from r.2)]
              have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨q.1, hlt⟩)
              have hv : i.1 + n * r.1 = q.1 := by simpa [finProdFinEquiv, r, i] using this
              exact Fin.ext (by simp only [Fin.val_castSucc]; linarith)
            exact hq i r.castSucc heq
          have hge2 : ¬(q.1 < m * n + n) := fun hlt => by
            have heq : eFlag ⟨q.1 - m * n, by omega⟩ (Fin.last m) = q := by
              rw [heFlag_apply, dite_eq_right (by simp)]
              exact Fin.ext (by dsimp; omega)
            exact hq _ (Fin.last m) heq
          simp [st1, initBasis_apply, hge1, hge2]
        rw [ite_eq_left hoff, one_mul]
        refine Finset.prod_eq_one fun i _ => ite_eq_left (funext fun s => ?_)
        rw [Function.comp_apply, heFlag_apply]
        refine Fin.lastCases ?_ (fun r => ?_) s
        · rw [dite_eq_right (by simp), show Fin.last m = Fin.natAdd m 0 from rfl, joinBits_natAdd]
          simp [st1, show ¬(m * n + i.1 < m * n) by omega, show m * n + i.1 < m * n + n by omega]
        · rw [dite_eq_left (show (r.castSucc : ℕ) < m from r.2)]
          conv_rhs => rw [show r.castSucc = Fin.castAdd 1 r from rfl, joinBits_castAdd]
          simp [st1, show r.1 * n + i.1 < m * n by have := r.2; nlinarith [i.2], col, block]
      · rw [ite_eq_right hw]
        by_cases hoff : ∀ q : Fin N, (∀ i : Fin n, ∀ s, eFlag i s ≠ q) → w q = initBasis z q
        · rw [ite_eq_left hoff, one_mul]
          have hex : ∃ q : Fin N, w q ≠ st1 q := by
            by_contra h; push Not at h; exact hw (funext h)
          obtain ⟨q, hq⟩ := hex
          by_cases h1 : q.1 < m * n
          · let r : Fin m := (finProdFinEquiv.symm ⟨q.1, h1⟩).1
            let i : Fin n := (finProdFinEquiv.symm ⟨q.1, h1⟩).2
            have heq : eFlag i r.castSucc = q := by
              rw [heFlag_apply, dite_eq_left (show (r.castSucc : ℕ) < m from r.2)]
              have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨q.1, h1⟩)
              have hv : i.1 + n * r.1 = q.1 := by simpa [finProdFinEquiv, r, i] using this
              exact Fin.ext (by simp only [Fin.val_castSucc]; linarith)
            refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun hcomp => hq ?_)
            have hs := congrFun hcomp r.castSucc
            rw [Function.comp_apply, heq, show r.castSucc = Fin.castAdd 1 r from rfl,
              joinBits_castAdd] at hs
            rw [hs]; simp only [st1, h1, ↓reduceDIte, col, block]
            congr 1; apply Fin.ext
            have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨q.1, h1⟩)
            have hv : i.1 + n * r.1 = q.1 := by simpa [finProdFinEquiv, r, i] using this
            dsimp only; linarith
          · by_cases h2 : q.1 < m * n + n
            · let i : Fin n := ⟨q.1 - m * n, by omega⟩
              have heq : eFlag i (Fin.last m) = q := by
                rw [heFlag_apply, dite_eq_right (by simp)]; exact Fin.ext (by dsimp [i]; omega)
              refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun hcomp => hq ?_)
              have hs := congrFun hcomp (Fin.last m)
              rw [Function.comp_apply, heq, show Fin.last m = Fin.natAdd m 0 from rfl,
                joinBits_natAdd] at hs
              rw [hs]; simp [st1, h1, h2, i]
            · exfalso; apply hq
              have hnotF : ∀ i : Fin n, ∀ s, eFlag i s ≠ q := fun i s h => by
                have hv := congrArg Fin.val h; rw [heFlag_apply] at hv
                by_cases hs : s.1 < m
                · simp only [hs, ↓reduceDIte] at hv
                  have : (s.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n hs
                  rw [add_mul, one_mul] at this; omega
                · simp only [hs, ↓reduceDIte] at hv; omega
              rw [hoff q hnotF]; simp [st1, initBasis_apply, h1, h2]
        · rw [ite_eq_right hoff, zero_mul]
    -- Step 2: `CEq` negates flags and writes `allEq` to `eqWire`!
    let st2 : Fin N → Bool := fun q =>
      if h1 : q.1 < m * n then z ⟨q.1, h1⟩
      else if h2 : q.1 < m * n + n then !neFlag ⟨q.1 - m * n, by omega⟩
      else if q = eqWire then allEq
      else false
    have hEq_eval : CEq.eval (ket st1) = ket st2 := by
      let st1' : Fin N → Bool := fun q =>
        if h1 : q.1 < m * n then z ⟨q.1, h1⟩
        else if h2 : q.1 < m * n + n then !neFlag ⟨q.1 - m * n, by omega⟩
        else false
      have hnot_eval : ((notAllLayer n).mapWires eNotFlags).eval (ket st1) =
          ket st1' := by
        have hk : ket st1 = embedState eNotFlags st1 (ket neFlag) := by
          rw [embedState_ket]; congr 1; funext q
          by_cases hmem : ∃ i : Fin n, eNotFlags i = q
          · obtain ⟨i, rfl⟩ := hmem
            rw [glue_apply_emb, heNotFlags_apply]
            dsimp only [st1]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [glue_of_not eNotFlags _ _ (forall_not_of_not_exists hmem)]
        rw [hk, LayeredCircuit.eval_mapWires_embedState, notAllLayer_eval_ket, embedState_ket]
        congr 1; funext q
        by_cases h1 : q.1 < m * n
        · have hnot : ∀ i : Fin n, eNotFlags i ≠ q := fun i h => by
            have := congrArg Fin.val h; rw [heNotFlags_apply] at this; dsimp at this; omega
          rw [glue_of_not eNotFlags _ _ hnot]; simp [st1, st1', h1]
        · by_cases h2 : q.1 < m * n + n
          · have hq : q = eNotFlags ⟨q.1 - m * n, by omega⟩ := by
              rw [heNotFlags_apply]; exact Fin.ext (by dsimp only; omega)
            rw [hq, glue_apply_emb, heNotFlags_apply]
            dsimp only [st1']
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
          · have hnot : ∀ i : Fin n, eNotFlags i ≠ q := fun i h => by
              have := congrArg Fin.val h; rw [heNotFlags_apply] at this; dsimp at this; omega
            rw [glue_of_not eNotFlags _ _ hnot]; simp [st1, st1', h1, h2]
      dsimp only [CEq]
      rw [LayeredCircuit.eval_comp, hnot_eval, LayeredCircuit.eval_ofGate,
        placedGenToffoli_eval_ket]
      congr 1; funext q
      have heL : eEqTof (Fin.last n) = eqWire := by
        rw [heEqTof_apply, dite_eq_right (by simp)]
      have hdec : decide (∀ i : Fin n, st1' (eEqTof i.castSucc) = true) = allEq := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, decide_eq_true_eq, ← hallEq_iff]
        refine forall_congr' fun i => ?_
        have hi : eEqTof i.castSucc = ⟨m * n + i.1, by dsimp only [N, aTot]; omega⟩ := by
          rw [heEqTof_apply, dite_eq_left (show (i.castSucc : ℕ) < n from i.2)]; rfl
        rw [hi]
        simp [st1', show ¬(m * n + i.1 < m * n) by omega, show m * n + i.1 < m * n + n by omega]
      rw [heL, hdec]
      by_cases hq : q = eqWire
      · subst hq
        rw [Function.update_self]
        have h1 : ¬(eqWire.1 < m * n) := by simp [eqWire]
        have h2 : ¬(eqWire.1 < m * n + n) := by simp [eqWire]
        simp [st1', st2, h1, h2]
      · rw [Function.update_of_ne hq]
        simp [st1', st2, hq]
    -- Step 3: `Q.mapWires eQ` maps `ket st2` to `embedState eQ st2 (Q.run (initBasis z))`!
    have hQ_eval : (Q.mapWires eQ).eval (ket st2) = embedState eQ st2 (Q.run (initBasis z)) := by
      have hcomp : st2 ∘ eQ = initBasis (a := aQ) z := by
        funext s; rw [Function.comp_apply, heQ_apply, initBasis_apply]
        by_cases hs : s.1 < m * n
        · rw [dite_eq_left hs, dite_eq_left hs]; simp [st2, hs]
        · rw [dite_eq_right hs, dite_eq_right hs]
          have h1 : ¬(m * n + n + 1 + (s.1 - m * n) < m * n) := by omega
          have h2 : ¬(m * n + n + 1 + (s.1 - m * n) < m * n + n) := by omega
          have h3 : (⟨m * n + n + 1 + (s.1 - m * n), by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
              eqWire := fun h => by have := congrArg Fin.val h; dsimp [eqWire] at this; omega
          simp [st2, h1, h2, h3]
      have hk : ket st2 = embedState eQ st2 (ket (initBasis z)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eQ st2)]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    -- Step 4: `placedGenToffoli eAnd` writes `allEq && qOut` to `finalWire`!
    have hAnd_eval : (LayeredCircuit.ofGate (placedGenToffoli eAnd)).eval
          (embedState eQ st2 (Q.run (initBasis z))) =
        ∑ w : Fin (m * n + aQ + 1) → Bool,
          (Q.run (initBasis z)).ofLp w •
            ket (Function.update (glue eQ w st2) finalWire
              (allEq && w (Fin.last (m * n + aQ)))) := by
      rw [embedState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, LayeredCircuit.eval_ofGate, placedGenToffoli_eval_ket]
      have hL : eAnd (Fin.last 2) = finalWire := by
        rw [heAnd_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
      have h0 : eAnd (0 : Fin 2).castSucc = eqWire := by rw [heAnd_apply, ite_eq_left (by decide)]
      have h1 : eAnd (1 : Fin 2).castSucc = qOutWire := by
        rw [heAnd_apply, ite_eq_right (by decide), ite_eq_left (by decide)]
      have hnotEq : ∀ s, eQ s ≠ eqWire := fun s h => by
        have hv := congrArg Fin.val h; rw [heQ_apply] at hv; dsimp [eqWire] at hv
        by_cases hs : s.1 < m * n <;> simp only [hs, ↓reduceDIte] at hv <;> omega
      have hnotFin : ∀ s, eQ s ≠ finalWire := fun s h => by
        have hv := congrArg Fin.val h; rw [heQ_apply] at hv; dsimp [finalWire, aTot] at hv
        by_cases hs : s.1 < m * n <;> simp only [hs, ↓reduceDIte] at hv <;> omega
      have heQ_last : eQ (Fin.last (m * n + aQ)) = qOutWire := by
        rw [heQ_apply, dite_eq_right (by simp)]
        exact Fin.ext (by simp [qOutWire])
      have hgl_eq : glue eQ w st2 eqWire = allEq := by
        rw [glue_of_not eQ w st2 hnotEq]
        simp [st2, eqWire]
      have hgl_qOut : glue eQ w st2 qOutWire = w (Fin.last (m * n + aQ)) := by
        rw [← heQ_last, glue_apply_emb]
      have hgl_fin : glue eQ w st2 finalWire = false := by
        rw [glue_of_not eQ w st2 hnotFin]
        have hne : finalWire ≠ eqWire := fun h => by
          have := congrArg Fin.val h; simp [finalWire, eqWire, aTot] at this; omega
        dsimp only [st2]
        rw [dite_eq_right (by simp [finalWire, aTot]),
          dite_eq_right (by simp [finalWire, aTot]; omega), ite_eq_right hne]
      have hdec : decide (∀ i : Fin 2, glue eQ w st2 (eAnd i.castSucc) = true) =
          (allEq && w (Fin.last (m * n + aQ))) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, Fin.forall_fin_two, h0, h1, hgl_eq, hgl_qOut, Bool.and_eq_true]
      rw [hL, hgl_fin, Bool.false_xor, hdec]
    have hCrun : C.run (initBasis z) =
        ∑ w : Fin (m * n + aQ + 1) → Bool,
          (Q.run (initBasis z)).ofLp w •
            ket (Function.update (glue eQ w st2) finalWire
              (allEq && w (Fin.last (m * n + aQ)))) := by
      rw [LayeredCircuit.run_eq_eval_ket]
      simp only [C, LayeredCircuit.eval_comp, hFlag_eval, hEq_eval, hQ_eval, hAnd_eval]
    -- Compute `acceptProb C z` from `hCrun`!
    have hnotFin : ∀ s, eQ s ≠ finalWire := fun s h => by
      have hv := congrArg Fin.val h; rw [heQ_apply] at hv; dsimp [finalWire, aTot] at hv
      by_cases hs : s.1 < m * n <;> simp only [hs, ↓reduceDIte] at hv <;> omega
    have hket_inj : ∀ w₁ w₂ : Fin (m * n + aQ + 1) → Bool,
        Function.update (glue eQ w₁ st2) finalWire (allEq && w₁ (Fin.last (m * n + aQ))) =
          Function.update (glue eQ w₂ st2) finalWire (allEq && w₂ (Fin.last (m * n + aQ))) →
        w₁ = w₂ := fun w₁ w₂ h => funext fun s => by
      have hs := congrFun h (eQ s)
      rw [Function.update_of_ne (hnotFin s), Function.update_of_ne (hnotFin s),
        glue_apply_emb, glue_apply_emb] at hs
      exact hs
    dsimp only; conv_rhs => rw [acceptProb_eq_measureProb, hCrun, measureProb]
    by_cases hall : ∀ r : Fin m, block r = block ⟨0, hm⟩
    · rw [ite_eq_left hall]
      have haT : allEq = true := decide_eq_true hall
      simp_rw [haT, Bool.true_and]
      let fW (w : Fin (m * n + aQ + 1) → Bool) : Fin N → Bool :=
        Function.update (glue eQ w st2) finalWire (w (Fin.last (m * n + aQ)))
      have hfW_inj : Function.Injective fW := fun w₁ w₂ h => by
        have h' := hket_inj w₁ w₂
        simp_rw [haT, Bool.true_and] at h'
        exact h' h
      have hsub :
          ∑ y ∈ lastQubitEvent (m * n) aTot true,
            ‖(∑ w : Fin (m * n + aQ + 1) → Bool,
                (Q.run (initBasis z)).ofLp w • ket (fW w)).ofLp y‖ ^ 2 =
          ∑ y ∈ (lastQubitEvent (m * n) aTot true).filter (fun y => ∃ w, fW w = y),
            ‖(∑ w : Fin (m * n + aQ + 1) → Bool,
                (Q.run (initBasis z)).ofLp w • ket (fW w)).ofLp y‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun y => ∃ w, fW w = y)
          (lastQubitEvent (m * n) aTot true))]
        intro y hy hnot
        have hnone : ∀ w, fW w ≠ y := fun w hw => hnot (Finset.mem_filter.mpr ⟨hy, ⟨w, hw⟩⟩)
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        have h0 : ∀ w, ((Q.run (initBasis z)).ofLp w • ket (fW w)).ofLp y = 0 := fun w => by
          simp [ket_apply, (hnone w).symm]
        rw [Finset.sum_eq_zero fun w _ => h0 w, norm_zero, zero_pow two_ne_zero]
      rw [acceptProb_eq_measureProb, measureProb]
      change _ = ∑ y ∈ lastQubitEvent (m * n) aTot true,
        ‖(∑ w : Fin (m * n + aQ + 1) → Bool,
            (Q.run (initBasis z)).ofLp w • ket (fW w)).ofLp y‖ ^ 2
      rw [hsub]
      refine Finset.sum_bij (fun w _ => fW w)
        (fun w hw => Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [fW,
              finalWire]; rw [Function.update_self]; exact (Finset.mem_filter.mp hw).2⟩,
            ⟨w, rfl⟩⟩)
        (fun _ _ _ _ h => hfW_inj h)
        (fun y hy => by
          obtain ⟨hyE, ⟨w, rfl⟩⟩ := Finset.mem_filter.mp hy
          have hwT : w (Fin.last (m * n + aQ)) = true := by
            have h1 := (Finset.mem_filter.mp hyE).2
            dsimp only [fW, finalWire] at h1
            rwa [Function.update_self] at h1
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT⟩, rfl⟩)
        (fun w _ => by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single w]
          · simp [ket_apply]
          · intro w' _ hne
            have hne' : fW w ≠ fW w' := fun h => hne (hfW_inj h).symm
            simp [ket_apply, hne']
          · intro h; exact absurd (Finset.mem_univ w) h)
    · rw [ite_eq_right hall]
      have haF : allEq = false := decide_eq_false hall
      simp_rw [haF, Bool.false_and]
      symm
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyT : y finalWire = true := (Finset.mem_filter.mp hy).2
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have h0 : ∀ w : Fin (m * n + aQ + 1) → Bool,
          ((Q.run (initBasis z)).ofLp w •
            ket (Function.update (glue eQ w st2) finalWire false)).ofLp y = 0 := fun w => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
        have hne : y ≠ Function.update (glue eQ w st2) finalWire false := fun h => by
          have := congrFun h finalWire; rw [hyT, Function.update_self] at this; simp at this
        simp [hne]
      rw [Finset.sum_eq_zero fun w _ => h0 w, norm_zero, zero_pow two_ne_zero]

/-- **Lemma `lem:copy_lift`** (`arXiv:2601.03243`, §4.2):
if `f : BitString n → Bool` is decided with error `ε ≥ 0` by a `QAC` circuit `Q` given `m ≥ 1`
identical input copies, then `copyLift f m` is decided with error `ε` by a `QAC` circuit of
depth `≤ Q.depth + 8` and polynomial size overhead. -/
theorem lem_copy_lift {n m aQ : ℕ} (hm : 1 ≤ m) {f : BitString n → Bool} {ε : ℝ} (hε : 0 ≤ ε)
    (Q : LayeredCircuit (m * n + aQ + 1)) (hQB : Q.IsOver QACGateSet)
    (hQ : ∀ x : BitString n,
      1 - ε ≤ measureProb (Q.run (initBasis (repeatCopies m x)))
        (lastQubitEvent (m * n) aQ (f x))) :
    ∃ (a : ℕ) (C : LayeredCircuit (m * n + a + 1)),
      C.IsOver QACGateSet ∧ C.depth ≤ Q.depth + 8 ∧
      a ≤ aQ + n + 2 ∧ C.gateCount ≤ Q.gateCount + n * (2 * m + 6) + 2 ∧
      DecidesWithError C (copyLift f m) ε := by
  obtain ⟨a, C, hCB, hCd, hCa, hCg, hAcc⟩ := lem_copy_lift_exact hm Q hQB
  refine ⟨a, C, hCB, hCd, hCa, hCg, (decidesWithError_iff C (copyLift f m) ε).mpr fun z => ?_⟩
  let block (r : Fin m) : BitString n := fun i => z ⟨r.1 * n + i.1, by
    have hr : r.1 + 1 ≤ m := r.2; nlinarith [i.2]⟩
  have hzAcc := hAcc z
  dsimp only at hzAcc
  by_cases hall : ∀ r : Fin m, block r = block ⟨0, hm⟩
  · have hz_rep : z = repeatCopies m (block ⟨0, hm⟩) := by
      funext q
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Fin.elim0 q
      · let r : Fin m := (finProdFinEquiv.symm q).1
        let i : Fin n := (finProdFinEquiv.symm q).2
        have hq : q = ⟨r.1 * n + i.1, by have := r.2; nlinarith [i.2]⟩ := by
          apply Fin.ext
          have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
          have hv : i.1 + n * r.1 = q.1 := by simpa [finProdFinEquiv, r, i] using this
          dsimp only; linarith
        have hb := congrFun (hall r) i
        rw [hq, repeatCopies_apply]; exact hb
    have hlift : copyLift f m z = f (block ⟨0, hm⟩) := by
      rw [hz_rep]
      exact copyLift_eq_of_eq hm f (repeatCopies m (block ⟨0, hm⟩)) (block ⟨0, hm⟩)
        (fun r i => repeatCopies_apply _ r i _)
    rw [hlift]
    rw [ite_eq_left hall] at hzAcc
    have hpr := hQ (block ⟨0, hm⟩)
    rw [← hz_rep] at hpr
    cases hf : f (block ⟨0, hm⟩) with
    | true => rw [hf] at hpr; rw [← acceptProb_eq_measureProb, ← hzAcc]; exact hpr
    | false =>
      rw [hf, rejectProb_eq_one_sub_acceptProb] at hpr
      rw [rejectProb_eq_one_sub_acceptProb, ← hzAcc]; exact hpr
  · have hlift : copyLift f m z = false := by
      rw [copyLift_eq_ite (show 0 < m by omega), ite_eq_right hall]
    rw [ite_eq_right hall] at hzAcc
    rw [hlift, rejectProb_eq_one_sub_acceptProb, ← hzAcc]
    linarith


end Papers.arxiv_2601_03243
