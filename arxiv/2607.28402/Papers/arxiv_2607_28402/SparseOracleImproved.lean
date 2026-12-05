module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.SparseOracle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Sparse Boolean Oracle Tradeoff (`arXiv:2607.28402`, §6.2)

This module formalizes `thm_sparse_tradeoff_improved` (`thm:sparse_tradeoff_improved`,
`main.tex:537-551`), achieving size `O(n² + n log d log log d + nd / log(log d + m / n))`
(hence `Õ(n² + nd / log(log d + m / n))`) and depth `O(n² log n / (n + m) + log n + nd / m)`
with `5n + m = Θ(n) + m` clean ancillas via a Varshamov–Gilbert linear code and low-weight
`X`-separating hash functions.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset


private theorem sparse_improved_compose {n m : ℕ}
    (G : Fin (5 * n) → Fin n → Bool) (f : (Fin n → Bool) → Bool) (g : (Fin (5 * n) → Bool) → Bool)
    (hfg : ∀ x, g (linearHash G x) = f x)
    (CG : Circuit (n + 5 * n + m)) (Cmem : Circuit (5 * n + 1 + m))
    (hOverG : Circuit.IsOver nctGateSet CG) (hOverMem : Circuit.IsOver nctGateSet Cmem)
    (hImplG : ImplementsBooleanOracle (linearHash G) CG)
    (hImplMem : ImplementsBooleanOracle (fun z (_ : Fin 1) => g z) Cmem) :
    ∃ C : Circuit (n + 1 + (5 * n + m)),
      Circuit.IsOver nctGateSet C ∧
      ImplementsSparseBooleanOracle f C ∧
      C.length = 2 * CG.length + Cmem.length ∧
      circuitDepth C ≤ 2 * circuitDepth CG + circuitDepth Cmem := by
  let N := n + 1 + (5 * n + m)
  let eG : Fin (n + 5 * n + m) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < n then ⟨i.val, by omega⟩
      else ⟨i.val + 1, by have := i.isLt; omega⟩) (by
      intro u v huv
      split_ifs at huv <;>
        · have hv := congrArg Fin.val huv; dsimp at hv; exact Fin.ext (by omega))
  let eMem : Fin (5 * n + 1 + m) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < 5 * n then ⟨n + 1 + i.val, by omega⟩
      else if h2 : i.val = 5 * n then ⟨n, by omega⟩
      else ⟨n + 1 + 5 * n + (i.val - (5 * n + 1)), by have := i.isLt; omega⟩) (by
      intro u v huv
      split_ifs at huv <;>
        · have hv := congrArg Fin.val huv; dsimp at hv; exact Fin.ext (by omega))
  let CGemb : Circuit N := Circuit.mapWires eG CG
  let CmemEmb : Circuit N := Circuit.mapWires eMem Cmem
  let C : Circuit N := CGemb ++ CmemEmb ++ CGemb.reverse
  have hOverGE : Circuit.IsOver nctGateSet CGemb := isOver_mapWires eG hOverG
  have hOverME : Circuit.IsOver nctGateSet CmemEmb := isOver_mapWires eMem hOverMem
  have hOverC : Circuit.IsOver nctGateSet C :=
    isOver_append (isOver_append hOverGE hOverME) (isOver_reverse hOverGE)
  refine ⟨C, hOverC, ?_, ?_, ?_⟩
  · rw [implementsSparseBooleanOracle_iff, implementsBooleanOracle_iff]
    intro x t
    let stInit : Bool → Fin N → Bool := fun b0 =>
      padZero (n + 1) (5 * n + m) (Fin.append x (fun _ => b0))
    let stEnc : Bool → Fin N → Bool := fun b0 i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val = n then b0
      else if h3 : i.val < n + 1 + 5 * n then linearHash G x ⟨i.val - (n + 1), by omega⟩
      else false
    have hGact : ∀ b0 : Bool, Circuit.eval CGemb (ket (stInit b0)) = ket (stEnc b0) := by
      intro b0
      let z0 : Fin (5 * n) → Bool := fun _ => false
      have hcomp : stInit b0 ∘ eG = padZero (n + 5 * n) m (Fin.append x z0) := by
        funext i; rw [Function.comp_apply]; dsimp only [eG]; rw [finEmb_apply]
        by_cases h1 : i.val < n
        · rw [dite_eq_left h1]; dsimp only [stInit]
          have hi' : i = ⟨i.val, by omega⟩ := rfl
          conv_rhs => rw [hi']; rw [padZero_append_in x z0 ⟨i.val, h1⟩]
          exact padZero_append_in x _ ⟨i.val, h1⟩
        · rw [dite_eq_right h1]; dsimp only [stInit]
          have hlhs : (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin N) =
              ⟨n + 1 + (i.val - n), by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hlhs, padZero_append_anc x _ ⟨i.val - n, by have := i.isLt; omega⟩]
          by_cases h2 : i.val < n + 5 * n
          · have hi' : i = ⟨n + (i.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
            conv_rhs => rw [hi']; rw [padZero_append_out x z0 ⟨i.val - n, by omega⟩]
          · have hi' : i = ⟨n + 5 * n + (i.val - (n + 5 * n)), by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_rhs =>
              rw [hi']; rw [padZero_append_anc x z0
                ⟨i.val - (n + 5 * n), by have hiLt := i.isLt; omega⟩]
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplG) x z0
      rw [← hcomp] at hsub
      rw [eval_mapWires_ket eG CG _ _ hsub]
      congr 1; funext i
      by_cases h1 : i.val < n
      · have hie : i = eG ⟨i.val, by omega⟩ := by
          ext; dsimp only [eG]; rw [finEmb_apply]; simp only [h1, ↓reduceDIte]
        conv_lhs => rw [hie]; rw [glue_apply_emb]
        rw [padZero_append_in x _ ⟨i.val, h1⟩]
        simp only [stEnc, h1, ↓reduceDIte]
      · by_cases h2 : i.val = n
        · have hnot : ∀ u, eG u ≠ i := fun u hu => by
            have hv := congrArg Fin.val hu; dsimp only [eG] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp at hv; omega)
          rw [glue_of_not eG _ _ hnot]
          dsimp only [stInit, stEnc]
          rw [dite_eq_right h1, dite_eq_left h2]
          have hi' : i = ⟨n + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi', padZero_append_out x _ 0]
        · have hie : i = eG ⟨i.val - 1, by have := i.isLt; omega⟩ := by
            ext; dsimp only [eG]; rw [finEmb_apply]
            simp only [show ¬ (i.val - 1 < n) by omega, ↓reduceDIte]; omega
          conv_lhs => rw [hie]; rw [glue_apply_emb]
          by_cases h3 : i.val < n + 1 + 5 * n
          · have hi' : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 5 * n + m)) =
                ⟨n + (i.val - (n + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi', padZero_append_out x _ ⟨i.val - (n + 1), by omega⟩]
            simp only [stEnc, h1, h2, h3, ↓reduceDIte, z0, Bool.false_xor]
          · have hi' : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 5 * n + m)) =
                ⟨n + 5 * n + (i.val - (n + 1 + 5 * n)), by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi', padZero_append_anc x _ ⟨i.val - (n + 1 + 5 * n), by have := i.isLt; omega⟩]
            simp only [stEnc, h1, h2, h3, ↓reduceDIte]
    have hMemAct : Circuit.eval CmemEmb (ket (stEnc (t 0))) =
        ket (stEnc (xor (t 0) (f x))) := by
      let gx := linearHash G x
      have hcomp : stEnc (t 0) ∘ eMem = padZero (5 * n + 1) m (Fin.append gx (fun _ => t 0)) := by
        funext i; rw [Function.comp_apply]; dsimp only [eMem]; rw [finEmb_apply]
        by_cases h1 : i.val < 5 * n
        · rw [dite_eq_left h1]
          have hi' : i = ⟨i.val, by omega⟩ := rfl
          conv_rhs => rw [hi']; rw [padZero_append_in gx _ ⟨i.val, h1⟩]
          simp only [stEnc, show ¬ (n + 1 + i.val < n) by omega,
            show ¬ (n + 1 + i.val = n) by omega, show n + 1 + i.val < n + 1 + 5 * n by omega,
            ↓reduceDIte, gx]
          congr 1; ext; dsimp; omega
        · rw [dite_eq_right h1]
          by_cases h2 : i.val = 5 * n
          · rw [dite_eq_left h2]
            have hi' : i = ⟨5 * n + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
            conv_rhs => rw [hi']; rw [padZero_append_out gx _ 0]
            simp only [stEnc, show ¬ (n < n) by omega, ↓reduceDIte]
          · rw [dite_eq_right h2]
            have hi' : i = ⟨5 * n + 1 + (i.val - (5 * n + 1)), by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_rhs =>
              rw [hi']; rw [padZero_append_anc gx _
                ⟨i.val - (5 * n + 1), by have hiLt := i.isLt; omega⟩]
            simp only [stEnc, show ¬ (n + 1 + 5 * n + (i.val - (5 * n + 1)) < n) by omega,
              show ¬ (n + 1 + 5 * n + (i.val - (5 * n + 1)) = n) by omega,
              show ¬ (n + 1 + 5 * n + (i.val - (5 * n + 1)) < n + 1 + 5 * n) by omega, ↓reduceDIte]
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplMem) gx (fun _ => t 0)
      rw [← hcomp] at hsub
      rw [eval_mapWires_ket eMem Cmem _ _ hsub]
      congr 1; funext i
      by_cases h1 : i.val < n
      · have hnot : ∀ u, eMem u ≠ i := fun u hu => by
          have hv := congrArg Fin.val hu; dsimp only [eMem] at hv; rw [finEmb_apply] at hv
          split_ifs at hv <;> (dsimp at hv; omega)
        rw [glue_of_not eMem _ _ hnot]; simp only [stEnc, h1, ↓reduceDIte]
      · by_cases h2 : i.val = n
        · have hie : i = eMem ⟨5 * n, by omega⟩ := by
            ext; dsimp only [eMem]; rw [finEmb_apply]
            simp only [show ¬ (5 * n < 5 * n) by omega, ↓reduceDIte]; exact h2
          conv_lhs => rw [hie]; rw [glue_apply_emb]
          have hi' : (⟨5 * n, by omega⟩ : Fin (5 * n + 1 + m)) =
              ⟨5 * n + (0 : Fin 1).val, by omega⟩ := rfl
          rw [hi', padZero_append_out gx _ 0, show g gx = f x from hfg x]
          dsimp only [stEnc]; rw [dite_eq_right h1, dite_eq_left h2]
        · by_cases h3 : i.val < n + 1 + 5 * n
          · have hie : i = eMem ⟨i.val - (n + 1), by omega⟩ := by
              ext; dsimp only [eMem]; rw [finEmb_apply]
              simp only [show i.val - (n + 1) < 5 * n by omega, ↓reduceDIte]; omega
            conv_lhs => rw [hie]; rw [glue_apply_emb]
            rw [padZero_append_in gx _ ⟨i.val - (n + 1), by omega⟩]
            simp only [stEnc, h1, h2, h3, ↓reduceDIte, gx]
          · have hie : i = eMem ⟨5 * n + 1 + (i.val - (n + 1 + 5 * n)),
                by have hiLt := i.isLt; omega⟩ := by
              ext; dsimp only [eMem]; rw [finEmb_apply]; dsimp
              split_ifs <;> (dsimp; omega)
            conv_lhs => rw [hie]; rw [glue_apply_emb]
            rw [padZero_append_anc gx _ ⟨i.val - (n + 1 + 5 * n), by have hiLt := i.isLt; omega⟩]
            simp only [stEnc, h1, h2, h3, ↓reduceDIte]
    have hInit0 : padZero (n + 1) (5 * n + m) (Fin.append x t) = stInit (t 0) := by
      have ht : t = fun _ : Fin 1 => t 0 := by funext j; rw [Fin.eq_zero j]
      rw [ht]
    have hTarget : padZero (n + 1) (5 * n + m) (Fin.append x (fun j => xor (t j) (f x))) =
        stInit (xor (t 0) (f x)) := by
      have ht : (fun j : Fin 1 => xor (t j) (f x)) = fun _ : Fin 1 => xor (t 0) (f x) := by
        funext j; rw [Fin.eq_zero j]
      rw [ht]
    rw [hInit0, hTarget]
    dsimp only [C]
    rw [Circuit.eval_append, Circuit.eval_append, hGact (t 0), hMemAct,
      ← hGact (xor (t 0) (f x)), eval_reverse_eval_of_isOver_nct hOverGE]
  · dsimp only [C, CGemb, CmemEmb]
    simp only [List.length_append, List.length_reverse, Circuit.mapWires, List.length_map]
    omega
  · have hDepGE : circuitDepth CGemb = circuitDepth CG := circuitDepth_mapWires eG CG
    have hDepME : circuitDepth CmemEmb = circuitDepth Cmem := circuitDepth_mapWires eMem Cmem
    have hDepRev : circuitDepth CGemb.reverse = circuitDepth CGemb :=
      circuitDepth_reverse CGemb (arity_pos_of_isOver_nct hOverGE)
    have d1 := circuitDepth_append_le (CGemb ++ CmemEmb) CGemb.reverse
    have d2 := circuitDepth_append_le CGemb CmemEmb
    dsimp only [C] at d1 d2 ⊢; omega

private theorem sparse_improved_size_bound {n d m m_o r w μ ν C_len : ℕ} {C_w C_hs C_ms : ℝ}
    (hn : 2 ≤ n) (hd : 4 ≤ d) (hr : 2 ≤ r) (hμ : 1 ≤ μ) (hν : 1 ≤ ν)
    (hμ_le : μ ≤ n + 1) (hν_le : ν ≤ n + 1) (hνμ_le : ν * μ ≤ 4 * n)
    (hmo_ge_34 : 3 * m ≤ 4 * m_o) (hμ_mul_r2 : μ * (r + 2) ≤ m_o)
    (hCw : 0 < C_w) (hChs : 0 < C_hs) (hCms : 0 < C_ms)
    (hw_ub : (w : ℝ) ≤ (C_w + 2) * Real.logb 2 (Real.logb 2 (d : ℝ)))
    (hr_ub : (r : ℝ) ≤ 4 * Real.logb 2 (d : ℝ)) (hr_lb : Real.logb 2 (d : ℝ) ≤ (r : ℝ))
    (h2r_le : (2 : ℝ) ^ r ≤ 16 * (d : ℝ))
    (hLen : (C_len : ℝ) ≤
      2 * (C_hs * ((n : ℝ) * ((5 * n : ℕ) : ℝ))) +
      4 * ((ν : ℝ) * (C_ms * ((μ : ℝ) * (w : ℝ) * (r : ℝ) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))))) +
      (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3) :
    (C_len : ℝ) ≤ (10 * C_hs + 4 * C_ms * (16 * (C_w + 2) + 256) + 3000) *
      ((n : ℝ) ^ 2 +
        (n : ℝ) * Real.logb 2 (d : ℝ) * Real.logb 2 (Real.logb 2 (d : ℝ)) +
        ((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hd
  have hloglogd_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (d : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hlogd_ge2])]
    norm_num; exact hlogd_ge2
  obtain ⟨hlog_ge1, hlog_cmp, hlog_tgt_pos⟩ :=
    sparse_log_ratio_bounds hn hd hr hμ hμ_le hmo_ge_34 hμ_mul_r2 hr_lb
  have hνμ_R : (ν : ℝ) * (μ : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hνμ_le
  have hLenG' : 2 * (C_hs * ((n : ℝ) * ((5 * n : ℕ) : ℝ))) = 10 * C_hs * (n : ℝ) ^ 2 := by
    push_cast; ring
  have hT1 : (ν : ℝ) * ((μ : ℝ) * (w : ℝ) * (r : ℝ)) ≤
      16 * (C_w + 2) *
        ((n : ℝ) * Real.logb 2 (d : ℝ) * Real.logb 2 (Real.logb 2 (d : ℝ))) := by
    have hmul1 := mul_le_mul hνμ_R hw_ub (by positivity) (by positivity)
    have hmul2 := mul_le_mul hmul1 hr_ub (by positivity) (by positivity)
    linarith only [hmul2]
  have hT2 : (ν : ℝ) * (((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))) ≤
      256 * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))) := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith only [hlog_ge1]) hlog_tgt_pos]
    have hnum : (ν : ℝ) * ((μ : ℝ) * (2 : ℝ) ^ r) ≤ 64 * ((n : ℝ) * (d : ℝ)) := by
      have hmul := mul_le_mul hνμ_R h2r_le (by positivity) (by positivity)
      linarith only [hmul]
    have hmul := mul_le_mul hnum hlog_cmp (le_of_lt hlog_tgt_pos) (by positivity)
    linarith only [hmul]
  have hTof : (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3 ≤ 3000 * (n : ℝ) ^ 2 := by
    have hν2n : (ν : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : ν ≤ 2 * n)
    have hclog_le : (Nat.clog 2 ν : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : Nat.clog 2 ν ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 hν_le
      have h2 : Nat.clog 2 (n + 1) ≤ n + 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast (by omega : Nat.clog 2 ν ≤ 2 * n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := mul_le_mul hν2n (by linarith only [hclog_le] :
      326 * (Nat.clog 2 ν : ℝ) + 460 ≤ 326 * (2 * (n : ℝ)) + 460) (by positivity) (by positivity)
    nlinarith only [h1, hn2]
  let S1 : ℝ := (n : ℝ) ^ 2
  let S2 : ℝ := (n : ℝ) * Real.logb 2 (d : ℝ) * Real.logb 2 (Real.logb 2 (d : ℝ))
  let S3 : ℝ := ((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))
  have hS1 : 0 ≤ S1 := by positivity
  have hS2 : 0 ≤ S2 := by positivity
  have hS3 : 0 ≤ S3 := by positivity
  have hStep : 4 * ((ν : ℝ) * (C_ms * ((μ : ℝ) * (w : ℝ) * (r : ℝ) +
      ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))))) ≤
      4 * C_ms * (16 * (C_w + 2) + 256) * (S1 + S2 + S3) := by
    have h1 : (ν : ℝ) * ((μ : ℝ) * (w : ℝ) * (r : ℝ) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))) ≤
        16 * (C_w + 2) * S2 + 256 * S3 := by linarith only [hT1, hT2]
    have h2 : 16 * (C_w + 2) * S2 + 256 * S3 ≤ (16 * (C_w + 2) + 256) * (S1 + S2 + S3) := by
      have p1 : 0 ≤ (C_w + 2) * S1 := by positivity
      have p2 : 0 ≤ (C_w + 2) * S3 := by positivity
      linarith only [hS1, hS2, hS3, p1, p2]
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ 4 * C_ms)
    linarith only [hmul]
  have hGbound : 10 * C_hs * S1 ≤ 10 * C_hs * (S1 + S2 + S3) := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hS2, hS3] : S1 ≤ S1 + S2 + S3)
      (by positivity : 0 ≤ 10 * C_hs)
    exact this
  rw [hLenG'] at hLen
  linarith only [hLen, hStep, hGbound, hTof, hS2, hS3]

private theorem sparse_improved_depth_bound {n d m m_o r w C_dep : ℕ}
    {c_max C_w C_hd C_md : ℝ}
    (hn : 2 ≤ n) (hd : 4 ≤ d) (hr : 2 ≤ r) (hw : 2 ≤ w) (hwr : w ≤ r)
    (hc : 0 < c_max) (hCw : 0 < C_w) (hChd : 0 < C_hd) (hCmd : 0 < C_md)
    (hm_pos_nat : 0 < m) (hmo_ge_34 : 3 * m ≤ 4 * m_o) (hmo_ge_r2 : 2 * (r + 2) ≤ m_o)
    (hm_ub : (m : ℝ) ≤ c_max * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ)))
    (hw_ub : (w : ℝ) ≤ (C_w + 2) * Real.logb 2 (Real.logb 2 (d : ℝ)))
    (hr_ub : (r : ℝ) ≤ 4 * Real.logb 2 (d : ℝ)) (h2r_le : (2 : ℝ) ^ r ≤ 16 * (d : ℝ))
    (hDep : let κ := n + 1; let μ := min κ (m_o / (r + 2)); let ν := (κ + μ - 1) / μ
      (C_dep : ℝ) ≤
        2 * (C_hd * (((n : ℝ) * ((5 * n : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
          Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ)))) +
        4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
            ((w : ℝ) + (m_o : ℝ)) +
          ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
          Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))))) +
        (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3) :
    (C_dep : ℝ) ≤
      (20 * C_hd + 4 * C_md * (40000 * (C_w + 2) ^ 2 + 9000 + 2 * c_max) + 2500000) *
        (((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
          Real.logb 2 (n : ℝ) + ((n : ℝ) * (d : ℝ)) / (m : ℝ)) := by
  let κ := n + 1
  let μ := min κ (m_o / (r + 2))
  let ν := (κ + μ - 1) / μ
  have hDep' : (C_dep : ℝ) ≤
      2 * (C_hd * (((n : ℝ) * ((5 * n : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
        Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ)))) +
      4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
          ((w : ℝ) + (m_o : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
        Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))))) +
      (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 := hDep
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hmo_pos : (0 : ℝ) < (m_o : ℝ) := by exact_mod_cast (by omega : 0 < m_o)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hd
  have hμ_ge1 : 1 ≤ μ := le_min (by omega) (Nat.div_pos (by omega) (by omega))
  have hμ_le_κ : μ ≤ κ := min_le_left _ _
  have hν_ge1 : 1 ≤ ν := Nat.div_pos (by omega) (by omega)
  have hν_le_κ : ν ≤ κ := ceil_div_le_self (by omega) hμ_ge1
  have hνμ_le : ν * μ ≤ 4 * n := by
    have h1 : ν * μ ≤ κ + μ - 1 := Nat.div_mul_le_self _ _
    dsimp only [κ] at h1; omega
  have hνμ_R : (ν : ℝ) * (μ : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hνμ_le
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hm34 : 3 * (m : ℝ) ≤ 4 * (m_o : ℝ) := by exact_mod_cast hmo_ge_34
  let A : ℝ := ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ))
  let B : ℝ := ((n : ℝ) * (d : ℝ)) / (m : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hDepG' : 2 * (C_hd * (((n : ℝ) * ((5 * n : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) /
        ((n : ℝ) + (m : ℝ)) + Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ)))) ≤
      20 * C_hd * (A + Real.logb 2 (n : ℝ) + B) := by
    have hlog5n2 : Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ)) ≤ 5 * Real.logb 2 (n : ℝ) := by
      have hle : (n : ℝ) * ((5 * n : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by
        push_cast
        have : 0 ≤ (n : ℝ) ^ 2 := by positivity
        linarith only [this]
      calc Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ))
          ≤ Real.logb 2 (8 * (n : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = Real.logb 2 8 + Real.logb 2 ((n : ℝ) ^ 2) :=
            Real.logb_mul (by norm_num) (by positivity)
        _ = 3 + 2 * Real.logb 2 (n : ℝ) := by
            have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [h8, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ ≤ 5 * Real.logb 2 (n : ℝ) := by linarith only [hlogn_ge1]
    have h2 : ((n : ℝ) * ((5 * n : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) =
        5 * A := by dsimp only [A]; push_cast; ring
    rw [h2]
    have hsum : 5 * A + Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ)) ≤
        10 * (A + Real.logb 2 (n : ℝ) + B) := by linarith only [hlog5n2, hA_nn, hB_nn, hlogn_ge1]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * C_hd)
    linarith only [hmul]
  have hll : Real.logb 2 (Real.logb 2 (d : ℝ)) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith only [hlogd_ge2])]
    rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
    rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := d))
  have hD1 : (ν : ℝ) * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
        ((w : ℝ) + (m_o : ℝ))) ≤ 40000 * (C_w + 2) ^ 2 * B := by
    have hw_le_logd : (w : ℝ) ≤ (C_w + 2) * Real.logb 2 (d : ℝ) :=
      hw_ub.trans (mul_le_mul_of_nonneg_left hll (by positivity))
    have hlogw_le_w : Real.logb 2 (w : ℝ) ≤ (w : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < w))]
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := w))
    have hcube : (Real.logb 2 (d : ℝ)) ^ 3 ≤ 216 * (d : ℝ) :=
      logb_cube_le_mul (by exact_mod_cast (by omega : 1 ≤ d))
    have hprod : (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ) ≤ 864 * (C_w + 2) ^ 2 * (d : ℝ) := by
      have h1 : (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ) ≤ (w : ℝ) ^ 2 * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogw_le_w (by positivity : 0 ≤ (w : ℝ) * (r : ℝ))
        linarith only [this]
      have h2 : (w : ℝ) ^ 2 ≤ (C_w + 2) ^ 2 * (Real.logb 2 (d : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hw_le_logd 2
        have hsq_eq : ((C_w + 2) * Real.logb 2 (d : ℝ)) ^ 2 =
            (C_w + 2) ^ 2 * (Real.logb 2 (d : ℝ)) ^ 2 := by ring
        linarith only [this, hsq_eq]
      have h3 : (w : ℝ) ^ 2 * (r : ℝ) ≤ 4 * (C_w + 2) ^ 2 * (Real.logb 2 (d : ℝ)) ^ 3 := by
        have hmul := mul_le_mul h2 hr_ub (by positivity) (by positivity)
        have hcb : (C_w + 2) ^ 2 * (Real.logb 2 (d : ℝ)) ^ 2 * (4 * Real.logb 2 (d : ℝ)) =
            4 * (C_w + 2) ^ 2 * (Real.logb 2 (d : ℝ)) ^ 3 := by ring
        linarith only [hmul, hcb]
      have h4 := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 4 * (C_w + 2) ^ 2)
      linarith only [h1, h3, h4]
    dsimp only [B]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) hm_pos]
    have hm34' : (m : ℝ) ≤ (4 / 3) * ((w : ℝ) + (m_o : ℝ)) := by
      have : 0 ≤ (w : ℝ) := by positivity
      linarith only [hm34, this]
    have hnum : (ν : ℝ) * ((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) ≤
        3456 * (C_w + 2) ^ 2 * ((n : ℝ) * (d : ℝ)) := by
      have hlogw_nn : (0 : ℝ) ≤ Real.logb 2 (w : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ w))
      have hmul := mul_le_mul hνμ_R hprod (by positivity) (by positivity)
      linarith only [hmul]
    have hmul := mul_le_mul hnum hm34' (le_of_lt hm_pos) (by positivity)
    have hnn : 0 ≤ (C_w + 2) ^ 2 * ((n : ℝ) * (d : ℝ)) * ((w : ℝ) + (m_o : ℝ)) := by positivity
    linarith only [hmul, hnn]
  have hD2 : (ν : ℝ) * (((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ)) ≤ 90 * B := by
    dsimp only [B]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hmo_pos hm_pos]
    have hnum : (ν : ℝ) * ((μ : ℝ) * (2 : ℝ) ^ r) ≤ 64 * ((n : ℝ) * (d : ℝ)) := by
      have hmul := mul_le_mul hνμ_R h2r_le (by positivity) (by positivity)
      linarith only [hmul]
    have hmul := mul_le_mul hnum (by linarith only [hm34] : (m : ℝ) ≤ (4 / 3) * (m_o : ℝ))
      (le_of_lt hm_pos) (by positivity)
    have hnn : 0 ≤ (n : ℝ) * (d : ℝ) * (m_o : ℝ) := by positivity
    linarith only [hmul, hnn]
  have hν_m_or_1 : ν = 1 ∨ (ν : ℝ) * (m : ℝ) ≤ 64 * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by
    by_cases hν1 : ν = 1
    · exact Or.inl hν1
    · right
      have hμ_lt_κ : μ < κ := by
        by_contra hge
        have hμeq : μ = κ := by omega
        have : ν = 1 := by
          dsimp only [ν]; rw [hμeq]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
        exact hν1 this
      have hμeq : μ = m_o / (r + 2) := by
        dsimp only [μ] at hμ_lt_κ ⊢
        by_cases h : κ ≤ m_o / (r + 2)
        · rw [min_eq_left h] at hμ_lt_κ; omega
        · exact min_eq_right (by omega)
      have hdm : m_o < (μ + 1) * (r + 2) := by
        have := Nat.lt_div_mul_add (a := m_o) (b := r + 2) (by omega)
        rw [← hμeq] at this; nlinarith
      have hmo_4 : m_o ≤ 4 * μ * r := by nlinarith
      have hνμ_3n : (ν : ℝ) * (μ : ℝ) ≤ 3 * (n : ℝ) := by
        have h1' : ν * μ ≤ κ + μ - 1 := Nat.div_mul_le_self _ _
        have : ν * μ ≤ 3 * n := by dsimp only [κ] at h1' hμ_lt_κ; omega
        exact_mod_cast this
      have h1 : (ν : ℝ) * (m_o : ℝ) ≤ 4 * ((ν : ℝ) * (μ : ℝ)) * (r : ℝ) := by
        have : ν * m_o ≤ 4 * (ν * μ) * r := by
          have := Nat.mul_le_mul_left ν hmo_4
          linarith only [this]
        exact_mod_cast this
      have h2 : 4 * ((ν : ℝ) * (μ : ℝ)) * (r : ℝ) ≤ 48 * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by
        have hmul := mul_le_mul hνμ_3n hr_ub (by positivity) (by positivity)
        linarith only [hmul]
      have h3 : 3 * ((ν : ℝ) * (m : ℝ)) ≤ 4 * ((ν : ℝ) * (m_o : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hm34 (le_of_lt hν_pos)
        linarith only [this]
      linarith only [h1, h2, h3]
  have hν_logn : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 128 * A + Real.logb 2 (n : ℝ) + 1024 * B := by
    rcases hν_m_or_1 with hν1 | hνm
    · rw [hν1, Nat.cast_one, one_mul]; linarith only [hA_nn, hB_nn]
    · by_cases hmn : m ≤ n
      · have hν2n : (ν : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : ν ≤ 2 * n)
        have hnm : (n : ℝ) + (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * n)
        have hbound : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 4 * A := by
          dsimp only [A]
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have h1 := mul_le_mul hν2n hnm (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.logb 2 (n : ℝ))
          have heq : 2 * (n : ℝ) * (2 * (n : ℝ)) * Real.logb 2 (n : ℝ) =
              4 * ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) := by ring
          linarith only [h2, heq]
        linarith only [hbound, hA_nn, hB_nn, hlogn_ge1]
      · have hnm : (n : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * m)
        by_cases hdn : Real.logb 2 (d : ℝ) ≤ (n : ℝ)
        · have hbound : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 128 * A := by
            dsimp only [A]
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            have h1 : (ν : ℝ) * ((n : ℝ) + (m : ℝ)) ≤ 128 * (n : ℝ) ^ 2 := by
              have hstep1 := mul_le_mul_of_nonneg_left hnm (le_of_lt hν_pos)
              have hstep2 := mul_le_mul_of_nonneg_left hdn (by positivity : 0 ≤ 128 * (n : ℝ))
              linarith only [hstep1, hνm, hstep2]
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.logb 2 (n : ℝ))
            linarith only [h2]
          linarith only [hbound, hB_nn, hlogn_ge1]
        · have hlogn_le_logd : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (d : ℝ) := by
            have h1 : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
              rw [Real.logb_le_iff_le_rpow (by norm_num) hn_pos]
              exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
            linarith only [h1, hdn]
          have hsq : (Real.logb 2 (d : ℝ)) ^ 2 ≤ 16 * (d : ℝ) :=
            logb_sq_le_16_mul (by exact_mod_cast (by omega : 1 ≤ d))
          have hbound : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 1024 * B := by
            dsimp only [B]
            rw [mul_div_assoc', le_div_iff₀ hm_pos]
            have h1 := mul_le_mul hνm hlogn_le_logd (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 64 * (n : ℝ))
            linarith only [h1, h2]
          linarith only [hbound, hA_nn, hlogn_ge1]
  have hν_logd : (ν : ℝ) * Real.logb 2 (d : ℝ) ≤ (c_max + 1024) * B := by
    dsimp only [B]
    rcases hν_m_or_1 with hν1 | hνm
    · rw [hν1, Nat.cast_one, one_mul]
      have h1 : Real.logb 2 (d : ℝ) ≤ c_max * (((n : ℝ) * (d : ℝ)) / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        have hm_ub' : (m : ℝ) ≤ c_max * ((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ) := by
          rw [← mul_div_assoc']; exact hm_ub
        have hmul : (m : ℝ) * Real.logb 2 (d : ℝ) ≤ c_max * ((n : ℝ) * (d : ℝ)) :=
          (le_div_iff₀ (by linarith only [hlogd_ge2] : 0 < Real.logb 2 (d : ℝ))).mp hm_ub'
        linarith only [hmul]
      have hnn : 0 ≤ ((n : ℝ) * (d : ℝ)) / (m : ℝ) := by positivity
      linarith only [h1, hnn]
    · rw [mul_div_assoc', le_div_iff₀ hm_pos]
      have hsq : (Real.logb 2 (d : ℝ)) ^ 2 ≤ 16 * (d : ℝ) :=
        logb_sq_le_16_mul (by exact_mod_cast (by omega : 1 ≤ d))
      have h1 := mul_le_mul_of_nonneg_right hνm (by linarith only [hlogd_ge2])
      have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 64 * (n : ℝ))
      have hnn : 0 ≤ c_max * ((n : ℝ) * (d : ℝ)) := by positivity
      linarith only [h1, h2, hnn]
  have hlog_μwr : Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)) ≤
      6 * Real.logb 2 (n : ℝ) + 2 * Real.logb 2 (d : ℝ) := by
    have hμ2n : (μ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : μ ≤ 2 * n)
    have hwrR : (w : ℝ) ≤ (r : ℝ) := by exact_mod_cast hwr
    have hle : (μ : ℝ) * (w : ℝ) * (r : ℝ) ≤ 2 * (n : ℝ) * ((r : ℝ) ^ 2) := by
      have h1 := mul_le_mul hμ2n hwrR (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (r : ℝ))
      linarith only [h2]
    have hlogr : Real.logb 2 (r : ℝ) ≤ 2 + Real.logb 2 (Real.logb 2 (d : ℝ)) := by
      calc Real.logb 2 (r : ℝ) ≤ Real.logb 2 (4 * Real.logb 2 (d : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < r)) hr_ub
        _ = Real.logb 2 4 + Real.logb 2 (Real.logb 2 (d : ℝ)) :=
            Real.logb_mul (by norm_num) (by linarith only [hlogd_ge2])
        _ = 2 + Real.logb 2 (Real.logb 2 (d : ℝ)) := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    calc Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))
        ≤ Real.logb 2 (2 * (n : ℝ) * (r : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = Real.logb 2 (2 * (n : ℝ)) + Real.logb 2 ((r : ℝ) ^ 2) :=
          Real.logb_mul (by positivity) (by positivity)
      _ = (1 + Real.logb 2 (n : ℝ)) + 2 * Real.logb 2 (r : ℝ) := by
          rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos),
            Real.logb_self_eq_one (by norm_num), Real.logb_pow]; norm_num
      _ ≤ 6 * Real.logb 2 (n : ℝ) + 2 * Real.logb 2 (d : ℝ) := by
          linarith only [hlogr, hll, hlogn_ge1, hlogd_ge2]
  have hclog_ν : (Nat.clog 2 ν : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 1 := by
    have h1 : (Nat.clog 2 ν : ℝ) ≤ (Nat.clog 2 κ : ℝ) := by
      exact_mod_cast Nat.clog_mono_right 2 hν_le_κ
    have h3 := nat_clog_le_logb_add_one_so (k := κ) (by dsimp only [κ]; omega)
    have hκ2n : (κ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by dsimp only [κ]; omega : κ ≤ 2 * n)
    have hlogκ : Real.logb 2 (κ : ℝ) ≤ 1 + Real.logb 2 (n : ℝ) := by
      calc Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < κ)) hκ2n
        _ = 1 + Real.logb 2 (n : ℝ) := by
            rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos), Real.logb_self_eq_one (by norm_num)]
    linarith only [h1, h3, hlogκ, hlogn_ge1]
  have hTof : (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 ≤
      2500000 * (A + Real.logb 2 (n : ℝ) + B) := by
    have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge1
    have h1 : 322 * (Nat.clog 2 ν : ℝ) + 1100 ≤ 2100 * Real.logb 2 (n : ℝ) := by
      linarith only [hclog_ν, hlogn_ge1]
    have h2 : (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) ≤
        2100 * ((ν : ℝ) * Real.logb 2 (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hν_pos)
      linarith only [this]
    have h3 : (3 : ℝ) ≤ 3 * ((ν : ℝ) * Real.logb 2 (n : ℝ)) := by
      have := mul_le_mul hν1 hlogn_ge1 (by norm_num) (by positivity)
      linarith only [this]
    linarith only [h2, h3, hν_logn, hA_nn, hB_nn, hlogn_ge1]
  have hMain : 4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
        ((w : ℝ) + (m_o : ℝ)) +
      ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
      Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))))) ≤
      4 * C_md * (40000 * (C_w + 2) ^ 2 + 9000 + 2 * c_max) *
        (A + Real.logb 2 (n : ℝ) + B) := by
    have hD3 : (ν : ℝ) * Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)) ≤
        768 * A + 6 * Real.logb 2 (n : ℝ) + (8192 + 2 * c_max) * B := by
      have hmul := mul_le_mul_of_nonneg_left hlog_μwr (le_of_lt hν_pos)
      linarith only [hmul, hν_logn, hν_logd]
    have hsum : (ν : ℝ) * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
          ((w : ℝ) + (m_o : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
        Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))) ≤
        (40000 * (C_w + 2) ^ 2 + 9000 + 2 * c_max) * (A + Real.logb 2 (n : ℝ) + B) := by
      have p1 : 0 ≤ (C_w + 2) ^ 2 * A := by positivity
      have p2 : 0 ≤ (C_w + 2) ^ 2 * Real.logb 2 (n : ℝ) := by positivity
      have p3 : 0 ≤ c_max * A := by positivity
      have p4 : 0 ≤ c_max * Real.logb 2 (n : ℝ) := by positivity
      linarith only [hD1, hD2, hD3, hA_nn, hB_nn, hlogn_ge1, p1, p2, p3, p4]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 * C_md)
    linarith only [hmul]
  linarith only [hDep', hDepG', hMain, hTof]

/-! ### Theorem `thm:sparse_tradeoff_improved` (`main.tex:537-551`) -/

/-- **Theorem (`thm:sparse_tradeoff_improved`, `main.tex:537-551`)**:
For any upper-bound constant `c_max > 0`, there exist constants `c_min, C_s, C_d > 0` such that any
sparse total Boolean function `f : {0, 1}^n → {0, 1}` (`n ≥ 2`) with true-input set `X = f⁻¹(1)`
of size `d = X.card ≥ 4` and `5 * n + m` clean ancillas (`Θ(n) + m`, where
`c_min · (log₂ n + log₂ d) ≤ m ≤ c_max · (nd / log₂ d)`) can be implemented over `nctGateSet` in
`O(n² + n log₂ d log₂(log₂ d) + nd / log₂(log₂ d + m / n))` size (hence
`Õ(n² + nd / log₂(log₂ d + m / n))`) and `O(n² log₂ n / (n + m) + log₂ n + nd / m)` depth. -/
theorem thm_sparse_tradeoff_improved (c_max : ℝ) (hc : 0 < c_max) :
    ∃ c_min C_s C_d : ℝ, 0 < c_min ∧ 0 < C_s ∧ 0 < C_d ∧
      ∀ (n m : ℕ), 2 ≤ n →
        ∀ (X : Finset (Fin n → Bool)), 4 ≤ X.card →
          c_min * (Real.logb 2 (n : ℝ) + Real.logb 2 (X.card : ℝ)) ≤ (m : ℝ) →
          (m : ℝ) ≤ c_max * (((n : ℝ) * (X.card : ℝ)) / Real.logb 2 (X.card : ℝ)) →
          ∀ f : (Fin n → Bool) → Bool, IsSparseBooleanFun X f →
            ∃ C : Circuit (n + 1 + (5 * n + m)),
              Circuit.IsOver nctGateSet C ∧
              ImplementsSparseBooleanOracle f C ∧
              (C.length : ℝ) ≤
                C_s * ((n : ℝ) ^ 2 +
                  (n : ℝ) * Real.logb 2 (X.card : ℝ) *
                    Real.logb 2 (Real.logb 2 (X.card : ℝ)) +
                  ((n : ℝ) * (X.card : ℝ)) /
                    Real.logb 2 (Real.logb 2 (X.card : ℝ) + (m : ℝ) / (n : ℝ))) ∧
              (circuitDepth C : ℝ) ≤
                C_d * (((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
                  Real.logb 2 (n : ℝ) + ((n : ℝ) * (X.card : ℝ)) / (m : ℝ)) := by
  obtain ⟨c_min0, C_s0, C_d0, hcmin0, hCs0, hCd0, hBase⟩ := thm_sparse_tradeoff c_max hc
  obtain ⟨C_w, hCw, hSepImp⟩ := lem_hash_separator_improved (1 / 10) (by norm_num)
  obtain ⟨C_hs, C_hd, hChs, hChd, hHash⟩ := lem_hash_tradeoff
  let c_max' : ℝ := max 16 (2 * c_max)
  obtain ⟨C_ms, C_md, hCms, hCmd, hMemImp⟩ :=
    lem_sparse_membership_rich_anc_improved c_max' (by positivity)
  let L_0 : ℝ := max 1 (16 * (C_w + 2) ^ 2)
  let c_min : ℝ := max 32 c_min0
  let C_s : ℝ := max (C_s0 * L_0) (10 * C_hs + 4 * C_ms * (16 * (C_w + 2) + 256) + 3000)
  let C_d : ℝ := max (C_d0 * L_0)
    (20 * C_hd + 4 * C_md * (40000 * (C_w + 2) ^ 2 + 9000 + 2 * c_max) + 2500000)
  refine ⟨c_min, C_s, C_d, by positivity, by positivity, by positivity,
    fun n m hn X hX hm_lb hm_ub f hf => ?_⟩
  let d := X.card
  let κ := n + 1
  let r := Nat.clog 2 d + 3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hX
  have hloglogd_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (d : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hlogd_ge2])]
    norm_num; exact hlogd_ge2
  have hm_ge32 : 32 * (Real.logb 2 (n : ℝ) + Real.logb 2 (d : ℝ)) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hm_lb
  have hm_pos_nat : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge32, hlogn_ge1, hlogd_ge2]
    exact_mod_cast this
  let w : ℕ := max 2 (Nat.floor (C_w * Real.logb 2 (Real.logb 2 (d : ℝ))))
  have hw_ge2 : 2 ≤ w := le_max_left _ _
  have hw_ub : (w : ℝ) ≤ (C_w + 2) * Real.logb 2 (Real.logb 2 (d : ℝ)) := by
    have hfl : (Nat.floor (C_w * Real.logb 2 (Real.logb 2 (d : ℝ))) : ℝ) ≤
        C_w * Real.logb 2 (Real.logb 2 (d : ℝ)) := Nat.floor_le (by positivity)
    have hmax : (w : ℝ) =
      max (2 : ℝ) (Nat.floor (C_w * Real.logb 2 (Real.logb 2 (d : ℝ))) : ℝ) := by
      dsimp only [w]; push_cast; rfl
    rw [hmax]
    refine max_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left hloglogd_ge1 (by positivity : (0 : ℝ) ≤ C_w + 2)
      linarith only [this, hCw]
    · have : 0 ≤ 2 * Real.logb 2 (Real.logb 2 (d : ℝ)) := by positivity
      linarith only [hfl, this]
  by_cases hwr : w ≤ r
  · -- Main case (`2 ≤ w ≤ r`): encode by Varshamov–Gilbert code `G : 𝔽₂ⁿ → 𝔽₂⁵ⁿ`.
    obtain ⟨G, hG_dist⟩ := exists_good_binary_linear_code n (by omega)
    have hG_rel : ∀ x : Fin n → Bool, x ≠ (fun _ => false) →
        (1 / 10 : ℝ) * ((5 * n : ℕ) : ℝ) ≤ (rowWeight (linearHash G x) : ℝ) := fun x hx => by
      have h1 : (n + 1) / 2 ≤ rowWeight (linearHash G x) := hG_dist x hx
      have h2 : n ≤ 2 * rowWeight (linearHash G x) := by omega
      have h2R : (n : ℝ) ≤ 2 * (rowWeight (linearHash G x) : ℝ) := by exact_mod_cast h2
      push_cast; linarith only [h2R]
    obtain ⟨H, hHrow_R, hSep⟩ := hSepImp n (5 * n) G (by omega) hG_rel X hX
    have hHrow : ∀ j p, rowWeight (H j p) ≤ w := fun j p =>
      le_trans (Nat.le_floor (hHrow_R j p)) (le_max_right _ _)
    have hr_ge5 : 5 ≤ r := by
      have := two_le_clog_of_four_le (d := d) hX; dsimp only [r]; omega
    have hr_ub : (r : ℝ) ≤ 4 * Real.logb 2 (d : ℝ) := by
      have h1 := nat_clog_le_logb_add_one_so (k := d) (by omega)
      have h2 : (r : ℝ) = (Nat.clog 2 d : ℝ) + 3 := by dsimp only [r]; push_cast; ring
      linarith only [h1, h2, hlogd_ge2]
    have hr_lb : Real.logb 2 (d : ℝ) ≤ (r : ℝ) := by
      have h1 : d ≤ 2 ^ r := (Nat.le_pow_clog (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega))
      rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]; exact_mod_cast h1
    have h2r_le : (2 : ℝ) ^ r ≤ 16 * (d : ℝ) := by
      have hpos : 0 < Nat.clog 2 d := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (Nat.clog 2 d - 1) < d := by
        have hnot : ¬ d ≤ 2 ^ (Nat.clog 2 d - 1) :=
          (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
        omega
      have hpow : 2 ^ r = 16 * 2 ^ (Nat.clog 2 d - 1) := by
        dsimp only [r]
        have : Nat.clog 2 d + 3 = (Nat.clog 2 d - 1) + 4 := by omega
        rw [this, pow_add]; ring
      exact_mod_cast (by omega : 2 ^ r ≤ 16 * d)
    have h2r_ge : 8 * (d : ℝ) ≤ (2 : ℝ) ^ r := by
      have h1 : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by omega) d
      have h2 : 8 * d ≤ 2 ^ r := by dsimp only [r]; rw [pow_add]; norm_num; omega
      exact_mod_cast h2
    let k_tof := Nat.clog 2 κ + 3
    have hk_tof_le : (k_tof : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) := by
      have h1 := nat_clog_le_logb_add_one_so (k := κ) (by dsimp only [κ]; omega)
      have hκ2n : (κ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by dsimp only [κ]; omega : κ ≤ 2 * n)
      have hlogκ : Real.logb 2 (κ : ℝ) ≤ 1 + Real.logb 2 (n : ℝ) := by
        calc Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < κ)) hκ2n
          _ = 1 + Real.logb 2 (n : ℝ) := by
              rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos),
                Real.logb_self_eq_one (by norm_num)]
      have hkcast : (k_tof : ℝ) = (Nat.clog 2 κ : ℝ) + 3 := by dsimp only [k_tof]; push_cast; ring
      linarith only [h1, hlogκ, hkcast, hlogn_ge1]
    have hm_ge_4k : 4 * k_tof ≤ m := by
      have hR : ((4 * k_tof : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast; linarith only [hk_tof_le, hm_ge32, hlogd_ge2]
      exact_mod_cast hR
    let m_o := m - k_tof
    have hmo_ge_34 : 3 * m ≤ 4 * m_o := by dsimp only [m_o]; omega
    have hmo_ge_r2 : 2 * (r + 2) ≤ m_o := by
      have hR : ((2 * (r + 2) : ℕ) : ℝ) ≤ (m_o : ℝ) := by
        have hm_oR : (m_o : ℝ) = (m : ℝ) - (k_tof : ℝ) := by rw [Nat.cast_sub (by omega)]
        push_cast; linarith only [hm_oR, hr_ub, hk_tof_le, hm_ge32, hlogn_ge1, hlogd_ge2]
      exact_mod_cast hR
    let μ := min κ (m_o / (r + 2))
    have hμ_ge1 : 1 ≤ μ := le_min (by dsimp only [κ]; omega) (Nat.div_pos (by omega) (by omega))
    have hμ_le_κ : μ ≤ κ := min_le_left _ _
    have hμ_mul_r2 : μ * (r + 2) ≤ m_o :=
      (Nat.mul_le_mul_right (r + 2) (min_le_right _ _)).trans (Nat.div_mul_le_self m_o (r + 2))
    have hμ_lt_mo : μ * (r + 1) < m_o := by
      have : μ * (r + 1) + μ = μ * (r + 2) := by ring
      omega
    have hmo_ub : (m_o : ℝ) ≤ c_max' * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) :=
      sparse_mo_ub_helper hn hX (by omega) hc (by dsimp only [m_o]; omega) hmo_ge_r2 hm_ub
        4 hr_ub (by linarith only [h2r_ge, hd_pos])
    let ν := (κ + μ - 1) / μ
    have hν_ge1 : 1 ≤ ν := Nat.div_pos (by omega) (by omega)
    have hν_le_κ : ν ≤ κ := ceil_div_le_self (by dsimp only [κ]; omega) hμ_ge1
    have hνμ_le : ν * μ ≤ 4 * n := by
      have h1 : ν * μ ≤ κ + μ - 1 := Nat.div_mul_le_self _ _
      dsimp only [κ] at h1; omega
    -- Build encoding circuit `CG` for `G : 𝔽₂ⁿ → 𝔽₂⁵ⁿ` and batched membership circuit `Cmem`.
    obtain ⟨CG, hOverG, hImplG, hLenG, hDepG⟩ := hHash n (5 * n) m hn (by omega) G
    let Y : Fin κ → Finset (Fin r → Bool) :=
      fun j => X.image fun y => linearHash (H j) (linearHash G y)
    have hSepY : ∀ x : Fin n → Bool,
        (∀ j : Fin κ, linearHash (H j) (linearHash G x) ∈ Y j) ↔ x ∈ X := fun x => by
      have h := hSep x
      constructor
      · intro hall; exact h.mp fun j => by
          rcases Finset.mem_image.mp (hall j) with ⟨y, hy, hyx⟩
          exact ⟨y, hy, hyx.symm⟩
      · intro hx j; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hκ_pos : 0 < κ := by dsimp only [κ]; omega
    have hBatch : ∀ j : Fin ν,
        ∃ Oj : Circuit (5 * n + 1 + m_o),
          Circuit.IsOver nctGateSet Oj ∧
          ImplementsBooleanOracle
            (fun z (_ : Fin 1) =>
              finAll fun s : Fin μ =>
                decide (linearHash (batchHash hκ_pos H j s) z ∈ batchSet hκ_pos Y j s)) Oj ∧
          (Oj.length : ℝ) ≤
            C_ms * ((μ : ℝ) * (w : ℝ) * (r : ℝ) +
              ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))) ∧
          (circuitDepth Oj : ℝ) ≤
            C_md * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
                ((w : ℝ) + (m_o : ℝ)) +
              ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
              Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))) := fun j =>
      hMemImp μ (5 * n) r w m_o hμ_ge1 hw_ge2 hwr hμ_lt_mo hmo_ub
        (batchHash hκ_pos H j)
        (fun s p => rowWeight_batchHash hκ_pos H hHrow j s p)
        (batchSet hκ_pos Y j)
    choose Os hOverO hImplO hLenO hDepO using hBatch
    let gMem : (Fin (5 * n) → Bool) → Bool := fun z =>
      finAll fun j : Fin ν =>
        finAll fun s : Fin μ =>
          decide (linearHash (batchHash hκ_pos H j s) z ∈ batchSet hκ_pos Y j s)
    obtain ⟨Cmem0, hOverM0, hImplM0, hLenM0, hDepM0⟩ :=
      exists_sparse_toffoli_oracle
        (fun j z => finAll fun s : Fin μ =>
          decide (linearHash (batchHash hκ_pos H j s) z ∈ batchSet hκ_pos Y j s))
        Os hOverO hImplO
    have hAnc_le : Nat.clog 2 ν + 3 + m_o ≤ m := by
      have : Nat.clog 2 ν ≤ Nat.clog 2 κ := Nat.clog_mono_right 2 hν_le_κ
      dsimp only [m_o, k_tof]; omega
    obtain ⟨Cmem, hOverMem, hImplMem, hLenMem_eq, hDepMem_eq⟩ :=
      implementsBooleanOracle_padAncilla hAnc_le hOverM0 hImplM0
    have hfg : ∀ x, gMem (linearHash G x) = f x := fun x => by
      dsimp only [gMem]
      rw [finAll_batch_iff hκ_pos hμ_ge1 H Y (linearHash G x), sparse_eq_decide hf x]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hSepY x]
    obtain ⟨C, hOverC, hImplC, hLenC_eq, hDepC_le⟩ :=
      sparse_improved_compose G f gMem hfg CG Cmem hOverG hOverMem hImplG hImplMem
    refine ⟨C, hOverC, hImplC, ?_, ?_⟩
    · have hLenM0R : (Cmem0.length : ℝ) ≤
          4 * (∑ j : Fin ν, ((Os j).length : ℝ)) +
            (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3 := by exact_mod_cast hLenM0
      have hSumO : ∑ j : Fin ν, ((Os j).length : ℝ) ≤
          (ν : ℝ) * (C_ms * ((μ : ℝ) * (w : ℝ) * (r : ℝ) +
            ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ)))) := by
        calc ∑ j : Fin ν, ((Os j).length : ℝ)
            ≤ ∑ _j : Fin ν, _ := Finset.sum_le_sum fun j _ => hLenO j
          _ = (ν : ℝ) * _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hLenC_R : (C.length : ℝ) = 2 * (CG.length : ℝ) + (Cmem0.length : ℝ) := by
        rw [hLenMem_eq] at hLenC_eq; exact_mod_cast hLenC_eq
      have hBound := sparse_improved_size_bound (C_len := C.length) hn hX (by omega) hμ_ge1 hν_ge1
        hμ_le_κ hν_le_κ hνμ_le hmo_ge_34 hμ_mul_r2 hCw hChs hCms hw_ub hr_ub hr_lb h2r_le
        (by linarith only [hLenC_R, hLenG, hLenM0R, hSumO])
      exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
        have h1 : 0 ≤ (n : ℝ) ^ 2 := by positivity
        have h2 : 0 ≤ (n : ℝ) * Real.logb 2 (d : ℝ) * Real.logb 2 (Real.logb 2 (d : ℝ)) := by
          positivity
        have hge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ) := by
          have : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
          linarith only [hlogd_ge2, this]
        have hlogp : (0 : ℝ) < Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
          have : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hge2])]
            norm_num; exact hge2
          linarith only [this]
        have h3 : 0 ≤ ((n : ℝ) * (d : ℝ)) /
            Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by positivity
        linarith only [h1, h2, h3]))
    · have hDepM0R : (circuitDepth Cmem0 : ℝ) ≤
          4 * (∑ j : Fin ν, (circuitDepth (Os j) : ℝ)) +
            (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 := by exact_mod_cast hDepM0
      have hSumO : ∑ j : Fin ν, (circuitDepth (Os j) : ℝ) ≤
          (ν : ℝ) * (C_md * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
              ((w : ℝ) + (m_o : ℝ)) +
            ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
            Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ)))) := by
        calc ∑ j : Fin ν, (circuitDepth (Os j) : ℝ)
            ≤ ∑ _j : Fin ν, _ := Finset.sum_le_sum fun j _ => hDepO j
          _ = (ν : ℝ) * _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hDepC_R : (circuitDepth C : ℝ) ≤
          2 * (circuitDepth CG : ℝ) + (circuitDepth Cmem0 : ℝ) := by
        rw [hDepMem_eq] at hDepC_le; exact_mod_cast hDepC_le
      have hDep_in :
          (circuitDepth C : ℝ) ≤
            2 * (C_hd * (((n : ℝ) * ((5 * n : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) /
                ((n : ℝ) + (m : ℝ)) +
              Real.logb 2 ((n : ℝ) * ((5 * n : ℕ) : ℝ)))) +
            4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (w : ℝ) * (r : ℝ) * Real.logb 2 (w : ℝ)) /
                ((w : ℝ) + (m_o : ℝ)) +
              ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
              Real.logb 2 ((μ : ℝ) * (w : ℝ) * (r : ℝ))))) +
            (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 := by
        linarith only [hDepC_R, hDepG, hDepM0R, hSumO]
      have hBound := sparse_improved_depth_bound (C_dep := circuitDepth C) hn hX (by omega) hw_ge2
        hwr hc hCw hChd hCmd hm_pos_nat hmo_ge_34 hmo_ge_r2 hm_ub hw_ub hr_ub h2r_le hDep_in
      exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · -- Small-`d` case (`r < w`): `log₂ d ≤ 16 * (C_w + 2)^2 ≤ L_0`, fall back to
    -- `thm_sparse_tradeoff`.
    have hlogd_le_L0 : Real.logb 2 (d : ℝ) ≤ L_0 := by
      have hlogd_le_r : Real.logb 2 (d : ℝ) ≤ (r : ℝ) := by
        have h1 : d ≤ 2 ^ r := (Nat.le_pow_clog (by omega) d).trans
          (Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega))
        rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]; exact_mod_cast h1
      have hr_lt_w : (r : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : r < w)
      have hsq : (Real.logb 2 (Real.logb 2 (d : ℝ))) ^ 2 ≤ 16 * Real.logb 2 (d : ℝ) :=
        logb_sq_le_16_mul (by linarith only [hlogd_ge2])
      have h1 : Real.logb 2 (d : ℝ) ≤ (C_w + 2) * Real.logb 2 (Real.logb 2 (d : ℝ)) := by
        linarith only [hlogd_le_r, hr_lt_w, hw_ub]
      have h2 : (Real.logb 2 (d : ℝ)) ^ 2 ≤ 16 * (C_w + 2) ^ 2 * Real.logb 2 (d : ℝ) := by
        have hsq1 : (Real.logb 2 (d : ℝ)) ^ 2 ≤
            ((C_w + 2) * Real.logb 2 (Real.logb 2 (d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hlogd_ge2]) h1 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (C_w + 2) ^ 2)
        have heq : ((C_w + 2) * Real.logb 2 (Real.logb 2 (d : ℝ))) ^ 2 =
            (C_w + 2) ^ 2 * (Real.logb 2 (Real.logb 2 (d : ℝ))) ^ 2 := by ring
        linarith only [hsq1, hmul, heq]
      have h3 : Real.logb 2 (d : ℝ) ≤ 16 * (C_w + 2) ^ 2 := by
        nlinarith only [h2, hlogd_ge2]
      exact h3.trans (le_max_right _ _)
    have hm_lb0 : c_min0 * (Real.logb 2 (n : ℝ) + Real.logb 2 (d : ℝ)) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hm_lb
    obtain ⟨C0, hOver0, hImpl0, hLen0, hDep0⟩ := hBase n m hn X hX hm_lb0 hm_ub f hf
    rw [implementsSparseBooleanOracle_iff] at hImpl0
    obtain ⟨C, hOverC, hImplC, hLenEq, hDepEq⟩ :=
      implementsBooleanOracle_padAncilla (by omega : m ≤ 5 * n + m) hOver0 hImpl0
    refine ⟨C, hOverC, (implementsSparseBooleanOracle_iff f C).mpr hImplC, ?_, ?_⟩
    · rw [hLenEq]
      have hL0_ge1 : (1 : ℝ) ≤ L_0 := le_max_left _ _
      have hCs_ge : C_s0 * L_0 ≤ C_s := le_max_left _ _
      have hge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ) := by
        have : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
        linarith only [hlogd_ge2, this]
      have hlog_tgt_pos : 0 < Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
        have : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hge2])]
          norm_num; exact hge2
        linarith only [this]
      let S1 : ℝ := (n : ℝ) ^ 2
      let S2 : ℝ := (n : ℝ) * Real.logb 2 (d : ℝ) * Real.logb 2 (Real.logb 2 (d : ℝ))
      let S3 : ℝ := ((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))
      have hS1 : 0 ≤ S1 := by positivity
      have hS2 : 0 ≤ S2 := by positivity
      have hS3 : 0 ≤ S3 := by positivity
      have hsub1 : (n : ℝ) ^ 2 * Real.logb 2 (d : ℝ) + S3 ≤ L_0 * (S1 + S2 + S3) := by
        have h1 : (n : ℝ) ^ 2 * Real.logb 2 (d : ℝ) ≤ L_0 * S1 := by
          have := mul_le_mul_of_nonneg_left hlogd_le_L0 hS1
          linarith only [this]
        have h2 : S3 ≤ L_0 * S3 := by
          have := mul_le_mul_of_nonneg_right hL0_ge1 hS3
          linarith only [this]
        have h3 : 0 ≤ L_0 * S2 := by positivity
        linarith only [h1, h2, h3]
      have hsub2 := mul_le_mul_of_nonneg_left hsub1 (le_of_lt hCs0)
      have hsub3 := mul_le_mul_of_nonneg_right hCs_ge
        (by linarith only [hS1, hS2, hS3] : 0 ≤ S1 + S2 + S3)
      linarith only [hLen0, hsub2, hsub3]
    · rw [hDepEq]
      have hL0_ge1 : (1 : ℝ) ≤ L_0 := le_max_left _ _
      have hCd_ge : C_d0 * L_0 ≤ C_d := le_max_left _ _
      let A : ℝ := ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ))
      let B : ℝ := ((n : ℝ) * (d : ℝ)) / (m : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      have hmulA : ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) /
            ((n : ℝ) + (m : ℝ)) ≤ L_0 * A := by
        dsimp only [A]
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hlogd_le_L0
          (by positivity : 0 ≤ (n : ℝ) ^ 2 * Real.logb 2 (n : ℝ))
        linarith only [this]
      have hsub1 : ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) /
            ((n : ℝ) + (m : ℝ)) + Real.logb 2 (n : ℝ) + B ≤
          L_0 * (A + Real.logb 2 (n : ℝ) + B) := by
        have h1 : Real.logb 2 (n : ℝ) ≤ L_0 * Real.logb 2 (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hL0_ge1 (by positivity : 0 ≤ Real.logb 2 (n : ℝ))
          linarith only [this]
        have h2 : B ≤ L_0 * B := by
          have := mul_le_mul_of_nonneg_right hL0_ge1 hB_nn
          linarith only [this]
        linarith only [hmulA, h1, h2]
      have hsub2 := mul_le_mul_of_nonneg_left hsub1 (le_of_lt hCd0)
      have hsub3 := mul_le_mul_of_nonneg_right hCd_ge
        (by positivity : 0 ≤ A + Real.logb 2 (n : ℝ) + B)
      linarith only [hDep0, hsub2, hsub3]

end Papers.arxiv_2607_28402
