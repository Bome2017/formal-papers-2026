module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ApproximateCounting.Collapse
public import Papers.arxiv_2608_22290.H4Gadget

import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `#P`-AP Hardness of `#Hom(H_4)` and `#Ret(H_4)` under Standard Lean Axioms

Proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
that both `#Hom(H_4)` and `#Ret(H_4)` are `#P`-hard under `AP`-reductions, and that any
deterministic `FPTAS` for `#Hom(H_4)` yields a deterministic `FPTAS` for `SharpSAT`:

1. **Exact Scaling Factor & Postprocessing (`h4Scale`, `postScale`)**: polynomial-time binary
   normalization of `#Hom(h4GadgetGraph ψ p, H_4)` recovering `ψ.oneModelCount` within relative
   error `1 / p` from any `(1 ± 1 / (4 * p))`-approximation of `#Hom(h4GadgetGraph ψ p, H_4)`.
2. **Quantitative Partition-Function Bounds (`homCount_h4GadgetGraph_bounds`)**: combines the
   exact state-sum formula `homCount_buildGadgetGraph` with State-2 domination, exact `{0, 1}`
   activity/penalty factorization `(99 / 100) ^ k`, and the conflict-graph bijection
   `card_indepSet_eq_oneModelCount`.
3. **Deterministic 1-Query `AP`-Reduction & `FPTAS` Pullback**:
   * `hom_h4_sharpSAT_apReducible` & `hom_h4_sharpPHardAP`: `SharpSAT ≤_AP #Hom(H_4)`.
   * `ret_h4_sharpSAT_apReducible` & `ret_h4_sharpPHardAP`: `SharpSAT ≤_AP #Ret(H_4)` via
     the unpinned parsimonious reduction `G ↦ ⟨G, []⟩`.
   * `sharpSAT_mem_FPTAS_of_hom_h4_mem_FPTAS`: deterministic `FPTAS` pullback from `#Hom(H_4)` to
     `SharpSAT`.
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Probability PaperLib PaperLib.Computability
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Normalization Factor `h4Scale` and Postprocessing `postScale` -/

/-- Exact natural scaling factor normalizing `#Hom(h4GadgetGraph ψ p, H_4)` to `ψ.oneModelCount`. -/
@[expose] def h4Scale (ψ : CNF ℕ) (p : ℕ) : ℕ :=
  let m := ψ.length
  let r := gadgetR m p
  let k := gadgetK m p
  let M := (conflictEdges ψ).length
  let Dtot := (conflictDummyList ψ).length
  ((3 ^ r - 1) * 9 ^ r) ^ m * 16 ^ (2 * r * m) *
    10 ^ (conflictMaxDeg * k * m) * 11 ^ (k * (M + Dtot - conflictMaxDeg * m))

/-- Thresholded division of a rational oracle answer `(num, den)` by `scale`. -/
@[expose] def postScale (scale : ℕ) (ans : ℕ × ℕ) : ℕ × ℕ :=
  if 2 * ans.1 < ans.2 * scale then (0, 1) else (ans.1, ans.2 * scale)

theorem h4Scale_pos (ψ : CNF ℕ) (p : ℕ) : 0 < h4Scale ψ p := by
  unfold h4Scale
  dsimp only
  have hr : 1 ≤ gadgetR ψ.length p := (chooseR_spec _ _).1
  have h3 : 1 < 3 ^ gadgetR ψ.length p := by
    calc 1 < 3 ^ 1 := by decide
      _ ≤ 3 ^ gadgetR ψ.length p := Nat.pow_le_pow_right (by decide) hr
  have hsub : 0 < 3 ^ gadgetR ψ.length p - 1 := by omega
  positivity

theorem computableInPolyTime_h4Scale :
    ComputableInPolyTime (fun xp : CNF ℕ × ℕ => h4Scale xp.1 xp.2)
      (encPair encCNF encUnary) encNat := by
  let E := encPair encCNF encUnary
  have hψ : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.1) E encCNF :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.1.length) E encUnary :=
    (ComputableInPolyTime.length_list (encClause encNat)).comp hψ
  have hr : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => gadgetR xp.1.length xp.2) E encUnary := by
    have hcomp := computableInPolyTime_gadgetR.comp (hm.prod hp)
    have hfn :
        ((fun p : ℕ × ℕ => gadgetR p.1 p.2) ∘ fun xp : CNF ℕ × ℕ => (xp.1.length, xp.2)) =
        fun xp : CNF ℕ × ℕ => gadgetR xp.1.length xp.2 := by funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hcomp
  have hk : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => gadgetK xp.1.length xp.2) E encUnary := by
    have hcomp := computableInPolyTime_gadgetK.comp (hm.prod hp)
    have hfn :
        ((fun p : ℕ × ℕ => gadgetK p.1 p.2) ∘ fun xp : CNF ℕ × ℕ => (xp.1.length, xp.2)) =
        fun xp : CNF ℕ × ℕ => gadgetK xp.1.length xp.2 := by funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hcomp
  have hM : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => (conflictEdges xp.1).length) E encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (computableInPolyTime_conflictEdges.comp hψ)
  have hD : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => (conflictDummyList xp.1).length)
      E encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      (computableInPolyTime_conflictDummyList.comp hψ)
  have hf1 : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ =>
        ((3 ^ gadgetR xp.1.length xp.2 - 1) * 9 ^ gadgetR xp.1.length xp.2) ^ xp.1.length)
      E encNat :=
    ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_sub'
          (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 3) hr)
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 9) hr))
      hm
  have hf2 : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ => 16 ^ (2 * gadgetR xp.1.length xp.2 * xp.1.length)) E encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 16)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr) hm)
  have hf3 : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ => 10 ^ (conflictMaxDeg * gadgetK xp.1.length xp.2 * xp.1.length))
      E encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 10)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const conflictMaxDeg) hk) hm)
  have hf4 : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ =>
        11 ^ (gadgetK xp.1.length xp.2 *
          ((conflictEdges xp.1).length + (conflictDummyList xp.1).length -
            conflictMaxDeg * xp.1.length)))
      E encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 11)
      (ComputableInPolyTime.unary_mul' hk
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_add' hM hD)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const conflictMaxDeg) hm)))
  have hprod := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hf1 hf2) hf3) hf4
  have hfn :
      (fun xp : CNF ℕ × ℕ =>
        ((3 ^ gadgetR xp.1.length xp.2 - 1) * 9 ^ gadgetR xp.1.length xp.2) ^ xp.1.length *
          16 ^ (2 * gadgetR xp.1.length xp.2 * xp.1.length) *
          10 ^ (conflictMaxDeg * gadgetK xp.1.length xp.2 * xp.1.length) *
          11 ^ (gadgetK xp.1.length xp.2 *
            ((conflictEdges xp.1).length + (conflictDummyList xp.1).length -
              conflictMaxDeg * xp.1.length))) =
      fun xp : CNF ℕ × ℕ => h4Scale xp.1 xp.2 := by funext ⟨ψ, p⟩; rfl
  rw [← hfn]
  exact hprod

theorem computableInPolyTime_postScale :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => postScale p.1 p.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
  let E := encPair encNat (encPair encNat encNat)
  have hsc : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) E encNat :=
    ComputableInPolyTime.fst _ _
  have hnum : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) E encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hden : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) E encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hcond := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hnum)
    (ComputableInPolyTime.binary_mul' hden hsc)
  have hite := ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (0, 1))
    (hnum.prod (ComputableInPolyTime.binary_mul' hden hsc))
  have hfn :
      (fun p : ℕ × (ℕ × ℕ) =>
        if decide (2 * p.2.1 < p.2.2 * p.1) = true then (0, 1) else (p.2.1, p.2.2 * p.1)) =
      fun p : ℕ × (ℕ × ℕ) => postScale p.1 p.2 := by
    funext ⟨s, ⟨n, d⟩⟩
    simp [postScale]
  rw [← hfn]
  exact hite

/-- **Postprocessing accuracy**: if `Z` approximates `c * scale` within multiplicative factor
`(1 + 1 / (4 * p))` when `c ≥ 1` and is at most `scale / (4 * p)` when `c = 0`, then any
`(1 ± 1 / (4 * p))`-approximation of `Z` yields a `(1 ± 1 / p)`-approximation of `c` under
`postScale scale`. -/
theorem approxWithin_postScale_of_sandwich {c scale Z p num den : ℕ}
    (hp : 0 < p) (hscale : 0 < scale)
    (hlow : (c : ℝ) * (scale : ℝ) ≤ (Z : ℝ))
    (hhi0 : c = 0 → (Z : ℝ) ≤ (scale : ℝ) / (4 * (p : ℝ)))
    (hhi1 : 0 < c → (Z : ℝ) ≤ (1 + 1 / (4 * (p : ℝ))) * ((c : ℝ) * (scale : ℝ)))
    (happrox : ApproxWithin Z (4 * p) num den) :
    ApproxWithin c p (postScale scale (num, den)).1 (postScale scale (num, den)).2 := by
  obtain ⟨hden_pos, habs⟩ := happrox
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hscaleR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have h4p_cast : ((4 * p : ℕ) : ℝ) = 4 * (p : ℝ) := by push_cast; ring
  rw [h4p_cast, abs_le] at habs
  have hnum_le : (num : ℝ) / (den : ℝ) ≤ (1 + 1 / (4 * (p : ℝ))) * (Z : ℝ) := by
    have h1 := habs.2
    linarith [show (Z : ℝ) / (4 * (p : ℝ)) = (1 / (4 * (p : ℝ))) * (Z : ℝ) by ring]
  have hnum_ge : (1 - 1 / (4 * (p : ℝ))) * (Z : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    have h1 := habs.1
    linarith [show (Z : ℝ) / (4 * (p : ℝ)) = (1 / (4 * (p : ℝ))) * (Z : ℝ) by ring]
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have hZ_le := hhi0 rfl
    have h1_4p : 1 / (4 * (p : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlt_half : (num : ℝ) / (den : ℝ) < (scale : ℝ) / 2 := by
      calc (num : ℝ) / (den : ℝ)
          ≤ (1 + 1 / (4 * (p : ℝ))) * (Z : ℝ) := hnum_le
        _ ≤ (1 + 1 / 4) * ((scale : ℝ) / (4 * (p : ℝ))) :=
            mul_le_mul (by linarith) hZ_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ (5 / 4) * ((scale : ℝ) / 4) := by
            have : (scale : ℝ) / (4 * (p : ℝ)) ≤ (scale : ℝ) / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
        _ < (scale : ℝ) / 2 := by linarith
    have hlt_nat : 2 * num < den * scale := by
      have hreal : (2 : ℝ) * (num : ℝ) < (den : ℝ) * (scale : ℝ) := by
        rw [div_lt_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)] at hlt_half
        linarith
      exact_mod_cast hreal
    simp only [postScale, hlt_nat, ↓reduceIte]
    exact ⟨Nat.zero_lt_one, by simp⟩
  · have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hZ_le := hhi1 hc_pos
    have h1_4p : 1 / (4 * (p : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hge_half : (scale : ℝ) / 2 < (num : ℝ) / (den : ℝ) := by
      have h1 : (3 / 4 : ℝ) * ((c : ℝ) * (scale : ℝ)) ≤ (1 - 1 / (4 * (p : ℝ))) * (Z : ℝ) :=
        mul_le_mul (by linarith) hlow (by positivity) (by linarith)
      have h2 : (3 / 4 : ℝ) * (scale : ℝ) ≤ (3 / 4 : ℝ) * ((c : ℝ) * (scale : ℝ)) := by
        nlinarith
      linarith
    have hnot_lt : ¬ (2 * num < den * scale) := by
      intro hlt
      have hreal : (2 : ℝ) * (num : ℝ) < (den : ℝ) * (scale : ℝ) := by exact_mod_cast hlt
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenR] at hge_half
      linarith
    simp only [postScale, hnot_lt, ↓reduceIte]
    refine ⟨Nat.mul_pos hden_pos hscale, ?_⟩
    rw [abs_le]
    have hdiv_eq : (num : ℝ) / ((den * scale : ℕ) : ℝ) = ((num : ℝ) / (den : ℝ)) / (scale : ℝ) := by
      push_cast
      rw [div_div]
    rw [hdiv_eq]
    constructor
    · have hlow_div :
          (1 - 1 / (4 * (p : ℝ))) * (c : ℝ) ≤ ((num : ℝ) / (den : ℝ)) / (scale : ℝ) := by
        rw [le_div_iff₀ hscaleR]
        calc (1 - 1 / (4 * (p : ℝ))) * (c : ℝ) * (scale : ℝ)
            = (1 - 1 / (4 * (p : ℝ))) * ((c : ℝ) * (scale : ℝ)) := by ring
          _ ≤ (1 - 1 / (4 * (p : ℝ))) * (Z : ℝ) :=
              mul_le_mul_of_nonneg_left hlow (by linarith)
          _ ≤ (num : ℝ) / (den : ℝ) := hnum_ge
      have hcmp : (c : ℝ) / (4 * (p : ℝ)) ≤ (c : ℝ) / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hp_pos]
        nlinarith
      linarith [show (1 - 1 / (4 * (p : ℝ))) * (c : ℝ) = (c : ℝ) - (c : ℝ) / (4 * (p : ℝ)) by ring]
    · have hhi_div : ((num : ℝ) / (den : ℝ)) / (scale : ℝ) ≤
          (1 + 1 / (4 * (p : ℝ))) * (1 + 1 / (4 * (p : ℝ))) * (c : ℝ) := by
        rw [div_le_iff₀ hscaleR]
        calc (num : ℝ) / (den : ℝ)
            ≤ (1 + 1 / (4 * (p : ℝ))) * (Z : ℝ) := hnum_le
          _ ≤ (1 + 1 / (4 * (p : ℝ))) * ((1 + 1 / (4 * (p : ℝ))) * ((c : ℝ) * (scale : ℝ))) :=
              mul_le_mul_of_nonneg_left hZ_le (by positivity)
          _ = (1 + 1 / (4 * (p : ℝ))) * (1 + 1 / (4 * (p : ℝ))) * (c : ℝ) * (scale : ℝ) := by ring
      have hsq_le : (1 + 1 / (4 * (p : ℝ))) * (1 + 1 / (4 * (p : ℝ))) ≤ 1 + 1 / (p : ℝ) := by
        have hsq : (1 / (4 * (p : ℝ))) * (1 / (4 * (p : ℝ))) ≤ 1 / (4 * (p : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ 1 / (4 * (p : ℝ)) by positivity]
        have hhalf : 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ)) ≤ 1 / (p : ℝ) := by
          have h3eq : 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ)) =
              3 / (4 * (p : ℝ)) := by ring
          have h3le : 3 / (4 * (p : ℝ)) ≤ 1 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hp_pos]
            linarith
          linarith
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsq_le (show (0 : ℝ) ≤ (c : ℝ) by positivity)
      linarith [show (1 + 1 / (p : ℝ)) * (c : ℝ) = (c : ℝ) + (c : ℝ) / (p : ℝ) by ring]

/-! ### 2. Quantitative Partition-Function Analysis of `h4GadgetGraph ψ p` -/

private def gadgetCfgWeight {N : ℕ} (r k : ℕ) (edges : List (ℕ × ℕ)) (dummies : List ℕ)
    (hedges : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hdummies : ∀ u ∈ dummies, u < N)
    (cfg : Fin N → Fin 3) : ℕ :=
  (∏ u : Fin N, stateXYWeight r (cfg u)) *
  (∏ ei : Fin edges.length,
    (bridgeWeight
      (cfg ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
      (cfg ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) ^ k) *
  (∏ di : Fin dummies.length,
    (dummyWeight (cfg ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) ^ k)

private def proj01 {N : ℕ} (cfg : Fin N → Fin 3) : Fin N → Fin 3 :=
  fun u => if cfg u = 2 then 1 else cfg u

private lemma proj01_ne_two {N : ℕ} (cfg : Fin N → Fin 3) (u : Fin N) :
    proj01 cfg u ≠ 2 := by
  unfold proj01
  split_ifs with h
  · decide
  · exact h

private lemma bridgeWeight_le_proj (s₁ s₂ : Fin 3) :
    bridgeWeight s₁ s₂ ≤
      bridgeWeight (if s₁ = 2 then 1 else s₁) (if s₂ = 2 then 1 else s₂) := by
  fin_cases s₁ <;> fin_cases s₂ <;> decide

private lemma dummyWeight_le_proj (s : Fin 3) :
    dummyWeight s ≤ dummyWeight (if s = 2 then 1 else s) := by
  fin_cases s <;> decide

private lemma state2_domination {N : ℕ} (r k : ℕ) (edges : List (ℕ × ℕ)) (dummies : List ℕ)
    (hedges : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hdummies : ∀ u ∈ dummies, u < N) :
    4 ^ r * (∑ cfg : Fin N → Fin 3, gadgetCfgWeight r k edges dummies hedges hdummies cfg) ≤
      (4 ^ r + 2 ^ N) *
        (∑ cfg ∈ Finset.univ.filter fun cfg : Fin N → Fin 3 => ∀ u, cfg u ≠ 2,
          gadgetCfgWeight r k edges dummies hedges hdummies cfg) := by
  classical
  set W := gadgetCfgWeight r k edges dummies hedges hdummies
  set S01 : Finset (Fin N → Fin 3) := Finset.univ.filter fun cfg => ∀ u, cfg u ≠ 2
  have hmaps : ∀ cfg ∈ (Finset.univ : Finset (Fin N → Fin 3)), proj01 cfg ∈ S01 := by
    intro cfg _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, proj01_ne_two cfg⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj01) hmaps, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun cfg₀ hcfg₀ => ?_
  have hcfg₀_ne2 : ∀ u, cfg₀ u ≠ 2 := (Finset.mem_filter.1 hcfg₀).2
  set Fib := Finset.univ.filter fun cfg : Fin N → Fin 3 => proj01 cfg = cfg₀
  have hself_mem : cfg₀ ∈ Fib := by
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
    funext u; simp [proj01, hcfg₀_ne2 u]
  have hsplit : ∑ cfg ∈ Fib, W cfg = W cfg₀ + ∑ cfg ∈ Fib.erase cfg₀, W cfg :=
    (Finset.add_sum_erase Fib W hself_mem).symm
  rw [hsplit, mul_add, add_mul]
  refine Nat.add_le_add_left ?_ _
  have hpt : ∀ cfg ∈ Fib.erase cfg₀, 4 ^ r * W cfg ≤ W cfg₀ := by
    intro cfg hcfg
    rw [Finset.mem_erase] at hcfg
    obtain ⟨hne, hfib⟩ := hcfg
    have hproj : proj01 cfg = cfg₀ := (Finset.mem_filter.1 hfib).2
    have hex2 : ∃ u₀ : Fin N, cfg u₀ = 2 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [← hproj]
      funext u
      simp [proj01, hall u]
    obtain ⟨u₀, hu₀⟩ := hex2
    have hxy_le : 4 ^ r * (∏ u : Fin N, stateXYWeight r (cfg u)) ≤
        ∏ u : Fin N, stateXYWeight r (cfg₀ u) := by
      have hfactor :
          4 ^ r * stateXYWeight r (cfg u₀) ≤ stateXYWeight r (cfg₀ u₀) := by
        have h0 : cfg₀ u₀ = 1 := by
          rw [← hproj]; simp [proj01, hu₀]
        rw [hu₀, h0, stateXYWeight_two, stateXYWeight_one]
        have h16 : 16 ^ r = 4 ^ r * 4 ^ r := by
          have : (16 : ℕ) = 4 * 4 := rfl
          rw [this, mul_pow]
        rw [h16]
        exact Nat.mul_le_mul_left (4 ^ r) (Nat.sub_le _ _)
      have hrest : ∀ u ∈ Finset.univ.erase u₀,
          stateXYWeight r (cfg u) ≤ stateXYWeight r (cfg₀ u) := by
        intro u _
        rw [← hproj]
        unfold proj01
        split_ifs with h2
        · rw [h2, stateXYWeight_two, stateXYWeight_one]
          exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide) r)
        · exact le_rfl
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀), ← mul_assoc]
      exact Nat.mul_le_mul hfactor (Finset.prod_le_prod hrest)
    have hbr_le :
        (∏ ei : Fin edges.length,
          (bridgeWeight
            (cfg ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
            (cfg ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) ^ k) ≤
        (∏ ei : Fin edges.length,
          (bridgeWeight
            (cfg₀ ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
            (cfg₀ ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) ^ k) := by
      refine Finset.prod_le_prod fun ei _ => Nat.pow_le_pow_left ?_ k
      rw [← hproj]
      exact bridgeWeight_le_proj _ _
    have hdum_le :
        (∏ di : Fin dummies.length,
          (dummyWeight (cfg ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) ^ k) ≤
        (∏ di : Fin dummies.length,
          (dummyWeight (cfg₀ ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) ^ k) := by
      refine Finset.prod_le_prod fun di _ => Nat.pow_le_pow_left ?_ k
      rw [← hproj]
      exact dummyWeight_le_proj _
    dsimp only [W, gadgetCfgWeight]
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hxy_le hbr_le) hdum_le
  have hfib_card : (Fib.erase cfg₀).card ≤ 2 ^ N := by
    have hinj : Set.InjOn (fun cfg : Fin N → Fin 3 => fun u : Fin N => decide (cfg u = 2))
        ((Fib.erase cfg₀ : Finset (Fin N → Fin 3)) : Set (Fin N → Fin 3)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hp1 : proj01 c₁ = cfg₀ := (Finset.mem_filter.1 (Finset.mem_erase.1 hc₁).2).2
      have hp2 : proj01 c₂ = cfg₀ := (Finset.mem_filter.1 (Finset.mem_erase.1 hc₂).2).2
      funext u
      have hu := congrFun heq u
      by_cases h1 : c₁ u = 2
      · have h2 : c₂ u = 2 := by simpa [h1] using hu.symm
        rw [h1, h2]
      · have h2 : c₂ u ≠ 2 := by simpa [h1] using hu.symm
        have e1 : c₁ u = cfg₀ u := by have := congrFun hp1 u; simpa [proj01, h1] using this
        have e2 : c₂ u = cfg₀ u := by have := congrFun hp2 u; simpa [proj01, h2] using this
        exact e1.trans e2.symm
    calc (Fib.erase cfg₀).card
        = ((Fib.erase cfg₀).image fun cfg u => decide (cfg u = 2)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin N → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ N := by simp
  rw [Finset.mul_sum]
  calc ∑ cfg ∈ Fib.erase cfg₀, 4 ^ r * W cfg
      ≤ ∑ _cfg ∈ Fib.erase cfg₀, W cfg₀ := Finset.sum_le_sum hpt
    _ = (Fib.erase cfg₀).card * W cfg₀ := by simp
    _ ≤ 2 ^ N * W cfg₀ := Nat.mul_le_mul_right _ hfib_card

private lemma bridgeWeight_real_factor {s₁ s₂ : Fin 3} (h₁ : s₁ ≠ 2) (h₂ : s₂ ≠ 2) :
    (bridgeWeight s₁ s₂ : ℝ) =
      11 * (if s₁ = 0 then (10 / 11 : ℝ) else 1) *
           (if s₂ = 0 then (10 / 11 : ℝ) else 1) *
           (if s₁ = 0 ∧ s₂ = 0 then (99 / 100 : ℝ) else 1) := by
  fin_cases s₁ <;> fin_cases s₂
  · rw [Fin.zero_eta, bridgeWeight_zero_zero]; norm_num
  · rw [Fin.zero_eta, Fin.mk_one, bridgeWeight_zero_one]; norm_num
  · exact absurd rfl h₂
  · rw [Fin.zero_eta, Fin.mk_one, bridgeWeight_one_zero]; norm_num
  · rw [Fin.mk_one, bridgeWeight_one_one]; norm_num
  · exact absurd rfl h₂
  · exact absurd rfl h₁
  · exact absurd rfl h₁
  · exact absurd rfl h₁

private lemma dummyWeight_real_factor {s : Fin 3} (hs : s ≠ 2) :
    (dummyWeight s : ℝ) = 11 * (if s = 0 then (10 / 11 : ℝ) else 1) := by
  fin_cases s
  · rw [Fin.zero_eta, dummyWeight_zero]; norm_num
  · rw [Fin.mk_one, dummyWeight_one]; norm_num
  · exact absurd rfl hs

private lemma prod_ite_const {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (a : ℝ) :
    (∏ i : ι, if p i then a else 1) = a ^ (Finset.univ.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma conflictEdges_incidence_sum {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    (u : Fin (3 * ψ.length)) :
    (Finset.univ.filter fun ei : Fin (conflictEdges ψ).length =>
        (conflictEdges ψ)[ei.1].1 = u.1).card +
      (Finset.univ.filter fun ei : Fin (conflictEdges ψ).length =>
        (conflictEdges ψ)[ei.1].2 = u.1).card =
      conflictDeg ψ (u.1 / 3) (u.1 % 3) := by
  rw [conflictDeg_eq_card_filter]
  set Nbrs := Finset.univ.filter fun v : Fin (3 * ψ.length) =>
    conflictPairBool ψ (u.1 / 3) (u.1 % 3) (v.1 / 3) (v.1 % 3) = true
  set NbrGt := Nbrs.filter fun v => u.1 < v.1
  set NbrLt := Nbrs.filter fun v => v.1 < u.1
  have hpart : Nbrs = NbrGt ∪ NbrLt := by
    ext v
    simp only [NbrGt, NbrLt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hne : u.1 ≠ v.1 := by
        intro heq
        have hmem := (Finset.mem_filter.1 hv).2
        have hveq : v = u := Fin.ext heq.symm
        rw [hveq] at hmem
        exact Bool.false_ne_true
          ((conflictPairBool_irrefl hSyn (j := u.1 / 3) (a := u.1 % 3) (by omega)).symm.trans hmem)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, hgt⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint NbrGt NbrLt := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [NbrGt, NbrLt, Finset.mem_filter] at h1 h2
    omega
  have hnd := nodup_conflictEdges ψ
  have hgt :
      (Finset.univ.filter fun ei : Fin (conflictEdges ψ).length =>
        (conflictEdges ψ)[ei.1].1 = u.1).card = NbrGt.card := by
    refine Finset.card_bij
      (fun ei hei => ⟨(conflictEdges ψ)[ei.1].2,
        ((mem_conflictEdges_iff ψ _).1 (List.getElem_mem ei.2)).2.1⟩) ?_ ?_ ?_
    · intro ei hei
      have h1 : (conflictEdges ψ)[ei.1].1 = u.1 := (Finset.mem_filter.1 hei).2
      have hm := (mem_conflictEdges_iff ψ _).1 (List.getElem_mem ei.2)
      simp only [NbrGt, Nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h1]
      exact ⟨hm.2.2, hm.1⟩
    · intro ei₁ h1 ei₂ h2 heq
      have hu1 : (conflictEdges ψ)[ei₁.1].1 = u.1 := (Finset.mem_filter.1 h1).2
      have hu2 : (conflictEdges ψ)[ei₂.1].1 = u.1 := (Finset.mem_filter.1 h2).2
      have hv : (conflictEdges ψ)[ei₁.1].2 = (conflictEdges ψ)[ei₂.1].2 := congrArg Fin.val heq
      have hpair : (conflictEdges ψ)[ei₁.1] = (conflictEdges ψ)[ei₂.1] :=
        Prod.ext (hu1.trans hu2.symm) hv
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hpair)
    · intro v hv
      simp only [NbrGt, Nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hmem : (u.1, v.1) ∈ conflictEdges ψ :=
        (mem_conflictEdges_iff ψ _).2 ⟨hv.2, v.2, hv.1⟩
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      refine ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.fst heq⟩, ?_⟩
      exact Fin.ext (congrArg Prod.snd heq)
  have hlt :
      (Finset.univ.filter fun ei : Fin (conflictEdges ψ).length =>
        (conflictEdges ψ)[ei.1].2 = u.1).card = NbrLt.card := by
    refine Finset.card_bij
      (fun ei hei => ⟨(conflictEdges ψ)[ei.1].1, by
        have hm := (mem_conflictEdges_iff ψ _).1 (List.getElem_mem ei.2)
        omega⟩) ?_ ?_ ?_
    · intro ei hei
      have h2 : (conflictEdges ψ)[ei.1].2 = u.1 := (Finset.mem_filter.1 hei).2
      have hm := (mem_conflictEdges_iff ψ _).1 (List.getElem_mem ei.2)
      simp only [NbrLt, Nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h2, conflictPairBool_symm]
      exact ⟨hm.2.2, hm.1⟩
    · intro ei₁ h1 ei₂ h2 heq
      have hv1 : (conflictEdges ψ)[ei₁.1].2 = u.1 := (Finset.mem_filter.1 h1).2
      have hv2 : (conflictEdges ψ)[ei₂.1].2 = u.1 := (Finset.mem_filter.1 h2).2
      have hu : (conflictEdges ψ)[ei₁.1].1 = (conflictEdges ψ)[ei₂.1].1 := congrArg Fin.val heq
      have hpair : (conflictEdges ψ)[ei₁.1] = (conflictEdges ψ)[ei₂.1] :=
        Prod.ext hu (hv1.trans hv2.symm)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hpair)
    · intro v hv
      simp only [NbrLt, Nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hmem : (v.1, u.1) ∈ conflictEdges ψ := by
        refine (mem_conflictEdges_iff ψ _).2 ⟨hv.2, u.2, ?_⟩
        rw [conflictPairBool_symm]; exact hv.1
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      refine ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.snd heq⟩, ?_⟩
      exact Fin.ext (congrArg Prod.fst heq)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hgt, hlt]

private lemma card_fin_eq_list_count {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter fun i : Fin l.length => l[i.1] = x).card = l.count x := by
  have h1 : l = List.ofFn fun i : Fin l.length => l[i.1] := (List.ofFn_getElem (xs := l)).symm
  conv_rhs => rw [h1, List.count_eq_countP, List.countP_ofFn]
  simp [beq_iff_eq]

private lemma two_mul_99_pow_70_le : 2 * (99 : ℕ) ^ 70 ≤ 100 ^ 70 := by
  norm_num

private lemma ratio_99_100_pow_70 : (99 / 100 : ℝ) ^ 70 ≤ 1 / 2 := by
  have h : (2 : ℝ) * (99 : ℝ) ^ 70 ≤ (100 : ℝ) ^ 70 := by exact_mod_cast two_mul_99_pow_70_le
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma sixteen_mul_le_two_pow_add_ten (p : ℕ) : 16 * p ≤ 2 ^ (p + 10) := by
  have hlin : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
  have hpow : 2 ^ (p + 10) = 2 ^ p * 1024 := by rw [pow_add]; norm_num
  omega

private lemma h4_sum01_exact {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) (r k : ℕ)
    (hedges : ∀ e ∈ conflictEdges ψ, e.1 < 3 * ψ.length ∧ e.2 < 3 * ψ.length)
    (hdummies : ∀ u ∈ conflictDummyList ψ, u < 3 * ψ.length) :
    let m := ψ.length
    let N := 3 * m
    let edges := conflictEdges ψ
    let dummies := conflictDummyList ψ
    let Λ : ℝ := (((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) / ((16 ^ r : ℕ) : ℝ) *
      ((10 / 11 : ℝ) ^ (conflictMaxDeg * k))
    let Cbase : ℝ := ((16 ^ r : ℕ) : ℝ) ^ N * (11 : ℝ) ^ (k * (edges.length + dummies.length))
    let eViol : Finset (Fin N) → ℕ := fun I =>
      (Finset.univ.filter fun ei : Fin edges.length =>
        (⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ : Fin N) ∈ I ∧
        (⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ : Fin N) ∈ I).card
    ((∑ cfg ∈ Finset.univ.filter fun cfg : Fin N → Fin 3 => ∀ u, cfg u ≠ 2,
        gadgetCfgWeight r k edges dummies hedges hdummies cfg : ℕ) : ℝ) =
      ∑ I : Finset (Fin N), Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) := by
  classical
  intro m N edges dummies Λ Cbase eViol
  let cfgOf (I : Finset (Fin N)) : Fin N → Fin 3 := fun u => if u ∈ I then 0 else 1
  have hcfg_term : ∀ I : Finset (Fin N),
      (gadgetCfgWeight r k edges dummies hedges hdummies (cfgOf I) : ℝ) =
        Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) := by
    intro I
    have hne2 : ∀ u : Fin N, cfgOf I u ≠ 2 := fun u => by
      dsimp only [cfgOf]; split_ifs <;> decide
    have hzero_iff : ∀ u : Fin N, cfgOf I u = 0 ↔ u ∈ I := fun u => by
      dsimp only [cfgOf]; split_ifs with h <;> simp [h]
    have hxy :
        (∏ u : Fin N, (stateXYWeight r (cfgOf I u) : ℝ)) =
          ((16 ^ r : ℕ) : ℝ) ^ N *
            ((((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) / ((16 ^ r : ℕ) : ℝ)) ^ I.card := by
      have h16_ne : ((16 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
      have hpt : ∀ u : Fin N, (stateXYWeight r (cfgOf I u) : ℝ) =
          ((16 ^ r : ℕ) : ℝ) *
            (if u ∈ I then (((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) / ((16 ^ r : ℕ) : ℝ) else 1) := by
        intro u
        by_cases hu : u ∈ I
        · simp only [cfgOf, hu, ↓reduceIte]
          rw [stateXYWeight_zero]
          field_simp [h16_ne]
        · simp only [cfgOf, hu, ↓reduceIte]
          rw [stateXYWeight_one, mul_one]
      simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_ite_const]
      have hfilt : (Finset.univ.filter fun u : Fin N => u ∈ I) = I := by ext u; simp
      rw [hfilt]
    have hbr_dum :
        (∏ ei : Fin edges.length,
          ((bridgeWeight
            (cfgOf I ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
            (cfgOf I ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) : ℝ) ^ k) *
        (∏ di : Fin dummies.length,
          ((dummyWeight (cfgOf I ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) : ℝ) ^ k) =
        (11 : ℝ) ^ (k * (edges.length + dummies.length)) *
          ((10 / 11 : ℝ) ^ (conflictMaxDeg * k)) ^ I.card *
          ((99 / 100 : ℝ) ^ k) ^ (eViol I) := by
      have hbr_pt : ∀ ei : Fin edges.length,
          ((bridgeWeight
            (cfgOf I ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
            (cfgOf I ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) : ℝ) ^ k =
          (11 : ℝ) ^ k *
            ((if (⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ : Fin N) ∈ I
              then (10 / 11 : ℝ) ^ k else 1) *
             (if (⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ : Fin N) ∈ I
              then (10 / 11 : ℝ) ^ k else 1)) *
            (if (⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ : Fin N) ∈ I ∧
                (⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ : Fin N) ∈ I
              then (99 / 100 : ℝ) ^ k else 1) := by
        intro ei
        rw [bridgeWeight_real_factor (hne2 _) (hne2 _)]
        simp only [hzero_iff]
        rw [mul_pow, mul_pow, mul_pow]
        simp only [apply_ite (fun x : ℝ => x ^ k), one_pow]
        ring
      have hdum_pt : ∀ di : Fin dummies.length,
          ((dummyWeight (cfgOf I ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) : ℝ) ^ k =
          (11 : ℝ) ^ k *
            (if (⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩ : Fin N) ∈ I
              then (10 / 11 : ℝ) ^ k else 1) := by
        intro di
        rw [dummyWeight_real_factor (hne2 _)]
        simp only [hzero_iff]
        rw [mul_pow]
        simp only [apply_ite (fun x : ℝ => x ^ k), one_pow]
      simp_rw [hbr_pt, hdum_pt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, prod_ite_const]
      set c1 := (Finset.univ.filter fun ei : Fin edges.length =>
        (⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ : Fin N) ∈ I).card
      set c2 := (Finset.univ.filter fun ei : Fin edges.length =>
        (⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ : Fin N) ∈ I).card
      set c3 := (Finset.univ.filter fun di : Fin dummies.length =>
        (⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩ : Fin N) ∈ I).card
      have hinc : c1 + c2 + c3 = conflictMaxDeg * I.card := by
        have hc1 : c1 = ∑ u ∈ I, (Finset.univ.filter fun ei : Fin edges.length =>
            (edges[ei.1]).1 = u.1).card := by
          let f : Fin edges.length → Fin N := fun ei =>
            ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩
          calc c1 = (Finset.univ.filter fun ei => f ei ∈ I).card := rfl
            _ = ∑ u ∈ I, ((Finset.univ.filter fun ei => f ei ∈ I).filter fun ei => f ei = u).card :=
                Finset.card_eq_sum_card_fiberwise fun ei hei => (Finset.mem_filter.1 hei).2
            _ = ∑ u ∈ I, (Finset.univ.filter fun ei : Fin edges.length =>
                  (edges[ei.1]).1 = u.1).card := by
                refine Finset.sum_congr rfl fun u hu => ?_
                congr 1; ext ei
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
                exact ⟨fun h => h.2, fun h => ⟨by convert hu using 1; exact Fin.ext h, h⟩⟩
        have hc2 : c2 = ∑ u ∈ I, (Finset.univ.filter fun ei : Fin edges.length =>
            (edges[ei.1]).2 = u.1).card := by
          let f : Fin edges.length → Fin N := fun ei =>
            ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩
          calc c2 = (Finset.univ.filter fun ei => f ei ∈ I).card := rfl
            _ = ∑ u ∈ I, ((Finset.univ.filter fun ei => f ei ∈ I).filter fun ei => f ei = u).card :=
                Finset.card_eq_sum_card_fiberwise fun ei hei => (Finset.mem_filter.1 hei).2
            _ = ∑ u ∈ I, (Finset.univ.filter fun ei : Fin edges.length =>
                  (edges[ei.1]).2 = u.1).card := by
                refine Finset.sum_congr rfl fun u hu => ?_
                congr 1; ext ei
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
                exact ⟨fun h => h.2, fun h => ⟨by convert hu using 1; exact Fin.ext h, h⟩⟩
        have hc3 : c3 = ∑ u ∈ I, (conflictMaxDeg - conflictDeg ψ (u.1 / 3) (u.1 % 3)) := by
          let f : Fin dummies.length → Fin N := fun di =>
            ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩
          calc c3 = (Finset.univ.filter fun di => f di ∈ I).card := rfl
            _ = ∑ u ∈ I, ((Finset.univ.filter fun di => f di ∈ I).filter fun di => f di = u).card :=
                Finset.card_eq_sum_card_fiberwise fun di hdi => (Finset.mem_filter.1 hdi).2
            _ = ∑ u ∈ I, (conflictMaxDeg - conflictDeg ψ (u.1 / 3) (u.1 % 3)) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                have hfilt_eq :
                    ((Finset.univ.filter fun di => f di ∈ I).filter fun di => f di = u) =
                    Finset.univ.filter fun di : Fin dummies.length => dummies[di.1] = u.1 := by
                  ext di
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
                  exact ⟨fun h => h.2, fun h => ⟨by convert hu using 1; exact Fin.ext h, h⟩⟩
                rw [hfilt_eq, card_fin_eq_list_count, count_conflictDummyList ψ u.2]
        rw [hc1, hc2, hc3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have hsum_deg : ∀ u ∈ I,
            (Finset.univ.filter fun ei : Fin edges.length => (edges[ei.1]).1 = u.1).card +
              (Finset.univ.filter fun ei : Fin edges.length => (edges[ei.1]).2 = u.1).card +
              (conflictMaxDeg - conflictDeg ψ (u.1 / 3) (u.1 % 3)) = conflictMaxDeg := fun u _ => by
          rw [conflictEdges_incidence_sum hSyn u]
          exact Nat.add_sub_of_le
            (conflictDeg_le_twenty hSyn (by omega) (Nat.mod_lt _ (by omega)))
        rw [Finset.sum_congr rfl hsum_deg, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hpow11 : ((11 : ℝ) ^ k) ^ edges.length * ((11 : ℝ) ^ k) ^ dummies.length =
          (11 : ℝ) ^ (k * (edges.length + dummies.length)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add]
      have hpow10 :
          ((10 / 11 : ℝ) ^ k) ^ c1 * ((10 / 11 : ℝ) ^ k) ^ c2 * ((10 / 11 : ℝ) ^ k) ^ c3 =
          ((10 / 11 : ℝ) ^ (conflictMaxDeg * k)) ^ I.card := by
        rw [← pow_add, ← pow_add, hinc, ← pow_mul, ← pow_mul]
        exact congrArg ((10 / 11 : ℝ) ^ ·) (by ring)
      calc ((11 : ℝ) ^ k) ^ edges.length *
              (((10 / 11 : ℝ) ^ k) ^ c1 * ((10 / 11 : ℝ) ^ k) ^ c2) *
              ((99 / 100 : ℝ) ^ k) ^ eViol I *
            (((11 : ℝ) ^ k) ^ dummies.length * ((10 / 11 : ℝ) ^ k) ^ c3)
          = (((11 : ℝ) ^ k) ^ edges.length * ((11 : ℝ) ^ k) ^ dummies.length) *
              (((10 / 11 : ℝ) ^ k) ^ c1 * ((10 / 11 : ℝ) ^ k) ^ c2 * ((10 / 11 : ℝ) ^ k) ^ c3) *
              ((99 / 100 : ℝ) ^ k) ^ eViol I := by ring
        _ = (11 : ℝ) ^ (k * (edges.length + dummies.length)) *
              ((10 / 11 : ℝ) ^ (conflictMaxDeg * k)) ^ I.card *
              ((99 / 100 : ℝ) ^ k) ^ eViol I := by rw [hpow11, hpow10]
    dsimp only [gadgetCfgWeight]
    push_cast
    rw [mul_assoc, hxy, hbr_dum]
    dsimp only [Cbase, Λ]
    rw [mul_pow]
    ring
  have hnat :
      (∑ cfg ∈ Finset.univ.filter fun cfg : Fin N → Fin 3 => ∀ u, cfg u ≠ 2,
          gadgetCfgWeight r k edges dummies hedges hdummies cfg) =
        ∑ I : Finset (Fin N), gadgetCfgWeight r k edges dummies hedges hdummies (cfgOf I) := by
    symm
    refine Finset.sum_bij (fun I _ => cfgOf I) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro I _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => by
        dsimp [cfgOf]; split_ifs <;> decide⟩
    · intro I₁ _ I₂ _ heq
      ext u
      have hu := congrFun heq u
      dsimp only [cfgOf] at hu
      by_cases h1 : u ∈ I₁ <;> by_cases h2 : u ∈ I₂ <;> simp [h1, h2] at hu ⊢
    · intro cfg hcfg
      have hne2 := (Finset.mem_filter.1 hcfg).2
      refine ⟨Finset.univ.filter fun u => cfg u = 0, Finset.mem_univ _, ?_⟩
      funext u
      dsimp only [cfgOf]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hu2 := hne2 u
      rcases hcu : cfg u with ⟨_ | _ | _, _⟩
      · simp
      · simp
      · exact absurd (Fin.ext (by simp [hcu]; omega)) hu2
  rw [hnat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun I _ => hcfg_term I

/-- **Quantitative Sandwich Theorem for `h4GadgetGraph ψ p`**: for every valid positive
1-in-3-SAT-3 formula `ψ` and every `p > 0`, `#Hom(h4GadgetGraph ψ p, H_4)` lies tightly around
`ψ.oneModelCount * h4Scale ψ p`. -/
theorem homCount_h4GadgetGraph_bounds {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {p : ℕ} (hp : 0 < p) :
    let Z := (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ)
    let c := ψ.oneModelCount
    let S := (h4Scale ψ p : ℝ)
    (c : ℝ) * S ≤ Z ∧
      (c = 0 → Z ≤ S / (4 * (p : ℝ))) ∧
      (0 < c → Z ≤ (1 + 1 / (4 * (p : ℝ))) * ((c : ℝ) * S)) := by
  classical
  set m := ψ.length
  set N := 3 * m
  set L := gadgetL m p
  set k := gadgetK m p
  set r := gadgetR m p
  set edges := conflictEdges ψ
  set dummies := conflictDummyList ψ
  have hedges : ∀ e ∈ edges, e.1 < N ∧ e.2 < N := fun e he => by
    have hm := (mem_conflictEdges_iff ψ e).1 he
    exact ⟨by omega, hm.2.1⟩
  have hdummies : ∀ u ∈ dummies, u < N := fun u hu => mem_conflictDummyList_lt ψ hu
  have hspec := chooseR_spec L k
  have hL_lt_r : L < r := lt_chooseR L k
  have h20m_le := conflictMaxDeg_mul_le_edges_add_dummy hSyn
  -- Express `#Hom(h4GadgetGraph ψ p, H_4)` via `homCount_buildGadgetGraph`.
  set W := gadgetCfgWeight r k edges dummies hedges hdummies
  have hhom : h4Graph.homCount (h4GadgetGraph ψ p) = ∑ cfg : Fin N → Fin 3, W cfg :=
    homCount_buildGadgetGraph hedges hdummies
  set S01 : Finset (Fin N → Fin 3) := Finset.univ.filter fun cfg => ∀ u, cfg u ≠ 2
  set sum01 : ℕ := ∑ cfg ∈ S01, W cfg
  have hsum01_le_all : sum01 ≤ h4Graph.homCount (h4GadgetGraph ψ p) := by
    rw [hhom]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Step 1: State-2 domination in `ℝ`: `Z ≤ (1 + 1 / (16 * p)) * sum01`.
  have hdom_nat : 4 ^ r * (∑ cfg : Fin N → Fin 3, W cfg) ≤ (4 ^ r + 2 ^ N) * sum01 :=
    state2_domination r k edges dummies hedges hdummies
  have hdom_real :
      (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ) ≤
        (1 + 1 / (16 * (p : ℝ))) * (sum01 : ℝ) := by
    have h4r_pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have h16p_2N : 16 * p * 2 ^ N ≤ 4 ^ r := by
      have h16 : 16 * p ≤ 2 ^ (p + 10) := sixteen_mul_le_two_pow_add_ten p
      have h2L : 2 ^ (p + 10) * 2 ^ N = 2 ^ L := by
        rw [← pow_add]; congr 1; dsimp only [L, N]; rw [gadgetL_eq]; omega
      have h2r : 2 ^ L ≤ 4 ^ r := by
        have h4 : 4 ^ r = 2 ^ (2 * r) := by
          rw [pow_mul]; norm_num
        rw [h4]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc 16 * p * 2 ^ N ≤ 2 ^ (p + 10) * 2 ^ N := Nat.mul_le_mul_right _ h16
        _ = 2 ^ L := h2L
        _ ≤ 4 ^ r := h2r
    have h16p_2N_R : (2 : ℝ) ^ N / (4 : ℝ) ^ r ≤ 1 / (16 * (p : ℝ)) := by
      rw [div_le_div_iff₀ h4r_pos (by positivity)]
      have hR : (16 : ℝ) * (p : ℝ) * (2 : ℝ) ^ N ≤ (4 : ℝ) ^ r := by exact_mod_cast h16p_2N
      linarith
    have hdom_nat' : 4 ^ r * h4Graph.homCount (h4GadgetGraph ψ p) ≤ (4 ^ r + 2 ^ N) * sum01 := by
      rwa [← hhom] at hdom_nat
    have hdom_R : (4 : ℝ) ^ r * (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ) ≤
        ((4 : ℝ) ^ r + (2 : ℝ) ^ N) * (sum01 : ℝ) := by
      exact_mod_cast hdom_nat'
    have hdiv : (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ) ≤
        (1 + (2 : ℝ) ^ N / (4 : ℝ) ^ r) * (sum01 : ℝ) := by
      have h1 : (4 : ℝ) ^ r * (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ) ≤
          (4 : ℝ) ^ r * ((1 + (2 : ℝ) ^ N / (4 : ℝ) ^ r) * (sum01 : ℝ)) := by
        have hrew : (4 : ℝ) ^ r * (1 + (2 : ℝ) ^ N / (4 : ℝ) ^ r) = (4 : ℝ) ^ r + (2 : ℝ) ^ N := by
          field_simp
        calc (4 : ℝ) ^ r * (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ)
            ≤ ((4 : ℝ) ^ r + (2 : ℝ) ^ N) * (sum01 : ℝ) := hdom_R
          _ = (4 : ℝ) ^ r * ((1 + (2 : ℝ) ^ N / (4 : ℝ) ^ r) * (sum01 : ℝ)) := by
              rw [← mul_assoc, hrew]
      exact le_of_mul_le_mul_left h1 h4r_pos
    exact hdiv.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  -- Step 2: Bounds on `Λ`, exact `h4Scale` identity, and `{0, 1}` sum representation.
  set Λ : ℝ := (((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) / ((16 ^ r : ℕ) : ℝ) *
    ((10 / 11 : ℝ) ^ (conflictMaxDeg * k))
  set Cbase : ℝ := ((16 ^ r : ℕ) : ℝ) ^ N * (11 : ℝ) ^ (k * (edges.length + dummies.length))
  have hΛ_bounds : (2 : ℝ) ^ L ≤ Λ ∧ Λ ≤ 4 * (2 : ℝ) ^ L := by
    have h16_pos : (0 : ℝ) < ((16 ^ r : ℕ) : ℝ) := by positivity
    have h11_pos : (0 : ℝ) < (11 : ℝ) ^ (conflictMaxDeg * k) := by positivity
    have hlowR : (2 : ℝ) ^ L * ((16 ^ r : ℕ) : ℝ) * (11 : ℝ) ^ (conflictMaxDeg * k) ≤
        (((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) * (10 : ℝ) ^ (conflictMaxDeg * k) := by
      exact_mod_cast hspec.2.2.1
    have hhiR : (((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) * (10 : ℝ) ^ (conflictMaxDeg * k) ≤
        4 * (2 : ℝ) ^ L * ((16 ^ r : ℕ) : ℝ) * (11 : ℝ) ^ (conflictMaxDeg * k) := by
      exact_mod_cast hspec.2.2.2
    have hΛ_eq : Λ = ((((3 ^ r - 1) * 9 ^ r : ℕ) : ℝ) * (10 : ℝ) ^ (conflictMaxDeg * k)) /
        (((16 ^ r : ℕ) : ℝ) * (11 : ℝ) ^ (conflictMaxDeg * k)) := by
      dsimp only [Λ]; rw [div_pow]; ring
    rw [hΛ_eq]
    constructor
    · rw [le_div_iff₀ (mul_pos h16_pos h11_pos)]; linarith
    · rw [div_le_iff₀ (mul_pos h16_pos h11_pos)]; linarith
  have hΛ_ge_one : (1 : ℝ) ≤ Λ :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hΛ_bounds.1
  have hScale_eq : Cbase * Λ ^ m = (h4Scale ψ p : ℝ) := by
    dsimp only [Cbase, Λ, h4Scale]
    have h16_ne : ((16 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
    have h11_ne : (11 : ℝ) ≠ 0 := by norm_num
    have hN_split : N = 2 * m + m := by dsimp [N]; omega
    have hMD_split : k * (edges.length + dummies.length) =
        k * (edges.length + dummies.length - conflictMaxDeg * m) + conflictMaxDeg * k * m := by
      have hmul : k * (edges.length + dummies.length - conflictMaxDeg * m) +
          k * (conflictMaxDeg * m) = k * (edges.length + dummies.length) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h20m_le]
      linarith [show k * (conflictMaxDeg * m) = conflictMaxDeg * k * m by ring]
    rw [hN_split, pow_add, hMD_split, pow_add, mul_pow, div_pow, div_pow, div_pow,
      ← pow_mul, ← pow_mul]
    have h16_2rm : (((16 ^ r : ℕ) : ℝ) ^ (2 * m)) = ((16 ^ (2 * r * m) : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul]; congr 1; ring
    rw [h16_2rm]
    push_cast
    field_simp [h16_ne, h11_ne]
    dsimp only [r, k, m, edges, dummies]
    ring
  let eViol (I : Finset (Fin N)) : ℕ :=
    (Finset.univ.filter fun ei : Fin edges.length =>
      (⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ : Fin N) ∈ I ∧
      (⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ : Fin N) ∈ I).card
  have hsum01_eq : (sum01 : ℝ) =
      ∑ I : Finset (Fin N), Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) :=
    h4_sum01_exact hSyn r k hedges hdummies
  -- Step 3: Split `{I : Finset (Fin N)}` into `Good`, `SmallIndep`, and `Bad`.
  have heViol_zero_iff : ∀ I : Finset (Fin N),
      eViol I = 0 ↔ (conflictGraph ψ hSyn).IsIndepSet (I : Set (Fin N)) := by
    intro I
    dsimp only [eViol]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h u hu v hv huv hadj
      rw [conflictGraph_adj_iff] at hadj
      have hne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (u.1, v.1) ∈ edges := (mem_conflictEdges_iff ψ _).2 ⟨hlt, v.2, hadj⟩
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        have hbad := h (Finset.mem_univ (⟨i, hi⟩ : Fin edges.length))
        have h1 : (⟨(edges[i]).1, (hedges _ (List.getElem_mem hi)).1⟩ : Fin N) = u :=
          Fin.ext (congrArg Prod.fst heq)
        have h2 : (⟨(edges[i]).2, (hedges _ (List.getElem_mem hi)).2⟩ : Fin N) = v :=
          Fin.ext (congrArg Prod.snd heq)
        exact hbad ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
      · have hmem : (v.1, u.1) ∈ edges := by
          refine (mem_conflictEdges_iff ψ _).2 ⟨hgt, u.2, ?_⟩
          rw [conflictPairBool_symm]; exact hadj
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        have hbad := h (Finset.mem_univ (⟨i, hi⟩ : Fin edges.length))
        have h1 : (⟨(edges[i]).1, (hedges _ (List.getElem_mem hi)).1⟩ : Fin N) = v :=
          Fin.ext (congrArg Prod.fst heq)
        have h2 : (⟨(edges[i]).2, (hedges _ (List.getElem_mem hi)).2⟩ : Fin N) = u :=
          Fin.ext (congrArg Prod.snd heq)
        exact hbad ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩
    · intro hindep ei _ ⟨hu, hv⟩
      have hm := (mem_conflictEdges_iff ψ _).1 (List.getElem_mem ei.2)
      have hne : (⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ : Fin N) ≠
          ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      exact hindep hu hv hne (by rw [conflictGraph_adj_iff]; exact hm.2.2)
  set Good : Finset (Finset (Fin N)) := Finset.univ.filter fun I => eViol I = 0 ∧ I.card = m
  set SmallIndep : Finset (Finset (Fin N)) := Finset.univ.filter fun I => eViol I = 0 ∧ I.card < m
  set Bad : Finset (Finset (Fin N)) := Finset.univ.filter fun I => 0 < eViol I
  have hGood_card : Good.card = ψ.oneModelCount := by
    rw [← card_indepSet_eq_oneModelCount hSyn]
    congr 1; ext I
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, heViol_zero_iff]
    exact and_comm
  have hGood_sum :
      ∑ I ∈ Good, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) =
        (ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ) := by
    have hpt : ∀ I ∈ Good,
        Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) = (h4Scale ψ p : ℝ) := by
      intro I hI
      obtain ⟨he0, hcard⟩ := (Finset.mem_filter.1 hI).2
      rw [he0, hcard, pow_zero, mul_one, hScale_eq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hGood_card]
  have hterm_nonneg : ∀ I : Finset (Fin N),
      0 ≤ Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) := fun _ => by
    have hC : 0 ≤ Cbase := by positivity
    have hΛ0 : 0 ≤ Λ := by linarith
    positivity
  have hlow_final :
      (ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ) ≤
        (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ) := by
    have h1 : (ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ) ≤ (sum01 : ℝ) := by
      rw [← hGood_sum, hsum01_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
    exact h1.trans (by exact_mod_cast hsum01_le_all)
  -- Partition `Finset.univ` into `Good ∪ SmallIndep ∪ Bad`:
  have hpart_all : (Finset.univ : Finset (Finset (Fin N))) = Good ∪ SmallIndep ∪ Bad := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_union, Good, SmallIndep, Bad, Finset.mem_filter,
      true_and, true_iff]
    rcases Nat.eq_zero_or_pos (eViol I) with he0 | hpos
    · have hle := card_le_of_isIndepSet_conflictGraph hSyn ((heViol_zero_iff I).1 he0)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (Or.inr ⟨he0, hlt⟩)
      · exact Or.inl (Or.inl ⟨he0, heq⟩)
    · exact Or.inr hpos
  have hdisj1 : Disjoint Good SmallIndep := by
    rw [Finset.disjoint_left]; intro I h1 h2
    simp only [Good, SmallIndep, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (Good ∪ SmallIndep) Bad := by
    rw [Finset.disjoint_left]; intro I h1 h2
    simp only [Finset.mem_union, Good, SmallIndep, Bad, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> omega
  have hsum01_split :
      (sum01 : ℝ) =
        (ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ) +
        (∑ I ∈ SmallIndep, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)) +
        (∑ I ∈ Bad, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)) := by
    rw [hsum01_eq, hpart_all, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hGood_sum]
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hS_nonneg : (0 : ℝ) ≤ (h4Scale ψ p : ℝ) := Nat.cast_nonneg _
  have h16p_2p10 : (1 : ℝ) / (2 : ℝ) ^ (p + 10) ≤ 1 / (16 * (p : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h16 : (16 : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ (p + 10) := by
      exact_mod_cast sixteen_mul_le_two_pow_add_ten p
    linarith
  -- Bound `SmallIndep`:
  have hSmall_le :
      (∑ I ∈ SmallIndep, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)) ≤
        (1 / (16 * (p : ℝ))) * (h4Scale ψ p : ℝ) := by
    have hpt : ∀ I ∈ SmallIndep,
        Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) ≤
          (1 / (2 : ℝ) ^ L) * (h4Scale ψ p : ℝ) := by
      intro I hI
      obtain ⟨he0, hlt⟩ := (Finset.mem_filter.1 hI).2
      rw [he0, pow_zero, mul_one, ← hScale_eq]
      have hdiff : 1 ≤ m - I.card := by omega
      have hpow_le : (2 : ℝ) ^ L * Λ ^ I.card ≤ Λ ^ m := by
        calc (2 : ℝ) ^ L * Λ ^ I.card
            ≤ Λ ^ 1 * Λ ^ I.card := by
              rw [pow_one]
              exact mul_le_mul_of_nonneg_right hΛ_bounds.1 (by positivity)
          _ ≤ Λ ^ (m - I.card) * Λ ^ I.card :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ_ge_one hdiff) (by positivity)
          _ = Λ ^ (m - I.card + I.card) := (pow_add _ _ _).symm
          _ = Λ ^ m := by rw [Nat.sub_add_cancel hlt.le]
      have hC_nn : 0 ≤ Cbase := by positivity
      calc Cbase * Λ ^ I.card
          = (1 / (2 : ℝ) ^ L) * (Cbase * ((2 : ℝ) ^ L * Λ ^ I.card)) := by field_simp
        _ ≤ (1 / (2 : ℝ) ^ L) * (Cbase * Λ ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC_nn) (by positivity)
    have hcard_le : (SmallIndep.card : ℝ) ≤ (2 : ℝ) ^ N := by
      have h1 : SmallIndep.card ≤ (Finset.univ : Finset (Finset (Fin N))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have h2 : (Finset.univ : Finset (Finset (Fin N))).card = 2 ^ N := by simp
      exact_mod_cast h1.trans_eq h2
    have hratio : (2 : ℝ) ^ N * (1 / (2 : ℝ) ^ L) = 1 / (2 : ℝ) ^ (p + 10) := by
      have hL_eq : L = N + (p + 10) := by dsimp only [L, N]; rw [gadgetL_eq]; omega
      rw [hL_eq, pow_add]
      field_simp
    calc ∑ I ∈ SmallIndep, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)
        ≤ ∑ _I ∈ SmallIndep, (1 / (2 : ℝ) ^ L) * (h4Scale ψ p : ℝ) := Finset.sum_le_sum hpt
      _ = (SmallIndep.card : ℝ) * ((1 / (2 : ℝ) ^ L) * (h4Scale ψ p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ N * ((1 / (2 : ℝ) ^ L) * (h4Scale ψ p : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 / (2 : ℝ) ^ (p + 10)) * (h4Scale ψ p : ℝ) := by rw [← mul_assoc, hratio]
      _ ≤ (1 / (16 * (p : ℝ))) * (h4Scale ψ p : ℝ) := mul_le_mul_of_nonneg_right h16p_2p10 hS_nonneg
  -- Bound `Bad`:
  have hBad_le :
      (∑ I ∈ Bad, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)) ≤
        (1 / (16 * (p : ℝ))) * (h4Scale ψ p : ℝ) := by
    have h99_k : (99 / 100 : ℝ) ^ k ≤
        (1 / 2 : ℝ) ^ (2 * m * (L + 2) + N + (p + 10)) := by
      have hk_eq : k = 70 * (2 * m * (L + 2) + N + (p + 10)) := by
        dsimp only [k, N, L]; rw [gadgetK_eq, gadgetL_eq]; ring
      rw [hk_eq, pow_mul]
      exact pow_le_pow_left₀ (by positivity) ratio_99_100_pow_70 _
    have hΛ_2m : Λ ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m * (L + 2)) := by
      have h4L : 4 * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + 2) := by
        rw [pow_add]; norm_num; ring
      have h1 : Λ ≤ (2 : ℝ) ^ (L + 2) := h4L ▸ hΛ_bounds.2
      calc Λ ^ (2 * m) ≤ ((2 : ℝ) ^ (L + 2)) ^ (2 * m) :=
            pow_le_pow_left₀ (by linarith) h1 _
        _ = (2 : ℝ) ^ (2 * m * (L + 2)) := by rw [← pow_mul]; congr 1; ring
    have hpt : ∀ I ∈ Bad,
        Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I) ≤
          (2 : ℝ) ^ (2 * m * (L + 2)) * (99 / 100 : ℝ) ^ k * (h4Scale ψ p : ℝ) := by
      intro I hI
      have he_pos : 1 ≤ eViol I := (Finset.mem_filter.1 hI).2
      have hcard_le : I.card ≤ 3 * m := by
        calc I.card ≤ (Finset.univ : Finset (Fin N)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 3 * m := by simp [N]
      have hΛ_I : Λ ^ I.card ≤ Λ ^ m * Λ ^ (2 * m) := by
        calc Λ ^ I.card ≤ Λ ^ (3 * m) := pow_le_pow_right₀ hΛ_ge_one hcard_le
          _ = Λ ^ (m + 2 * m) := by congr 1; ring
          _ = Λ ^ m * Λ ^ (2 * m) := pow_add _ _ _
      have hpen : ((99 / 100 : ℝ) ^ k) ^ (eViol I) ≤ (99 / 100 : ℝ) ^ k := by
        have hle1 : (99 / 100 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc ((99 / 100 : ℝ) ^ k) ^ (eViol I)
            ≤ ((99 / 100 : ℝ) ^ k) ^ 1 := pow_le_pow_of_le_one (by positivity) hle1 he_pos
          _ = (99 / 100 : ℝ) ^ k := pow_one _
      have hC_nn : 0 ≤ Cbase := by positivity
      calc Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)
          ≤ Cbase * (Λ ^ m * Λ ^ (2 * m)) * (99 / 100 : ℝ) ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΛ_I hC_nn) hpen (by positivity) (by positivity)
        _ = Λ ^ (2 * m) * (99 / 100 : ℝ) ^ k * (Cbase * Λ ^ m) := by ring
        _ = Λ ^ (2 * m) * (99 / 100 : ℝ) ^ k * (h4Scale ψ p : ℝ) := by rw [hScale_eq]
        _ ≤ (2 : ℝ) ^ (2 * m * (L + 2)) * (99 / 100 : ℝ) ^ k * (h4Scale ψ p : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hΛ_2m (by positivity)) hS_nonneg
    have hcard_le : (Bad.card : ℝ) ≤ (2 : ℝ) ^ N := by
      have h1 : Bad.card ≤ (Finset.univ : Finset (Finset (Fin N))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have h2 : (Finset.univ : Finset (Finset (Fin N))).card = 2 ^ N := by simp
      exact_mod_cast h1.trans_eq h2
    have hcancel :
        (2 : ℝ) ^ N * ((2 : ℝ) ^ (2 * m * (L + 2)) *
          (1 / 2 : ℝ) ^ (2 * m * (L + 2) + N + (p + 10))) = 1 / (2 : ℝ) ^ (p + 10) := by
      rw [one_div_pow, pow_add, pow_add]
      field_simp
    calc ∑ I ∈ Bad, Cbase * Λ ^ I.card * ((99 / 100 : ℝ) ^ k) ^ (eViol I)
        ≤ ∑ _I ∈ Bad, (2 : ℝ) ^ (2 * m * (L + 2)) * (99 / 100 : ℝ) ^ k * (h4Scale ψ p : ℝ) :=
            Finset.sum_le_sum hpt
      _ = (Bad.card : ℝ) *
            ((2 : ℝ) ^ (2 * m * (L + 2)) * (99 / 100 : ℝ) ^ k * (h4Scale ψ p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ N *
            ((2 : ℝ) ^ (2 * m * (L + 2)) *
              (1 / 2 : ℝ) ^ (2 * m * (L + 2) + N + (p + 10)) * (h4Scale ψ p : ℝ)) :=
            mul_le_mul hcard_le
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h99_k (by positivity)) hS_nonneg)
              (by positivity) (by positivity)
      _ = (2 : ℝ) ^ N * ((2 : ℝ) ^ (2 * m * (L + 2)) *
            (1 / 2 : ℝ) ^ (2 * m * (L + 2) + N + (p + 10))) * (h4Scale ψ p : ℝ) := by ring
      _ = (1 / (2 : ℝ) ^ (p + 10)) * (h4Scale ψ p : ℝ) := by rw [hcancel]
      _ ≤ (1 / (16 * (p : ℝ))) * (h4Scale ψ p : ℝ) := mul_le_mul_of_nonneg_right h16p_2p10 hS_nonneg
  -- Step 4: Combine `hdom_real`, `hsum01_split`, `hSmall_le`, and `hBad_le`.
  have hsum01_hi : (sum01 : ℝ) ≤
      ((ψ.oneModelCount : ℝ) + 1 / (8 * (p : ℝ))) * (h4Scale ψ p : ℝ) := by
    rw [hsum01_split]
    have hadd : (1 / (16 * (p : ℝ))) * (h4Scale ψ p : ℝ) +
        (1 / (16 * (p : ℝ))) * (h4Scale ψ p : ℝ) = (1 / (8 * (p : ℝ))) * (h4Scale ψ p : ℝ) := by
      ring
    linarith
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  refine ⟨hlow_final, ?_, ?_⟩
  · intro hc0
    rw [hc0, Nat.cast_zero, zero_add] at hsum01_hi
    have h16_le1 : 1 / (16 * (p : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ)
        ≤ (1 + 1 / (16 * (p : ℝ))) * (sum01 : ℝ) := hdom_real
      _ ≤ (1 + 1) * ((1 / (8 * (p : ℝ))) * (h4Scale ψ p : ℝ)) :=
          mul_le_mul (by linarith) hsum01_hi (Nat.cast_nonneg _) (by norm_num)
      _ = (h4Scale ψ p : ℝ) / (4 * (p : ℝ)) := by ring
  · intro hc_pos
    have hcR : (1 : ℝ) ≤ (ψ.oneModelCount : ℝ) := by exact_mod_cast hc_pos
    have hsum01_c : (sum01 : ℝ) ≤
        (1 + 1 / (8 * (p : ℝ))) * ((ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ)) := by
      have h1 : (ψ.oneModelCount : ℝ) + 1 / (8 * (p : ℝ)) ≤
          (1 + 1 / (8 * (p : ℝ))) * (ψ.oneModelCount : ℝ) := by
        have hmul : 1 / (8 * (p : ℝ)) ≤ 1 / (8 * (p : ℝ)) * (ψ.oneModelCount : ℝ) :=
          le_mul_of_one_le_right (by positivity) hcR
        linarith
      calc (sum01 : ℝ) ≤ ((ψ.oneModelCount : ℝ) + 1 / (8 * (p : ℝ))) * (h4Scale ψ p : ℝ) :=
            hsum01_hi
        _ ≤ ((1 + 1 / (8 * (p : ℝ))) * (ψ.oneModelCount : ℝ)) * (h4Scale ψ p : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hS_nonneg
        _ = (1 + 1 / (8 * (p : ℝ))) * ((ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ)) := by ring
    have hprod_le : (1 + 1 / (16 * (p : ℝ))) * (1 + 1 / (8 * (p : ℝ))) ≤
        1 + 1 / (4 * (p : ℝ)) := by
      have h1 : (1 / (16 * (p : ℝ))) * (1 / (8 * (p : ℝ))) ≤ 1 / (16 * (p : ℝ)) := by
        have h8 : 1 / (8 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact mul_le_of_le_one_right (by positivity) h8
      have h2 : 1 / (16 * (p : ℝ)) + 1 / (8 * (p : ℝ)) + 1 / (16 * (p : ℝ)) =
          1 / (4 * (p : ℝ)) := by ring
      linarith
    calc (h4Graph.homCount (h4GadgetGraph ψ p) : ℝ)
        ≤ (1 + 1 / (16 * (p : ℝ))) * (sum01 : ℝ) := hdom_real
      _ ≤ (1 + 1 / (16 * (p : ℝ))) *
            ((1 + 1 / (8 * (p : ℝ))) * ((ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum01_c (by positivity)
      _ = ((1 + 1 / (16 * (p : ℝ))) * (1 + 1 / (8 * (p : ℝ)))) *
            ((ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ)) := by ring
      _ ≤ (1 + 1 / (4 * (p : ℝ))) * ((ψ.oneModelCount : ℝ) * (h4Scale ψ p : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)

/-! ### 3. Deterministic 1-Query `AP`-Reduction & `FPTAS` Pullback -/

private def h4ReqFn (xp : CNF ℕ × ℕ) : List Bool :=
  encPair encGraph encUnary (h4GadgetGraph xp.1 xp.2, 4 * xp.2)

private def h4LimFn (B : Polynomial ℕ) (xp : CNF ℕ × ℕ) : ℕ :=
  B.eval (h4ReqFn xp).length

private def h4GuardBad (xp : CNF ℕ × ℕ) : Bool :=
  (xp.2 == 0) || !PositiveOneInExactThreeSATThree.syntaxCheck xp.1

private lemma computableInPolyTime_h4ReqFn :
    ComputableInPolyTime h4ReqFn (encPair encCNF encUnary) encBits := by
  have h4p : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => 4 * xp.2)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.snd encCNF encUnary)
  have hpair := computableInPolyTime_h4GadgetGraph.prod h4p
  have hcomp := (ComputableInPolyTime.of_eq (f := encPair encGraph encUnary)
    (encIn := encPair encGraph encUnary) (encOut := encBits) fun _ => rfl).comp hpair
  have hfn : (encPair encGraph encUnary ∘ fun xp : CNF ℕ × ℕ =>
      (h4GadgetGraph xp.1 xp.2, 4 * xp.2)) = h4ReqFn := by funext xp; rfl
  rw [← hfn]
  exact hcomp

private lemma computableInPolyTime_h4LimFn (B : Polynomial ℕ) :
    ComputableInPolyTime (h4LimFn B) (encPair encCNF encUnary) encUnary := by
  have hlen := ComputableInPolyTime.length_bits_comp computableInPolyTime_h4ReqFn
  have hcomp := (ComputableInPolyTime.unary_eval B).comp hlen
  have hfn : (B.eval ∘ fun a : CNF ℕ × ℕ => (h4ReqFn a).length) = h4LimFn B := by
    funext xp; rfl
  rw [← hfn]
  exact hcomp

private lemma computableInPolyTime_h4GuardBad :
    ComputableInPolyTime h4GuardBad (encPair encCNF encUnary) encBool := by
  have hp0 : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.2 == 0)
      (encPair encCNF encUnary) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encCNF encUnary)
      (ComputableInPolyTime.const 0)
  have hsyn0 : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ => PositiveOneInExactThreeSATThree.syntaxCheck xp.1)
      (encPair encCNF encUnary) encBool := by
    have hcomp := PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.comp
      (ComputableInPolyTime.fst encCNF encUnary)
    have hfn : (PositiveOneInExactThreeSATThree.syntaxCheck ∘ Prod.fst) =
        fun xp : CNF ℕ × ℕ => PositiveOneInExactThreeSATThree.syntaxCheck xp.1 := by
      funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hcomp
  have hsyn : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ => !PositiveOneInExactThreeSATThree.syntaxCheck xp.1)
      (encPair encCNF encUnary) encBool := by
    have hcomp := ComputableInPolyTime.bool_not.comp hsyn0
    have hfn :
        (Bool.not ∘ fun xp : CNF ℕ × ℕ => PositiveOneInExactThreeSATThree.syntaxCheck xp.1) =
        fun xp : CNF ℕ × ℕ => !PositiveOneInExactThreeSATThree.syntaxCheck xp.1 := by
      funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hcomp
  have hor := ComputableInPolyTime.bool_or' hp0 hsyn
  have hfn : (fun xp : CNF ℕ × ℕ =>
      (xp.2 == 0) || !PositiveOneInExactThreeSATThree.syntaxCheck xp.1) = h4GuardBad := by
    funext ⟨ψ, p⟩; rfl
  rw [← hfn]; exact hor

private def h4PostFn (xp : CNF ℕ × ℕ) (ans : ℕ × ℕ) : ℕ × ℕ :=
  postScale (h4Scale xp.1 xp.2) ans

private lemma computableInPolyTime_h4PostFn :
    ComputableInPolyTime (fun pair : (CNF ℕ × ℕ) × (ℕ × ℕ) => h4PostFn pair.1 pair.2)
      (encPair (encPair encCNF encUnary) (encPair encNat encNat)) (encPair encNat encNat) := by
  have hsc : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × (ℕ × ℕ) => h4Scale p.1.1 p.1.2)
      (encPair (encPair encCNF encUnary) (encPair encNat encNat)) encNat := by
    have hcomp := computableInPolyTime_h4Scale.comp
      (ComputableInPolyTime.fst (encPair encCNF encUnary) (encPair encNat encNat))
    have hfn : ((fun xp : CNF ℕ × ℕ => h4Scale xp.1 xp.2) ∘ Prod.fst) =
        fun p : (CNF ℕ × ℕ) × (ℕ × ℕ) => h4Scale p.1.1 p.1.2 := by
      funext ⟨⟨ψ, p⟩, ⟨n, d⟩⟩; rfl
    rw [← hfn]; exact hcomp
  have hpair := hsc.prod
    (ComputableInPolyTime.snd (encPair encCNF encUnary) (encPair encNat encNat))
  have hcomp := computableInPolyTime_postScale.comp hpair
  have hfn :
      ((fun p : ℕ × (ℕ × ℕ) => postScale p.1 p.2) ∘
        fun p : (CNF ℕ × ℕ) × (ℕ × ℕ) => (h4Scale p.1.1 p.1.2, p.2)) =
      fun pair : (CNF ℕ × ℕ) × (ℕ × ℕ) => h4PostFn pair.1 pair.2 := by
    funext ⟨⟨ψ, p⟩, ⟨n, d⟩⟩; rfl
  rw [← hfn]; exact hcomp

private def h4Dpair : Decoder (encPair encNat encNat) :=
  Decoder.pair Decoder.nat Decoder.nat

private def h4CallBranch (B : Polynomial ℕ) (xp : CNF ℕ × ℕ) : WordOracleComp Unit (ℕ × ℕ) :=
  h4PostFn xp <$>
    (h4Dpair.decode <$>
      (List.take (h4LimFn B xp) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), h4ReqFn xp)))

private def h4RedMachine (B : Polynomial ℕ) (xp : CNF ℕ × ℕ) : WordOracleComp Unit (ℕ × ℕ) :=
  if h4GuardBad xp then pure (0, 1) else h4CallBranch B xp

private lemma isOraclePPTOn_h4CallBranch (B : Polynomial ℕ) :
    IsOraclePPTOn (encPair encCNF encUnary) (encPair encNat encNat) (h4CallBranch B) := by
  have hq := (IsOraclePPTOn.query_take () computableInPolyTime_h4ReqFn
    (computableInPolyTime_h4LimFn B)).map h4Dpair.computableInPolyTime
  have hmapped := hq.map_with (f := h4PostFn) computableInPolyTime_h4PostFn
  have hfn : (fun a : CNF ℕ × ℕ =>
      h4PostFn a <$>
        (h4Dpair.decode <$>
          (List.take (h4LimFn B a) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), h4ReqFn a)))) = h4CallBranch B := by
    funext xp; rfl
  rw [← hfn]; exact hmapped

private lemma isOraclePPTOn_h4RedMachine (B : Polynomial ℕ) :
    IsOraclePPTOn (encPair encCNF encUnary) (encPair encNat encNat) (h4RedMachine B) := by
  have hconst : IsOraclePPTOn (encPair encCNF encUnary) (encPair encNat encNat)
      (fun _ : CNF ℕ × ℕ => (pure (0, 1) : WordOracleComp Unit (ℕ × ℕ))) :=
    (ComputableInPolyTime.const (0, 1)).isOraclePPTOn
  have hcond := IsOraclePPTOn.cond computableInPolyTime_h4GuardBad hconst
    (isOraclePPTOn_h4CallBranch B)
  have hfn : (fun xp : CNF ℕ × ℕ =>
      if h4GuardBad xp then (pure (0, 1) : WordOracleComp Unit (ℕ × ℕ)) else h4CallBranch B xp) =
      h4RedMachine B := by
    funext xp; rfl
  rw [← hfn]; exact hcond

/-- **Deterministic 1-query `AP`-reduction** from `SharpPositiveOneInExactThreeSATThree` to
`#Hom(H_4)` under standard Lean axioms. -/
theorem sharpPositiveOneInExactThreeSATThree_apReducible_hom_h4 :
    APReducible encCNF encGraph SharpPositiveOneInExactThreeSATThree h4Graph.homCount := by
  intro B
  refine ⟨h4RedMachine B, isOraclePPTOn_h4RedMachine B, fun ψ _ p hp => ⟨?_, fun O hO => ?_⟩⟩
  · have hp0 : (p == 0) = false := beq_eq_false_iff_ne.2 hp.ne'
    cases hsyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ
    · have hgb : h4GuardBad (ψ, p) = true := by simp [h4GuardBad, hp0, hsyn]
      simp only [h4RedMachine, hgb, ↓reduceIte]
      exact OracleComp.QueriesSatisfy.pure _
    · have hgb : h4GuardBad (ψ, p) = false := by simp [h4GuardBad, hp0, hsyn]
      simp only [h4RedMachine, hgb, Bool.false_eq_true, ↓reduceIte]
      dsimp only [h4CallBranch, ProbOracleComp.QueriesSatisfy]
      rw [OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff,
        OracleComp.queriesSatisfy_map_iff]
      exact ProbOracleComp.QueriesSatisfy.query
        ⟨h4GadgetGraph ψ p, trivial, 4 * p, by omega, rfl⟩
  · have hp0 : (p == 0) = false := beq_eq_false_iff_ne.2 hp.ne'
    cases hsyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ
    · have hgb : h4GuardBad (ψ, p) = true := by simp [h4GuardBad, hp0, hsyn]
      have hcount0 : SharpPositiveOneInExactThreeSATThree ψ = 0 := by
        simp [SharpPositiveOneInExactThreeSATThree, hsyn]
      have hrun :
          (ProbOracleComp.runWith (fun req _ => PMF.pure (O req.2, ()))
            (h4RedMachine B (ψ, p)) ()).map Prod.fst = PMF.pure (0, 1) := by
        simp [h4RedMachine, hgb, ProbOracleComp.runWith_pure]
      rw [hrun, PMF.toOuterMeasure_pure_apply, hcount0]
      have happ0 : ApproxWithin 0 p 0 1 := ⟨Nat.zero_lt_one, by simp⟩
      simp only [Set.mem_ofPred_eq, happ0, ↓reduceIte, ENNReal.toReal_one]
      norm_num
    · have hgb : h4GuardBad (ψ, p) = false := by simp [h4GuardBad, hp0, hsyn]
      have hcount : SharpPositiveOneInExactThreeSATThree ψ = ψ.oneModelCount := by
        simp [SharpPositiveOneInExactThreeSATThree, SharpOneSAT, hsyn]
      obtain ⟨num, den, hO_eq, happrox, hlen⟩ := hO (h4GadgetGraph ψ p) trivial (4 * p) (by omega)
      have htake :
          (O (h4ReqFn (ψ, p))).take (h4LimFn B (ψ, p)) = encPair encNat encNat (num, den) := by
        dsimp only [h4ReqFn, h4LimFn] at hlen ⊢
        rw [hO_eq]
        exact List.take_of_length_le hlen
      have hrun :
          (ProbOracleComp.runWith (fun req _ => PMF.pure (O req.2, ()))
            (h4RedMachine B (ψ, p)) ()).map Prod.fst =
            PMF.pure (postScale (h4Scale ψ p) (num, den)) := by
        simp only [h4RedMachine, hgb, Bool.false_eq_true, ↓reduceIte]
        dsimp only [h4CallBranch]
        rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query]
        simp only [Prod.map_apply, PMF.pure_map, htake, h4Dpair.decode_enc, h4PostFn]
      rw [hrun, PMF.toOuterMeasure_pure_apply, hcount]
      obtain ⟨hlow, hhi0, hhi1⟩ := homCount_h4GadgetGraph_bounds hsyn hp
      have happ := approxWithin_postScale_of_sandwich hp (h4Scale_pos ψ p) hlow hhi0 hhi1 happrox
      simp only [Set.mem_ofPred_eq, happ, ↓reduceIte, ENNReal.toReal_one]
      norm_num

/-- **Unconditional `AP`-reduction `SharpSAT ≤_AP #Hom(H_4)`** under standard Lean axioms. -/
theorem hom_h4_sharpSAT_apReducible :
    APReducible encCNF encGraph SharpSAT h4Graph.homCount :=
  (ParsimoniousReducible.apReducible parsimoniousReducible_SharpSAT_SharpThreeSAT).trans
    ((ParsimoniousReducible.apReducible
      parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree).trans
      sharpPositiveOneInExactThreeSATThree_apReducible_hom_h4)

/-- **Unconditional `#P`-AP hardness of `#Hom(H_4)`** under standard Lean axioms (Kelk 2003,
p. 71, Graph 39; `arXiv:2608.22290`, Section 2, p. 4). -/
theorem hom_h4_sharpPHardAP :
    SharpPHardAP encGraph h4Graph.homCount :=
  sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible hom_h4_sharpSAT_apReducible

/-- **Deterministic parsimonious reduction `#Hom(H_4) ≤_pars #Ret(H_4)`**: embed any graph `G`
as the unpinned instance `⟨G, []⟩`. -/
theorem hom_h4_parsimoniousReducible_ret_h4 :
    PromiseParsimoniousReducible encGraph (encPinnedGraph encH4Vertex) Set.univ Set.univ
      h4Graph.homCount h4Graph.retCount := by
  refine ⟨fun G => ⟨G, []⟩, ?_, fun G _ => ⟨trivial, (h4Graph.retCount_of_nil_eq_homCount G).symm⟩⟩
  have hcomp := (computableInPolyTime_pinnedGraph_mk encH4Vertex).comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const ([] : List (Option H4Vertex))))
  have hfn :
      ((fun p : Graph × List (Option H4Vertex) => PinnedGraph.mk p.1 p.2) ∘
        fun G : Graph => (G, ([] : List (Option H4Vertex)))) =
      fun G : Graph => PinnedGraph.mk G [] := by funext G; rfl
  rw [← hfn]
  exact hcomp

/-- **Unconditional `AP`-reduction `SharpSAT ≤_AP #Ret(H_4)`** under standard Lean axioms. -/
theorem ret_h4_sharpSAT_apReducible :
    APReducible encCNF (encPinnedGraph encH4Vertex) SharpSAT h4Graph.retCount :=
  hom_h4_sharpSAT_apReducible.trans hom_h4_parsimoniousReducible_ret_h4.promiseAPReducible

/-- **Unconditional `#P`-AP hardness of `#Ret(H_4)`** under standard Lean axioms. -/
theorem ret_h4_sharpPHardAP :
    SharpPHardAP (encPinnedGraph encH4Vertex) h4Graph.retCount :=
  sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible ret_h4_sharpSAT_apReducible

/-- **Deterministic `FPTAS` pullback from `#Hom(H_4)` to `SharpSAT`**: since the gadget
reduction is deterministic and makes a single `(4 * p)`-tolerance query, any deterministic `FPTAS`
for `#Hom(H_4)` yields a deterministic `FPTAS` for `SharpSAT`. -/
theorem sharpSAT_mem_FPTAS_of_hom_h4_mem_FPTAS
    (hFPTAS : h4Graph.homCount ∈ FPTAS encGraph) :
    SharpSAT ∈ FPTAS encCNF := by
  obtain ⟨A, hA_poly, hA_app⟩ := hFPTAS
  let B (ψ : CNF ℕ) (p : ℕ) : ℕ × ℕ :=
    if (p == 0) || !PositiveOneInExactThreeSATThree.syntaxCheck ψ then (0, 1)
    else postScale (h4Scale ψ p) (A (h4GadgetGraph ψ p) (4 * p))
  have hB_poly : ComputableInPolyTime (Function.uncurry B)
      (encPair encCNF encUnary) (encPair encNat encNat) := by
    let E := encPair encCNF encUnary
    have hp0 : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.2 == 0) E encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encCNF encUnary)
        (ComputableInPolyTime.const 0)
    have hsyn0 : ComputableInPolyTime
        (fun xp : CNF ℕ × ℕ => PositiveOneInExactThreeSATThree.syntaxCheck xp.1) E encBool := by
      have hcomp := PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.comp
        (ComputableInPolyTime.fst encCNF encUnary)
      have hfn : (PositiveOneInExactThreeSATThree.syntaxCheck ∘ Prod.fst) =
          fun xp : CNF ℕ × ℕ => PositiveOneInExactThreeSATThree.syntaxCheck xp.1 := by
        funext ⟨ψ, p⟩; rfl
      rw [← hfn]; exact hcomp
    have hsyn : ComputableInPolyTime
        (fun xp : CNF ℕ × ℕ => !PositiveOneInExactThreeSATThree.syntaxCheck xp.1) E encBool := by
      have hcomp := ComputableInPolyTime.bool_not.comp hsyn0
      have hfn :
          (Bool.not ∘ fun xp : CNF ℕ × ℕ => PositiveOneInExactThreeSATThree.syntaxCheck xp.1) =
          fun xp : CNF ℕ × ℕ => !PositiveOneInExactThreeSATThree.syntaxCheck xp.1 := by
        funext ⟨ψ, p⟩; rfl
      rw [← hfn]; exact hcomp
    have hcond := ComputableInPolyTime.bool_or' hp0 hsyn
    have h4p : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => 4 * xp.2) E encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.snd encCNF encUnary)
    have hA_call : ComputableInPolyTime
        (fun xp : CNF ℕ × ℕ => A (h4GadgetGraph xp.1 xp.2) (4 * xp.2))
        E (encPair encNat encNat) := by
      have hcomp := hA_poly.comp (computableInPolyTime_h4GadgetGraph.prod h4p)
      have hfn : (Function.uncurry A ∘ fun xp : CNF ℕ × ℕ =>
          (h4GadgetGraph xp.1 xp.2, 4 * xp.2)) =
          fun xp : CNF ℕ × ℕ => A (h4GadgetGraph xp.1 xp.2) (4 * xp.2) := by
        funext ⟨ψ, p⟩; rfl
      rw [← hfn]; exact hcomp
    have hpost : ComputableInPolyTime
        (fun xp : CNF ℕ × ℕ =>
          postScale (h4Scale xp.1 xp.2) (A (h4GadgetGraph xp.1 xp.2) (4 * xp.2)))
        E (encPair encNat encNat) := by
      have hcomp := computableInPolyTime_postScale.comp
        (computableInPolyTime_h4Scale.prod hA_call)
      have hfn : ((fun p : ℕ × (ℕ × ℕ) => postScale p.1 p.2) ∘
          fun xp : CNF ℕ × ℕ => (h4Scale xp.1 xp.2, A (h4GadgetGraph xp.1 xp.2) (4 * xp.2))) =
          fun xp : CNF ℕ × ℕ =>
            postScale (h4Scale xp.1 xp.2) (A (h4GadgetGraph xp.1 xp.2) (4 * xp.2)) := by
        funext ⟨ψ, p⟩; rfl
      rw [← hfn]; exact hcomp
    have hite := ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (0, 1)) hpost
    have hfn :
        (fun xp : CNF ℕ × ℕ =>
          if (xp.2 == 0) || !PositiveOneInExactThreeSATThree.syntaxCheck xp.1 then (0, 1)
          else postScale (h4Scale xp.1 xp.2) (A (h4GadgetGraph xp.1 xp.2) (4 * xp.2))) =
        Function.uncurry B := by funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hite
  have hOneInThree : SharpPositiveOneInExactThreeSATThree ∈ FPTAS encCNF := by
    refine ⟨B, hB_poly, fun ψ _ p hp => ?_⟩
    have hp0 : (p == 0) = false := beq_eq_false_iff_ne.2 hp.ne'
    cases hsyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ
    · simp only [B, hp0, hsyn, Bool.not_false, Bool.or_true, ↓reduceIte,
        SharpPositiveOneInExactThreeSATThree, Bool.false_eq_true]
      exact ⟨Nat.zero_lt_one, by simp⟩
    · simp only [B, hp0, hsyn, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        SharpPositiveOneInExactThreeSATThree, SharpOneSAT]
      obtain ⟨hlow, hhi0, hhi1⟩ := homCount_h4GadgetGraph_bounds hsyn hp
      exact approxWithin_postScale_of_sandwich hp (h4Scale_pos ψ p) hlow hhi0 hhi1
        (hA_app (h4GadgetGraph ψ p) trivial (4 * p) (by omega))
  have hThree : SharpThreeSAT ∈ FPTAS encCNF :=
    (promiseParsimoniousReducible_univ_iff.2
      parsimoniousReducible_SharpThreeSAT_SharpPositiveOneInExactThreeSATThree).mem_PromiseFPTAS
      hOneInThree
  exact (promiseParsimoniousReducible_univ_iff.2
    parsimoniousReducible_SharpSAT_SharpThreeSAT).mem_PromiseFPTAS hThree

end Papers.arxiv_2608_22290
