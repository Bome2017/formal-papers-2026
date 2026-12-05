module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Parameterized.Hardness
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import Papers.arxiv_2601_05166.LeftPPMReduction
public import Papers.arxiv_2601_05166.PSILowerBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of `Left PPM` and Exact Pattern Counting (`#PPM`)

Formalizes Theorems 3.1 (`thm:appm-hard`) and 3.2 (`thm:sppm-hard`) of Michal Opler,
"Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`,
`main.tex` lines 308–461):

1. `psiToLPPM` is polynomial-time computable (`computableInPolyTime_psiToLPPM`).
2. **Theorem 3.1 (`thm:appm-hard`)**: `Left PPM` (`LPPM`) is `W[1]`-hard parameterized by pattern
   length `k` (`LPPM_wHard`) and cannot be solved in time `f(k) * (n + 2)^(g(k))` for any `f` and
   any `g(k) = o(k / log k)`, unless `ETH` fails (`ETH.not_decidableInTimeO_LPPM`). We also
   export the master FPT+subexponential transfer `DecidableInSubexpTime.threeSAT_of_LPPM_fptSubexp`
   used directly in Section 4.
3. **Theorem 3.2 (`thm:sppm-hard`)**: alternative proof of Berendsohn–Kozma–Marx (2021, Theorem 4)
   ruling out `f(k) * (n + 2)^(o(k / log k))`-time exact counting of `#π(τ)` under `ETH`
   (`ETH.not_computableInTimeO_countPPM`).

## Main results

* `computableInPolyTime_psiToLPPM`: `psiToLPPM` runs in polynomial time.
* `LPPM_wHard`: `Left PPM` is `W[1]`-hard parameterized by pattern length (`thm:appm-hard`, part 1).
* `DecidableInSubexpTime.threeSAT_of_LPPM_fptSubexp`,
  `DecidableInSubexpTime.threeSAT_of_LPPM_subexp`, `ETH.not_decidableInTimeO_LPPM`: ETH lower
  bound for `Left PPM` (`thm:appm-hard`, part 2).
* `DecidableInSubexpTime.threeSAT_of_countPPM_subexp`, `ETH.not_computableInTimeO_countPPM`:
  ETH lower bound for exact `#PPM` (`thm:sppm-hard`).
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Polynomial-time computability of `psiToLPPM` -/

private theorem computableInPolyTime_listGetD_lppm {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) (d x)) encIn encA := by
  have h := ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.getElem? hl hidx) hd
  simpa only [List.getD_eq_getElem?_getD] using h

private theorem computableInPolyTime_edgeAdjBool :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => edgeAdjBool p.1 p.2.1 p.2.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encBool := by
  let encE := encPair encNat encNat
  let encP := encPair (encList encE) encE
  have hedges : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.1)
      encP (encList encE) := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) encP encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hv : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) encP encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hne : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => !decide (p.2.1 = p.2.2))
      encP encBool :=
    ComputableInPolyTime.bool_not.comp (hu.decide_eq' hv)
  have hany : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
        p.1.any fun e => decide ((e.1 = p.2.1 ∧ e.2 = p.2.2) ∨ (e.1 = p.2.2 ∧ e.2 = p.2.1)))
      encP encBool := by
    refine ComputableInPolyTime.anyWithInput hedges ?_
    let encQ := encPair encP encE
    have hq1 := ComputableInPolyTime.fst encP encE
    have he := ComputableInPolyTime.snd encP encE
    have he1 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        encQ encNat := (ComputableInPolyTime.fst _ _).comp he
    have he2 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        encQ encNat := (ComputableInPolyTime.snd _ _).comp he
    have hu' := hu.comp hq1
    have hv' := hv.comp hq1
    have hcond := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and' (he1.decide_eq' hu') (he2.decide_eq' hv'))
      (ComputableInPolyTime.bool_and' (he1.decide_eq' hv') (he2.decide_eq' hu'))
    exact hcond.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bool_and' hne hany).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_psiPatternPoints :
    ComputableInPolyTime psiPatternPoints encPSIInstance (encList (encPair encNat encNat)) := by
  let encPt := encPair encNat encNat
  let encPts := encList encPt
  have hk := computableInPolyTime_psi_k
  have heG := computableInPolyTime_psi_edgesG
  have h2k : ComputableInPolyTime (fun x : PSIInstance => 2 * x.k) encPSIInstance encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hk)
  have h2k2 : ComputableInPolyTime (fun x : PSIInstance => 2 * x.k + 2) encPSIInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h2k (ComputableInPolyTime.const 2))
  have hanch : ComputableInPolyTime
      (fun x : PSIInstance => [(1, 2 * x.k + 2), (2 * x.k + 2, 1)]) encPSIInstance encPts :=
    ComputableInPolyTime.cons' ((ComputableInPolyTime.const 1).prod h2k2)
      (ComputableInPolyTime.cons' (h2k2.prod (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const []))
  have haPts : ComputableInPolyTime
      (fun x : PSIInstance => (List.range x.k).flatMap fun u =>
        [(2 * (u + 1), 3 * (u + 1) + 2 * x.k), (2 * (u + 1) + 1, 3 * (u + 1) + 2 * x.k + 2)])
      encPSIInstance encPts := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
    let encQ := encPair encPSIInstance encUnary
    have hq1 := ComputableInPolyTime.fst encPSIInstance encUnary
    have hu := ComputableInPolyTime.snd encPSIInstance encUnary
    have hu1 := ComputableInPolyTime.unary_add' hu (ComputableInPolyTime.const 1)
    have hx0 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hu1)
    have hy0 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hu1))
      (h2k.comp hq1)
    have hp1 := (ComputableInPolyTime.unary_to_binary.comp hx0).prod
      (ComputableInPolyTime.unary_to_binary.comp hy0)
    have hp2 := (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hx0 (ComputableInPolyTime.const 1))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hy0 (ComputableInPolyTime.const 2)))
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hbPts : ComputableInPolyTime
      (fun x : PSIInstance => (List.range x.k).flatMap fun u =>
        [(3 * (u + 1) + 2 * x.k, 2 * (u + 1)), (3 * (u + 1) + 2 * x.k + 2, 2 * (u + 1) + 1)])
      encPSIInstance encPts := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
    let encQ := encPair encPSIInstance encUnary
    have hq1 := ComputableInPolyTime.fst encPSIInstance encUnary
    have hu := ComputableInPolyTime.snd encPSIInstance encUnary
    have hu1 := ComputableInPolyTime.unary_add' hu (ComputableInPolyTime.const 1)
    have hy0 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hu1)
    have hx0 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hu1))
      (h2k.comp hq1)
    have hp1 := (ComputableInPolyTime.unary_to_binary.comp hx0).prod
      (ComputableInPolyTime.unary_to_binary.comp hy0)
    have hp2 := (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hx0 (ComputableInPolyTime.const 2))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hy0 (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hcellPts : ComputableInPolyTime
      (fun x : PSIInstance => (List.range x.k).flatMap fun u =>
        ((List.range x.k).filter fun v => decide (u = v) || edgeAdjBool x.edgesG u v).map fun v =>
          (3 * (v + 1) + 2 * x.k + 1, 3 * (u + 1) + 2 * x.k + 1))
      encPSIInstance encPts := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
    let encQ := encPair encPSIInstance encUnary
    have hq1 := ComputableInPolyTime.fst encPSIInstance encUnary
    have hu := ComputableInPolyTime.snd encPSIInstance encUnary
    have hfilt : ComputableInPolyTime
        (fun q : PSIInstance × ℕ =>
          (List.range q.1.k).filter fun v => decide (q.2 = v) || edgeAdjBool q.1.edgesG q.2 v)
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (hk.comp hq1)) ?_
      let encR := encPair encQ encUnary
      have hr1 := ComputableInPolyTime.fst encQ encUnary
      have hv := ComputableInPolyTime.snd encQ encUnary
      have hu' := hu.comp hr1
      have heG' := heG.comp (hq1.comp hr1)
      have hadj := computableInPolyTime_edgeAdjBool.comp
        (heG'.prod ((ComputableInPolyTime.unary_to_binary.comp hu').prod
          (ComputableInPolyTime.unary_to_binary.comp hv)))
      exact ComputableInPolyTime.bool_or' (hu'.decide_eq' hv) hadj
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hv := ComputableInPolyTime.snd encQ encUnary
    have hu' := hu.comp hr1
    have h2k' := h2k.comp (hq1.comp hr1)
    have hx := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 3).prod
              (ComputableInPolyTime.unary_add' hv (ComputableInPolyTime.const 1))))
          h2k')
        (ComputableInPolyTime.const 1))
    have hy := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 3).prod
              (ComputableInPolyTime.unary_add' hu' (ComputableInPolyTime.const 1))))
          h2k')
        (ComputableInPolyTime.const 1))
    exact hx.prod hy
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hanch haPts) hbPts) hcellPts).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_psiTextVerts :
    ComputableInPolyTime psiTextVerts encPSIInstance
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  let encE := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hk := computableInPolyTime_psi_k
  have hn := computableInPolyTime_psi_n
  have hcol := computableInPolyTime_psi_color
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_).of_enc_eq
    fun _ => rfl
  let encQ := encPair encPSIInstance encUnary
  have hq1 := ComputableInPolyTime.fst encPSIInstance encUnary
  have hu := ComputableInPolyTime.snd encPSIInstance encUnary
  have hvu : ComputableInPolyTime
      (fun q : PSIInstance × ℕ =>
        (List.range q.1.n).filter fun w => decide (q.1.color.getD w q.1.k = q.2))
      encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (hn.comp hq1)) ?_
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hw := ComputableInPolyTime.snd encQ encUnary
    have hx := hq1.comp hr1
    have hget := computableInPolyTime_listGetD_lppm (hcol.comp hx) hw
      (ComputableInPolyTime.unary_to_binary.comp (hk.comp hx))
    exact hget.decide_eq' (ComputableInPolyTime.unary_to_binary.comp (hu.comp hr1))
  have hpref : ComputableInPolyTime
      (fun q : PSIInstance × ℕ =>
        ((List.range q.1.n).filter fun w => decide (q.1.color.getD w q.1.k < q.2)).length)
      encQ encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp ?_
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (hn.comp hq1)) ?_
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hw := ComputableInPolyTime.snd encQ encUnary
    have hx := hq1.comp hr1
    have hget := computableInPolyTime_listGetD_lppm (hcol.comp hx) hw
      (ComputableInPolyTime.unary_to_binary.comp (hk.comp hx))
    exact ComputableInPolyTime.binary_lt' hget
      (ComputableInPolyTime.unary_to_binary.comp (hu.comp hr1))
  have hvuLen : ComputableInPolyTime
      (fun q : PSIInstance × ℕ =>
        ((List.range q.1.n).filter fun w => decide (q.1.color.getD w q.1.k = q.2)).length)
      encQ encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hvu
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hvuLen) ?_
  have hr1 := ComputableInPolyTime.fst encQ encUnary
  have hr := ComputableInPolyTime.snd encQ encUnary
  have hw_get := computableInPolyTime_listGetD_lppm (hvu.comp hr1) hr (ComputableInPolyTime.const 0)
  have hu' := hu.comp hr1
  have hpref' := hpref.comp hr1
  have hlen' := hvuLen.comp hr1
  have hα := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hpref' hr) (ComputableInPolyTime.const 1)
  have hβ := ComputableInPolyTime.unary_add' hpref'
    (ComputableInPolyTime.unary_sub' hlen' hr)
  exact (hw_get.prod hu').prod (hα.prod hβ)

private theorem computableInPolyTime_psiTextPoints :
    ComputableInPolyTime psiTextPoints encPSIInstance (encList (encPair encNat encNat)) := by
  let encE := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let encPt := encPair encNat encNat
  let encPts := encList encPt
  have hn := computableInPolyTime_psi_n
  have heH := computableInPolyTime_psi_edgesH
  have htv := computableInPolyTime_psiTextVerts
  have h2n : ComputableInPolyTime (fun x : PSIInstance => 2 * x.n) encPSIInstance encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hn)
  have h2n2 : ComputableInPolyTime (fun x : PSIInstance => 2 * x.n + 2) encPSIInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h2n (ComputableInPolyTime.const 2))
  have hanch : ComputableInPolyTime
      (fun x : PSIInstance => [(1, 2 * x.n + 2), (2 * x.n + 2, 1)]) encPSIInstance encPts :=
    ComputableInPolyTime.cons' ((ComputableInPolyTime.const 1).prod h2n2)
      (ComputableInPolyTime.cons' (h2n2.prod (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const []))
  have hcPts : ComputableInPolyTime
      (fun x : PSIInstance => (psiTextVerts x).flatMap fun e =>
        [(2 * e.2.2, 3 * e.2.1 + 2 * x.n), (2 * e.2.2 + 1, 3 * e.2.1 + 2 * x.n + 2)])
      encPSIInstance encPts := by
    refine ComputableInPolyTime.flatMapWithInput htv ?_
    have hq1 := ComputableInPolyTime.fst encPSIInstance encE
    have he := ComputableInPolyTime.snd encPSIInstance encE
    have hα := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp he)
    have hβ := (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp he)
    have hx0 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hβ)
    have hy0 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hα))
      (h2n.comp hq1)
    have hp1 := (ComputableInPolyTime.unary_to_binary.comp hx0).prod
      (ComputableInPolyTime.unary_to_binary.comp hy0)
    have hp2 := (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hx0 (ComputableInPolyTime.const 1))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hy0 (ComputableInPolyTime.const 2)))
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hdPts : ComputableInPolyTime
      (fun x : PSIInstance => (psiTextVerts x).flatMap fun e =>
        [(3 * e.2.1 + 2 * x.n, 2 * e.2.2), (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1)])
      encPSIInstance encPts := by
    refine ComputableInPolyTime.flatMapWithInput htv ?_
    have hq1 := ComputableInPolyTime.fst encPSIInstance encE
    have he := ComputableInPolyTime.snd encPSIInstance encE
    have hα := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp he)
    have hβ := (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp he)
    have hy0 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hβ)
    have hx0 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hα))
      (h2n.comp hq1)
    have hp1 := (ComputableInPolyTime.unary_to_binary.comp hx0).prod
      (ComputableInPolyTime.unary_to_binary.comp hy0)
    have hp2 := (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hx0 (ComputableInPolyTime.const 2))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hy0 (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hcellPts : ComputableInPolyTime
      (fun x : PSIInstance => (psiTextVerts x).flatMap fun e₁ =>
        ((psiTextVerts x).filter fun e₂ =>
          (decide (e₁.1.2 = e₂.1.2) && decide (e₁.2.1 = e₂.2.1)) ||
          (!decide (e₁.1.2 = e₂.1.2) && edgeAdjBool x.edgesH e₁.1.1 e₂.1.1)).map fun e₂ =>
          (3 * e₂.2.1 + 2 * x.n + 1, 3 * e₁.2.1 + 2 * x.n + 1))
      encPSIInstance encPts := by
    refine ComputableInPolyTime.flatMapWithInput htv ?_
    let encQ := encPair encPSIInstance encE
    have hq1 := ComputableInPolyTime.fst encPSIInstance encE
    have he1 := ComputableInPolyTime.snd encPSIInstance encE
    have hfilt : ComputableInPolyTime
        (fun q : PSIInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          (psiTextVerts q.1).filter fun e₂ =>
            (decide (q.2.1.2 = e₂.1.2) && decide (q.2.2.1 = e₂.2.1)) ||
            (!decide (q.2.1.2 = e₂.1.2) && edgeAdjBool q.1.edgesH q.2.1.1 e₂.1.1))
        encQ (encList encE) := by
      refine ComputableInPolyTime.filterWithInput (htv.comp hq1) ?_
      have hr1 := ComputableInPolyTime.fst encQ encE
      have he2 := ComputableInPolyTime.snd encQ encE
      have he1' := he1.comp hr1
      have hw1 := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary)
          (encPair encUnary encUnary)).comp he1')
      have hc1 := (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary)
          (encPair encUnary encUnary)).comp he1')
      have hα1 := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd (encPair encUnary encUnary)
          (encPair encUnary encUnary)).comp he1')
      have hw2 := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary)
          (encPair encUnary encUnary)).comp he2)
      have hc2 := (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary)
          (encPair encUnary encUnary)).comp he2)
      have hα2 := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd (encPair encUnary encUnary)
          (encPair encUnary encUnary)).comp he2)
      have hceq := hc1.decide_eq' hc2
      have hαeq := hα1.decide_eq' hα2
      have hadj := computableInPolyTime_edgeAdjBool.comp
        ((heH.comp (hq1.comp hr1)).prod
          ((ComputableInPolyTime.unary_to_binary.comp hw1).prod
            (ComputableInPolyTime.unary_to_binary.comp hw2)))
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and' hceq hαeq)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hceq) hadj)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hr1 := ComputableInPolyTime.fst encQ encE
    have he2 := ComputableInPolyTime.snd encQ encE
    have hα1 := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary)
        (encPair encUnary encUnary)).comp (he1.comp hr1))
    have hα2 := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary)
        (encPair encUnary encUnary)).comp he2)
    have h2n' := h2n.comp (hq1.comp hr1)
    have hx := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hα2)) h2n')
        (ComputableInPolyTime.const 1))
    have hy := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hα1)) h2n')
        (ComputableInPolyTime.const 1))
    exact hx.prod hy
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hanch hcPts) hdPts) hcellPts).of_enc_eq fun _ => rfl

/-- The `PSI → Left PPM` reduction `psiToLPPM` is computable in polynomial time. -/
theorem computableInPolyTime_psiToLPPM :
    ComputableInPolyTime psiToLPPM encPSIInstance encPermPair := by
  have hk0 : ComputableInPolyTime (fun x : PSIInstance => decide (x.k = 0))
      encPSIInstance encBool :=
    computableInPolyTime_psi_k.decide_eq' (ComputableInPolyTime.const 0)
  have hpat := computableInPolyTime_cwReductionList.comp computableInPolyTime_psiPatternPoints
  have htxt := computableInPolyTime_cwReductionList.comp computableInPolyTime_psiTextPoints
  have hpair := ComputableInPolyTime.ite hk0
    (ComputableInPolyTime.const (([0] : List ℕ), ([0] : List ℕ)))
    (hpat.prod htxt)
  refine hpair.of_enc_eq fun x => ?_
  change encPair (encList encNat) (encList encNat)
      ((psiToLPPM x).pattern.toList, (psiToLPPM x).text.toList) = _
  rw [psiToLPPM_toList]
  rfl

/-! ### Theorem 3.1 (`thm:appm-hard`): `W[1]`-hardness and ETH lower bound for `Left PPM` -/

/-- `PSI` fpt-reduces to `Left PPM` parameterized by pattern length. -/
theorem fptReducible_PSI_LPPM :
    FPTReducible encPSIInstance encPermPair (·.k) PermPair.patternLen PSI LPPM :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_psiToLPPM
    (h := fun k => 2 + 5 * k + k * k) psiToLPPM_patternLen_le_sq
    (fun x => (psiToLPPM_mem_LPPM_iff x).symm)

/-- **Theorem 3.1 (`thm:appm-hard`, part 1)** (`main.tex` line 309):
`Left PPM` is `W[1]`-hard parameterized by the pattern length `k`. -/
theorem LPPM_wHard : WHard 1 encPermPair PermPair.patternLen LPPM :=
  PSI_wHard.trans fptReducible_PSI_LPPM

/-- **Master unconditional ETH transfer from `Left PPM`**: any decider for `LPPM` running in time
`O(f(k) * ((|enc p| + 1)^E + (n + 2)^(g(k))))` with `E : ℕ` independent of `k` and
`g(k) = o(k / log k)` decides `ThreeSAT` in subexponential time. -/
theorem DecidableInSubexpTime.threeSAT_of_LPPM_fptSubexp
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) (E : ℕ)
    {dec : PermPair → Bool}
    (hdec_iff : ∀ p : PermPair, p ∈ LPPM ↔ dec p = true)
    (hdec_time : ComputableInTimeO dec encPermPair encBool
      (fun p => f p.patternLen * ((((encPermPair p).length + 1 : ℕ) : ℝ) ^ E +
        ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  obtain ⟨t_dec, c_dec, hdecO, ht_dec⟩ := hdec_time.exists_computableInO
  obtain ⟨T_red, S_red, hT_red, hS_red, hredO⟩ :=
    computableInPolyTime_psiToLPPM.exists_computableInO
  obtain ⟨c_r, d_r, hT_le⟩ := hT_red.exists_le
  obtain ⟨c_l, hlen_red⟩ := hredO.length_le_time
  have hguard_poly : ComputableInPolyTime
      (fun x : PSIInstance =>
        decide (x.k = 0) || decide ((psiToLPPM x).patternLen = 7 * x.k + 2))
      encPSIInstance encBool := by
    have hk := computableInPolyTime_psi_k
    have hk0 := hk.decide_eq' (ComputableInPolyTime.const 0)
    have hplen : ComputableInPolyTime (fun x : PSIInstance => (psiToLPPM x).patternLen)
        encPSIInstance encUnary :=
      (computableInPolyTime_finPerm_len_unary.comp computableInPolyTime_permPair_pattern).comp
        computableInPolyTime_psiToLPPM
    have h7k2 : ComputableInPolyTime (fun x : PSIInstance => 7 * x.k + 2)
        encPSIInstance encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 7).prod hk))
        (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.bool_or' hk0 (hplen.decide_eq' h7k2)
  obtain ⟨T_g, S_g, hT_g, hS_g, hguardO⟩ := hguard_poly.exists_computableInO
  obtain ⟨c_g, d_g, hTg_le⟩ := hT_g.exists_le
  let guard : PSIInstance → Bool := fun x =>
    decide (x.k = 0) || decide ((psiToLPPM x).patternLen = 7 * x.k + 2)
  let dec' : PSIInstance → Bool := fun x =>
    if guard x then dec (psiToLPPM x) else false
  have hdec'_O := ComputableInO.ite hguardO (hdecO.comp hredO) (ComputableInO.const false)
  let E' : ℕ := max 1 (max d_g (max d_r (d_r * E)))
  let K_enc : ℝ := ((c_l : ℝ) * ((c_r : ℝ) + 1) + 1) ^ E
  let F_k : ℕ → ℝ := fun k => max (max (f (7 * k + 2)) (f 1)) 1
  let f' : ℕ → ℝ := fun k =>
    (c_g : ℝ) + (c_r : ℝ) + (c_dec : ℝ) + 1 +
      (c_dec : ℝ) * F_k k * (K_enc + (3 : ℝ) ^ (max (g 1) 0) + 1)
  let g' : ℕ → ℝ := fun k => 3 * max (g (7 * k + 2)) 0
  have hg' : IsLittleOOverLog g' := by
    have h := hg.linear_rescale (A := 3) (B := 0) (by norm_num) 7 2 (by omega)
    simpa only [add_zero, g'] using h
  have hbal : ∀ x : PSIInstance, x.numEdgesG = x.k → (x ∈ PSI ↔ dec' x = true) := by
    intro x hbal
    have hgt : guard x = true := by
      dsimp only [guard]
      by_cases hk : x.k = 0
      · simp [hk]
      · have hpeq : (psiToLPPM x).patternLen = 7 * x.k + 2 := by
          have := psiToLPPM_patternLen_eq (x := x) (by omega)
          rw [hbal] at this; omega
        simp [hpeq]
    simp only [dec', hgt, ↓reduceIte]
    exact (psiToLPPM_mem_LPPM_iff x).symm.trans (hdec_iff (psiToLPPM x))
  have hcomp_time : ComputableInTimeO dec' encPSIInstance encBool
      (fun x => f' x.k * ((((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E' +
        ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k))) := by
    refine ComputableInTimeO.of_computableInO hdec'_O ?_
    intro x
    set L : ℕ := (encPSIInstance x).length
    set p : PermPair := psiToLPPM x
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hpow_le : ∀ m : ℕ, m ≤ E' → ((L : ℝ) + 1) ^ m ≤ ((L : ℝ) + 1) ^ E' := fun m hm =>
      pow_le_pow_right₀ hL1 hm
    have hLE'_ge1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ E' := one_le_pow₀ hL1
    have hgnn : (0 : ℝ) ≤ ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k) := by positivity
    have hFk_ge1 : (1 : ℝ) ≤ F_k x.k := le_max_right _ _
    have hTg : (T_g x : ℝ) ≤ (c_g : ℝ) * ((L : ℝ) + 1) ^ E' := by
      have h1 : (T_g x : ℝ) ≤ (c_g : ℝ) * ((L : ℝ) + 1) ^ d_g := by exact_mod_cast hTg_le x
      exact h1.trans (mul_le_mul_of_nonneg_left
        (hpow_le d_g ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))
    by_cases hgt : guard x = true
    · have hgt' : (decide (x.k = 0) || decide (p.patternLen = 7 * x.k + 2)) = true := hgt
      simp only [hgt', ↓reduceIte]
      have hTr : (T_red x : ℝ) ≤ (c_r : ℝ) * ((L : ℝ) + 1) ^ E' := by
        have h1 : (T_red x : ℝ) ≤ (c_r : ℝ) * ((L : ℝ) + 1) ^ d_r := by exact_mod_cast hT_le x
        exact h1.trans (mul_le_mul_of_nonneg_left
          (hpow_le d_r ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
          (by positivity))
      have hlen_p : (((encPermPair p).length + 1 : ℕ) : ℝ) ^ E ≤ K_enc * ((L : ℝ) + 1) ^ E' := by
        have hlen1 : ((encPermPair p).length : ℝ) ≤ (c_l : ℝ) * ((T_red x : ℝ) + 1) := by
          exact_mod_cast hlen_red x
        have hTr_d : (T_red x : ℝ) ≤ (c_r : ℝ) * ((L : ℝ) + 1) ^ d_r := by exact_mod_cast hT_le x
        have hpow_d : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ d_r := one_le_pow₀ hL1
        have hlen2 : (((encPermPair p).length + 1 : ℕ) : ℝ) ≤
            ((c_l : ℝ) * ((c_r : ℝ) + 1) + 1) * ((L : ℝ) + 1) ^ d_r := by
          push_cast
          have hcl_nn : (0 : ℝ) ≤ c_l := Nat.cast_nonneg c_l
          have hmul : (c_l : ℝ) * ((T_red x : ℝ) + 1) ≤
              (c_l : ℝ) * (((c_r : ℝ) + 1) * ((L : ℝ) + 1) ^ d_r) := by
            refine mul_le_mul_of_nonneg_left ?_ hcl_nn
            nlinarith
          linarith
        calc (((encPermPair p).length + 1 : ℕ) : ℝ) ^ E
            ≤ (((c_l : ℝ) * ((c_r : ℝ) + 1) + 1) * ((L : ℝ) + 1) ^ d_r) ^ E :=
              pow_le_pow_left₀ (by positivity) hlen2 E
          _ = K_enc * ((L : ℝ) + 1) ^ (d_r * E) := by
              rw [mul_pow, ← pow_mul]
          _ ≤ K_enc * ((L : ℝ) + 1) ^ E' := by
              gcongr
              exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hfp_le : f p.patternLen ≤ F_k x.k := by
        simp only [guard, Bool.or_eq_true, decide_eq_true_eq] at hgt
        rcases hgt with hk | hpeq
        · have hp1 : p.patternLen = 1 := psiToLPPM_patternLen_zero hk
          rw [hp1]
          exact (le_max_right _ _).trans (le_max_left _ _)
        · rw [hpeq]
          exact (le_max_left _ _).trans (le_max_left _ _)
      have hnp_le : ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
          (3 : ℝ) ^ (max (g 1) 0) * ((L : ℝ) + 1) ^ E' + ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k) := by
        simp only [guard, Bool.or_eq_true, decide_eq_true_eq] at hgt
        rcases hgt with hk | hpeq
        · have hp1 : p.patternLen = 1 := psiToLPPM_patternLen_zero hk
          have ht1 : p.textLen = 1 := psiToLPPM_textLen_zero hk
          rw [hp1, ht1]
          have h1 : ((1 + 2 : ℕ) : ℝ) ^ (g 1) ≤ (3 : ℝ) ^ (max (g 1) 0) := by
            norm_num
          have h2 : (3 : ℝ) ^ (max (g 1) 0) ≤ (3 : ℝ) ^ (max (g 1) 0) * ((L : ℝ) + 1) ^ E' :=
            le_mul_of_one_le_right (by positivity) hLE'_ge1
          linarith
        · rw [hpeq]
          have htxt_le : p.textLen + 2 ≤ (x.n + 2) ^ 3 := by
            have hsq : p.textLen ≤ (x.n + 2) ^ 2 := psiToLPPM_textLen_le x
            have hn2 : 2 ≤ x.n + 2 := by omega
            nlinarith
          have h1 : ((p.textLen + 2 : ℕ) : ℝ) ^ (g (7 * x.k + 2)) ≤
              ((p.textLen + 2 : ℕ) : ℝ) ^ (max (g (7 * x.k + 2)) 0) :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (show 1 ≤ p.textLen + 2 by omega)) (le_max_left _ _)
          have h2 : ((p.textLen + 2 : ℕ) : ℝ) ^ (max (g (7 * x.k + 2)) 0) ≤
              (((x.n + 2) ^ 3 : ℕ) : ℝ) ^ (max (g (7 * x.k + 2)) 0) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast htxt_le) (le_max_right _ _)
          have h3 : (((x.n + 2) ^ 3 : ℕ) : ℝ) ^ (max (g (7 * x.k + 2)) 0) =
              ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k) := by
            push_cast
            rw [← Real.rpow_natCast ((x.n + 2 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
            rfl
          have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (max (g 1) 0) * ((L : ℝ) + 1) ^ E' := by positivity
          linarith
      have htdec : (t_dec p : ℝ) ≤
          (c_dec : ℝ) * F_k x.k * (K_enc + (3 : ℝ) ^ (max (g 1) 0) + 1) *
            (((L : ℝ) + 1) ^ E' + ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k)) +
          (c_dec : ℝ) * ((L : ℝ) + 1) ^ E' := by
        have h1 := ht_dec p
        have hsum_nn : (0 : ℝ) ≤ (((encPermPair p).length + 1 : ℕ) : ℝ) ^ E +
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) := by positivity
        have hsum_le : (((encPermPair p).length + 1 : ℕ) : ℝ) ^ E +
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
            (K_enc + (3 : ℝ) ^ (max (g 1) 0) + 1) *
              (((L : ℝ) + 1) ^ E' + ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k)) := by
          have hK_nn : (0 : ℝ) ≤ K_enc := by dsimp [K_enc]; positivity
          have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (max (g 1) 0) := by positivity
          nlinarith
        have h2 : f p.patternLen * ((((encPermPair p).length + 1 : ℕ) : ℝ) ^ E +
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) ≤
            F_k x.k * ((K_enc + (3 : ℝ) ^ (max (g 1) 0) + 1) *
              (((L : ℝ) + 1) ^ E' + ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k))) :=
          (mul_le_mul_of_nonneg_right hfp_le hsum_nn).trans
            (mul_le_mul_of_nonneg_left hsum_le (by linarith))
        have hcdec_le : (c_dec : ℝ) ≤ (c_dec : ℝ) * ((L : ℝ) + 1) ^ E' :=
          le_mul_of_one_le_right (Nat.cast_nonneg c_dec) hLE'_ge1
        have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c_dec)
        linarith
      have hcast : ((T_g x + (T_red x + t_dec p) : ℕ) : ℝ) =
          (T_g x : ℝ) + ((T_red x : ℝ) + (t_dec p : ℝ)) := by push_cast; rfl
      have hL_eq : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      rw [hcast, hL_eq]
      have hterm_nn : (0 : ℝ) ≤
          ((c_g : ℝ) + (c_r : ℝ) + (c_dec : ℝ) + 1) * ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k) := by
        positivity
      dsimp only [f']
      linarith
    · have hgt' : (decide (x.k = 0) || decide (p.patternLen = 7 * x.k + 2)) = false := by
        simpa [guard, p] using hgt
      simp only [hgt', Bool.false_eq_true, ↓reduceIte]
      have hL_le : (L : ℝ) ≤ ((L : ℝ) + 1) ^ E' := by
        have h1 : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 1 := by simp
        exact h1.trans (hpow_le 1 (le_max_left _ _))
      have hcast : ((T_g x + L : ℕ) : ℝ) = (T_g x : ℝ) + (L : ℝ) := by push_cast; rfl
      have hL_eq : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      rw [hcast, hL_eq]
      have hK_nn : (0 : ℝ) ≤ K_enc := by dsimp [K_enc]; positivity
      have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (max (g 1) 0) := by positivity
      have hextra_nn : (0 : ℝ) ≤
          ((c_g : ℝ) + (c_r : ℝ) + (c_dec : ℝ) + 1 +
            (c_dec : ℝ) * F_k x.k * (K_enc + (3 : ℝ) ^ (max (g 1) 0) + 1)) *
            ((x.n + 2 : ℕ) : ℝ) ^ (g' x.k) := by positivity
      have hextra2 : (0 : ℝ) ≤
          ((c_r : ℝ) + (c_dec : ℝ) +
            (c_dec : ℝ) * F_k x.k * (K_enc + (3 : ℝ) ^ (max (g 1) 0) + 1)) *
            ((L : ℝ) + 1) ^ E' := by positivity
      dsimp only [f']
      linarith
  exact DecidableInSubexpTime.threeSAT_of_PSI_balanced_fptSubexp hg' E' hbal hcomp_time

/-- **Theorem 3.1 (`thm:appm-hard`, part 2, transfer)**: any `O(f(k) * (n + 2)^(g(k)))`-time
decider for `Left PPM` with `g(k) = o(k / log k)` decides `ThreeSAT` in subexponential time. -/
theorem DecidableInSubexpTime.threeSAT_of_LPPM_subexp
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    (hLPPM : DecidableInTimeO LPPM encPermPair
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  obtain ⟨dec, hdec_iff, hdec_time⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hLPPM
  have hdec_time' : ComputableInTimeO dec encPermPair encBool
      (fun p => max (f p.patternLen) 0 *
        ((((encPermPair p).length + 1 : ℕ) : ℝ) ^ 0 +
          ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen))) := by
    refine hdec_time.mono 1 (fun p => ?_) (fun p => by positivity)
    simp only [Nat.cast_one, one_mul, pow_zero]
    have hnp : (0 : ℝ) ≤ ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) := by positivity
    have hfk : f p.patternLen ≤ max (f p.patternLen) 0 := le_max_left _ _
    have hnn : 0 ≤ max (f p.patternLen) 0 := le_max_right _ _
    nlinarith
  exact DecidableInSubexpTime.threeSAT_of_LPPM_fptSubexp (f := fun k => max (f k) 0)
    hg 0 hdec_iff hdec_time'

/-- **Theorem 3.1 (`thm:appm-hard`, part 2)** (`main.tex` line 309): assuming `ETH`, no algorithm
decides `Left PPM` in time `O(f(k) * (n + 2)^(g(k)))` for any `f` and any `g(k) = o(k / log k)`. -/
theorem ETH.not_decidableInTimeO_LPPM (hETH : ETH) {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬DecidableInTimeO LPPM encPermPair
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) :=
  fun h => ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_LPPM_subexp hg h)

/-! ### Theorem 3.2 (`thm:sppm-hard`): ETH lower bound for exact pattern counting (`#PPM`) -/

private theorem length_encNat_patternCount_le (p : PermPair) :
    (encNat (patternCountPair p)).length ≤ ((encPermPair p).length + 1) ^ 2 := by
  set L := (encPermPair p).length
  have hk : p.patternLen ≤ L := p.patternLen_le_enc_length
  have hn : p.textLen ≤ L := p.textLen_le_enc_length
  have hcnt : patternCountPair p ≤ (L + 1) ^ L := by
    rw [patternCountPair_eq]
    calc patternCount p.pattern.perm p.text.perm
        ≤ p.textLen ^ p.patternLen := patternCount_le_pow p.pattern.perm p.text.perm
      _ ≤ (L + 1) ^ p.patternLen := Nat.pow_le_pow_left (by omega) _
      _ ≤ (L + 1) ^ L := Nat.pow_le_pow_right (by omega) hk
  have hlen := length_encNat_le_of_le_pow hcnt
  have hlog : Nat.log2 L ≤ L := Nat.log2_le_self L
  have hmul : (L + 1) * (Nat.log2 L + 1) ≤ (L + 1) * (L + 1) :=
    Nat.mul_le_mul_left (L + 1) (by omega)
  simpa only [sq] using hlen.trans hmul

private theorem length_encNat_patternCount_del_le (p : PermPair) :
    (encNat (patternCountPair ⟨p.pattern, deleteLeftmost p.text⟩)).length ≤
      ((encPermPair p).length + 1) ^ 2 := by
  set L := (encPermPair p).length
  have hk : p.patternLen ≤ L := p.patternLen_le_enc_length
  have hn : (deleteLeftmost p.text).len ≤ L := by
    rw [deleteLeftmost_len]; exact (Nat.sub_le _ 1).trans p.textLen_le_enc_length
  have hcnt : patternCountPair ⟨p.pattern, deleteLeftmost p.text⟩ ≤ (L + 1) ^ L := by
    rw [patternCountPair_eq]
    calc patternCount p.pattern.perm (deleteLeftmost p.text).perm
        ≤ (deleteLeftmost p.text).len ^ p.patternLen :=
          patternCount_le_pow p.pattern.perm (deleteLeftmost p.text).perm
      _ ≤ (L + 1) ^ p.patternLen := Nat.pow_le_pow_left (by omega) _
      _ ≤ (L + 1) ^ L := Nat.pow_le_pow_right (by omega) hk
  have hlen := length_encNat_le_of_le_pow hcnt
  have hlog : Nat.log2 L ≤ L := Nat.log2_le_self L
  have hmul : (L + 1) * (Nat.log2 L + 1) ≤ (L + 1) * (L + 1) :=
    Nat.mul_le_mul_left (L + 1) (by omega)
  simpa only [sq] using hlen.trans hmul

/-- **Theorem 3.2 (`thm:sppm-hard`, transfer)**: an `O(f(k) * (n + 2)^(g(k)))`-time algorithm
computing `#π(τ)` with `g(k) = o(k / log k)` decides `ThreeSAT` in subexponential time
(`main.tex` lines 447–461, alternative proof of Berendsohn–Kozma–Marx 2021 Theorem 4). -/
theorem DecidableInSubexpTime.threeSAT_of_countPPM_subexp
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    (hcnt : ComputableInTimeO patternCountPair encPermPair encNat
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  obtain ⟨t_c, c_c, hcntO, ht_c⟩ := hcnt.exists_computableInO
  have hdel_poly : ComputableInPolyTime
      (fun p : PermPair => PermPair.mk p.pattern (deleteLeftmost p.text))
      encPermPair encPermPair :=
    computableInPolyTime_permPair_mk computableInPolyTime_permPair_pattern
      (computableInPolyTime_deleteLeftmost.comp computableInPolyTime_permPair_text)
  obtain ⟨T_d, S_d, hT_d, hS_d, hdelO⟩ := hdel_poly.exists_computableInO
  obtain ⟨c_d, d_d, hTd_le⟩ := hT_d.exists_le
  obtain ⟨T_not, S_not, hT_not, hS_not, hnotO⟩ :=
    ComputableInPolyTime.bool_not.exists_computableInO
  have hpairO := hcntO.prod (hcntO.comp hdelO)
  have heqO := (ComputableInO.eq encNat).comp hpairO
  have hdecO := hnotO.comp heqO
  let dec : PermPair → Bool := fun p =>
    !decide (patternCountPair p = patternCountPair ⟨p.pattern, deleteLeftmost p.text⟩)
  have hdec_iff : ∀ p : PermPair, p ∈ LPPM ↔ dec p = true := by
    intro p
    have hsplit := patternCount_eq_leftAlignedCount_add_deleteLeftmost p.pattern p.text
    simp only [dec, mem_LPPM_iff, hasLeftAlignedCopy_iff_pos, Bool.not_eq_true',
      decide_eq_false_iff_not, patternCountPair_eq]
    omega
  let E : ℕ := max 4 d_d
  let C_not : ℝ := (max (T_not true) (T_not false) : ℕ)
  let f' : ℕ → ℝ := fun k =>
    (c_d : ℝ) + 6 + C_not + 2 * (c_c : ℝ) + 2 * (c_c : ℝ) * max (f k) 0
  let g' : ℕ → ℝ := fun k => max (g k) 0
  have hg' : IsLittleOOverLog g' := by
    have h := hg.linear_rescale (A := 1) (B := 0) (by norm_num) 1 0 (by omega)
    simpa only [one_mul, add_zero, g'] using h
  have hdec_time : ComputableInTimeO dec encPermPair encBool
      (fun p => f' p.patternLen * ((((encPermPair p).length + 1 : ℕ) : ℝ) ^ E +
        ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen))) := by
    refine ComputableInTimeO.of_computableInO hdecO ?_
    intro p
    set L : ℕ := (encPermPair p).length
    set p' : PermPair := ⟨p.pattern, deleteLeftmost p.text⟩
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hpow_le : ∀ m : ℕ, m ≤ E → ((L : ℝ) + 1) ^ m ≤ ((L : ℝ) + 1) ^ E := fun m hm =>
      pow_le_pow_right₀ hL1 hm
    have hLE_ge1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ E := one_le_pow₀ hL1
    have hnp_nn : (0 : ℝ) ≤ ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by positivity
    have hTd : (T_d p : ℝ) ≤ (c_d : ℝ) * ((L : ℝ) + 1) ^ E := by
      have h1 : (T_d p : ℝ) ≤ (c_d : ℝ) * ((L : ℝ) + 1) ^ d_d := by exact_mod_cast hTd_le p
      exact h1.trans (mul_le_mul_of_nonneg_left (hpow_le d_d (le_max_right _ _)) (by positivity))
    have heq_t : (((encNat (patternCountPair p)).length + 1) *
        ((encNat (patternCountPair p)).length + (encNat (patternCountPair p')).length + 1) : ℝ) ≤
        6 * ((L : ℝ) + 1) ^ E := by
      have ha : ((encNat (patternCountPair p)).length : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
        exact_mod_cast length_encNat_patternCount_le p
      have hb : ((encNat (patternCountPair p')).length : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
        exact_mod_cast length_encNat_patternCount_del_le p
      have hsq : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := one_le_pow₀ hL1
      have h4 : ((L : ℝ) + 1) ^ 4 ≤ ((L : ℝ) + 1) ^ E := hpow_le 4 (le_max_left _ _)
      have hmul : (((encNat (patternCountPair p)).length : ℝ) + 1) *
          (((encNat (patternCountPair p)).length : ℝ) +
            ((encNat (patternCountPair p')).length : ℝ) + 1) ≤
          (2 * ((L : ℝ) + 1) ^ 2) * (3 * ((L : ℝ) + 1) ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h6 : (2 * ((L : ℝ) + 1) ^ 2) * (3 * ((L : ℝ) + 1) ^ 2) = 6 * ((L : ℝ) + 1) ^ 4 := by
        ring
      linarith
    have hnot_t : (T_not (decide (patternCountPair p = patternCountPair p')) : ℝ) ≤
        C_not * ((L : ℝ) + 1) ^ E := by
      have h1 : T_not (decide (patternCountPair p = patternCountPair p')) ≤
          max (T_not true) (T_not false) := by
        cases decide (patternCountPair p = patternCountPair p')
        · exact le_max_right _ _
        · exact le_max_left _ _
      have h2 : (T_not (decide (patternCountPair p = patternCountPair p')) : ℝ) ≤ C_not := by
        dsimp [C_not]; exact_mod_cast h1
      exact h2.trans (le_mul_of_one_le_right (by dsimp [C_not]; positivity) hLE_ge1)
    have ht1 : (t_c p : ℝ) ≤
        (c_c : ℝ) * max (f p.patternLen) 0 * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) +
          (c_c : ℝ) * ((L : ℝ) + 1) ^ E := by
      have h1 := ht_c p
      have hpow : ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
          ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show 1 ≤ p.textLen + 2 by omega)) (le_max_left _ _)
      have hfk : f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
          max (f p.patternLen) 0 * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))
      have hcc_le : (c_c : ℝ) ≤ (c_c : ℝ) * ((L : ℝ) + 1) ^ E :=
        le_mul_of_one_le_right (Nat.cast_nonneg c_c) hLE_ge1
      have hmul := mul_le_mul_of_nonneg_left hfk (Nat.cast_nonneg c_c)
      linarith
    have ht2 : (t_c p' : ℝ) ≤
        (c_c : ℝ) * max (f p.patternLen) 0 * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) +
          (c_c : ℝ) * ((L : ℝ) + 1) ^ E := by
      have h1 := ht_c p'
      have hpk : p'.patternLen = p.patternLen := rfl
      have htn : p'.textLen ≤ p.textLen := by
        rw [PermPair.textLen_eq_len, PermPair.textLen_eq_len]
        dsimp only [p']; rw [deleteLeftmost_len]; omega
      rw [hpk] at h1
      have hpow : ((p'.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
          ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
        have ha : ((p'.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
            ((p'.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) :=
          Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ p'.textLen + 2 by omega)) (le_max_left _ _)
        have hb : ((p'.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) ≤
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : p'.textLen + 2 ≤
            p.textLen + 2)) (le_max_right _ _)
        exact ha.trans hb
      have hfk : f p.patternLen * ((p'.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen) ≤
          max (f p.patternLen) 0 * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))
      have hcc_le : (c_c : ℝ) ≤ (c_c : ℝ) * ((L : ℝ) + 1) ^ E :=
        le_mul_of_one_le_right (Nat.cast_nonneg c_c) hLE_ge1
      have hmul := mul_le_mul_of_nonneg_left hfk (Nat.cast_nonneg c_c)
      linarith
    simp only [Function.comp_apply]
    have hsum : ((t_c p + (T_d p + t_c p') +
        ((encNat (patternCountPair p)).length + 1) *
          ((encNat (patternCountPair p)).length + (encNat (patternCountPair p')).length + 1) +
        T_not (decide (patternCountPair p = patternCountPair p')) : ℕ) : ℝ) ≤
        ((c_d : ℝ) + 6 + C_not + 2 * (c_c : ℝ)) * ((L : ℝ) + 1) ^ E +
          (2 * (c_c : ℝ) * max (f p.patternLen) 0) *
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
      have hcast : ((t_c p + (T_d p + t_c p') +
          ((encNat (patternCountPair p)).length + 1) *
            ((encNat (patternCountPair p)).length + (encNat (patternCountPair p')).length + 1) +
          T_not (decide (patternCountPair p = patternCountPair p')) : ℕ) : ℝ) =
          (t_c p : ℝ) + ((T_d p : ℝ) + (t_c p' : ℝ)) +
          (((encNat (patternCountPair p)).length : ℝ) + 1) *
            (((encNat (patternCountPair p)).length : ℝ) +
              ((encNat (patternCountPair p')).length : ℝ) + 1) +
          (T_not (decide (patternCountPair p = patternCountPair p')) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      linarith [hTd, heq_t, hnot_t, ht1, ht2]
    have hgoal : ((c_d : ℝ) + 6 + C_not + 2 * (c_c : ℝ)) * ((L : ℝ) + 1) ^ E +
        (2 * (c_c : ℝ) * max (f p.patternLen) 0) *
          ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) ≤
        f' p.patternLen * ((((L + 1 : ℕ) : ℝ) ^ E) +
          ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen)) := by
      have hfmax_nn : (0 : ℝ) ≤ max (f p.patternLen) 0 := le_max_right _ _
      have hCnot_nn : (0 : ℝ) ≤ C_not := by dsimp [C_not]; positivity
      have hL_eq : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      rw [hL_eq]
      dsimp only [f']
      have hc1 : (0 : ℝ) ≤
          ((c_d : ℝ) + 6 + C_not + 2 * (c_c : ℝ)) * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) :=
        by positivity
      have hc2 : (0 : ℝ) ≤ (2 * (c_c : ℝ) * max (f p.patternLen) 0) * ((L : ℝ) + 1) ^ E := by
        positivity
      linarith
    exact hsum.trans hgoal
  exact DecidableInSubexpTime.threeSAT_of_LPPM_fptSubexp hg' E hdec_iff hdec_time

/-- **Theorem 3.2 (`thm:sppm-hard`)** (`main.tex` line 447, Berendsohn–Kozma–Marx 2021
Theorem 4): assuming `ETH`, no algorithm counts `#π(τ)` in time `O(f(k) * (n + 2)^(g(k)))` for
any `f` and any `g(k) = o(k / log k)`. -/
theorem ETH.not_computableInTimeO_countPPM (hETH : ETH) {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬ComputableInTimeO patternCountPair encPermPair encNat
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) :=
  fun h => ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_countPPM_subexp hg h)

end Papers.arxiv_2601_05166
