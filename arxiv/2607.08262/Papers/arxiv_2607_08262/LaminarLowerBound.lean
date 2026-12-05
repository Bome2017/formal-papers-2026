module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08262.Defs
public import Papers.arxiv_2607_08262.Recurrence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Laminar Lower Bound for Fractional Online PPP

This module formalizes the inductive laminar construction at the heart of Lemma 7
(`lem:randomizedlowerbound`) from Coester and Turoczy's *Primal-Dual Online Algorithms for the
Parking Permit Problem* (`arXiv:2607.08262`). Using the discrete integrating-factor inequality from
`Recurrence.lean`, it proves that for every `K ≥ 1` and `R < lowerBoundSeq K`, there is a
`K`-permit laminar catalog on which no online laminar fractional algorithm is `R`-competitive
against `optLaminarInt`.

## Main results

* `Papers.arxiv_2607_08262.not_isLaminarFracCompetitiveAgainstInt_of_lt`: inductive laminar
  lower bound against `optLaminarInt` for every `K ≥ 1` and `R < lowerBoundSeq K`.
-/

public section

namespace Papers.arxiv_2607_08262

open scoped BigOperators
open Filter Topology

private theorem alg_sol_congr {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    {σ₁ σ₂ : List Bool} (h : σ₁ = σ₂) {i j : ℕ} (hi : i < σ₁.length) (hj : j < σ₂.length)
    (hij : i = j) {k₁ k₂ : Fin K} (hk : k₁ = k₂) :
    alg.sol σ₁ ⟨i, hi⟩ k₁ = alg.sol σ₂ ⟨j, hj⟩ k₂ := by
  subst h; subst hij; subst hk; rfl

/-! ### Inductive Laminar Lower Bound Construction -/

/-- Extend a `K`-permit laminar catalog by adding a `(K+1)`-st permit of duration `M · D_{K-1}`
and cost `N · C_{K-1}`. -/
private def extendLaminarSpec {K : ℕ} (hK : 0 < K) (spec₀ : LaminarPermitSpec K)
    (N M : ℕ) (hN : 0 < N) (hM : 0 < M) : LaminarPermitSpec (K + 1) where
  duration k :=
    if h : k.val < K then spec₀.duration ⟨k.val, h⟩
    else M * spec₀.duration ⟨K - 1, by omega⟩
  cost k :=
    if h : k.val < K then spec₀.cost ⟨k.val, h⟩
    else (N : ℝ) * spec₀.cost ⟨K - 1, by omega⟩
  duration_pos k := by
    split_ifs with h
    · exact spec₀.duration_pos ⟨k.val, h⟩
    · exact Nat.mul_pos hM (spec₀.duration_pos _)
  cost_pos k := by
    split_ifs with h
    · exact spec₀.cost_pos ⟨k.val, h⟩
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact mul_pos hNpos (spec₀.cost_pos _)
  dvd_succ k hk := by
    dsimp only
    by_cases h1 : k.val + 1 < K
    · have h0 : k.val < K := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact spec₀.dvd_succ ⟨k.val, h0⟩ h1
    · have h0 : k.val < K := by omega
      have hkeq : k.val = K - 1 := by omega
      simp only [h0, h1, ↓reduceDIte]
      have hfin : (⟨k.val, h0⟩ : Fin K) = ⟨K - 1, by omega⟩ := Fin.ext hkeq
      rw [hfin]
      exact dvd_mul_left _ _

/-- `η`-regularized online scaling of a `(K+1)`-permit laminar algorithm `alg` on the next
`D_{K-1}`-day block after prefix `π` (whose length is a multiple of `D_{K-1}`). -/
private noncomputable def scaledSubAlg {K : ℕ} (hK : 0 < K) (spec₀ : LaminarPermitSpec K)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (alg : LaminarFracOnlineAlg (extendLaminarSpec hK spec₀ N M hN hM))
    (π : List Bool) (hπ_dvd : spec₀.duration ⟨K - 1, by omega⟩ ∣ π.length)
    (hπ_lt : π.length + spec₀.duration ⟨K - 1, by omega⟩ ≤ M * spec₀.duration ⟨K - 1, by omega⟩)
    (η : ℝ) (hη : 0 < η) : LaminarFracOnlineAlg spec₀ :=
  let spec := extendLaminarSpec hK spec₀ N M hN hM
  let Dtop := spec₀.duration ⟨K - 1, by omega⟩
  let xK : List Bool → ℝ := fun τ =>
    let τ₀ := τ.take Dtop
    if h0 : 0 < (π ++ τ₀).length then alg.sol (π ++ τ₀) ⟨0, h0⟩ ⟨K, by omega⟩ else 0
  { sol := fun τ s k =>
      if hs : s.val < Dtop then
        if spec₀.duration k ∣ s.val then
          let τ₀ := τ.take Dtop
          have hs' : π.length + s.val < (π ++ τ₀).length := by
            rw [List.length_append, List.length_take]
            have := s.isLt; omega
          let val := alg.sol (π ++ τ₀) ⟨π.length + s.val, hs'⟩ ⟨k.val, by omega⟩
          let d := max (1 - xK τ) η
          max (val / d) (if 1 - η ≤ xK τ then 1 else 0)
        else 0
      else if spec₀.duration k ∣ s.val then 1 else 0
    feasible := by
      intro τ
      set τ₀ := τ.take Dtop
      have hfeas_alg := (isFracFeasible_iff _ _ _).mp (alg.feasible (π ++ τ₀))
      have hlam_alg := (isLaminarSolution_iff _ _).mp (alg.laminar (π ++ τ₀))
      let subSol : Fin τ.length → Fin K → ℝ := fun s k =>
        if hs : s.val < Dtop then
          if spec₀.duration k ∣ s.val then
            max (alg.sol (π ++ τ₀) ⟨π.length + s.val, by
              rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
              ⟨k.val, by omega⟩ / max (1 - xK τ) η)
              (if 1 - η ≤ xK τ then 1 else 0)
          else 0
        else if spec₀.duration k ∣ s.val then 1 else 0
      have hnn : ∀ (s : Fin τ.length) (k : Fin K), 0 ≤ subSol s k := by
        intro s k
        dsimp only [subSol]
        by_cases hs : s.val < Dtop
        · by_cases hdvd : spec₀.duration k ∣ s.val
          · simp only [hs, hdvd, ↓reduceDIte, ↓reduceIte]
            refine le_trans ?_ (le_max_right _ _)
            split_ifs
            · exact zero_le_one
            · exact le_rfl
          · simp only [hs, hdvd, ↓reduceDIte, ↓reduceIte, le_rfl]
        · by_cases hdvd : spec₀.duration k ∣ s.val
          · simp only [hs, hdvd, ↓reduceDIte, ↓reduceIte, zero_le_one]
          · simp only [hs, hdvd, ↓reduceDIte, ↓reduceIte, le_rfl]
      rw [isFracFeasible_iff]
      refine ⟨hnn, fun t => ?_⟩
      cases ht : τ[t]
      · rw [rainVal_false]
        exact dayCoverage_nonneg _ hnn t
      · rw [rainVal_true]
        by_cases ht_lt : t.val < Dtop
        · by_cases hbig : 1 - η ≤ xK τ
          · -- Fallback `1` covers day `t` via type `0`
            let k₀ : Fin K := ⟨0, hK⟩
            let s₀ : Fin τ.length := ⟨(t.val / spec₀.duration k₀) * spec₀.duration k₀,
              lt_of_le_of_lt (Nat.div_mul_le_self _ _) t.isLt⟩
            have hs₀_lt : s₀.val < Dtop :=
              lt_of_le_of_lt (Nat.div_mul_le_self _ _) ht_lt
            have hdvd₀ : spec₀.duration k₀ ∣ s₀.val := Nat.dvd_mul_left _ _
            have hcov₀ : covers spec₀.toPermitSpec k₀ s₀.val t.val := by
              rw [covers_iff]
              have hpos := spec₀.duration_pos k₀
              have h1 := Nat.div_mul_le_self t.val (spec₀.duration k₀)
              have h2 := Nat.lt_div_mul_add hpos (a := t.val)
              dsimp only [s₀]; omega
            rw [dayCoverage_eq]
            refine le_trans ?_ (Finset.single_le_sum
              (fun k _ => permitCoverage_nonneg _ hnn k t) (Finset.mem_univ k₀))
            rw [permitCoverage_eq]
            refine le_trans ?_ (Finset.single_le_sum
              (f := fun s : Fin τ.length =>
                if covers spec₀.toPermitSpec k₀ s.val t.val then
                  (if hs : s.val < Dtop then
                    if spec₀.duration k₀ ∣ s.val then
                      max (alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                        rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                        ⟨k₀.val, by omega⟩ / max (1 - xK τ) η)
                        (if 1 - η ≤ xK τ then 1 else 0)
                    else 0
                  else if spec₀.duration k₀ ∣ s.val then 1 else 0)
                else 0)
              (fun s _ => by
                by_cases hc : covers spec₀.toPermitSpec k₀ s.val t.val
                · simp only [hc, ↓reduceIte]; exact hnn s k₀
                · simp only [hc, ↓reduceIte]; exact le_rfl)
              (Finset.mem_univ s₀))
            simp only [hcov₀, hs₀_lt, hdvd₀, hbig, ↓reduceIte, ↓reduceDIte, le_max_right]
          · -- Main case `xK τ < 1 - η`: scale `alg`'s type `0..(K-1)` coverage by `1 / (1 - xK τ)`
            have hlt_eta : xK τ < 1 - η := not_le.mp hbig
            have hd_pos : 0 < 1 - xK τ := by linarith
            have hd_eq : max (1 - xK τ) η = 1 - xK τ := max_eq_left (by linarith)
            have ht'_lt : π.length + t.val < (π ++ τ₀).length := by
              rw [List.length_append, List.length_take]; have := t.isLt; omega
            let t' : Fin (π ++ τ₀).length := ⟨π.length + t.val, ht'_lt⟩
            have ht'_rain : (π ++ τ₀)[t'] = true := by
              have hge : π.length ≤ π.length + t.val := Nat.le_add_right _ _
              have hsub : π.length + t.val - π.length = t.val := Nat.add_sub_cancel_left _ _
              have ht_tau0 : t.val < τ₀.length := by rw [List.length_take]; have := t.isLt; omega
              simp only [t', Fin.getElem_fin, List.getElem_append_right hge]
              have hget : τ₀[π.length + t.val - π.length]'(by omega) = τ[t.val]'t.isLt := by
                simp only [hsub, τ₀, List.getElem_take]
              rw [hget]
              exact ht
            have hcov_alg : 1 ≤ dayCoverage spec.toPermitSpec (alg.sol (π ++ τ₀)) t' := by
              have := hfeas_alg.2 t'; rwa [ht'_rain, rainVal_true] at this
            rw [dayCoverage_eq, Fin.sum_univ_castSucc] at hcov_alg
            -- Top permit `Fin.last K` contributes at most `xK τ`
            have htop_eq : permitCoverage spec.toPermitSpec (alg.sol (π ++ τ₀)) (Fin.last K) t' =
                xK τ := by
              rw [permitCoverage_eq]
              have h0_lt : 0 < (π ++ τ₀).length := by omega
              let s0 : Fin (π ++ τ₀).length := ⟨0, h0_lt⟩
              rw [Finset.sum_eq_single s0]
              · have hcov0 : covers spec.toPermitSpec (Fin.last K) 0 t'.val := by
                  rw [covers_iff]
                  have hdurK : spec.duration (Fin.last K) = M * Dtop := by
                    simp [spec, extendLaminarSpec, Dtop]
                  dsimp only [t', Dtop] at *
                  rw [hdurK]; omega
                simp only [s0, hcov0, ↓reduceIte]
                dsimp only [xK]
                have h0_lt' : 0 < (π ++ τ.take Dtop).length := h0_lt
                simp only [h0_lt', ↓reduceDIte]
                exact alg_sol_congr alg.toFracOnlineAlg rfl h0_lt h0_lt' rfl (Fin.ext rfl)
              · intro s _ hsne
                have hspos : 0 < s.val := Nat.pos_of_ne_zero fun h => hsne (Fin.ext h)
                have hdurK : spec.duration (Fin.last K) = M * Dtop := by
                  simp [spec, extendLaminarSpec, Dtop]
                have hslt : s.val < spec.duration (Fin.last K) := by
                  rw [hdurK]
                  have hs_len : s.val < π.length + τ₀.length := by
                    simpa [List.length_append] using s.isLt
                  have htau_le : τ₀.length ≤ Dtop := List.length_take_le Dtop τ
                  dsimp only [Dtop] at *
                  omega
                have hndvd : ¬ spec.duration (Fin.last K) ∣ s.val :=
                  Nat.not_dvd_of_pos_of_lt hspos hslt
                simp [hlam_alg s (Fin.last K) hndvd]
              · intro h; exact False.elim (h (Finset.mem_univ s0))
            have hrem_ge : 1 - xK τ ≤ ∑ k : Fin K,
                permitCoverage spec.toPermitSpec (alg.sol (π ++ τ₀)) k.castSucc t' := by
              linarith
            -- Bound each `k : Fin K` coverage in `π ++ τ₀` by `(1 - xK τ) * subAlg` coverage in `τ`
            have hmul_le : (∑ k : Fin K,
                permitCoverage spec.toPermitSpec (alg.sol (π ++ τ₀)) k.castSucc t') ≤
                (1 - xK τ) * dayCoverage spec₀.toPermitSpec subSol t := by
              rw [dayCoverage_eq, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ => ?_
              rw [permitCoverage_eq, permitCoverage_eq, Finset.mul_sum]
              have hk_dur : spec.duration k.castSucc = spec₀.duration k := by
                simp [spec, extendLaminarSpec, k.isLt]
              have hk_dvd_pi : spec₀.duration k ∣ π.length :=
                dvd_trans (spec₀.duration_dvd_of_le
                  (show k.val ≤ (⟨K - 1, by omega⟩ : Fin K).val by dsimp; omega)) hπ_dvd
              -- Any `s'` in `π ++ τ₀` covering `t'` with `D_k ∣ s'` must satisfy `π.length ≤ s'`
              have hstep_sum :
                  (∑ s' : Fin (π ++ τ₀).length,
                    if covers spec.toPermitSpec k.castSucc s'.val t'.val then
                      alg.sol (π ++ τ₀) s' k.castSucc else 0) ≤
                  ∑ s : Fin τ.length,
                    if covers spec₀.toPermitSpec k s.val t.val then
                      (if hs : s.val < Dtop then
                        if spec₀.duration k ∣ s.val then
                          alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                            rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                            k.castSucc
                        else 0
                      else 0)
                    else 0 := by
                have hzero_outside :
                    (∑ s' : Fin (π ++ τ₀).length,
                      if covers spec.toPermitSpec k.castSucc s'.val t'.val then
                        alg.sol (π ++ τ₀) s' k.castSucc else 0) =
                    ∑ s' ∈ Finset.univ.filter (fun s' : Fin (π ++ τ₀).length =>
                        π.length ≤ s'.val ∧ s'.val - π.length < τ.length ∧
                          s'.val - π.length < Dtop ∧ spec₀.duration k ∣ s'.val),
                      if covers spec.toPermitSpec k.castSucc s'.val t'.val then
                        alg.sol (π ++ τ₀) s' k.castSucc else 0 := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun s' _ hs' => ?_
                  by_cases hc : covers spec.toPermitSpec k.castSucc s'.val t'.val
                  · by_cases hdvd : spec₀.duration k ∣ s'.val
                    · exfalso; apply hs'
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [covers_iff, hk_dur] at hc
                      have hge_pi : π.length ≤ s'.val := by
                        obtain ⟨q₁, hq₁⟩ := hdvd
                        obtain ⟨q₂, hq₂⟩ := hk_dvd_pi
                        have hpos := spec₀.duration_pos k
                        by_contra hlt_pi
                        have hq_lt : q₁ < q₂ := by
                          by_contra hge; push Not at hge
                          have : π.length ≤ s'.val := by
                            rw [hq₁, hq₂]; exact Nat.mul_le_mul_left _ hge
                          omega
                        have : s'.val + spec₀.duration k ≤ π.length := by
                          rw [hq₁, hq₂]
                          calc spec₀.duration k * q₁ + spec₀.duration k
                              = spec₀.duration k * (q₁ + 1) := by ring
                            _ ≤ spec₀.duration k * q₂ := Nat.mul_le_mul_left _ hq_lt
                        dsimp only [t'] at hc; omega
                      have hs'_le_t : s'.val ≤ π.length + t.val := hc.1
                      have := t.isLt
                      exact ⟨hge_pi, by omega, by omega, hdvd⟩
                    · have hndvd' : ¬ spec.duration k.castSucc ∣ s'.val := by rwa [hk_dur]
                      simp [hc, hlam_alg s' k.castSucc hndvd']
                  · simp [hc]
                rw [hzero_outside]
                let g : Fin (π ++ τ₀).length → Fin τ.length := fun s' =>
                  if h : s'.val - π.length < τ.length then ⟨s'.val - π.length, h⟩ else t
                let filt := Finset.univ.filter (fun s' : Fin (π ++ τ₀).length =>
                    π.length ≤ s'.val ∧ s'.val - π.length < τ.length ∧
                      s'.val - π.length < Dtop ∧ spec₀.duration k ∣ s'.val)
                have hginj : ∀ a ∈ filt, ∀ b ∈ filt, g a = g b → a = b := by
                  intro a ha b hb hab
                  have ha' : π.length ≤ a.val ∧ a.val - π.length < τ.length ∧
                      a.val - π.length < Dtop ∧ spec₀.duration k ∣ a.val := by
                    simpa [filt] using ha
                  have hb' : π.length ≤ b.val ∧ b.val - π.length < τ.length ∧
                      b.val - π.length < Dtop ∧ spec₀.duration k ∣ b.val := by
                    simpa [filt] using hb
                  have hval := congr_arg Fin.val hab
                  simp only [g, ha'.2.1, hb'.2.1, ↓reduceDIte] at hval
                  exact Fin.ext (by omega)
                let term : Fin τ.length → ℝ := fun s =>
                  if covers spec₀.toPermitSpec k s.val t.val then
                    if hs : s.val < Dtop then
                      if spec₀.duration k ∣ s.val then
                        alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                          rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                          k.castSucc
                      else 0
                    else 0
                  else 0
                calc
                  (∑ s' ∈ filt,
                      if covers spec.toPermitSpec k.castSucc s'.val t'.val then
                        alg.sol (π ++ τ₀) s' k.castSucc else 0)
                    = ∑ s' ∈ filt, term (g s') := by
                          refine Finset.sum_congr rfl fun s' hs' => ?_
                          have hsp : π.length ≤ s'.val ∧ s'.val - π.length < τ.length ∧
                              s'.val - π.length < Dtop ∧ spec₀.duration k ∣ s'.val := by
                            simpa [filt] using hs'
                          have hgval : (g s').val = s'.val - π.length := by
                            simp only [g, hsp.2.1, ↓reduceDIte]
                          have hdvd_sub : spec₀.duration k ∣ s'.val - π.length :=
                            (Nat.dvd_sub_iff_left hsp.1 hk_dvd_pi).mpr hsp.2.2.2
                          have hcov_iff : covers spec.toPermitSpec k.castSucc s'.val t'.val ↔
                              covers spec₀.toPermitSpec k (g s').val t.val := by
                            rw [covers_iff, covers_iff, hk_dur, hgval]
                            dsimp only [t']; omega
                          dsimp only [term]
                          simp only [hcov_iff, hgval, hsp.2.2.1, hdvd_sub, ↓reduceDIte, ↓reduceIte]
                          split_ifs
                          · exact alg_sol_congr alg.toFracOnlineAlg rfl s'.isLt _ (by omega) rfl
                          · rfl
                  _ = ∑ s ∈ filt.image g, term s := (Finset.sum_image (f := term) hginj).symm
                  _ ≤ ∑ s : Fin τ.length, term s := Finset.sum_le_univ_sum_of_nonneg fun s => by
                        dsimp only [term]
                        split_ifs
                        · exact hfeas_alg.1 _ _
                        · exact le_rfl
                        · exact le_rfl
                        · exact le_rfl
              refine le_trans hstep_sum (Finset.sum_le_sum fun s _ => ?_)
              dsimp only [subSol]
              by_cases hcov : covers spec₀.toPermitSpec k s.val t.val
              · simp only [hcov, ↓reduceIte]
                by_cases hs : s.val < Dtop
                · by_cases hdvd : spec₀.duration k ∣ s.val
                  · simp only [hs, hdvd, ↓reduceDIte, ↓reduceIte, hd_eq]
                    have hle := le_max_left
                      (alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                        rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                        ⟨k.val, by omega⟩ / (1 - xK τ))
                      (if 1 - η ≤ xK τ then 1 else 0)
                    have hcancel : (1 - xK τ) *
                        (alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                          rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                          ⟨k.val, by omega⟩ / (1 - xK τ)) =
                        alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                          rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                          k.castSucc := by
                      rw [mul_div_cancel₀ _ (ne_of_gt hd_pos)]; rfl
                    nlinarith
                  · simp [hs, hdvd]
                · simp only [hs, ↓reduceDIte]
                  exact mul_nonneg (le_of_lt hd_pos) (by split_ifs <;> norm_num)
              · simp [hcov]
            have hge1 : 1 - xK τ ≤ (1 - xK τ) * dayCoverage spec₀.toPermitSpec subSol t :=
              le_trans hrem_ge hmul_le
            change 1 ≤ dayCoverage spec₀.toPermitSpec subSol t
            nlinarith
        · -- `Dtop ≤ t.val`: fallback `1` at `s₀ = (t.val / D_0) * D_0 ≥ Dtop`
          let k₀ : Fin K := ⟨0, hK⟩
          let s₀ : Fin τ.length := ⟨(t.val / spec₀.duration k₀) * spec₀.duration k₀,
            lt_of_le_of_lt (Nat.div_mul_le_self _ _) t.isLt⟩
          have hdvd_d0 : spec₀.duration k₀ ∣ Dtop :=
            spec₀.duration_dvd_of_le (Nat.zero_le _)
          have hs₀_ge : Dtop ≤ s₀.val := by
            obtain ⟨q, hq⟩ := hdvd_d0
            have hpos := spec₀.duration_pos k₀
            have hle : q ≤ t.val / spec₀.duration k₀ := by
              rw [Nat.le_div_iff_mul_le hpos]
              have : Dtop ≤ t.val := not_lt.mp ht_lt
              linarith [mul_comm q (spec₀.duration k₀)]
            dsimp only [s₀]
            calc Dtop = q * spec₀.duration k₀ := by rw [hq, mul_comm]
              _ ≤ (t.val / spec₀.duration k₀) * spec₀.duration k₀ := Nat.mul_le_mul_right _ hle
          have hs₀_notlt : ¬ s₀.val < Dtop := not_lt.mpr hs₀_ge
          have hdvd₀ : spec₀.duration k₀ ∣ s₀.val := Nat.dvd_mul_left _ _
          have hcov₀ : covers spec₀.toPermitSpec k₀ s₀.val t.val := by
            rw [covers_iff]
            have hpos := spec₀.duration_pos k₀
            have h1 := Nat.div_mul_le_self t.val (spec₀.duration k₀)
            have h2 := Nat.lt_div_mul_add hpos (a := t.val)
            dsimp only [s₀]; omega
          rw [dayCoverage_eq]
          refine le_trans ?_ (Finset.single_le_sum
            (fun k _ => permitCoverage_nonneg _ hnn k t) (Finset.mem_univ k₀))
          rw [permitCoverage_eq]
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun s : Fin τ.length =>
              if covers spec₀.toPermitSpec k₀ s.val t.val then
                (if hs : s.val < Dtop then
                  if spec₀.duration k₀ ∣ s.val then
                    max (alg.sol (π ++ τ₀) ⟨π.length + s.val, by
                      rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                      ⟨k₀.val, by omega⟩ / max (1 - xK τ) η)
                      (if 1 - η ≤ xK τ then 1 else 0)
                  else 0
                else if spec₀.duration k₀ ∣ s.val then 1 else 0)
              else 0)
            (fun s _ => by
              by_cases hc : covers spec₀.toPermitSpec k₀ s.val t.val
              · simp only [hc, ↓reduceIte]; exact hnn s k₀
              · simp only [hc, ↓reduceIte]; exact le_rfl)
            (Finset.mem_univ s₀))
          simp only [hcov₀, hs₀_notlt, hdvd₀, ↓reduceIte, ↓reduceDIte, le_rfl]
    monotone := by
      intro τ₁ τ₂ s k
      dsimp only
      by_cases hs : s.val < Dtop
      · by_cases hdvd : spec₀.duration k ∣ s.val
        · simp only [hs, hdvd, ↓reduceDIte, ↓reduceIte]
          -- `(τ₁ ++ τ₂).take Dtop = τ₁.take Dtop ++ suffix`
          have hpref : ∃ suf : List Bool, (τ₁ ++ τ₂).take Dtop = τ₁.take Dtop ++ suf := by
            by_cases hle : Dtop ≤ τ₁.length
            · refine ⟨[], ?_⟩
              rw [List.take_append_of_le_length hle, List.append_nil]
            · refine ⟨τ₂.take (Dtop - τ₁.length), ?_⟩
              rw [List.take_append, List.take_of_length_le (by omega)]
          rcases hpref with ⟨suf, hsuf⟩
          have hxK_mono : xK τ₁ ≤ xK (τ₁ ++ τ₂) := by
            dsimp only [xK]
            have hlen1 : 0 < (π ++ τ₁.take Dtop).length := by
              rw [List.length_append, List.length_take]; have := s.isLt; omega
            have hlen2 : 0 < (π ++ (τ₁ ++ τ₂).take Dtop).length := by
              rw [List.length_append, List.length_take, List.length_append]; have := s.isLt; omega
            simp only [hlen1, hlen2, ↓reduceDIte]
            have h1 := alg.monotone (π ++ τ₁.take Dtop) suf ⟨0, hlen1⟩ ⟨K, by omega⟩
            have heq : (π ++ τ₁.take Dtop) ++ suf = π ++ (τ₁ ++ τ₂).take Dtop := by
              rw [List.append_assoc, hsuf]
            exact le_trans h1 (le_of_eq (alg_sol_congr alg.toFracOnlineAlg heq _ hlen2 rfl rfl))
          have hval_mono :
              alg.sol (π ++ τ₁.take Dtop) ⟨π.length + s.val, by
                rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                ⟨k.val, by omega⟩ ≤
              alg.sol (π ++ (τ₁ ++ τ₂).take Dtop) ⟨π.length + s.val, by
                rw [List.length_append, List.length_take, List.length_append];
                have := s.isLt; omega⟩ ⟨k.val, by omega⟩ := by
            have h1 := alg.monotone (π ++ τ₁.take Dtop) suf
              ⟨π.length + s.val, by
                rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
              ⟨k.val, by omega⟩
            have heq : (π ++ τ₁.take Dtop) ++ suf = π ++ (τ₁ ++ τ₂).take Dtop := by
              rw [List.append_assoc, hsuf]
            exact le_trans h1 (le_of_eq (alg_sol_congr alg.toFracOnlineAlg heq _ _ rfl rfl))
          have hval_nn : 0 ≤ alg.sol (π ++ τ₁.take Dtop) ⟨π.length + s.val, by
              rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
              ⟨k.val, by omega⟩ :=
            ((isFracFeasible_iff _ _ _).mp (alg.feasible (π ++ τ₁.take Dtop))).1 _ _
          have hd_pos2 : 0 < max (1 - xK (τ₁ ++ τ₂)) η := lt_of_lt_of_le hη (le_max_right _ _)
          have hd_le : max (1 - xK (τ₁ ++ τ₂)) η ≤ max (1 - xK τ₁) η :=
            max_le_max_right η (by linarith)
          have hdiv_le :
              alg.sol (π ++ τ₁.take Dtop) ⟨π.length + s.val, by
                rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
                ⟨k.val, by omega⟩ / max (1 - xK τ₁) η ≤
              alg.sol (π ++ (τ₁ ++ τ₂).take Dtop) ⟨π.length + s.val, by
                rw [List.length_append, List.length_take, List.length_append];
                have := s.isLt; omega⟩ ⟨k.val, by omega⟩ / max (1 - xK (τ₁ ++ τ₂)) η :=
            div_le_div₀ (le_trans hval_nn hval_mono) hval_mono hd_pos2 hd_le
          have hind_le : (if 1 - η ≤ xK τ₁ then (1 : ℝ) else 0) ≤
              if 1 - η ≤ xK (τ₁ ++ τ₂) then 1 else 0 := by
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 (le_trans h1 hxK_mono)
            · norm_num
            · exact le_rfl
          exact max_le_max hdiv_le hind_le
        · simp [hs, hdvd]
      · simp [hs]
    laminar := by
      intro τ
      rw [isLaminarSolution_iff]
      intro s k hndvd
      split_ifs <;> simp }

private theorem scaledSubAlg_sol_of_lt {K : ℕ} (hK : 0 < K) (spec₀ : LaminarPermitSpec K)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (alg : LaminarFracOnlineAlg (extendLaminarSpec hK spec₀ N M hN hM))
    (π : List Bool) (hπ_dvd : spec₀.duration ⟨K - 1, by omega⟩ ∣ π.length)
    (hπ_lt : π.length + spec₀.duration ⟨K - 1, by omega⟩ ≤ M * spec₀.duration ⟨K - 1, by omega⟩)
    (η : ℝ) (hη : 0 < η) (τ : List Bool) (s : Fin τ.length) (k : Fin K)
    (hs : s.val < spec₀.duration ⟨K - 1, by omega⟩)
    (hpos : 0 < (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)).length)
    (hxK_lt : alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)) ⟨0, hpos⟩ ⟨K, by omega⟩ <
      1 - η) :
    (scaledSubAlg hK spec₀ hN hM alg π hπ_dvd hπ_lt η hη).sol τ s k =
      if spec₀.duration k ∣ s.val then
        alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩))
          ⟨π.length + s.val, by rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
          ⟨k.val, by omega⟩ /
          (1 - alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)) ⟨0, hpos⟩ ⟨K, by omega⟩)
      else 0 := by
  dsimp only [scaledSubAlg]
  simp only [hs, ↓reduceDIte, hpos]
  have hnot : ¬ 1 - η ≤
      alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)) ⟨0, hpos⟩ ⟨K, by omega⟩ :=
    not_le.mpr hxK_lt
  have hmax : max (1 - alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)) ⟨0, hpos⟩
      ⟨K, by omega⟩) η =
      1 - alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)) ⟨0, hpos⟩ ⟨K, by omega⟩ :=
    max_eq_left (by linarith)
  simp only [hnot, ↓reduceIte, hmax]
  by_cases hdvd : spec₀.duration k ∣ s.val
  · simp only [hdvd, ↓reduceIte]
    have hnn : 0 ≤ alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩))
        ⟨π.length + s.val, by rw [List.length_append, List.length_take]; have := s.isLt; omega⟩
        ⟨k.val, by omega⟩ /
        (1 - alg.sol (π ++ τ.take (spec₀.duration ⟨K - 1, by omega⟩)) ⟨0, hpos⟩ ⟨K, by omega⟩) :=
      div_nonneg (((isFracFeasible_iff _ _ _).mp (alg.feasible _)).1 _ _) (by linarith)
    exact max_eq_left hnn
  · simp only [hdvd, ↓reduceIte]

private theorem optLaminarInt_extend_le {K : ℕ} (hK : 0 < K) (spec₀ : LaminarPermitSpec K)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (τ : List Bool) :
    optLaminarInt (extendLaminarSpec hK spec₀ N M hN hM).toPermitSpec τ ≤
      optLaminarInt spec₀.toPermitSpec τ := by
  let spec := extendLaminarSpec hK spec₀ N M hN hM
  refine le_optLaminarInt_of_forall hK spec₀.toPermitSpec fun x hx => ?_
  have hx_rf := (isLaminarFracFeasible_iff _ _ _).mp
    ((isLaminarFracFeasible_intToReal_iff spec₀.toPermitSpec τ x).mpr hx)
  have hx_lam : ∀ (t : Fin τ.length) (k : Fin K), ¬ spec₀.duration k ∣ t.val → x t k = 0 := by
    have hlr := (isLaminarSolution_iff _ _).mp hx_rf.2
    intro t k hnd
    have h0 := hlr t k hnd
    rw [intToReal_apply] at h0
    exact_mod_cast h0
  have hx_feas := (isIntegralFeasible_iff _ _ _).mp
    ((isLaminarIntegralFeasible_iff _ _ _).mp hx).1
  let x' : Fin τ.length → Fin (K + 1) → ℕ := fun t k =>
    if hk : k.val < K then x t ⟨k.val, hk⟩ else 0
  have hx'_int : IsIntegralFeasible spec.toPermitSpec τ x' := by
    rw [isIntegralFeasible_iff]
    intro t ht
    rcases hx_feas t ht with ⟨k, s, hcov, hpos⟩
    refine ⟨k.castSucc, s, ?_, by simp [x', k.isLt, hpos]⟩
    rw [covers_iff] at hcov ⊢
    have hkdur : spec.duration k.castSucc = spec₀.duration k := by
      simp [spec, extendLaminarSpec, k.isLt]
    rw [hkdur]; exact hcov
  have hx'_feas : IsLaminarIntegralFeasible spec.toPermitSpec τ x' := by
    rw [← isLaminarFracFeasible_intToReal_iff, isLaminarFracFeasible_iff]
    refine ⟨(isFracFeasible_intToReal_iff spec.toPermitSpec τ x').mpr hx'_int, ?_⟩
    rw [isLaminarSolution_iff]
    intro t k hnd
    rw [intToReal_apply]
    dsimp only [x']
    split_ifs with hk
    · have hkdur : spec.duration k = spec₀.duration ⟨k.val, hk⟩ := by
        simp [spec, extendLaminarSpec, hk]
      rw [hkdur] at hnd
      simp [hx_lam t ⟨k.val, hk⟩ hnd]
    · simp
  have hcost_eq : integralCost spec.toPermitSpec x' = integralCost spec₀.toPermitSpec x := by
    rw [integralCost_eq, integralCost_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlast0 : spec.cost (Fin.last K) * (x' t (Fin.last K) : ℝ) = 0 := by simp [x']
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkc : spec.cost k.castSucc = spec₀.cost k := by
      simp [spec, extendLaminarSpec, k.isLt]
    simp [x', k.isLt, hkc]
  rw [← hcost_eq]
  exact optLaminarInt_le_of_feasible spec.toPermitSpec hx'_feas

/-- Build the `M`-block adversarial prefix sequence `pref`, top-permit mass sequence `z`, and
normalized block optima `Δ` for an algorithm `alg` on `extendLaminarSpec`. -/
private theorem laminar_block_sequence {K : ℕ} (hKpos : 0 < K) (spec₀ : LaminarPermitSpec K)
    {c₀ S' : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : ∀ k : Fin K, c₀ ≤ spec₀.cost k) (hS'_pos : 0 < S')
    (hIH : ∀ alg : LaminarFracOnlineAlg spec₀, ∃ σ : List Bool,
      σ.length = spec₀.duration ⟨K - 1, by omega⟩ ∧
      c₀ ≤ optLaminarInt spec₀.toPermitSpec σ ∧
      S' * optLaminarInt spec₀.toPermitSpec σ < alg.cost σ)
    {N M : ℕ} (hN_pos : 0 < N) (hM_pos : 0 < M)
    (alg : LaminarFracOnlineAlg (extendLaminarSpec hKpos spec₀ N M hN_pos hM_pos)) :
    let spec := extendLaminarSpec hKpos spec₀ N M hN_pos hM_pos
    let Dtop := spec₀.duration ⟨K - 1, by omega⟩
    let CK := (N : ℝ) * spec₀.cost ⟨K - 1, by omega⟩
    let η : ℝ := 1 / (2 * (M : ℝ))
    ∃ (pref : ℕ → List Bool) (z Δ : Fin M → ℝ),
      (∀ m : ℕ, m ≤ M → (pref m).length = m * Dtop) ∧
      (∀ i : Fin M, 0 < Δ i) ∧
      (∀ i : Fin M, c₀ / CK ≤ Δ i) ∧
      (∀ i : Fin M, Δ i ≤ 1 / (N : ℝ)) ∧
      (∀ i : Fin M, 0 ≤ z i) ∧
      (∀ i : Fin M, z i ≤ 1) ∧
      (∀ {i j : Fin M}, i.val ≤ j.val → z i ≤ z j) ∧
      (∀ (m : ℕ), 1 ≤ m → m ≤ M → c₀ ≤ optLaminarInt spec.toPermitSpec (pref m)) ∧
      (∀ (m : ℕ) (hm : m ≤ M),
        optLaminarInt spec.toPermitSpec (pref m) ≤
          CK * ∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) ∧
      (∀ (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M),
        z ⟨m - 1, by omega⟩ +
          S' * (∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ *
            (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩)) -
          η * S' * (∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) ≤
        alg.cost (pref m) / CK) := by
  dsimp only
  let spec := extendLaminarSpec hKpos spec₀ N M hN_pos hM_pos
  set Dtop : ℕ := spec₀.duration ⟨K - 1, by omega⟩
  set Ctop : ℝ := spec₀.cost ⟨K - 1, by omega⟩
  have hDtop_pos : 0 < Dtop := spec₀.duration_pos ⟨K - 1, by omega⟩
  have hCtop_pos : 0 < Ctop := spec₀.cost_pos ⟨K - 1, by omega⟩
  have hc₀_le_Ctop : c₀ ≤ Ctop := hc₀_le ⟨K - 1, by omega⟩
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set CK : ℝ := (N : ℝ) * Ctop
  have hCK_pos : 0 < CK := mul_pos hN_real_pos hCtop_pos
  have hCK_eq : spec.cost (Fin.last K) = CK := by simp [spec, extendLaminarSpec, CK, Ctop]
  set η : ℝ := 1 / (2 * (M : ℝ))
  have hη_pos : 0 < η := by positivity
  have hc₀_le_spec : ∀ k : Fin (K + 1), c₀ ≤ spec.cost k := by
    intro k
    dsimp only [spec, extendLaminarSpec]
    split_ifs with hk
    · exact hc₀_le ⟨k.val, hk⟩
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
  have hblock_step : ∀ (m : ℕ) (π : List Bool) (hm : m < M) (hlen : π.length = m * Dtop),
      ∃ τ : List Bool, τ.length = Dtop ∧
        c₀ ≤ optLaminarInt spec₀.toPermitSpec τ ∧
        optLaminarInt spec₀.toPermitSpec τ ≤ Ctop ∧
        S' * optLaminarInt spec₀.toPermitSpec τ <
          (scaledSubAlg hKpos spec₀ hN_pos hM_pos alg π
            (by rw [hlen]; exact dvd_mul_left Dtop m)
            (by rw [hlen]
                calc m * Dtop + Dtop = (m + 1) * Dtop := by ring
                  _ ≤ M * Dtop := Nat.mul_le_mul_right Dtop (by omega))
            η hη_pos).cost τ := by
    intro m π hm hlen
    let sub := scaledSubAlg hKpos spec₀ hN_pos hM_pos alg π
      (by rw [hlen]; exact dvd_mul_left Dtop m)
      (by rw [hlen]
          calc m * Dtop + Dtop = (m + 1) * Dtop := by ring
            _ ≤ M * Dtop := Nat.mul_le_mul_right Dtop (by omega))
      η hη_pos
    rcases hIH sub with ⟨τ, hτ_len, hτ_opt, hτ_beat⟩
    have hopt_le_Ctop : optLaminarInt spec₀.toPermitSpec τ ≤ Ctop :=
      optLaminarInt_le_single_permit spec₀.toPermitSpec τ ⟨K - 1, by omega⟩ (le_of_eq hτ_len)
    exact ⟨τ, hτ_len, hτ_opt, hopt_le_Ctop, hτ_beat⟩
  let nextBlk : List Bool → List Bool := fun π =>
    if h : ∃ m : ℕ, m < M ∧ π.length = m * Dtop then
      Classical.choose (hblock_step h.choose π h.choose_spec.1 h.choose_spec.2)
    else []
  let pref : ℕ → List Bool := fun m => Nat.rec [] (fun _ p => p ++ nextBlk p) m
  have hpref_len : ∀ m : ℕ, m ≤ M → (pref m).length = m * Dtop := by
    intro m
    induction m with
    | zero => intro _; simp [pref]
    | succ m ihm =>
      intro hm
      have ih1 := ihm (by omega)
      have hex : ∃ k : ℕ, k < M ∧ (pref m).length = k * Dtop := ⟨m, by omega, ih1⟩
      have hstep_len : (nextBlk (pref m)).length = Dtop := by
        dsimp only [nextBlk]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact (Classical.choose_spec
          (hblock_step hex.choose (pref m) hex.choose_spec.1 hex.choose_spec.2)).1
      change (pref m ++ nextBlk (pref m)).length = (m + 1) * Dtop
      rw [List.length_append, ih1, hstep_len]
      ring
  let blk : Fin M → List Bool := fun i => nextBlk (pref i.val)
  have hblk_props : ∀ i : Fin M,
      (blk i).length = Dtop ∧
      c₀ ≤ optLaminarInt spec₀.toPermitSpec (blk i) ∧
      optLaminarInt spec₀.toPermitSpec (blk i) ≤ Ctop ∧
      S' * optLaminarInt spec₀.toPermitSpec (blk i) <
        (scaledSubAlg hKpos spec₀ hN_pos hM_pos alg (pref i.val)
          (by rw [hpref_len i.val (le_of_lt i.isLt)]; exact dvd_mul_left Dtop i.val)
          (by rw [hpref_len i.val (le_of_lt i.isLt)]
              calc i.val * Dtop + Dtop = (i.val + 1) * Dtop := by ring
                _ ≤ M * Dtop := Nat.mul_le_mul_right Dtop i.isLt)
          η hη_pos).cost (blk i) := by
    intro i
    have hex : ∃ m : ℕ, m < M ∧ (pref i.val).length = m * Dtop :=
      ⟨i.val, i.isLt, hpref_len i.val (le_of_lt i.isLt)⟩
    have hchoose := Classical.choose_spec
      (hblock_step hex.choose (pref i.val) hex.choose_spec.1 hex.choose_spec.2)
    have hbe : blk i = Classical.choose
        (hblock_step hex.choose (pref i.val) hex.choose_spec.1 hex.choose_spec.2) := by
      dsimp only [blk, nextBlk]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hbe]
    exact hchoose
  have hpref_pos : ∀ (m : ℕ), 1 ≤ m → m ≤ M → 0 < (pref m).length := fun m hm1 hmM => by
    rw [hpref_len m hmM]; exact Nat.mul_pos (by omega) hDtop_pos
  let xK_at : (m : ℕ) → 1 ≤ m → m ≤ M → ℝ := fun m hm1 hmM =>
    alg.sol (pref m) ⟨0, hpref_pos m hm1 hmM⟩ (Fin.last K)
  let z : Fin M → ℝ := fun i => min (xK_at (i.val + 1) (by omega) i.isLt) 1
  let Δ : Fin M → ℝ := fun i => optLaminarInt spec₀.toPermitSpec (blk i) / CK
  let blkCost : Fin M → ℝ := fun i =>
    ∑ s : Fin Dtop, ∑ k : Fin K,
      spec₀.cost k * alg.sol (pref (i.val + 1))
        ⟨i.val * Dtop + s.val, by
          rw [hpref_len (i.val + 1) i.isLt]
          have := s.isLt
          calc i.val * Dtop + s.val < i.val * Dtop + Dtop := by omega
            _ = (i.val + 1) * Dtop := by ring⟩ k.castSucc
  have hΔ_pos : ∀ i : Fin M, 0 < Δ i := fun i =>
    div_pos (lt_of_lt_of_le hc₀_pos (hblk_props i).2.1) hCK_pos
  have hΔ_ge : ∀ i : Fin M, c₀ / CK ≤ Δ i := fun i =>
    div_le_div_of_nonneg_right (hblk_props i).2.1 (le_of_lt hCK_pos)
  have hΔ_le : ∀ i : Fin M, Δ i ≤ 1 / (N : ℝ) := fun i => by
    dsimp only [Δ]
    rw [div_le_div_iff₀ hCK_pos hN_real_pos]
    have := (hblk_props i).2.2.1
    dsimp only [CK]; nlinarith
  have hz_le1 : ∀ i : Fin M, z i ≤ 1 := fun i => min_le_right _ _
  have hz_nn : ∀ i : Fin M, 0 ≤ z i := fun i =>
    le_min (((isFracFeasible_iff _ _ _).mp (alg.feasible _)).1 _ _) zero_le_one
  have hpref_append : ∀ {a b : ℕ}, a ≤ b → ∃ suf : List Bool, pref b = pref a ++ suf := by
    intro a b hab
    induction hab with
    | refl => exact ⟨[], by simp⟩
    | @step b _ ih' =>
      rcases ih' with ⟨suf, hsuf⟩
      exact ⟨suf ++ nextBlk (pref b), by
        change pref b ++ nextBlk (pref b) = _; rw [hsuf, List.append_assoc]⟩
  have hz_mono : ∀ {i j : Fin M}, i.val ≤ j.val → z i ≤ z j := by
    intro i j hij
    refine min_le_min_right 1 ?_
    dsimp only [xK_at]
    rcases hpref_append (Nat.add_le_add_right hij 1) with ⟨suf, hsuf⟩
    have h1 := alg.monotone (pref (i.val + 1)) suf ⟨0, hpref_pos _ (by omega) i.isLt⟩
      (Fin.last K)
    exact le_trans h1 (le_of_eq (alg_sol_congr alg.toFracOnlineAlg hsuf.symm _ _ rfl rfl))
  have hblk_lb : ∀ i : Fin M,
      S' * optLaminarInt spec₀.toPermitSpec (blk i) * (1 - z i) -
        η * S' * optLaminarInt spec₀.toPermitSpec (blk i) ≤ blkCost i := by
    intro i
    have hopt_nn : 0 ≤ optLaminarInt spec₀.toPermitSpec (blk i) :=
      le_trans (le_of_lt hc₀_pos) (hblk_props i).2.1
    have hblkCost_nn : 0 ≤ blkCost i := Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (spec₀.cost_pos k))
        (((isFracFeasible_iff _ _ _).mp (alg.feasible _)).1 _ _)
    by_cases hbig : 1 - η ≤ xK_at (i.val + 1) (by omega) i.isLt
    · have h1 : 1 - z i ≤ η := by
        have hz_ge : 1 - η ≤ z i := le_min hbig (by linarith)
        linarith
      have h2 : S' * optLaminarInt spec₀.toPermitSpec (blk i) * (1 - z i) ≤
          η * S' * optLaminarInt spec₀.toPermitSpec (blk i) := by
        have hprod_nn : 0 ≤ S' * optLaminarInt spec₀.toPermitSpec (blk i) :=
          mul_nonneg (le_of_lt hS'_pos) hopt_nn
        nlinarith
      linarith
    · have hlt_eta : xK_at (i.val + 1) (by omega) i.isLt < 1 - η := not_le.mp hbig
      have hz_eq : z i = xK_at (i.val + 1) (by omega) i.isLt :=
        min_eq_left (by linarith)
      have hd_pos : 0 < 1 - z i := by linarith
      have hbeat := (hblk_props i).2.2.2
      have hsub_cost_eq :
          (scaledSubAlg hKpos spec₀ hN_pos hM_pos alg (pref i.val)
            (by rw [hpref_len i.val (le_of_lt i.isLt)]; exact dvd_mul_left Dtop i.val)
            (by rw [hpref_len i.val (le_of_lt i.isLt)]
                calc i.val * Dtop + Dtop = (i.val + 1) * Dtop := by ring
                  _ ≤ M * Dtop := Nat.mul_le_mul_right Dtop i.isLt)
            η hη_pos).cost (blk i) = blkCost i / (1 - z i) := by
        rw [FracOnlineAlg.cost_eq, fracCost_eq]
        have hblen : (blk i).length = Dtop := (hblk_props i).1
        have htake_eq : (blk i).take Dtop = blk i := List.take_of_length_le (le_of_eq hblen)
        have happ_eq : pref i.val ++ (blk i).take Dtop = pref (i.val + 1) :=
          congr_arg (pref i.val ++ ·) htake_eq
        have hpos_app : 0 < (pref i.val ++ (blk i).take Dtop).length := by
          rw [happ_eq]; exact hpref_pos _ (by omega) i.isLt
        have hxK_eq : alg.sol (pref i.val ++ (blk i).take Dtop) ⟨0, hpos_app⟩
            ⟨K, by omega⟩ = z i := by
          rw [hz_eq]
          exact alg_sol_congr alg.toFracOnlineAlg happ_eq hpos_app _ rfl (Fin.ext rfl)
        have hreidx :
            (∑ s : Fin (blk i).length, ∑ k : Fin K, spec₀.cost k *
              (scaledSubAlg hKpos spec₀ hN_pos hM_pos alg (pref i.val)
                (by rw [hpref_len i.val (le_of_lt i.isLt)]; exact dvd_mul_left Dtop i.val)
                (by rw [hpref_len i.val (le_of_lt i.isLt)]
                    calc i.val * Dtop + Dtop = (i.val + 1) * Dtop := by ring
                      _ ≤ M * Dtop := Nat.mul_le_mul_right Dtop i.isLt)
                η hη_pos).sol (blk i) s k) =
            ∑ s : Fin Dtop, ∑ k : Fin K,
              spec₀.cost k * (alg.sol (pref (i.val + 1))
                ⟨i.val * Dtop + s.val, by
                  rw [hpref_len (i.val + 1) i.isLt]; have := s.isLt
                  calc i.val * Dtop + s.val < i.val * Dtop + Dtop := by omega
                    _ = (i.val + 1) * Dtop := by ring⟩ k.castSucc / (1 - z i)) := by
          refine Fintype.sum_equiv (finCongr hblen) _ _ fun s => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hs_lt : s.val < Dtop := by rw [← hblen]; exact s.isLt
          have hsol_eval := scaledSubAlg_sol_of_lt hKpos spec₀ hN_pos hM_pos alg (pref i.val)
            (by rw [hpref_len i.val (le_of_lt i.isLt)]; exact dvd_mul_left Dtop i.val)
            (by rw [hpref_len i.val (le_of_lt i.isLt)]
                calc i.val * Dtop + Dtop = (i.val + 1) * Dtop := by ring
                  _ ≤ M * Dtop := Nat.mul_le_mul_right Dtop i.isLt)
            η hη_pos (blk i) s k hs_lt hpos_app (by rw [hxK_eq, hz_eq]; exact hlt_eta)
          rw [hsol_eval, hxK_eq]
          by_cases hdvd : spec₀.duration k ∣ s.val
          · simp only [hdvd, ↓reduceIte]
            exact congr_arg (· / (1 - z i))
              (alg_sol_congr alg.toFracOnlineAlg happ_eq _ _
                (by rw [hpref_len i.val (le_of_lt i.isLt)]; rfl) (Fin.ext rfl))
          · simp only [hdvd, ↓reduceIte]
            have hndvd' : ¬ spec.duration k.castSucc ∣ (i.val * Dtop + s.val) := by
              have hkd : spec.duration k.castSucc = spec₀.duration k := by
                simp [spec, extendLaminarSpec, k.isLt]
              rw [hkd]
              have hdvd_left : spec₀.duration k ∣ i.val * Dtop :=
                dvd_mul_of_dvd_right (spec₀.duration_dvd_of_le
                  (show k.val ≤ (⟨K - 1, by omega⟩ : Fin K).val by dsimp; omega)) _
              intro hsum_dvd
              exact hdvd ((Nat.dvd_add_right hdvd_left).mp hsum_dvd)
            have hlam0 := (isLaminarSolution_iff _ _).mp (alg.laminar (pref (i.val + 1)))
              ⟨i.val * Dtop + s.val, by
                rw [hpref_len (i.val + 1) i.isLt]; have := s.isLt
                calc i.val * Dtop + s.val < i.val * Dtop + Dtop := by omega
                  _ = (i.val + 1) * Dtop := by ring⟩ k.castSucc hndvd'
            change 0 = alg.sol (pref (i.val + 1)) ⟨i.val * Dtop + s.val, _⟩ k.castSucc / (1 - z i)
            rw [hlam0, zero_div]
        rw [hreidx]
        dsimp only [blkCost]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub_cost_eq] at hbeat
      have hmul := (lt_div_iff₀ hd_pos).mp hbeat
      have hpen_nn : 0 ≤ η * S' * optLaminarInt spec₀.toPermitSpec (blk i) := by positivity
      linarith
  have hcum_cost : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M),
      CK * z ⟨m - 1, by omega⟩ +
        (∑ i : Fin m, blkCost ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) ≤ alg.cost (pref m) := by
    intro m hm1 hmM
    have hfeas_m := (isFracFeasible_iff _ _ _).mp (alg.feasible (pref m))
    rw [FracOnlineAlg.cost_eq, fracCost_eq]
    have hsplit_K :
        (∑ t : Fin (pref m).length, ∑ k : Fin (K + 1), spec.cost k * alg.sol (pref m) t k) =
        (∑ t : Fin (pref m).length, ∑ k : Fin K,
          spec₀.cost k * alg.sol (pref m) t k.castSucc) +
        (∑ t : Fin (pref m).length, CK * alg.sol (pref m) t (Fin.last K)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.sum_univ_castSucc, hCK_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : spec.cost k.castSucc = spec₀.cost k := by
        simp [spec, extendLaminarSpec, k.isLt]
      rw [hk]
    rw [hsplit_K]
    have htop_le : CK * z ⟨m - 1, by omega⟩ ≤
        ∑ t : Fin (pref m).length, CK * alg.sol (pref m) t (Fin.last K) := by
      let t0 : Fin (pref m).length := ⟨0, hpref_pos m hm1 hmM⟩
      have h1 : CK * z ⟨m - 1, by omega⟩ ≤ CK * alg.sol (pref m) t0 (Fin.last K) := by
        have hmeq : m - 1 + 1 = m := by omega
        have hzle : z ⟨m - 1, by omega⟩ ≤ alg.sol (pref m) t0 (Fin.last K) := by
          have hmin : z ⟨m - 1, by omega⟩ ≤ xK_at (m - 1 + 1) (by omega) (by omega) :=
            min_le_left _ _
          have hxkeq : xK_at (m - 1 + 1) (by omega) (by omega) =
              alg.sol (pref m) t0 (Fin.last K) :=
            alg_sol_congr alg.toFracOnlineAlg (congr_arg pref hmeq) _ _ rfl rfl
          linarith
        exact mul_le_mul_of_nonneg_left hzle (le_of_lt hCK_pos)
      exact le_trans h1 (Finset.single_le_sum
        (fun t _ => mul_nonneg (le_of_lt hCK_pos) (hfeas_m.1 t _)) (Finset.mem_univ t0))
    have hlow_le : (∑ i : Fin m, blkCost ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) ≤
        ∑ t : Fin (pref m).length, ∑ k : Fin K,
          spec₀.cost k * alg.sol (pref m) t k.castSucc := by
      have hmlen : (pref m).length = m * Dtop := hpref_len m hmM
      have hreidx :
          (∑ t : Fin (pref m).length, ∑ k : Fin K,
            spec₀.cost k * alg.sol (pref m) t k.castSucc) =
          ∑ i : Fin m, ∑ s : Fin Dtop, ∑ k : Fin K,
            spec₀.cost k * alg.sol (pref m)
              ⟨i.val * Dtop + s.val, by
                rw [hmlen]; have := i.isLt; have := s.isLt
                calc i.val * Dtop + s.val < i.val * Dtop + Dtop := by omega
                  _ = (i.val + 1) * Dtop := by ring
                  _ ≤ m * Dtop := Nat.mul_le_mul_right Dtop (by omega)⟩ k.castSucc := by
        symm
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (finProdFinEquiv.trans (finCongr hmlen.symm)) _ _ fun p => ?_
        refine Finset.sum_congr rfl fun k _ => congr_arg (spec₀.cost k * ·) ?_
        exact alg_sol_congr alg.toFracOnlineAlg rfl _ _
          (by simp [finProdFinEquiv]; ring) rfl
      rw [hreidx]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (spec₀.cost_pos k))
      rcases hpref_append (show i.val + 1 ≤ m by omega) with ⟨suf, hsuf⟩
      have hmono := alg.monotone (pref (i.val + 1)) suf
        ⟨i.val * Dtop + s.val, by
          rw [hpref_len (i.val + 1) (by omega)]; have := s.isLt
          calc i.val * Dtop + s.val < i.val * Dtop + Dtop := by omega
            _ = (i.val + 1) * Dtop := by ring⟩ k.castSucc
      exact le_trans hmono (le_of_eq (alg_sol_congr alg.toFracOnlineAlg hsuf.symm _ _ rfl rfl))
    linarith
  have hopt₀_sum_le : ∀ (m : ℕ) (hmM : m ≤ M),
      optLaminarInt spec₀.toPermitSpec (pref m) ≤
        ∑ i : Fin m, optLaminarInt spec₀.toPermitSpec (blk ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      change optLaminarInt spec₀.toPermitSpec [] ≤ 0
      let x0 : Fin ([] : List Bool).length → Fin K → ℕ := fun t => Fin.elim0 t
      have hx : IsLaminarIntegralFeasible spec₀.toPermitSpec [] x0 := by
        rw [← isLaminarFracFeasible_intToReal_iff, isLaminarFracFeasible_iff]
        refine ⟨(isFracFeasible_intToReal_iff _ _ _).mpr ?_, ?_⟩
        · rw [isIntegralFeasible_iff]; intro t; exact Fin.elim0 t
        · rw [isLaminarSolution_iff]; intro t; exact Fin.elim0 t
      have hle := optLaminarInt_le_of_feasible spec₀.toPermitSpec hx
      have hc : integralCost spec₀.toPermitSpec x0 = 0 := by
        rw [integralCost_eq]; simp
      rw [hc] at hle
      exact hle
    | succ m ihm =>
      intro hmM
      have hm' : m < M := by omega
      have happ := optLaminarInt_append_le hKpos spec₀.toPermitSpec (pref m) (blk ⟨m, hm'⟩)
        (fun k => by
          rw [hpref_len m (by omega)]
          exact dvd_mul_of_dvd_right (spec₀.duration_dvd_of_le
            (show k.val ≤ (⟨K - 1, by omega⟩ : Fin K).val by dsimp; omega)) m)
      have ih' := ihm (by omega)
      change optLaminarInt spec₀.toPermitSpec (pref m ++ blk ⟨m, hm'⟩) ≤ _
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
  have hopt_sum_le : ∀ (m : ℕ) (hmM : m ≤ M),
      optLaminarInt spec.toPermitSpec (pref m) ≤
        CK * ∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ := by
    intro m hmM
    have h1 := le_trans (optLaminarInt_extend_le hKpos spec₀ hN_pos hM_pos (pref m))
      (hopt₀_sum_le m hmM)
    rw [Finset.mul_sum]
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    exact (mul_div_cancel₀ _ (ne_of_gt hCK_pos)).symm
  have hblk0_rainy : ∃ t : Fin (blk ⟨0, hM_pos⟩).length, (blk ⟨0, hM_pos⟩)[t] = true := by
    by_contra hno_rain
    push Not at hno_rain
    have hx0 : IsLaminarIntegralFeasible spec₀.toPermitSpec (blk ⟨0, hM_pos⟩)
        (fun _ _ => 0) := by
      rw [← isLaminarFracFeasible_intToReal_iff, isLaminarFracFeasible_iff]
      refine ⟨(isFracFeasible_intToReal_iff _ _ _).mpr ?_, ?_⟩
      · rw [isIntegralFeasible_iff]; intro t ht; exact absurd ht (hno_rain t)
      · rw [isLaminarSolution_iff]; intro _ _ _; simp [intToReal_apply]
    have hle := optLaminarInt_le_of_feasible spec₀.toPermitSpec hx0
    have hc0 : integralCost spec₀.toPermitSpec (fun (_ : Fin (blk ⟨0, hM_pos⟩).length)
        (_ : Fin K) => (0 : ℕ)) = 0 := by
      rw [integralCost_eq]; simp
    linarith [(hblk_props ⟨0, hM_pos⟩).2.1]
  have hopt_ge_c₀ : ∀ (m : ℕ), 1 ≤ m → m ≤ M →
      c₀ ≤ optLaminarInt spec.toPermitSpec (pref m) := by
    intro m hm1 hmM
    rcases hblk0_rainy with ⟨t₀, ht₀⟩
    rcases hpref_append hm1 with ⟨suf, hsuf⟩
    have hpref1 : pref 1 = blk ⟨0, hM_pos⟩ := by simp [pref, blk]
    rw [hpref1] at hsuf
    have ht₀_lt : t₀.val < (pref m).length := by
      rw [hsuf, List.length_append]; omega
    let t₁ : Fin (pref m).length := ⟨t₀.val, ht₀_lt⟩
    have ht₀_rain : (pref m)[t₁] = true := by
      have h1 : (pref m)[t₀.val]'ht₀_lt = (blk ⟨0, hM_pos⟩)[t₀.val]'t₀.isLt := by
        generalize hL : pref m = L at hsuf ht₀_lt ⊢
        subst hsuf
        exact List.getElem_append_left t₀.isLt
      have h2 : (blk ⟨0, hM_pos⟩)[t₀.val]'t₀.isLt = true := by
        simpa [Fin.getElem_fin] using ht₀
      change (pref m)[t₀.val]'ht₀_lt = true
      exact h1.trans h2
    have hle := le_optFrac_of_rainy (by omega) spec.toPermitSpec (σ := pref m)
      (t₀ := t₁) ht₀_rain (c := c₀) hc₀_le_spec
    exact le_trans hle (le_trans (optFrac_le_optInt (by omega) _ _)
      (optInt_le_optLaminarInt (by omega) _ _))
  have hstep_div : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M),
      z ⟨m - 1, by omega⟩ +
        S' * (∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ *
          (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩)) -
        η * S' * (∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) ≤
      alg.cost (pref m) / CK := by
    intro m hm1 hmM
    have hsum_blk :
        S' * CK * (∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ *
            (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩)) -
          η * S' * CK * (∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) ≤
          ∑ i : Fin m, blkCost ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlb := hblk_lb ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩
      have hΔmul : CK * Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ =
          optLaminarInt spec₀.toPermitSpec (blk ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) :=
        mul_div_cancel₀ _ (ne_of_gt hCK_pos)
      have heq1 : S' * CK * (Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ *
          (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩)) =
          S' * optLaminarInt spec₀.toPermitSpec (blk ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) *
            (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) := by
        calc S' * CK * (Δ _ * (1 - z _)) = S' * (CK * Δ _) * (1 - z _) := by ring
          _ = _ := by rw [hΔmul]
      have heq2 : η * S' * CK * Δ ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩ =
          η * S' * optLaminarInt spec₀.toPermitSpec (blk ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩) := by
        calc η * S' * CK * Δ _ = η * S' * (CK * Δ _) := by ring
          _ = _ := by rw [hΔmul]
      rw [heq1, heq2]; exact hlb
    have hcum := hcum_cost m hm1 hmM
    rw [le_div_iff₀ hCK_pos]
    linarith
  exact ⟨pref, z, Δ, hpref_len, hΔ_pos, hΔ_ge, hΔ_le, hz_nn, hz_le1, hz_mono,
    hopt_ge_c₀, hopt_sum_le, hstep_div⟩

/-- Inductive step (`K → K + 1`) for the laminar fractional lower bound against `optLaminarInt`. -/
private theorem laminar_inductive_step {K : ℕ} (hK1 : 1 ≤ K) {R : ℝ}
    (hR : R < lowerBoundSeq (K + 1))
    (ih : ∀ {S' : ℝ}, S' < lowerBoundSeq K →
      ∃ (spec : LaminarPermitSpec K) (cMin : ℝ), 0 < cMin ∧ (∀ k, cMin ≤ spec.cost k) ∧
        ∀ alg : LaminarFracOnlineAlg spec, ∃ σ : List Bool,
          σ.length = spec.duration ⟨K - 1, by omega⟩ ∧
          cMin ≤ optLaminarInt spec.toPermitSpec σ ∧
          S' * optLaminarInt spec.toPermitSpec σ < alg.cost σ) :
    ∃ (spec : LaminarPermitSpec (K + 1)) (cMin : ℝ), 0 < cMin ∧ (∀ k, cMin ≤ spec.cost k) ∧
      ∀ alg : LaminarFracOnlineAlg spec, ∃ σ : List Bool,
        σ.length = spec.duration ⟨K, by omega⟩ ∧
        cMin ≤ optLaminarInt spec.toPermitSpec σ ∧
        R * optLaminarInt spec.toPermitSpec σ < alg.cost σ := by
  have hKpos : 0 < K := by omega
  rw [lowerBoundSeq_succ hK1] at hR
  -- Pick `S' < lowerBoundSeq K` with `1/2 ≤ S'` and `R < S' + S' / (exp S' - 1)`
  have hSK_ge1 : 1 ≤ lowerBoundSeq K := one_le_lowerBoundSeq hK1
  let stepG : ℝ → ℝ := fun s => s + s / (Real.exp s - 1)
  have hcont_G : ContinuousAt stepG (lowerBoundSeq K) := by
    have hden : Real.exp (lowerBoundSeq K) - 1 ≠ 0 := by
      have := Real.add_one_lt_exp (by linarith : lowerBoundSeq K ≠ 0); linarith
    exact continuousAt_id.add
      (continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const) hden)
  have hR_lt_G : R < stepG (lowerBoundSeq K) := hR
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_G
    (stepG (lowerBoundSeq K) - R) (by linarith)
  set S' : ℝ := lowerBoundSeq K - min (r / 2) (1 / 2)
  have hS'_lt : S' < lowerBoundSeq K := by
    have : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr_pos) (by norm_num)
    dsimp only [S']; linarith
  have hS'_ge_half : (1 / 2 : ℝ) ≤ S' := by
    have : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    dsimp only [S']; linarith
  have hS'_pos : 0 < S' := by linarith
  have hR_lt_GS' : R < S' + S' / (Real.exp S' - 1) := by
    have hdist : dist S' (lowerBoundSeq K) < r := by
      rw [Real.dist_eq]
      have h1 : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr_pos) (by norm_num)
      have h2 : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
      have hsub : S' - lowerBoundSeq K = -min (r / 2) (1 / 2) := by dsimp only [S']; ring
      rw [hsub, abs_neg, abs_of_pos h1]
      linarith
    have hGdist := hr_ball hdist
    rw [Real.dist_eq] at hGdist
    have := abs_lt.mp hGdist
    dsimp only [stepG] at this hR_lt_G ⊢
    linarith
  obtain ⟨spec₀, c₀, hc₀_pos, hc₀_le, hIH⟩ := ih hS'_lt
  set Dtop : ℕ := spec₀.duration ⟨K - 1, by omega⟩
  set Ctop : ℝ := spec₀.cost ⟨K - 1, by omega⟩
  have hDtop_pos : 0 < Dtop := spec₀.duration_pos ⟨K - 1, by omega⟩
  have hCtop_pos : 0 < Ctop := spec₀.cost_pos ⟨K - 1, by omega⟩
  have hc₀_le_Ctop : c₀ ≤ Ctop := hc₀_le ⟨K - 1, by omega⟩
  set Rpos : ℝ := max R 0
  have hRpos_nn : 0 ≤ Rpos := le_max_right R 0
  have hR_le_Rpos : R ≤ Rpos := le_max_left R 0
  have hRpos_lt : Rpos < S' + S' / (Real.exp S' - 1) := by
    have hGS'_pos : 0 < S' + S' / (Real.exp S' - 1) := by
      have := Real.add_one_lt_exp (ne_of_gt hS'_pos)
      have : 0 < Real.exp S' - 1 := by linarith
      positivity
    exact max_lt hR_lt_GS' hGS'_pos
  set gap : ℝ := (S' + S' / (Real.exp S' - 1)) - Rpos
  have hgap_pos : 0 < gap := by linarith
  set R1 : ℝ := Rpos + S'
  have hR1_nn : 0 ≤ R1 := by positivity
  set Cbig : ℝ := 1 + S' + S' * Real.exp S' * (1 + 2 * R1 + 2 * ((1 + 2 * R1) * S' + R1)) +
    (Real.exp S' - 1 - S')
  have hexpS'_gt : 1 + S' < Real.exp S' := by linarith [Real.add_one_lt_exp (ne_of_gt hS'_pos)]
  have hCbig_pos : 0 < Cbig := by
    have h1 : 0 < Real.exp S' - 1 - S' := by linarith
    positivity
  set denom_fac : ℝ := (Real.exp S' - 1) / S'
  have hdenom_pos : 0 < denom_fac := div_pos (by linarith) hS'_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Cbig / (gap * denom_fac))
  set N : ℕ := max N0 2
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge : Cbig / (gap * denom_fac) < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 2)
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((N : ℝ) ^ 2 * Ctop * (Rpos + S' + 1) / (S' * c₀))
  set M : ℕ := max (max M0 N) 2
  have hM_pos : 0 < M := by omega
  have hM_ge_N : N ≤ M := le_trans (le_max_right M0 N) (le_max_left _ 2)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let spec := extendLaminarSpec hKpos spec₀ N M hN_pos hM_pos
  have hc₀_le_spec : ∀ k : Fin (K + 1), c₀ ≤ spec.cost k := by
    intro k
    dsimp only [spec, extendLaminarSpec]
    split_ifs with hk
    · exact hc₀_le ⟨k.val, hk⟩
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
  refine ⟨spec, c₀, hc₀_pos, hc₀_le_spec, fun alg => ?_⟩
  by_contra hno
  push Not at hno
  have hnot_def : ∀ σ : List Bool, σ.length = M * Dtop →
      c₀ ≤ optLaminarInt spec.toPermitSpec σ →
      alg.cost σ ≤ R * optLaminarInt spec.toPermitSpec σ := by
    intro σ hlen hopt
    have hdur_last : spec.duration ⟨K, by omega⟩ = M * Dtop := by
      simp [spec, extendLaminarSpec, Dtop]
    exact hno σ (by rw [hdur_last]; exact hlen) hopt
  have hnot_def_pref : ∀ σ : List Bool, σ.length ≤ M * Dtop →
      c₀ ≤ optLaminarInt spec.toPermitSpec σ →
      alg.cost σ ≤ R * optLaminarInt spec.toPermitSpec σ := by
    intro σ hle hopt
    set σ_pad := σ ++ List.replicate (M * Dtop - σ.length) false
    have hpad_len : σ_pad.length = M * Dtop := by simp [σ_pad]; omega
    have hopt_eq : optLaminarInt spec.toPermitSpec σ_pad = optLaminarInt spec.toPermitSpec σ :=
      optLaminarInt_append_replicate_false (by omega) spec.toPermitSpec σ _
    have hcost_mono : alg.cost σ ≤ alg.cost σ_pad := by
      rw [FracOnlineAlg.cost_eq, FracOnlineAlg.cost_eq, fracCost_eq, fracCost_eq]
      let f : Fin σ.length → Fin σ_pad.length :=
        fun t => ⟨t.val, by rw [hpad_len]; have := t.isLt; omega⟩
      have hinj : Function.Injective f := fun a b hab =>
        Fin.ext (by have := congr_arg Fin.val hab; dsimp only [f] at this; exact this)
      have h1 :
          (∑ t : Fin σ.length, ∑ k : Fin (K + 1), spec.cost k * alg.sol σ t k) ≤
          ∑ t : Fin σ.length, ∑ k : Fin (K + 1), spec.cost k * alg.sol σ_pad (f t) k := by
        refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (alg.monotone σ _ t k) (le_of_lt (spec.cost_pos k))
      refine le_trans h1 ?_
      rw [← Finset.sum_image (f := fun t : Fin σ_pad.length =>
        ∑ k : Fin (K + 1), spec.cost k * alg.sol σ_pad t k)
        (g := f) (fun a _ b _ hab => hinj hab)]
      refine Finset.sum_le_univ_sum_of_nonneg fun t => Finset.sum_nonneg fun k _ =>
        mul_nonneg (le_of_lt (spec.cost_pos k))
          (((isFracFeasible_iff _ _ _).mp (alg.feasible σ_pad)).1 t k)
    have hdef := hnot_def σ_pad hpad_len (by rwa [hopt_eq])
    rw [hopt_eq] at hdef
    exact le_trans hcost_mono hdef
  set CK : ℝ := (N : ℝ) * Ctop
  have hCK_pos : 0 < CK := mul_pos hN_real_pos hCtop_pos
  have hCK_eq : spec.cost (Fin.last K) = CK := by simp [spec, extendLaminarSpec, CK, Ctop]
  set η : ℝ := 1 / (2 * (M : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨pref, z, Δ, hpref_len, hΔ_pos, hΔ_ge, hΔ_le, hz_nn, hz_le1, hz_mono,
    hopt_ge_c₀, hopt_sum_le, hstep_div_raw⟩ :=
    laminar_block_sequence hKpos spec₀ hc₀_pos hc₀_le hS'_pos hIH hN_pos hM_pos alg
  let Y : ℕ → ℝ := fun m =>
    ∑ i : Fin m, if h : i.val < M then Δ ⟨i.val, h⟩ else 0
  let U : ℕ → ℝ := fun m =>
    ∑ i : Fin m, if h : i.val < M then Δ ⟨i.val, h⟩ * (1 - z ⟨i.val, h⟩) else 0
  have hY_eq : ∀ (m : ℕ) (hm : m ≤ M),
      Y m = ∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := fun m hm => by
    dsimp only [Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < M := lt_of_lt_of_le i.isLt hm
    simp only [hi, ↓reduceDIte]
  have hU_eq : ∀ (m : ℕ) (hm : m ≤ M),
      U m = ∑ i : Fin m, Δ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ *
        (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) := fun m hm => by
    dsimp only [U]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < M := lt_of_lt_of_le i.isLt hm
    simp only [hi, ↓reduceDIte]
  have hstep_div : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M),
      z ⟨m - 1, by omega⟩ + S' * U m - η * S' * Y m ≤ alg.cost (pref m) / CK := fun m hm1 hmM => by
    rw [hU_eq m hmM, hY_eq m hmM]
    exact hstep_div_raw m hm1 hmM
  set R' : ℝ := Rpos + η * S'
  have hR'_nn : 0 ≤ R' := by positivity
  have hR'_le_R1 : R' ≤ R1 := by
    have hη_le1 : η ≤ 1 := by
      dsimp only [η]
      rw [div_le_one (by positivity)]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      linarith
    have : η * S' ≤ S' := by nlinarith
    dsimp only [R', R1]; linarith
  have hconstr_all : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M),
      z ⟨m - 1, by omega⟩ + S' * U m ≤ R' * Y m := by
    intro m hm1 hmM
    have hsd := hstep_div m hm1 hmM
    have hopt_le : optLaminarInt spec.toPermitSpec (pref m) ≤ CK * Y m := by
      rw [hY_eq m hmM]
      exact hopt_sum_le m hmM
    have hopt_nn : 0 ≤ optLaminarInt spec.toPermitSpec (pref m) :=
      le_trans (le_of_lt hc₀_pos) (hopt_ge_c₀ m hm1 hmM)
    have halg_le : alg.cost (pref m) ≤ Rpos * (CK * Y m) := by
      have hdef := hnot_def_pref (pref m)
        (by rw [hpref_len m hmM]; exact Nat.mul_le_mul_right Dtop hmM)
        (hopt_ge_c₀ m hm1 hmM)
      exact le_trans hdef (le_trans (mul_le_mul_of_nonneg_right hR_le_Rpos hopt_nn)
        (mul_le_mul_of_nonneg_left hopt_le hRpos_nn))
    have hdiv_le : alg.cost (pref m) / CK ≤ Rpos * Y m := by
      rw [div_le_iff₀ hCK_pos]; linarith
    dsimp only [R']; linarith
  have hYM_lb : (N : ℝ) * (Rpos + S' + 1) < S' * Y M := by
    have hY_ge : (M : ℝ) * (c₀ / CK) ≤ Y M := by
      rw [hY_eq M le_rfl]
      have h1 := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin M => c₀ / CK) (g := fun i : Fin M => Δ i)
        (fun i _ => hΔ_ge i)
      simpa using h1
    have hM_gt : (N : ℝ) ^ 2 * Ctop * (Rpos + S' + 1) / (S' * c₀) < (M : ℝ) :=
      lt_of_lt_of_le hM0 (by exact_mod_cast le_trans (le_max_left M0 N) (le_max_left _ 2))
    have h1 : (N : ℝ) ^ 2 * Ctop * (Rpos + S' + 1) < (M : ℝ) * (S' * c₀) :=
      (div_lt_iff₀ (mul_pos hS'_pos hc₀_pos)).mp hM_gt
    have h2 : (N : ℝ) * (Rpos + S' + 1) < S' * ((M : ℝ) * (c₀ / CK)) := by
      have heq : S' * ((M : ℝ) * (c₀ / CK)) = (M : ℝ) * (S' * c₀) / CK := by ring
      rw [heq, lt_div_iff₀ hCK_pos]
      have heq2 : (N : ℝ) * (Rpos + S' + 1) * CK = (N : ℝ) ^ 2 * Ctop * (Rpos + S' + 1) := by
        dsimp only [CK]; ring
      rw [heq2]; exact h1
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hY_ge (le_of_lt hS'_pos))
  have hYM_ge1 : 1 ≤ Y M := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have h1 : S' < S' * Y M := by
      have h2 : S' ≤ (N : ℝ) * (Rpos + S' + 1) := by nlinarith only [hN2, hRpos_nn, hS'_pos]
      linarith only [h2, hYM_lb]
    nlinarith only [h1, hS'_pos]
  have hmStar_ex : ∃ mStar : ℕ, mStar ≤ M ∧ 1 ≤ Y mStar ∧ Y mStar ≤ 1 + 1 / (N : ℝ) := by
    have haux : ∀ k : ℕ, k ≤ M → 1 ≤ Y k →
        ∃ m : ℕ, m ≤ k ∧ 1 ≤ Y m ∧ Y m ≤ 1 + 1 / (N : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _ h1
        have h0 : Y 0 = 0 := by simp [Y]
        linarith
      | succ k ihk =>
        intro hkM hk1
        rcases le_or_gt 1 (Y k) with hge | hlt
        · rcases ihk (by omega) hge with ⟨m, hmk, hm1, hmle⟩
          exact ⟨m, by omega, hm1, hmle⟩
        · refine ⟨k + 1, le_rfl, hk1, ?_⟩
          have hstep : Y (k + 1) = Y k + Δ ⟨k, by omega⟩ := by
            dsimp only [Y]
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, show k < M by omega, ↓reduceDIte]
          linarith [hΔ_le ⟨k, by omega⟩]
    exact haux M le_rfl hYM_ge1
  rcases hmStar_ex with ⟨mStar, hmStar_le, hYstar_ge1, hYstar_le⟩
  have hδ0 : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_real_pos
  have hδ1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_real_pos]; exact_mod_cast (by omega : 1 ≤ N)
  have hDIF := discrete_integrating_factor hS'_pos hR'_nn hδ0 hδ1 hΔ_pos hΔ_le hz_le1
    hmStar_le (by rwa [← hY_eq mStar hmStar_le]) (by rwa [← hY_eq mStar hmStar_le])
    (fun i => by
      have hc := hconstr_all (i.val + 1) (by omega) (by have := i.isLt; omega)
      rw [hU_eq (i.val + 1) (by have := i.isLt; omega),
        hY_eq (i.val + 1) (by have := i.isLt; omega)] at hc
      simpa using hc)
  rw [← hU_eq mStar hmStar_le] at hDIF
  have hoptM_le_CK : optLaminarInt spec.toPermitSpec (pref M) ≤ CK := by
    have hdur : spec.duration (Fin.last K) = M * Dtop := by
      simp [spec, extendLaminarSpec, Dtop]
    rw [← hCK_eq]
    exact optLaminarInt_le_single_permit spec.toPermitSpec (pref M) (Fin.last K)
      (by rw [hpref_len M le_rfl, hdur])
  have hstepM : z ⟨M - 1, by omega⟩ + S' * U M ≤ Rpos + S' / (N : ℝ) := by
    have hsd := hstep_div M (by omega) le_rfl
    have hoptM_nn : 0 ≤ optLaminarInt spec.toPermitSpec (pref M) :=
      le_trans (le_of_lt hc₀_pos) (hopt_ge_c₀ M (by omega) le_rfl)
    have hdefM := hnot_def_pref (pref M) (by rw [hpref_len M le_rfl])
      (hopt_ge_c₀ M (by omega) le_rfl)
    have halgM : alg.cost (pref M) / CK ≤ Rpos := by
      rw [div_le_iff₀ hCK_pos]
      exact le_trans hdefM (le_trans (mul_le_mul_of_nonneg_right hR_le_Rpos hoptM_nn)
        (mul_le_mul_of_nonneg_left hoptM_le_CK hRpos_nn))
    have hYM_ub : Y M ≤ (M : ℝ) / (N : ℝ) := by
      rw [hY_eq M le_rfl]
      calc (∑ i : Fin M, Δ i)
          ≤ ∑ _ : Fin M, (1 / (N : ℝ)) := Finset.sum_le_sum fun i _ => hΔ_le i
        _ = (M : ℝ) * (1 / (N : ℝ)) := by simp
        _ = (M : ℝ) / (N : ℝ) := by ring
    have hηY : η * Y M ≤ 1 / (N : ℝ) := by
      have h1 : η * Y M ≤ (1 / (2 * (M : ℝ))) * ((M : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hYM_ub (le_of_lt hη_pos)
      have h2 : (1 / (2 * (M : ℝ))) * ((M : ℝ) / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
        field_simp [ne_of_gt hM_real_pos, ne_of_gt hN_real_pos]
      have h3 : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hN_real_pos]; linarith
      linarith
    have hηSY : η * S' * Y M ≤ S' / (N : ℝ) := by
      calc η * S' * Y M = S' * (η * Y M) := by ring
        _ ≤ S' * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hηY (le_of_lt hS'_pos)
        _ = S' / (N : ℝ) := by ring
    linarith
  have hzM_ge : 1 - 1 / (N : ℝ) ≤ z ⟨M - 1, by omega⟩ := by
    have hUM_lb : (1 - z ⟨M - 1, by omega⟩) * Y M ≤ U M := by
      rw [hY_eq M le_rfl, hU_eq M le_rfl, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hzle : z i ≤ z ⟨M - 1, by omega⟩ :=
        hz_mono (show i.val ≤ (⟨M - 1, by omega⟩ : Fin M).val by dsimp; omega)
      have hΔnn : 0 ≤ Δ i := le_of_lt (hΔ_pos i)
      have h1 := mul_le_mul_of_nonneg_right (show 1 - z ⟨M - 1, by omega⟩ ≤ 1 - z i by
        linarith only [hzle]) hΔnn
      linarith only [h1]
    have hzM_nn : 0 ≤ z ⟨M - 1, by omega⟩ := hz_nn ⟨M - 1, by omega⟩
    have hSUM_le : S' * U M ≤ Rpos + S' := by
      have h1 : S' / (N : ℝ) ≤ S' := by
        rw [div_le_iff₀ hN_real_pos]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith only [hN1, hS'_pos]
      linarith only [hstepM, hzM_nn, h1]
    have hprod : (1 - z ⟨M - 1, by omega⟩) * (S' * Y M) ≤ Rpos + S' := by
      have h1 := mul_le_mul_of_nonneg_left hUM_lb (le_of_lt hS'_pos)
      have heq : S' * ((1 - z ⟨M - 1, by omega⟩) * Y M) =
          (1 - z ⟨M - 1, by omega⟩) * (S' * Y M) := by ring
      linarith only [h1, heq, hSUM_le]
    have h1m_le : 1 - z ⟨M - 1, by omega⟩ ≤ 1 / (N : ℝ) := by
      have h1m_nn : 0 ≤ 1 - z ⟨M - 1, by omega⟩ := by linarith only [hz_le1 ⟨M - 1, by omega⟩]
      have h2 : (1 - z ⟨M - 1, by omega⟩) * ((N : ℝ) * (Rpos + S' + 1)) ≤ Rpos + S' :=
        le_trans (mul_le_mul_of_nonneg_left (le_of_lt hYM_lb) h1m_nn) hprod
      rw [le_div_iff₀ hN_real_pos]
      nlinarith only [h2, h1m_nn, hN_real_pos, hRpos_nn, hS'_pos]
    linarith only [h1m_le]
  have hU_mono : U mStar ≤ U M := by
    have haux : ∀ {a b : ℕ}, a ≤ b → U a ≤ U b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step b _ ih' =>
        dsimp only [U] at ih' ⊢
        rw [Fin.sum_univ_castSucc]
        have hnn : 0 ≤ if h' : b < M then Δ ⟨b, h'⟩ * (1 - z ⟨b, h'⟩) else 0 := by
          split_ifs with h'
          · exact mul_nonneg (le_of_lt (hΔ_pos ⟨b, h'⟩)) (by linarith [hz_le1 ⟨b, h'⟩])
          · exact le_rfl
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
    exact haux hmStar_le
  have hSUstar_ub : S' * U mStar ≤ Rpos - 1 + (1 + S') / (N : ℝ) := by
    have h1 : S' * U mStar ≤ S' * U M := mul_le_mul_of_nonneg_left hU_mono (le_of_lt hS'_pos)
    have h2 : (1 + S') / (N : ℝ) = 1 / (N : ℝ) + S' / (N : ℝ) := by ring
    linarith
  have hη_le_invN : η ≤ 1 / (N : ℝ) := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) hN_real_pos]
    have hMN : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_N
    linarith
  have hmain_id :
      (Real.exp S' - 1) - (Rpos / S') * (Real.exp S' - 1 - S') - (Rpos - 1) =
        gap * denom_fac := by
    dsimp only [gap, denom_fac]
    have hexp_ne : Real.exp S' - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hS'_pos, hexp_ne]
    ring
  have hR'_split :
      (R' / S') * (Real.exp S' - 1 - S') =
        (Rpos / S') * (Real.exp S' - 1 - S') + η * (Real.exp S' - 1 - S') := by
    dsimp only [R']
    field_simp [ne_of_gt hS'_pos]
  have herr1 : η * (Real.exp S' - 1 - S') ≤ (Real.exp S' - 1 - S') / (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hη_le_invN (by linarith : 0 ≤ Real.exp S' - 1 - S')
    linarith [one_div_mul_eq_div (N : ℝ) (Real.exp S' - 1 - S')]
  have herr2 :
      S' * Real.exp S' * (1 + 2 * R' + 2 * ((1 + 2 * R') * S' + R')) * (1 / (N : ℝ)) ≤
        S' * Real.exp S' * (1 + 2 * R1 + 2 * ((1 + 2 * R1) * S' + R1)) / (N : ℝ) := by
    have hcoeff : 1 + 2 * R' + 2 * ((1 + 2 * R') * S' + R') ≤
        1 + 2 * R1 + 2 * ((1 + 2 * R1) * S' + R1) := by nlinarith only [hR'_le_R1, hS'_pos]
    have hfac_nn : 0 ≤ S' * Real.exp S' * (1 / (N : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcoeff hfac_nn
    have heq1 : S' * Real.exp S' * (1 / (N : ℝ)) *
        (1 + 2 * R' + 2 * ((1 + 2 * R') * S' + R')) =
        S' * Real.exp S' * (1 + 2 * R' + 2 * ((1 + 2 * R') * S' + R')) * (1 / (N : ℝ)) := by
      ring
    have heq2 : S' * Real.exp S' * (1 / (N : ℝ)) *
        (1 + 2 * R1 + 2 * ((1 + 2 * R1) * S' + R1)) =
        S' * Real.exp S' * (1 + 2 * R1 + 2 * ((1 + 2 * R1) * S' + R1)) / (N : ℝ) := by
      ring
    linarith
  have hgap_le : gap * denom_fac ≤ Cbig / (N : ℝ) := by
    have hCsplit : Cbig / (N : ℝ) =
        (1 + S') / (N : ℝ) +
          S' * Real.exp S' * (1 + 2 * R1 + 2 * ((1 + 2 * R1) * S' + R1)) / (N : ℝ) +
          (Real.exp S' - 1 - S') / (N : ℝ) := by
      dsimp only [Cbig]; ring
    rw [← hmain_id, hCsplit]
    rw [hR'_split] at hDIF
    linarith
  have hN_le : (N : ℝ) ≤ Cbig / (gap * denom_fac) := by
    rw [le_div_iff₀ (mul_pos hgap_pos hdenom_pos)]
    have h1 := (le_div_iff₀ hN_real_pos).mp hgap_le
    linarith
  linarith

/-- Main inductive lower bound for Laminar PPP against `optLaminarInt` (the core of Lemma 7). -/
theorem not_isLaminarFracCompetitiveAgainstInt_of_lt {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hR : R < lowerBoundSeq K) :
    ∃ (spec : LaminarPermitSpec K) (cMin : ℝ), 0 < cMin ∧ (∀ k, cMin ≤ spec.cost k) ∧
      ∀ alg : LaminarFracOnlineAlg spec, ∃ σ : List Bool,
        σ.length = spec.duration ⟨K - 1, by omega⟩ ∧
        cMin ≤ optLaminarInt spec.toPermitSpec σ ∧
        R * optLaminarInt spec.toPermitSpec σ < alg.cost σ := by
  induction K generalizing R with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      rw [lowerBoundSeq_one] at hR
      let spec : LaminarPermitSpec 1 :=
        ⟨⟨fun _ => 1, fun _ => 1, fun _ => Nat.one_pos, fun _ => one_pos⟩,
         fun k hk => by have := k.isLt; omega⟩
      refine ⟨spec, 1, one_pos, fun _ => le_rfl, fun alg => ⟨[true], rfl, ?_, ?_⟩⟩
      · have hle := le_optFrac_of_rainy Nat.one_pos spec.toPermitSpec (σ := [true])
          (t₀ := ⟨0, by simp⟩) rfl (c := 1) (fun _ => le_rfl)
        exact le_trans hle (le_trans (optFrac_le_optInt Nat.one_pos _ _)
          (optInt_le_optLaminarInt Nat.one_pos _ _))
      · have hopt_le : optLaminarInt spec.toPermitSpec [true] ≤ 1 :=
          optLaminarInt_le_single_permit spec.toPermitSpec [true] ⟨0, by omega⟩ (by simp [spec])
        have hopt_ge : 1 ≤ optLaminarInt spec.toPermitSpec [true] := by
          have hle := le_optFrac_of_rainy Nat.one_pos spec.toPermitSpec (σ := [true])
            (t₀ := ⟨0, by simp⟩) rfl (c := 1) (fun _ => le_rfl)
          exact le_trans hle (le_trans (optFrac_le_optInt Nat.one_pos _ _)
            (optInt_le_optLaminarInt Nat.one_pos _ _))
        have hfeas := (isFracFeasible_iff spec.toPermitSpec [true] (alg.sol [true])).mp
          (alg.feasible [true])
        have hcov := hfeas.2 ⟨0, by simp⟩
        simp only [Fin.getElem_fin, List.getElem_cons_zero] at hcov
        rw [rainVal_true, dayCoverage_eq, Fin.sum_univ_one, permitCoverage_eq] at hcov
        rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin [true].length)] at hcov
        · have hcov0 : covers spec.toPermitSpec 0 0 0 := covers_self _ _ _
          simp only [hcov0, ↓reduceIte] at hcov
          have hcost : alg.cost [true] = alg.sol [true] ⟨0, by simp⟩ 0 := by
            rw [FracOnlineAlg.cost_eq, fracCost_eq,
              Finset.sum_eq_single (⟨0, by simp⟩ : Fin [true].length)]
            · rw [Fin.sum_univ_one]; simp [spec]
            · intro s _ hs
              exact False.elim (hs (Fin.ext (Nat.lt_one_iff.mp s.isLt)))
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have hopt_eq : optLaminarInt spec.toPermitSpec [true] = 1 := le_antisymm hopt_le hopt_ge
          rw [hopt_eq, mul_one]
          linarith
        · intro s _ hs
          exact False.elim (hs (Fin.ext (Nat.lt_one_iff.mp s.isLt)))
        · intro h; exact False.elim (h (Finset.mem_univ _))
    · exact laminar_inductive_step (by omega) hR (fun hS' => ih (by omega) hS')

end Papers.arxiv_2607_08262
