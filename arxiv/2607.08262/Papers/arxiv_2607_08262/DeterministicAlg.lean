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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Primal-Dual Online Algorithm for the Parking Permit Problem

This module formalizes Section 2.1 (`alg:kcompdeterministic` and `lem:kcompetitivealg`) of
Christian Coester and Alex Turoczy, *Primal-Dual Online Algorithms for the Parking Permit Problem*
(`arXiv:2607.08262`).

## Main definitions

* `detPrimalDualAlg`: Algorithm 1 (`alg:kcompdeterministic`), the `K`-competitive deterministic
  primal-dual online algorithm for the PPP.

## Main results

* `detPrimalDualAlg_isCompetitive`: Lemma 1 (`lem:kcompetitivealg`), proving that Algorithm 1 is
  `K`-competitive for every `K ≥ 1` and every permit catalog.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2607_08262


/-- Internal state of Algorithm 1 after processing a prefix of days. -/
private structure DetPDState (K : ℕ) where
  expiry : ℕ
  ys : List ℝ
  choices : List (Option (Fin K))

private def detPDInit (K : ℕ) : DetPDState K :=
  ⟨0, [], []⟩

/-- Sum of previous dual variables `y_s` over `s < t` whose window `[s, s + D_k - 1]` contains
day `t`. -/
private def prevDualWindow {K : ℕ} (spec : PermitSpec K) (ys : List ℝ) (k : Fin K) : ℝ :=
  ∑ s : Fin ys.length, if ys.length < s.val + spec.duration k then ys[s] else 0

/-- Choice of permit type minimizing the remaining dual slack on day `ys.length`. -/
private noncomputable def detPDMinChoice {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (ys : List ℝ) : Fin K :=
  let slack : Fin K → ℝ := fun k => spec.cost k - prevDualWindow spec ys k
  Classical.choose (Finset.exists_min_image Finset.univ slack ⟨⟨0, hK⟩, Finset.mem_univ _⟩)

private theorem detPDMinChoice_spec {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (ys : List ℝ) (k : Fin K) :
    spec.cost (detPDMinChoice hK spec ys) - prevDualWindow spec ys (detPDMinChoice hK spec ys) ≤
      spec.cost k - prevDualWindow spec ys k :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ
      (fun j => spec.cost j - prevDualWindow spec ys j) ⟨⟨0, hK⟩, Finset.mem_univ _⟩)).2 k
    (Finset.mem_univ k)

/-- One online step of Algorithm 1 when rain flag `b` arrives on day `st.ys.length`. -/
private noncomputable def detPDStep {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (st : DetPDState K) (b : Bool) : DetPDState K :=
  if b = true ∧ st.expiry ≤ st.ys.length then
    let kStar := detPDMinChoice hK spec st.ys
    let yNew := spec.cost kStar - prevDualWindow spec st.ys kStar
    ⟨st.ys.length + spec.duration kStar, st.ys ++ [yNew], st.choices ++ [some kStar]⟩
  else
    ⟨st.expiry, st.ys ++ [0], st.choices ++ [none]⟩

private noncomputable def detPDRun {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) :
    List Bool → DetPDState K :=
  List.foldl (detPDStep hK spec) (detPDInit K)

private theorem detPDRun_snoc {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ : List Bool) (b : Bool) :
    detPDRun hK spec (σ ++ [b]) = detPDStep hK spec (detPDRun hK spec σ) b := by
  simp [detPDRun, List.foldl_append]

private theorem detPDRun_lengths {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    (detPDRun hK spec σ).ys.length = σ.length ∧
      (detPDRun hK spec σ).choices.length = σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [detPDRun, detPDInit]
  | append_singleton σ b ih =>
    rw [detPDRun_snoc]
    unfold detPDStep
    split_ifs <;> simp [ih.1, ih.2]

private theorem detPDRun_prefix_choices {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ₁ σ₂ : List Bool) (t : ℕ) (ht : t < σ₁.length) :
    (detPDRun hK spec (σ₁ ++ σ₂)).choices[t]'(by
        rw [(detPDRun_lengths hK spec _).2, List.length_append]; omega) =
      (detPDRun hK spec σ₁).choices[t]'(by rw [(detPDRun_lengths hK spec _).2]; exact ht) := by
  induction σ₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ₂ b ih =>
    have hlt : t < (detPDRun hK spec (σ₁ ++ σ₂)).choices.length := by
      rw [(detPDRun_lengths hK spec _).2, List.length_append]; omega
    simp only [← List.append_assoc, detPDRun_snoc]
    unfold detPDStep
    split_ifs <;> simp only [List.getElem_append_left hlt] <;> exact ih

/-- Combined invariant maintained by Algorithm 1 across all days. -/
private structure DetPDInv {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (st : DetPDState K) : Prop where
  ys_len : st.ys.length = σ.length
  choices_len : st.choices.length = σ.length
  ys_nonneg : ∀ t : Fin σ.length, 0 ≤ st.ys[t.val]'(by omega)
  ys_dry : ∀ t : Fin σ.length, σ[t] = false → st.ys[t.val]'(by omega) = 0
  dual_feas : ∀ (s : Fin σ.length) (k : Fin K),
    (∑ t : Fin σ.length, if covers spec k s.val t.val then st.ys[t.val]'(by omega) else 0) ≤
      spec.cost k
  expiry_witness : 0 < st.expiry →
    ∃ s : Fin σ.length, ∃ k : Fin K,
      st.choices[s.val]'(by omega) = some k ∧ s.val + spec.duration k = st.expiry
  rainy_covered : ∀ t : Fin σ.length, σ[t] = true →
    ∃ s : Fin σ.length, ∃ k : Fin K,
      st.choices[s.val]'(by omega) = some k ∧ covers spec k s.val t.val
  purchase_expiry : ∀ (s : Fin σ.length) (k : Fin K),
    st.choices[s.val]'(by omega) = some k → s.val + spec.duration k ≤ st.expiry
  purchase_separated : ∀ (s₁ s₂ : Fin σ.length) (k₁ k₂ : Fin K),
    st.choices[s₁.val]'(by omega) = some k₁ →
    st.choices[s₂.val]'(by omega) = some k₂ →
    s₁.val < s₂.val → s₁.val + spec.duration k₁ ≤ s₂.val
  purchase_tight : ∀ (t : Fin σ.length) (k : Fin K),
    st.choices[t.val]'(by omega) = some k →
    (∑ s : Fin σ.length, if covers spec k s.val t.val then st.ys[s.val]'(by omega) else 0) =
      spec.cost k

private theorem prevDualWindow_le_cost {K : ℕ} {spec : PermitSpec K} {σ : List Bool}
    {st : DetPDState K} (hinv : DetPDInv spec σ st) (k : Fin K) :
    prevDualWindow spec st.ys k ≤ spec.cost k := by
  unfold prevDualWindow
  by_cases hne : ∃ s : Fin st.ys.length, st.ys.length < s.val + spec.duration k
  · let P : Fin st.ys.length → Prop := fun s => st.ys.length < s.val + spec.duration k
    have hPne : (Finset.univ.filter P).Nonempty := by
      obtain ⟨s, hs⟩ := hne
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    obtain ⟨s₀, hs₀mem, hs₀min⟩ :=
      Finset.exists_min_image (Finset.univ.filter P) (fun s => s.val) hPne
    have hs₀P : st.ys.length < s₀.val + spec.duration k := (Finset.mem_filter.mp hs₀mem).2
    have hlen : st.ys.length = σ.length := hinv.ys_len
    have hreidx :
        (∑ s : Fin st.ys.length, if st.ys.length < s.val + spec.duration k then st.ys[s] else 0) =
          ∑ t : Fin σ.length,
            if st.ys.length < t.val + spec.duration k then st.ys[t.val]'(by omega) else 0 :=
      Fintype.sum_equiv (finCongr hlen) _ _ (fun s => by simp)
    rw [hreidx]
    calc
      (∑ t : Fin σ.length,
          if st.ys.length < t.val + spec.duration k then st.ys[t.val]'(by omega) else 0)
        ≤ ∑ t : Fin σ.length,
            if covers spec k s₀.val t.val then st.ys[t.val]'(by omega) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            apply h2
            have htmem : (⟨t.val, by omega⟩ : Fin st.ys.length) ∈ Finset.univ.filter P :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            have hle : s₀.val ≤ t.val := hs₀min _ htmem
            exact (covers_iff spec k s₀.val t.val).mpr ⟨hle, by omega⟩
          · exact hinv.ys_nonneg t
          · exact le_rfl
      _ ≤ spec.cost k := hinv.dual_feas ⟨s₀.val, by omega⟩ k
  · push Not at hne
    have hzero :
        (∑ s : Fin st.ys.length,
          if st.ys.length < s.val + spec.duration k then st.ys[s] else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have hnot : ¬ (st.ys.length < s.val + spec.duration k) := not_lt.mpr (hne s)
      simp [hnot]
    rw [hzero]
    exact le_of_lt (spec.cost_pos k)

private theorem detPDInv_snoc {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    {σ : List Bool} {st : DetPDState K} (hinv : DetPDInv spec σ st) (b : Bool) :
    DetPDInv spec (σ ++ [b]) (detPDStep hK spec st b) := by
  have hylen : st.ys.length = σ.length := hinv.ys_len
  have hclen : st.choices.length = σ.length := hinv.choices_len
  have hlen' : (σ ++ [b]).length = σ.length + 1 := by simp
  unfold detPDStep
  split_ifs with hbuy
  · rcases hbuy with ⟨hb, hexp⟩
    set kStar : Fin K := detPDMinChoice hK spec st.ys
    have hkStar_min : ∀ k : Fin K,
        spec.cost kStar - prevDualWindow spec st.ys kStar ≤
          spec.cost k - prevDualWindow spec st.ys k :=
      detPDMinChoice_spec hK spec st.ys
    set yNew : ℝ := spec.cost kStar - prevDualWindow spec st.ys kStar
    have hyNew_nonneg : 0 ≤ yNew := by
      have := prevDualWindow_le_cost hinv kStar
      dsimp only [yNew]
      linarith
    refine
      { ys_len := by simp [hylen]
        choices_len := by simp [hclen]
        ys_nonneg := ?_
        ys_dry := ?_
        dual_feas := ?_
        expiry_witness := ?_
        rainy_covered := ?_
        purchase_expiry := ?_
        purchase_separated := ?_
        purchase_tight := ?_ }
    · intro t
      by_cases ht : t.val < σ.length
      · have hlt : t.val < st.ys.length := by omega
        simp only [List.getElem_append_left hlt]
        exact hinv.ys_nonneg ⟨t.val, ht⟩
      · have hteq : t.val = σ.length := by omega
        have hge : st.ys.length ≤ t.val := by omega
        have hsub : t.val - st.ys.length = 0 := by omega
        simp only [List.getElem_append_right hge, hsub, List.getElem_cons_zero]
        exact hyNew_nonneg
    · intro t hdry
      by_cases ht : t.val < σ.length
      · have hlt : t.val < st.ys.length := by omega
        simp only [List.getElem_append_left hlt]
        have hdry' : σ[t.val]'ht = false := by
          simpa [List.getElem_append_left ht] using hdry
        exact hinv.ys_dry ⟨t.val, ht⟩ hdry'
      · have hteq : t.val = σ.length := by omega
        have hge : σ.length ≤ t.val := by omega
        have hfalse : (σ ++ [b])[t.val] = b := by
          rw [List.getElem_append_right hge]
          simp [hteq]
        have hdry' : (σ ++ [b])[t.val] = false := hdry
        rw [hfalse, hb] at hdry'
        cases hdry'
    · intro s k
      have hreidx :
          (∑ t : Fin (σ ++ [b]).length,
              if covers spec k s.val t.val then
                (st.ys ++ [yNew])[t.val]'(by simp [hylen]; omega)
              else 0) =
            (∑ t : Fin σ.length,
              if covers spec k s.val t.val then st.ys[t.val]'(by omega) else 0) +
            (if covers spec k s.val σ.length then yNew else 0) := by
        have h1 :
            (∑ t : Fin (σ ++ [b]).length,
                if covers spec k s.val t.val then
                  (st.ys ++ [yNew])[t.val]'(by simp [hylen]; omega)
                else 0) =
              ∑ t : Fin (σ.length + 1),
                if covers spec k s.val t.val then
                  (st.ys ++ [yNew])[t.val]'(by simp [hylen]; omega)
                else 0 :=
          Fintype.sum_equiv (finCongr hlen') _ _ (fun _ => rfl)
        rw [h1, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hlt : t.val < st.ys.length := by omega
          simp [List.getElem_append_left hlt]
        · have hge : st.ys.length ≤ σ.length := by omega
          simp [List.getElem_append_right hge, hylen]
      rw [hreidx]
      split_ifs with hcovT
      · have hprev_le :
            (∑ t : Fin σ.length,
              if covers spec k s.val t.val then st.ys[t.val]'(by omega) else 0) ≤
              prevDualWindow spec st.ys k := by
          unfold prevDualWindow
          have h2 :
              (∑ t : Fin st.ys.length,
                  if st.ys.length < t.val + spec.duration k then st.ys[t] else 0) =
                ∑ t : Fin σ.length,
                  if σ.length < t.val + spec.duration k then st.ys[t.val]'(by omega) else 0 :=
            Fintype.sum_equiv (finCongr hylen) _ _ (fun t => by simp [hylen])
          rw [h2]
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h1 h2'
          · exact le_rfl
          · exfalso; apply h2'
            have := covers_lt hcovT; have := covers_le h1; omega
          · exact hinv.ys_nonneg t
          · exact le_rfl
        have hy_le : yNew ≤ spec.cost k - prevDualWindow spec st.ys k := hkStar_min k
        linarith
      · rw [add_zero]
        by_cases hs : s.val < σ.length
        · exact hinv.dual_feas ⟨s.val, hs⟩ k
        · have hseq : s.val = σ.length := by omega
          have hzero :
              (∑ t : Fin σ.length,
                if covers spec k s.val t.val then st.ys[t.val]'(by omega) else 0) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnot : ¬ covers spec k s.val t.val := fun hc => by have := covers_le hc; omega
            simp [hnot]
          rw [hzero]
          exact le_of_lt (spec.cost_pos k)
    · intro _
      refine ⟨⟨σ.length, by omega⟩, kStar, ?_, ?_⟩
      · have hge : st.choices.length ≤ σ.length := by omega
        have hsub : σ.length - st.choices.length = 0 := by omega
        simp [List.getElem_append_right hge, hsub]
      · dsimp only; omega
    · intro t hrain
      by_cases ht : t.val < σ.length
      · have hrain' : σ[t.val]'ht = true := by
          simpa [List.getElem_append_left ht] using hrain
        obtain ⟨s, k, hch, hcov⟩ := hinv.rainy_covered ⟨t.val, ht⟩ hrain'
        refine ⟨⟨s.val, by omega⟩, k, ?_, hcov⟩
        have hlt : s.val < st.choices.length := by omega
        simpa [List.getElem_append_left hlt] using hch
      · have hteq : t.val = σ.length := by omega
        refine ⟨⟨σ.length, by omega⟩, kStar, ?_, ?_⟩
        · have hge : st.choices.length ≤ σ.length := by omega
          have hsub : σ.length - st.choices.length = 0 := by omega
          simp [List.getElem_append_right hge, hsub]
        · exact (covers_iff spec kStar σ.length t.val).mpr
            ⟨by omega, by have := spec.duration_pos kStar; omega⟩
    · intro s k hch
      by_cases hs : s.val < σ.length
      · have hlt : s.val < st.choices.length := by omega
        have hch' : st.choices[s.val]'hlt = some k := by
          simpa [List.getElem_append_left hlt] using hch
        have hpe := hinv.purchase_expiry ⟨s.val, hs⟩ k hch'
        dsimp only at hpe
        have hdpos := spec.duration_pos kStar
        dsimp only
        omega
      · have hseq : s.val = σ.length := by omega
        have hge : st.choices.length ≤ s.val := by omega
        have hsub : s.val - st.choices.length = 0 := by omega
        have hkeq : k = kStar := by
          have : some kStar = some k := by
            simpa [List.getElem_append_right hge, hsub] using hch
          exact (Option.some.inj this).symm
        subst hkeq
        dsimp only
        omega
    · intro s₁ s₂ k₁ k₂ hch₁ hch₂ hlt
      by_cases hs₂ : s₂.val < σ.length
      · have hs₁ : s₁.val < σ.length := by omega
        have hlt₁ : s₁.val < st.choices.length := by omega
        have hlt₂ : s₂.val < st.choices.length := by omega
        have hch₁' : st.choices[s₁.val]'hlt₁ = some k₁ := by
          simpa [List.getElem_append_left hlt₁] using hch₁
        have hch₂' : st.choices[s₂.val]'hlt₂ = some k₂ := by
          simpa [List.getElem_append_left hlt₂] using hch₂
        exact hinv.purchase_separated ⟨s₁.val, hs₁⟩ ⟨s₂.val, hs₂⟩ k₁ k₂ hch₁' hch₂' hlt
      · have hs₂eq : s₂.val = σ.length := by omega
        have hs₁ : s₁.val < σ.length := by omega
        have hlt₁ : s₁.val < st.choices.length := by omega
        have hch₁' : st.choices[s₁.val]'hlt₁ = some k₁ := by
          simpa [List.getElem_append_left hlt₁] using hch₁
        have hpe := hinv.purchase_expiry ⟨s₁.val, hs₁⟩ k₁ hch₁'
        dsimp only at hpe
        omega
    · intro t k hch
      have hreidx :
          (∑ s : Fin (σ ++ [b]).length,
              if covers spec k s.val t.val then
                (st.ys ++ [yNew])[s.val]'(by simp [hylen]; omega)
              else 0) =
            (∑ s : Fin σ.length,
              if covers spec k s.val t.val then st.ys[s.val]'(by omega) else 0) +
            (if covers spec k σ.length t.val then yNew else 0) := by
        have h1 :
            (∑ s : Fin (σ ++ [b]).length,
                if covers spec k s.val t.val then
                  (st.ys ++ [yNew])[s.val]'(by simp [hylen]; omega)
                else 0) =
              ∑ s : Fin (σ.length + 1),
                if covers spec k s.val t.val then
                  (st.ys ++ [yNew])[s.val]'(by simp [hylen]; omega)
                else 0 :=
          Fintype.sum_equiv (finCongr hlen') _ _ (fun _ => rfl)
        rw [h1, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hlt : s.val < st.ys.length := by omega
          simp [List.getElem_append_left hlt]
        · have hge : st.ys.length ≤ σ.length := by omega
          simp [List.getElem_append_right hge, hylen]
      rw [hreidx]
      by_cases ht : t.val < σ.length
      · have hnot : ¬ covers spec k σ.length t.val := fun hc => by have := covers_le hc; omega
        simp only [hnot, ↓reduceIte, add_zero]
        have hlt : t.val < st.choices.length := by omega
        have hch' : st.choices[t.val]'hlt = some k := by
          simpa [List.getElem_append_left hlt] using hch
        exact hinv.purchase_tight ⟨t.val, ht⟩ k hch'
      · have hteq : t.val = σ.length := by omega
        have hge : st.choices.length ≤ t.val := by omega
        have hsub : t.val - st.choices.length = 0 := by omega
        have hkeq : k = kStar := by
          have : some kStar = some k := by
            simpa [List.getElem_append_right hge, hsub] using hch
          exact (Option.some.inj this).symm
        subst hkeq
        have hcovSelf : covers spec kStar σ.length t.val := by
          rw [hteq]; exact covers_self spec kStar σ.length
        simp only [hcovSelf, ↓reduceIte]
        have hprev_eq :
            (∑ s : Fin σ.length,
              if covers spec kStar s.val t.val then st.ys[s.val]'(by omega) else 0) =
              prevDualWindow spec st.ys kStar := by
          unfold prevDualWindow
          symm
          refine Fintype.sum_equiv (finCongr hylen) _ _ fun s => ?_
          have hiff : st.ys.length < s.val + spec.duration kStar ↔
              covers spec kStar s.val t.val := by
            rw [covers_iff]
            omega
          simp [hiff]
        rw [hprev_eq]
        dsimp only [yNew]
        ring
  · refine
      { ys_len := by simp [hylen]
        choices_len := by simp [hclen]
        ys_nonneg := ?_
        ys_dry := ?_
        dual_feas := ?_
        expiry_witness := ?_
        rainy_covered := ?_
        purchase_expiry := ?_
        purchase_separated := ?_
        purchase_tight := ?_ }
    · intro t
      by_cases ht : t.val < σ.length
      · have hlt : t.val < st.ys.length := by omega
        simp only [List.getElem_append_left hlt]
        exact hinv.ys_nonneg ⟨t.val, ht⟩
      · have hteq : t.val = σ.length := by omega
        have hge : st.ys.length ≤ t.val := by omega
        have hsub : t.val - st.ys.length = 0 := by omega
        simp [List.getElem_append_right hge, hsub]
    · intro t hdry
      by_cases ht : t.val < σ.length
      · have hlt : t.val < st.ys.length := by omega
        simp only [List.getElem_append_left hlt]
        have hdry' : σ[t.val]'ht = false := by
          simpa [List.getElem_append_left ht] using hdry
        exact hinv.ys_dry ⟨t.val, ht⟩ hdry'
      · have hteq : t.val = σ.length := by omega
        have hge : st.ys.length ≤ t.val := by omega
        have hsub : t.val - st.ys.length = 0 := by omega
        simp [List.getElem_append_right hge, hsub]
    · intro s k
      have hreidx :
          (∑ t : Fin (σ ++ [b]).length,
              if covers spec k s.val t.val then
                (st.ys ++ [0])[t.val]'(by simp [hylen]; omega)
              else 0) =
            ∑ t : Fin σ.length,
              if covers spec k s.val t.val then st.ys[t.val]'(by omega) else 0 := by
        have h1 :
            (∑ t : Fin (σ ++ [b]).length,
                if covers spec k s.val t.val then
                  (st.ys ++ [0])[t.val]'(by simp [hylen]; omega)
                else 0) =
              ∑ t : Fin (σ.length + 1),
                if covers spec k s.val t.val then
                  (st.ys ++ [0])[t.val]'(by simp [hylen]; omega)
                else 0 :=
          Fintype.sum_equiv (finCongr hlen') _ _ (fun _ => rfl)
        rw [h1, Fin.sum_univ_castSucc]
        have hlast : (if covers spec k s.val σ.length then
            (st.ys ++ [0])[σ.length]'(by simp [hylen]) else 0) = 0 := by
          have hge : st.ys.length ≤ σ.length := by omega
          have hsub : σ.length - st.ys.length = 0 := by omega
          simp [List.getElem_append_right hge, hsub]
        have hlast' : (if covers spec k s.val (Fin.last σ.length).val then
            (st.ys ++ [0])[(Fin.last σ.length).val]'(by simp [hylen]) else 0) = 0 := hlast
        rw [hlast', add_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hlt : t.val < st.ys.length := by omega
        simp [List.getElem_append_left hlt]
      rw [hreidx]
      by_cases hs : s.val < σ.length
      · exact hinv.dual_feas ⟨s.val, hs⟩ k
      · have hseq : s.val = σ.length := by omega
        have hzero :
            (∑ t : Fin σ.length,
              if covers spec k s.val t.val then st.ys[t.val]'(by omega) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnot : ¬ covers spec k s.val t.val := fun hc => by have := covers_le hc; omega
          simp [hnot]
        rw [hzero]
        exact le_of_lt (spec.cost_pos k)
    · intro hpos
      obtain ⟨s, k, hch, heq⟩ := hinv.expiry_witness hpos
      refine ⟨⟨s.val, by omega⟩, k, ?_, heq⟩
      have hlt : s.val < st.choices.length := by omega
      simpa [List.getElem_append_left hlt] using hch
    · intro t hrain
      by_cases ht : t.val < σ.length
      · have hrain' : σ[t.val]'ht = true := by
          simpa [List.getElem_append_left ht] using hrain
        obtain ⟨s, k, hch, hcov⟩ := hinv.rainy_covered ⟨t.val, ht⟩ hrain'
        refine ⟨⟨s.val, by omega⟩, k, ?_, hcov⟩
        have hlt : s.val < st.choices.length := by omega
        simpa [List.getElem_append_left hlt] using hch
      · have hteq : t.val = σ.length := by omega
        have hge : σ.length ≤ t.val := by omega
        have hbtrue : b = true := by
          have : (σ ++ [b])[t.val] = b := by
            rw [List.getElem_append_right hge]; simp [hteq]
          have hrain' : (σ ++ [b])[t.val] = true := hrain
          rw [this] at hrain'
          exact hrain'
        have hexp_gt : σ.length < st.expiry := by
          have hnot : ¬ st.expiry ≤ st.ys.length := fun h => hbuy ⟨hbtrue, h⟩
          omega
        obtain ⟨s, k, hch, heq⟩ := hinv.expiry_witness (by omega)
        have hs_lt : s.val < σ.length := s.isLt
        refine ⟨⟨s.val, by omega⟩, k, ?_, (covers_iff spec k s.val t.val).mpr ⟨by omega, by omega⟩⟩
        have hlt : s.val < st.choices.length := by omega
        simpa [List.getElem_append_left hlt] using hch
    · intro s k hch
      by_cases hs : s.val < σ.length
      · have hlt : s.val < st.choices.length := by omega
        have hch' : st.choices[s.val]'hlt = some k := by
          simpa [List.getElem_append_left hlt] using hch
        exact hinv.purchase_expiry ⟨s.val, hs⟩ k hch'
      · exfalso
        have hseq : s.val = σ.length := by omega
        have hge : st.choices.length ≤ s.val := by omega
        have hsub : s.val - st.choices.length = 0 := by omega
        simp [List.getElem_append_right hge, hsub] at hch
    · intro s₁ s₂ k₁ k₂ hch₁ hch₂ hlt
      by_cases hs₂ : s₂.val < σ.length
      · have hs₁ : s₁.val < σ.length := by omega
        have hlt₁ : s₁.val < st.choices.length := by omega
        have hlt₂ : s₂.val < st.choices.length := by omega
        have hch₁' : st.choices[s₁.val]'hlt₁ = some k₁ := by
          simpa [List.getElem_append_left hlt₁] using hch₁
        have hch₂' : st.choices[s₂.val]'hlt₂ = some k₂ := by
          simpa [List.getElem_append_left hlt₂] using hch₂
        exact hinv.purchase_separated ⟨s₁.val, hs₁⟩ ⟨s₂.val, hs₂⟩ k₁ k₂ hch₁' hch₂' hlt
      · exfalso
        have hs₂eq : s₂.val = σ.length := by omega
        have hge : st.choices.length ≤ s₂.val := by omega
        have hsub : s₂.val - st.choices.length = 0 := by omega
        simp [List.getElem_append_right hge, hsub] at hch₂
    · intro t k hch
      by_cases ht : t.val < σ.length
      · have hreidx :
            (∑ s : Fin (σ ++ [b]).length,
                if covers spec k s.val t.val then
                  (st.ys ++ [0])[s.val]'(by simp [hylen]; omega)
                else 0) =
              ∑ s : Fin σ.length,
                if covers spec k s.val t.val then st.ys[s.val]'(by omega) else 0 := by
          have h1 :
              (∑ s : Fin (σ ++ [b]).length,
                  if covers spec k s.val t.val then
                    (st.ys ++ [0])[s.val]'(by simp [hylen]; omega)
                  else 0) =
                ∑ s : Fin (σ.length + 1),
                  if covers spec k s.val t.val then
                    (st.ys ++ [0])[s.val]'(by simp [hylen]; omega)
                  else 0 :=
            Fintype.sum_equiv (finCongr hlen') _ _ (fun _ => rfl)
          rw [h1, Fin.sum_univ_castSucc]
          have hlast' : (if covers spec k (Fin.last σ.length).val t.val then
              (st.ys ++ [0])[(Fin.last σ.length).val]'(by simp [hylen]) else 0) = 0 := by
            have hge : st.ys.length ≤ σ.length := by omega
            have hsub : σ.length - st.ys.length = 0 := by omega
            simp [List.getElem_append_right hge, hsub]
          rw [hlast', add_zero]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hlt : s.val < st.ys.length := by omega
          simp [List.getElem_append_left hlt]
        rw [hreidx]
        have hlt : t.val < st.choices.length := by omega
        have hch' : st.choices[t.val]'hlt = some k := by
          simpa [List.getElem_append_left hlt] using hch
        exact hinv.purchase_tight ⟨t.val, ht⟩ k hch'
      · exfalso
        have hteq : t.val = σ.length := by omega
        have hge : st.choices.length ≤ t.val := by omega
        have hsub : t.val - st.choices.length = 0 := by omega
        simp [List.getElem_append_right hge, hsub] at hch

private theorem detPDRun_inv {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    DetPDInv spec σ (detPDRun hK spec σ) := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine
      { ys_len := rfl
        choices_len := rfl
        ys_nonneg := fun t => Fin.elim0 t
        ys_dry := fun t => Fin.elim0 t
        dual_feas := fun s => Fin.elim0 s
        expiry_witness := fun h => by simp [detPDRun, detPDInit] at h
        rainy_covered := fun t => Fin.elim0 t
        purchase_expiry := fun s => Fin.elim0 s
        purchase_separated := fun s₁ => Fin.elim0 s₁
        purchase_tight := fun t => Fin.elim0 t }
  | append_singleton σ b ih =>
    rw [detPDRun_snoc]
    exact detPDInv_snoc hK spec ih b

/-- Choice made by Algorithm 1 on the day after `past` with rain flag `b`. -/
private noncomputable def detPDChoice {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (past : List Bool) (b : Bool) : Option (Fin K) :=
  (detPDRun hK spec (past ++ [b])).choices[past.length]'(by
    rw [(detPDRun_lengths hK spec _).2]; simp)

private theorem detPDChoice_eq_run {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ : List Bool) (t : Fin σ.length) :
    detPDChoice hK spec (σ.take t.val) σ[t] =
      (detPDRun hK spec σ).choices[t.val]'(by rw [(detPDRun_lengths hK spec σ).2]; exact t.isLt)
    := by
  have hsplit : σ.take t.val ++ [σ[t]] ++ σ.drop (t.val + 1) = σ := by
    have h1 : σ.take t.val ++ [σ[t]] = σ.take (t.val + 1) :=
      (List.take_succ_eq_append_getElem t.isLt).symm
    rw [h1, List.take_append_drop]
  have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
  have hpref := detPDRun_prefix_choices hK spec (σ.take t.val ++ [σ[t]]) (σ.drop (t.val + 1))
    t.val (by simp)
  have hEq : (detPDRun hK spec (σ.take t.val ++ [σ[t]] ++ σ.drop (t.val + 1))).choices[t.val]'(by
        rw [(detPDRun_lengths hK spec _).2, List.length_append]; simp) =
      (detPDRun hK spec σ).choices[t.val]'(by
        rw [(detPDRun_lengths hK spec σ).2]; exact t.isLt) := by
    congr 1
    rw [hsplit]
  rw [← hEq, hpref]
  unfold detPDChoice
  simp [htlen]

/-- Algorithm 1 (`alg:kcompdeterministic`): the deterministic `K`-competitive primal-dual online
algorithm for the Parking Permit Problem. -/
noncomputable def detPrimalDualAlg {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) :
    DetOnlineAlg spec where
  stepBuy past b k := if detPDChoice hK spec past b = some k then 1 else 0
  feasible σ := by
    rw [isIntegralFeasible_iff]
    have hinv := detPDRun_inv hK spec σ
    intro t ht
    obtain ⟨s, k, hch, hcov⟩ := hinv.rainy_covered t ht
    refine ⟨k, s, hcov, ?_⟩
    rw [detPDChoice_eq_run hK spec σ s]
    simp [hch]

/-- Lemma 1 (`lem:kcompetitivealg`): Algorithm 1 is `K`-competitive for the Parking Permit
Problem. -/
theorem detPrimalDualAlg_isCompetitive {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) :
    (detPrimalDualAlg hK spec).IsCompetitive (K : ℝ) := by
  rw [DetOnlineAlg.isCompetitive_iff]
  intro σ
  have hinv := detPDRun_inv hK spec σ
  let y : Fin σ.length → ℝ := fun t => (detPDRun hK spec σ).ys[t.val]'(by
    rw [hinv.ys_len]; exact t.isLt)
  have hy_feas : IsDualFeasible spec y := by
    rw [isDualFeasible_iff]
    refine ⟨fun t => hinv.ys_nonneg t, fun s k => ?_⟩
    rw [dualWindowSum_eq]
    exact hinv.dual_feas s k
  have hy_obj_eq : dualObj σ y = ∑ t : Fin σ.length, y t := by
    rw [dualObj_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hσ : σ[t]
    · simp [hinv.ys_dry t hσ, y]
    · simp
  have htype_bound : ∀ k : Fin K,
      (∑ t : Fin σ.length, spec.cost k * ((detPrimalDualAlg hK spec).run σ t k : ℝ)) ≤
        dualObj σ y := by
    intro k
    let Pk : Finset (Fin σ.length) :=
      Finset.univ.filter fun t =>
        (detPDRun hK spec σ).choices[t.val]'(by rw [hinv.choices_len]; exact t.isLt) = some k
    let Wk : Fin σ.length → Finset (Fin σ.length) :=
      fun t => Finset.univ.filter fun s => covers spec k s.val t.val
    have hdisj : Set.PairwiseDisjoint (Pk : Set (Fin σ.length)) Wk := by
      intro t₁ ht₁ t₂ ht₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro s hs₁ hs₂
      have hch₁ : (detPDRun hK spec σ).choices[t₁.val]'(by rw [hinv.choices_len]; exact t₁.isLt) =
          some k := (Finset.mem_filter.mp ht₁).2
      have hch₂ : (detPDRun hK spec σ).choices[t₂.val]'(by rw [hinv.choices_len]; exact t₂.isLt) =
          some k := (Finset.mem_filter.mp ht₂).2
      have hc₁ : covers spec k s.val t₁.val := (Finset.mem_filter.mp hs₁).2
      have hc₂ : covers spec k s.val t₂.val := (Finset.mem_filter.mp hs₂).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hsep := hinv.purchase_separated t₁ t₂ k k hch₁ hch₂ hlt
        have := covers_le hc₁; have := covers_lt hc₂; omega
      · have hsep := hinv.purchase_separated t₂ t₁ k k hch₂ hch₁ hgt
        have := covers_le hc₂; have := covers_lt hc₁; omega
    calc
      (∑ t : Fin σ.length, spec.cost k * ((detPrimalDualAlg hK spec).run σ t k : ℝ))
        = ∑ t ∈ Pk, spec.cost k := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun t : Fin σ.length =>
              (detPDRun hK spec σ).choices[t.val]'(by rw [hinv.choices_len]; exact t.isLt) =
                some k)]
          have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin σ.length =>
              ¬ (detPDRun hK spec σ).choices[t.val]'(by rw [hinv.choices_len]; exact t.isLt) =
                some k),
              spec.cost k * ((detPrimalDualAlg hK spec).run σ t k : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hne : (detPDRun hK spec σ).choices[t.val]'(by
                rw [hinv.choices_len]; exact t.isLt) ≠ some k := (Finset.mem_filter.mp ht).2
            rw [DetOnlineAlg.run_apply]
            dsimp only [detPrimalDualAlg]
            rw [detPDChoice_eq_run hK spec σ t]
            simp [hne]
          rw [h2, add_zero]
          refine Finset.sum_congr rfl fun t ht => ?_
          have heq : (detPDRun hK spec σ).choices[t.val]'(by
              rw [hinv.choices_len]; exact t.isLt) = some k := (Finset.mem_filter.mp ht).2
          rw [DetOnlineAlg.run_apply]
          dsimp only [detPrimalDualAlg]
          rw [detPDChoice_eq_run hK spec σ t]
          simp [heq]
      _ = ∑ t ∈ Pk, ∑ s ∈ Wk t, y s := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hch : (detPDRun hK spec σ).choices[t.val]'(by
              rw [hinv.choices_len]; exact t.isLt) = some k := (Finset.mem_filter.mp ht).2
          have htight := hinv.purchase_tight t k hch
          rw [← htight]
          symm
          exact Finset.sum_filter _ _
      _ = ∑ s ∈ Pk.biUnion Wk, y s := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ s : Fin σ.length, y s :=
          Finset.sum_le_univ_sum_of_nonneg (fun s => hinv.ys_nonneg s)
      _ = dualObj σ y := hy_obj_eq.symm
  calc
    (detPrimalDualAlg hK spec).cost σ
      = ∑ t : Fin σ.length, ∑ k : Fin K,
          spec.cost k * ((detPrimalDualAlg hK spec).run σ t k : ℝ) := by
        rw [DetOnlineAlg.cost_eq, integralCost_eq]
    _ = ∑ k : Fin K, ∑ t : Fin σ.length,
          spec.cost k * ((detPrimalDualAlg hK spec).run σ t k : ℝ) := Finset.sum_comm
    _ ≤ ∑ _k : Fin K, dualObj σ y := Finset.sum_le_sum fun k _ => htype_bound k
    _ = (K : ℝ) * dualObj σ y := by simp
    _ ≤ (K : ℝ) * optInt spec σ :=
        mul_le_mul_of_nonneg_left (dualObj_le_optInt hK spec hy_feas) (Nat.cast_nonneg K)

end Papers.arxiv_2607_08262
