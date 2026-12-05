module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.Closure
public import Papers.lipics_itcs_2026_81.AmortizedClosure
public import Papers.lipics_itcs_2026_81.Stifling
public import Papers.lipics_itcs_2026_81.BussThapenLower
public import Papers.lipics_itcs_2026_81.Games
public import Papers.lipics_itcs_2026_81.WidthDepthGames
public import Papers.lipics_itcs_2026_81.WalkStepBound
public import Papers.lipics_itcs_2026_81.RandomWalk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supercritical Size-Depth Tradeoffs for `Res(⊕)` (Section 6)

This module formalizes Section 6 of `lipics-itcs-2026-81`:
* `clauseMu` (`μ(C) = |tildeCl(L(C))|`) and `correspondsTo` (`C ~ ρ`).
* **Claim 26** (`claim26_clause_count`): lower bound `2^w ≤ |Π|` when every `(t - r)`-reachable
  clause `C` matching a winning/bounded game extension has `μ(C) ≥ r + w ℓ`.
* **Theorem 25 / Theorem 1** (`theorem25_tradeoff`): size-depth tradeoff for `(ψ ∘ ⊕_s) ∘ g`
  when `ψ` has no Resolution refutation of width `≤ w` and depth `≤ h` with `h ≥ s^2 w - w`.
* **Theorem 27 / Theorem 2** (`theorem27_bussThapen_lifted`): explicit doubly-lifted
  Buss–Thapen formulas separating Resolution from bounded-depth `Res(⊕)`.
* **Corollary 28 / Corollary 3** (`corollary28_depth_supercritical_separation`):
  `Depth-(n^{4/3} / log^{4/3 + δ} n) Res(⊕)` does not `p`-simulate Resolution.
* **Theorem 29 / Theorem 4** (`theorem29_general_width_tradeoff`): lifting any `c₀`-CNF of
  Resolution width `w` by `⊕_K ∘ Maj₅`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### Measure `μ(C)`, Correspondence `C ~ ρ`, and Claim 26 -/

section TradeoffCore

variable {V : Type*}

/-- Clause complexity measure `μ(C) = |tildeCl(L(C))|`. -/
@[expose] noncomputable def clauseMu [Fintype V] [DecidableEq V] [LinearOrder V] {ℓ : ℕ}
    (C : LinearClause (V × Fin ℓ)) : ℕ :=
  (amortizedClosure (ℓ := ℓ) (C.forms : Set (LinearForm (V × Fin ℓ)))).card

/-- Correspondence relation `C ~ ρ`: there is a full assignment `τ` falsifying `C` whose
induced unlifted assignment `(hat τ)|_{Cl(L(C))}` equals `ρ`. -/
@[expose] noncomputable def correspondsTo [Fintype V] [DecidableEq V] {ℓ : ℕ}
    (g : (Fin ℓ → Bool) → Bool) (C : LinearClause (V × Fin ℓ)) (ρ : V → Option Bool) : Prop :=
  ∃ τ : (V × Fin ℓ) → ZMod 2,
    C.eval τ = false ∧
    fullToPartial (liftAssign g fun x => zmod2ToBool (τ x))
      (closure (ℓ := ℓ) (C.forms : Set (LinearForm (V × Fin ℓ)))) = ρ

private theorem amortizedClosure_empty_card [Fintype V] [LinearOrder V] {ℓ : ℕ} :
    (amortizedClosure (ℓ := ℓ) (∅ : Set (LinearForm (V × Fin ℓ)))).card = 0 := by
  classical
  have h9 := lemma9_amortizedClosure_card_le (V := V) (ℓ := ℓ) ∅
  rw [Submodule.span_empty, finrank_bot] at h9
  omega

private theorem closure_empty_eq_empty [Fintype V] [DecidableEq V] [LinearOrder V] {ℓ : ℕ} :
    closure (ℓ := ℓ) (∅ : Set (LinearForm (V × Fin ℓ))) = ∅ := by
  have h10 := Finset.card_le_card (lemma10_closure_subset_amortized (V := V) (ℓ := ℓ) ∅)
  have h9 := amortizedClosure_empty_card (V := V) (ℓ := ℓ)
  have hcard : (closure (ℓ := ℓ) (∅ : Set (LinearForm (V × Fin ℓ)))).card = 0 := by omega
  exact Finset.card_eq_zero.1 hcard

private theorem clauseMu_nil [Fintype V] [DecidableEq V] [LinearOrder V] {ℓ : ℕ} :
    clauseMu (V := V) (ℓ := ℓ) [] = 0 := by
  dsimp only [clauseMu]
  have hf : ((LinearClause.forms ([] : LinearClause (V × Fin ℓ)) : Finset _) :
      Set (LinearForm (V × Fin ℓ))) = ∅ := by
    ext f
    simp
  rw [hf]
  exact amortizedClosure_empty_card

private theorem correspondsTo_nil_empty [Fintype V] [DecidableEq V] [LinearOrder V] {ℓ : ℕ}
    (g : (Fin ℓ → Bool) → Bool) :
    correspondsTo (V := V) (ℓ := ℓ) g [] emptyAssign := by
  refine ⟨fun _ => 0, LinearClause.eval_nil _, ?_⟩
  have hf : ((LinearClause.forms ([] : LinearClause (V × Fin ℓ)) : Finset _) :
      Set (LinearForm (V × Fin ℓ))) = ∅ := by
    ext f
    simp
  rw [hf, closure_empty_eq_empty]
  funext v
  simp [fullToPartial_apply, emptyAssign_apply]

/-- **Claim 26**: Suppose `Π` contains a clause `C₀` with `μ(C₀) ≤ r < t` corresponding to
`ρ₀ ∈ A` from which `H` wins `t - |ρ₀|` white coins while paying at most `w` black coins.
If every clause `C` reachable from `C₀` along a weighted path of length `t - r` and
corresponding to some `ρ ∈ A` with `Δ_{A, H}(ρ₀, ρ) ≤ t` satisfies `μ(C) ≥ r + w ℓ`, then
`|Π| ≥ 2 ^ w`. -/
theorem claim26_clause_count [Fintype V] [DecidableEq V] [LinearOrder V]
    {φ : CNF V} {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool} (hg : IsKStifling g 2)
    (p : ResXorProof (cnfLift φ g))
    {A : Set (V → Option Bool)} (hA : ProperSet φ A) (H : LinearDesc V)
    {i₀ : Fin p.size} {r t w : ℕ} (hrt : r < t) (hmu₀ : clauseMu (p.clause i₀) ≤ r)
    {ρ₀ : V → Option Bool} (hsim₀ : correspondsTo g (p.clause i₀) ρ₀)
    (hwin : H.IsWinningFrom A ρ₀ (t - assignCard ρ₀) w)
    (hfail : ∀ (i : Fin p.size) (ρ : V → Option Bool),
      WeightedPath p (t - r) i₀ i → ρ ∈ A → correspondsTo g (p.clause i) ρ →
      gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ ((t : ℕ) : WithTop ℕ) →
      r + w * ℓ ≤ clauseMu (p.clause i)) :
    2 ^ w ≤ p.size := by
  classical
  obtain ⟨τ, hτ_eval, hτ_eq⟩ := hsim₀
  let S₀ := closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))
  have hS₀_card : S₀.card ≤ clauseMu (p.clause i₀) :=
    Finset.card_le_card (lemma10_closure_subset_amortized _)
  have hρ₀_card : assignCard ρ₀ = S₀.card := by
    rw [← hτ_eq]
    exact fullToPartial_card _ S₀
  have ht_le : (t - r) + (amortizedClosure (ℓ := ℓ)
      ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card ≤
      (t - assignCard ρ₀) + S₀.card := by
    change (t - r) + clauseMu (p.clause i₀) ≤ (t - assignCard ρ₀) + S₀.card
    omega
  have hwin' : H.IsWinningFrom A
      (fullToPartial (liftAssign g fun x => zmod2ToBool (τ x)) S₀)
      (t - assignCard ρ₀) w := by
    rwa [hτ_eq]
  obtain ⟨hSig_ne, hSig_card⟩ := theorem24_random_walk_nat hg p i₀ τ hτ_eval hA H hwin' ht_le
  dsimp only at hSig_ne hSig_card
  rw [hτ_eq] at hSig_card
  let Sigma : Finset ((V × Fin ℓ) → ZMod 2) :=
    Finset.univ.filter fun σ =>
      (p.clause i₀).eval σ = false ∧
      ∀ v ∈ S₀, liftAssign g (fun x => zmod2ToBool (σ x)) v =
        liftAssign g (fun x => zmod2ToBool (τ x)) v
  let Good := Sigma.filter fun σ =>
    let C := (walkResult p i₀ (t - r) σ).1
    let ρ := fullToPartial (liftAssign g fun x => zmod2ToBool (σ x))
      (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
    ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ ((t - assignCard ρ₀ : ℕ) : WithTop ℕ)
  change Sigma.Nonempty at hSig_ne
  change Sigma.card ≤ 2 ^ (w * (ℓ - 1)) * Good.card at hSig_card
  let BigIdx : Finset (Fin p.size) := Finset.univ.filter fun i => r + w * ℓ ≤ clauseMu (p.clause i)
  have hGood_mem_Big : ∀ σ ∈ Good, (walkResult p i₀ (t - r) σ).1 ∈ BigIdx := by
    intro σ hσ
    obtain ⟨hσSig, hρA, hρdist⟩ := Finset.mem_filter.1 hσ
    have hσEval : (p.clause i₀).eval σ = false := (Finset.mem_filter.1 hσSig).2.1
    let C := (walkResult p i₀ (t - r) σ).1
    let ρ := fullToPartial (liftAssign g fun x => zmod2ToBool (σ x))
      (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
    have hC_eval : (p.clause C).eval σ = false := walkResult_eval_false p i₀ (t - r) σ hσEval
    have hnot_ax : ∀ c : Clause (V × Fin ℓ), p.rule C ≠ .axiomClause c :=
      walkResult_not_axiom_of_proper (hg.mono (by omega : 1 ≤ 2)) hσEval hA hρA
    have hlen_eq : (walkResult p i₀ (t - r) σ).2.length = t - r :=
      walkResult_not_axiom_implies_length_eq p i₀ (t - r) σ hnot_ax
    have hpath : WeightedPath p (t - r) i₀ C := by
      rw [← hlen_eq]; exact walkResult_weightedPath p i₀ (t - r) σ
    have hdist_t : gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ ((t : ℕ) : WithTop ℕ) :=
      hρdist.trans (WithTop.coe_le_coe.2 (Nat.sub_le t _))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfail C ρ hpath hρA ⟨σ, hC_eval, rfl⟩ hdist_t⟩
  have hGood_sub : Good ⊆ BigIdx.biUnion fun i => Sigma.filter fun σ => (p.clause i).eval σ =
    false := by
    intro σ hσ
    refine Finset.mem_biUnion.2 ⟨(walkResult p i₀ (t - r) σ).1, hGood_mem_Big σ hσ, ?_⟩
    have hσSig := (Finset.mem_filter.1 hσ).1
    have hσEval := (Finset.mem_filter.1 hσSig).2.1
    exact Finset.mem_filter.2 ⟨hσSig, walkResult_eval_false p i₀ (t - r) σ hσEval⟩
  let Φ₀ := (p.clause i₀).negSystem
  have hΦ₀_forms : Φ₀.formSet = (p.clause i₀).forms := by
    ext f; rw [LinearSystem.formSet_eq_coe_forms, LinearClause.forms_negSystem]
  let P : (closure Φ₀.formSet → Fin ℓ → ZMod 2) → Prop := fun π =>
    ∀ x : closure Φ₀.formSet, g (fun j => zmod2ToBool (π x j)) =
      liftAssign g (fun y => zmod2ToBool (τ y)) x.1
  have hSig_eq : Sigma = Finset.univ.filter fun σ : (V × Fin ℓ) → ZMod 2 =>
      Φ₀.eval σ = true ∧ P (fun i j => σ (i.1, j)) := by
    have hcl_eq : closure Φ₀.formSet = S₀ := congrArg closure hΦ₀_forms
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma, Φ₀,
      LinearClause.negSystem_eval_eq_true_iff, P]
    refine and_congr_right fun _ => ⟨fun h x => h x.1 ?_, fun h v hv => h ⟨v, ?_⟩⟩
    · exact (Finset.ext_iff.1 hcl_eq x.1).1 x.2
    · exact (Finset.ext_iff.1 hcl_eq v).2 hv
  have hfib_le : ∀ i ∈ BigIdx,
      2 ^ (w * ℓ) * (Sigma.filter fun σ => (p.clause i).eval σ = false).card ≤ Sigma.card := by
    intro i hi
    have hmu_i : r + w * ℓ ≤ clauseMu (p.clause i) := (Finset.mem_filter.1 hi).2
    let Ψ_i := (p.clause i).negSystem
    have hΨ_forms : Ψ_i.formSet = (p.clause i).forms := by
      ext f; rw [LinearSystem.formSet_eq_coe_forms, LinearClause.forms_negSystem]
    have hl12 := lemma12_unlifted_fiber_prob_le_nat Φ₀ Ψ_i P
    dsimp only at hl12
    rw [← hSig_eq] at hl12
    have hfilter_eq : (Sigma.filter fun σ => Ψ_i.eval σ = true) =
        (Sigma.filter fun σ => (p.clause i).eval σ = false) := by
      ext σ
      simp only [Finset.mem_filter, Ψ_i, LinearClause.negSystem_eval_eq_true_iff]
    rw [hfilter_eq, hΦ₀_forms, hΨ_forms] at hl12
    have hl_le : 2 ^ (r + w * ℓ) * (Sigma.filter fun σ => (p.clause i).eval σ = false).card ≤
        2 ^ r * Sigma.card := by
      calc 2 ^ (r + w * ℓ) * (Sigma.filter fun σ => (p.clause i).eval σ = false).card
          ≤ 2 ^ clauseMu (p.clause i) *
              (Sigma.filter fun σ => (p.clause i).eval σ = false).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hmu_i)
        _ ≤ 2 ^ clauseMu (p.clause i₀) * Sigma.card := hl12
        _ ≤ 2 ^ r * Sigma.card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hmu₀)
    rw [pow_add, mul_assoc] at hl_le
    exact Nat.le_of_mul_le_mul_left hl_le (Nat.pow_pos (by decide))
  have hGood_mul : 2 ^ (w * ℓ) * Good.card ≤ BigIdx.card * Sigma.card := by
    calc 2 ^ (w * ℓ) * Good.card
        ≤ 2 ^ (w * ℓ) * (BigIdx.biUnion fun i =>
            Sigma.filter fun σ => (p.clause i).eval σ = false).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hGood_sub)
      _ ≤ 2 ^ (w * ℓ) * ∑ i ∈ BigIdx,
            (Sigma.filter fun σ => (p.clause i).eval σ = false).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ BigIdx, 2 ^ (w * ℓ) *
            (Sigma.filter fun σ => (p.clause i).eval σ = false).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ BigIdx, Sigma.card := Finset.sum_le_sum hfib_le
      _ = BigIdx.card * Sigma.card := by rw [Finset.sum_const, smul_eq_mul]
  have hGood_pos : 0 < Good.card := by
    have h1 := hSig_ne.card_pos
    by_contra h0
    have hge : Good.card = 0 := by omega
    rw [hge, mul_zero] at hSig_card
    omega
  have hℓ_pos : 1 ≤ ℓ := by have := hg.1; omega
  have hpow_split : 2 ^ (w * ℓ) = 2 ^ (w * (ℓ - 1)) * 2 ^ w := by
    have hexp : w * ℓ = w * (ℓ - 1) + w := by
      calc w * ℓ = w * ((ℓ - 1) + 1) := by rw [Nat.sub_add_cancel hℓ_pos]
        _ = w * (ℓ - 1) + w := by ring
    rw [hexp, pow_add]
  have hchain : (2 ^ (w * (ℓ - 1)) * Good.card) * 2 ^ w ≤
      (2 ^ (w * (ℓ - 1)) * Good.card) * BigIdx.card := by
    calc (2 ^ (w * (ℓ - 1)) * Good.card) * 2 ^ w
        = 2 ^ (w * ℓ) * Good.card := by rw [hpow_split]; ring
      _ ≤ BigIdx.card * Sigma.card := hGood_mul
      _ ≤ BigIdx.card * (2 ^ (w * (ℓ - 1)) * Good.card) := Nat.mul_le_mul_left _ hSig_card
      _ = (2 ^ (w * (ℓ - 1)) * Good.card) * BigIdx.card := by ring
  have hpos_fac : 0 < 2 ^ (w * (ℓ - 1)) * Good.card :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hGood_pos
  have hw_le_big : 2 ^ w ≤ BigIdx.card := Nat.le_of_mul_le_mul_left hchain hpos_fac
  have hbig_le_size : BigIdx.card ≤ p.size := by
    simpa [BigIdx] using (Finset.card_le_univ BigIdx).trans_eq (Fintype.card_fin p.size)
  exact hw_le_big.trans hbig_le_size

end TradeoffCore

/-! ### Theorem 25 (Main Size-Depth Tradeoff) -/

section Theorem25

/-- **Theorem 25 (Theorem 1)**: Let `ψ` have no Resolution refutation of width `≤ w` and
depth `≤ h`, and let `s ≥ 2` satisfy `h ≥ w * s^2 - w`. For any `2`-stifling gadget
`g : Fin ℓ → Bool`, every `Res(⊕)` refutation of `(ψ ∘ ⊕_s) ∘ g` has either size at least
`2 ^ w` or depth at least `w * s^2 / (4 * ℓ)`. -/
theorem theorem25_tradeoff {V : Type*} [Finite V] [DecidableEq V]
    {ψ : CNF V} {w h s ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool}
    (hs : 2 ≤ s) (hwh : w * s ^ 2 - w ≤ h)
    (hnot : ¬ ResProof.RefutableInWidthDepth ψ w h)
    (hg : IsKStifling g 2)
    (p : ResXorProof (cnfLift (cnfLift ψ (parityGadget s)) g))
    (hp : p.IsRefutation) :
    2 ^ w ≤ p.size ∨ w * s ^ 2 ≤ 4 * ℓ * p.depth := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let : LinearOrder (V × Fin s) :=
    LinearOrder.lift' (Fintype.equivFin (V × Fin s)) (Fintype.equivFin _).injective
  by_cases hw0 : w = 0
  · subst hw0
    left
    simpa using Nat.succ_le_of_lt hp.1
  have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero hw0
  by_contra hnot_conc
  rw [not_or, not_le, not_le] at hnot_conc
  rcases hnot_conc with ⟨hpsize, hpdepth⟩
  obtain ⟨ℋ, hℋ⟩ := theorem20_winning_strategy_of_not_refutable hnot
  let ℬ := winningProperSet ℋ
  have hℬ : ProperSet ψ ℬ := winningProperSet_proper hℋ
  let 𝒜 := parityLiftProper ℬ s
  have h𝒜 : ProperSet (cnfLift ψ (parityGadget s)) 𝒜 := proposition18_parityLiftProper hℬ s
  let S_adv := winningAdversary ψ w h ℋ hℋ
  have hs1 : 1 ≤ s := by omega
  have hw_le_h : w ≤ h := by
    have h4 : 4 ≤ s ^ 2 := by nlinarith
    have h1 : w ≤ w * s ^ 2 - w := by
      have : 2 * w ≤ w * s ^ 2 := by nlinarith
      omega
    exact h1.trans hwh
  have hdist_win : ∀ ρ : (V × Fin s) → Option Bool,
      gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign ρ ≤ ((h - w : ℕ) : WithTop ℕ) →
      (lemma19LinearDesc S_adv ρ).IsWinningFrom 𝒜 ρ (w * s - assignCard ρ) w := by
    intro ρ hdist
    have hpr := proposition23_part2 hs1 hw_le_h hℋ hdist
    simpa [ℬ, 𝒜, S_adv, mul_comm] using hpr
  let t : ℕ := w * s
  have ht_pos : 0 < t := Nat.mul_pos hw_pos (by omega)
  have hℓ3 : 3 ≤ ℓ := hg.1
  let lastIdx : Fin p.size := ⟨p.size - 1, Nat.sub_lt hp.1 Nat.zero_lt_one⟩
  have hdepth_eq : p.depth = p.nodeDepth lastIdx.1 := ResXorProof.depth_eq_nodeDepth hp.1
  have hε_A : (emptyAssign : (V × Fin s) → Option Bool) ∈ 𝒜 := by
    change parityInduced s (emptyAssign : (V × Fin s) → Option Bool) ∈ ℬ
    rw [parityInduced_empty hs1]
    exact ⟨0, hℋ.empty_mem⟩
  have hlast_nil : p.clause lastIdx = [] := hp.2
  have hstep_from_le : ∀ ρ₀ ρ : (V × Fin s) → Option Bool, ∀ d : ℕ,
      gameDistance 𝒜 ((lemma19LinearDesc S_adv ρ₀).StepFrom ρ₀) ρ₀ ρ ≤ (d : WithTop ℕ) →
      gameDistance 𝒜 (parityLiftStep S_adv s) ρ₀ ρ ≤ (d : WithTop ℕ) := by
    intro ρ₀ ρ d hd
    refine le_trans (gameDistance_mono_step (fun _ _ hst => ?_) ρ₀ ρ) hd
    exact stepFrom_lemma19LinearDesc_le_parityLiftStep S_adv hst
  have hone_step : ∀ (i₀ : Fin p.size) (r : ℕ) (ρ₀ : (V × Fin s) → Option Bool),
      r < t → clauseMu (p.clause i₀) ≤ r → ρ₀ ∈ 𝒜 → correspondsTo g (p.clause i₀) ρ₀ →
      gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign ρ₀ ≤ ((h - w : ℕ) : WithTop ℕ) →
      ∃ (i₁ : Fin p.size) (ρ₁ : (V × Fin s) → Option Bool),
        WeightedPath p (t - r) i₀ i₁ ∧
        clauseMu (p.clause i₁) < r + w * ℓ ∧
        ρ₁ ∈ 𝒜 ∧
        correspondsTo g (p.clause i₁) ρ₁ ∧
        gameDistance 𝒜 (parityLiftStep S_adv s) ρ₀ ρ₁ ≤ ((t : ℕ) : WithTop ℕ) := by
    intro i₀ r ρ₀ hrt hmu₀ hρ₀A hsim₀ hdist₀
    by_contra hno
    have hfail : ∀ (i₁ : Fin p.size) (ρ₁ : (V × Fin s) → Option Bool),
        WeightedPath p (t - r) i₀ i₁ → ρ₁ ∈ 𝒜 → correspondsTo g (p.clause i₁) ρ₁ →
        gameDistance 𝒜 ((lemma19LinearDesc S_adv ρ₀).StepFrom ρ₀) ρ₀ ρ₁ ≤
          ((t : ℕ) : WithTop ℕ) →
        r + w * ℓ ≤ clauseMu (p.clause i₁) := by
      intro i₁ ρ₁ hwp hρ₁A hsim₁ hdist₁
      exact le_of_not_gt fun hlt =>
        hno ⟨i₁, ρ₁, hwp, hlt, hρ₁A, hsim₁, hstep_from_le ρ₀ ρ₁ t hdist₁⟩
    have hbig := claim26_clause_count hg p h𝒜 (lemma19LinearDesc S_adv ρ₀) hrt hmu₀ hsim₀
      (hdist_win ρ₀ hdist₀) hfail
    exact Nat.not_le.2 hpsize hbig
  by_cases hs4ℓ : s ≤ 4 * ℓ
  · have hmu_nil : clauseMu (p.clause lastIdx) ≤ 0 := by rw [hlast_nil, clauseMu_nil]
    have hsim_nil : correspondsTo g (p.clause lastIdx) emptyAssign := by
      rw [hlast_nil]; exact correspondsTo_nil_empty g
    have hdist_ε : gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign emptyAssign ≤
        ((h - w : ℕ) : WithTop ℕ) := by
      rw [gameDistance_self hε_A]; exact bot_le
    obtain ⟨i₁, _, hwp, _, _, _, _⟩ := hone_step lastIdx 0 emptyAssign ht_pos hmu_nil hε_A
      hsim_nil hdist_ε
    have hdep : t ≤ p.depth := by
      have hnd := hwp.nodeDepth_add_le
      rw [Nat.sub_zero] at hnd
      rw [hdepth_eq]
      omega
    have hmul : w * s ^ 2 ≤ 4 * ℓ * p.depth := by
      calc w * s ^ 2 = (w * s) * s := by ring
        _ ≤ (w * s) * (4 * ℓ) := Nat.mul_le_mul_left _ hs4ℓ
        _ = 4 * ℓ * t := by ring
        _ ≤ 4 * ℓ * p.depth := Nat.mul_le_mul_left _ hdep
    exact Nat.not_le.2 hpdepth hmul
  · have hs4ℓ_gt : 4 * ℓ < s := Nat.lt_of_not_ge hs4ℓ
    let k : ℕ := s / (2 * ℓ)
    have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * ℓ)).2 (by omega)
    have h2ℓk_le : 2 * ℓ * k ≤ s := Nat.mul_div_le s (2 * ℓ)
    have hs_lt_next : s < 2 * ℓ * (k + 1) :=
      (Nat.lt_div_mul_add (a := s) (by omega : 0 < 2 * ℓ)).trans_eq (by ring)
    have hloop : ∀ m ≤ k, ∃ (i : Fin p.size) (d : ℕ) (ρ : (V × Fin s) → Option Bool),
        WeightedPath p d lastIdx i ∧
        clauseMu (p.clause i) ≤ w * ℓ * m ∧
        ρ ∈ 𝒜 ∧
        correspondsTo g (p.clause i) ρ ∧
        gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign ρ ≤ ((m * t : ℕ) : WithTop ℕ) ∧
        2 * d + w * ℓ * m * (m - 1) = 2 * m * t := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨lastIdx, 0, emptyAssign, WeightedPath.refl _, ?_, hε_A, ?_, ?_, ?_⟩
        · rw [hlast_nil, clauseMu_nil]; simp
        · rw [hlast_nil]; exact correspondsTo_nil_empty g
        · rw [Nat.zero_mul, gameDistance_self hε_A]; exact le_rfl
        · simp
      | succ m ih =>
        intro hm_le
        have hmk : m < k := Nat.lt_of_succ_le hm_le
        obtain ⟨i_m, d_m, ρ_m, hwp_m, hmu_m, hρA_m, hsim_m, hdist_m, hlen_m⟩ :=
          ih (Nat.le_of_lt hmk)
        have hrt : w * ℓ * m < t := by
          have h1 : ℓ * m < ℓ * k := Nat.mul_lt_mul_of_pos_left hmk (by omega)
          have h2 : 2 * ℓ * m < s := by
            have : 2 * ℓ * m < 2 * ℓ * k := by nlinarith
            exact lt_of_lt_of_le this h2ℓk_le
          dsimp only [t]
          nlinarith
        have hmt_le_hw : m * t ≤ h - w := by
          have h6k : 6 * k ≤ s := by
            have h6 : 6 ≤ 2 * ℓ := by omega
            calc 6 * k ≤ (2 * ℓ) * k := Nat.mul_le_mul_right k h6
              _ ≤ s := h2ℓk_le
          have h6kt : 6 * (k * t) ≤ w * s ^ 2 := by
            calc 6 * (k * t) = (6 * k) * (w * s) := by ring
              _ ≤ s * (w * s) := Nat.mul_le_mul_right _ h6k
              _ = w * s ^ 2 := by ring
          have h6hw : w * s ^ 2 ≤ 6 * (w * s ^ 2 - 2 * w) := by
            have h4 : 4 ≤ s ^ 2 := by nlinarith
            have hws : 4 * w ≤ w * s ^ 2 := by nlinarith
            omega
          have hhw2 : w * s ^ 2 - 2 * w ≤ h - w := by omega
          have h6mt : 6 * (m * t) ≤ 6 * (h - w) := by
            have hmk_mul : m * t ≤ k * t := Nat.mul_le_mul_right t (Nat.le_of_lt hmk)
            nlinarith
          omega
        have hdist_m_hw : gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign ρ_m ≤
            ((h - w : ℕ) : WithTop ℕ) :=
          hdist_m.trans (WithTop.coe_le_coe.2 hmt_le_hw)
        obtain ⟨i', ρ', hwp', hmu', hρA', hsim', hdist'⟩ :=
          hone_step i_m (w * ℓ * m) ρ_m hrt hmu_m hρA_m hsim_m hdist_m_hw
        refine ⟨i', d_m + (t - w * ℓ * m), ρ', hwp_m.trans hwp', ?_, hρA', hsim', ?_, ?_⟩
        · have hmul_succ : w * ℓ * m + w * ℓ = w * ℓ * (m + 1) := by ring
          omega
        · calc gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign ρ'
              ≤ gameDistance 𝒜 (parityLiftStep S_adv s) emptyAssign ρ_m +
                  gameDistance 𝒜 (parityLiftStep S_adv s) ρ_m ρ' :=
                gameDistance_triangle _ _ _
            _ ≤ ((m * t : ℕ) : WithTop ℕ) + ((t : ℕ) : WithTop ℕ) := add_le_add hdist_m hdist'
            _ = (((m + 1) * t : ℕ) : WithTop ℕ) := by
                norm_cast
                ring
        · have hsub_eq : 2 * (d_m + (t - w * ℓ * m)) = 2 * d_m + 2 * t - 2 * (w * ℓ * m) := by
            omega
          have hm1 : m * (m + 1) = m * (m - 1) + 2 * m := by
            cases m with
            | zero => simp
            | succ n => simp; ring
          have hpoly : w * ℓ * (m + 1) * m = w * ℓ * m * (m - 1) + 2 * (w * ℓ * m) := by
            calc w * ℓ * (m + 1) * m = w * ℓ * (m * (m + 1)) := by ring
              _ = w * ℓ * (m * (m - 1) + 2 * m) := by rw [hm1]
              _ = w * ℓ * m * (m - 1) + 2 * (w * ℓ * m) := by ring
          have h2wlm : 2 * (w * ℓ * m) ≤ 2 * t := by omega
          calc 2 * (d_m + (t - w * ℓ * m)) + w * ℓ * (m + 1) * (m + 1 - 1)
              = (2 * d_m + 2 * t - 2 * (w * ℓ * m)) + (w * ℓ * m * (m - 1) + 2 * (w * ℓ * m)) := by
                  simp [hsub_eq, hpoly]
            _ = (2 * d_m + w * ℓ * m * (m - 1)) + 2 * t := by omega
            _ = 2 * m * t + 2 * t := by rw [hlen_m]
            _ = 2 * (m + 1) * t := by ring
    obtain ⟨i_k, d_k, _, hwp_k, _, _, _, _, hlen_k⟩ := hloop k le_rfl
    have hd_le : d_k ≤ p.depth := by
      have hnd := hwp_k.nodeDepth_add_le
      rw [hdepth_eq]
      omega
    have h4ℓ2d : 2 * (4 * ℓ * d_k) = 2 * ℓ * k * w * (4 * s - 2 * ℓ * (k - 1)) := by
      have h2d : 2 * d_k = 2 * k * w * s - w * ℓ * k * (k - 1) :=
        Nat.eq_sub_of_add_eq (hlen_k.trans (by dsimp only [t]; ring))
      have hsub : 2 * ℓ * (k - 1) ≤ 4 * s := by
        calc 2 * ℓ * (k - 1) ≤ 2 * ℓ * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
          _ ≤ s := h2ℓk_le
          _ ≤ 4 * s := by omega
      calc 2 * (4 * ℓ * d_k) = 4 * ℓ * (2 * d_k) := by ring
        _ = 4 * ℓ * (2 * k * w * s - w * ℓ * k * (k - 1)) := by rw [h2d]
        _ = 4 * ℓ * (2 * k * w * s) - 4 * ℓ * (w * ℓ * k * (k - 1)) := Nat.mul_sub _ _ _
        _ = 2 * ℓ * k * w * (4 * s) - 2 * ℓ * k * w * (2 * ℓ * (k - 1)) := by congr 1 <;> ring
        _ = 2 * ℓ * k * w * (4 * s - 2 * ℓ * (k - 1)) := (Nat.mul_sub _ _ _).symm
    have h3s_le : 3 * s ≤ 4 * s - 2 * ℓ * (k - 1) := by
      have hle_s : 2 * ℓ * (k - 1) ≤ s :=
        (Nat.mul_le_mul_left (2 * ℓ) (Nat.sub_le k 1)).trans h2ℓk_le
      omega
    have hs_le_3ℓk : s ≤ 3 * ℓ * k := by
      have h1 : 2 * (k + 1) ≤ 3 * k := by omega
      calc s ≤ 2 * ℓ * (k + 1) := Nat.le_of_lt hs_lt_next
        _ = ℓ * (2 * (k + 1)) := by ring
        _ ≤ ℓ * (3 * k) := Nat.mul_le_mul_left ℓ h1
        _ = 3 * ℓ * k := by ring
    have h2ws2 : 2 * (w * s ^ 2) ≤ 2 * (4 * ℓ * d_k) := by
      calc 2 * (w * s ^ 2) = 2 * w * s * s := by ring
        _ ≤ 2 * w * s * (3 * ℓ * k) := Nat.mul_le_mul_left _ hs_le_3ℓk
        _ = 2 * ℓ * k * w * (3 * s) := by ring
        _ ≤ 2 * ℓ * k * w * (4 * s - 2 * ℓ * (k - 1)) := Nat.mul_le_mul_left _ h3s_le
        _ = 2 * (4 * ℓ * d_k) := h4ℓ2d.symm
    have hfinal : w * s ^ 2 ≤ 4 * ℓ * p.depth := by
      have h1 : w * s ^ 2 ≤ 4 * ℓ * d_k := by omega
      exact h1.trans (Nat.mul_le_mul_left _ hd_le)
    exact Nat.not_le.2 hpdepth hfinal

end Theorem25

/-! ### Explicit Hard Families (`Theorem 27`, `Corollary 28`, `Theorem 29`) -/

section Applications

private def liftClauseByParents {V : Type*} [DecidableEq V] {φ : CNF V}
    (p : ResProof φ) (base : Fin p.size → Clause V) : ℕ → Clause V
  | i =>
    if hi : i < p.size then
      match hpar : p.parents ⟨i, hi⟩ with
      | none => base ⟨i, hi⟩
      | some (i₁, i₂, v) =>
        have hi₁ : i₁.1 < i := by have hv := p.valid ⟨i, hi⟩; rw [hpar] at hv; exact hv.1
        have hi₂ : i₂.1 < i := by have hv := p.valid ⟨i, hi⟩; rw [hpar] at hv; exact hv.2.1
        (liftClauseByParents p base i₁.1).resolvent (liftClauseByParents p base i₂.1) v
    else []

private theorem liftClauseByParents_none {V : Type*} [DecidableEq V] {φ : CNF V}
    (p : ResProof φ) (base : Fin p.size → Clause V) (i : ℕ) (hi : i < p.size)
    (hpar : p.parents ⟨i, hi⟩ = none) :
    liftClauseByParents p base i = base ⟨i, hi⟩ := by
  rw [liftClauseByParents]
  simp only [hi, ↓reduceDIte]
  split
  · rfl
  · simp_all

private theorem liftClauseByParents_some {V : Type*} [DecidableEq V] {φ : CNF V}
    (p : ResProof φ) (base : Fin p.size → Clause V) (i : ℕ) (hi : i < p.size)
    {i₁ i₂ : Fin p.size} {v : V} (hpar : p.parents ⟨i, hi⟩ = some (i₁, i₂, v)) :
    liftClauseByParents p base i =
      (liftClauseByParents p base i₁.1).resolvent (liftClauseByParents p base i₂.1) v := by
  rw [liftClauseByParents]
  simp only [hi, ↓reduceDIte]
  split
  · simp_all
  · rename_i i₁' i₂' v' h
    cases hpar.symm.trans h
    rfl

private theorem toFinset_resolvent {V : Type*} [DecidableEq V] (c₁ c₂ : Clause V) (v : V) :
    (c₁.resolvent c₂ v).toFinset =
      (c₁.toFinset.erase (v, true)) ∪ (c₂.toFinset.erase (v, false)) := by
  ext l
  simp only [Clause.resolvent, List.toFinset_append, List.toFinset_filter,
    Finset.mem_union, Finset.mem_filter, List.mem_toFinset, Finset.mem_erase,
    decide_eq_true_eq]
  tauto

private theorem liftClauseByParents_toFinset {V : Type*} [DecidableEq V] {φ : CNF V}
    (p : ResProof φ) (base : Fin p.size → Clause V)
    (hbase : ∀ i : Fin p.size, p.parents i = none → (base i).toFinset = (p.clause i).toFinset)
    (i : ℕ) (hi : i < p.size) :
    (liftClauseByParents p base i).toFinset = (p.clause ⟨i, hi⟩).toFinset := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hv := p.valid ⟨i, hi⟩
    cases hpar : p.parents ⟨i, hi⟩ with
    | none =>
      rw [liftClauseByParents_none p base i hi hpar]
      exact hbase ⟨i, hi⟩ hpar
    | some trip =>
      rcases trip with ⟨i₁, i₂, v⟩
      rw [hpar] at hv
      dsimp only at hv
      have h1 := ih i₁.1 hv.1 i₁.2
      have h2 := ih i₂.1 hv.2.1 i₂.2
      have hcl : p.clause ⟨i, hi⟩ = (p.clause i₁).resolvent (p.clause i₂) v := hv.2.2.2.2
      rw [liftClauseByParents_some p base i hi hpar, toFinset_resolvent, h1, h2, hcl,
        toFinset_resolvent]

private theorem resProof_transport_toFinset {V : Type*} [DecidableEq V] {φ₁ φ₂ : CNF V}
    (p : ResProof φ₁) (base : Fin p.size → Clause V)
    (hbase_mem : ∀ i : Fin p.size, p.parents i = none → base i ∈ φ₂)
    (hbase_fin : ∀ i : Fin p.size, p.parents i = none →
      (base i).toFinset = (p.clause i).toFinset)
    (hp : p.IsRefutation) :
    ∃ q : ResProof φ₂,
      q.IsRefutation ∧ q.size = p.size ∧ q.width = p.width ∧ q.depth = p.depth := by
  let q : ResProof φ₂ :=
    { size := p.size
      clause := fun i => liftClauseByParents p base i.1
      parents := p.parents
      valid := fun i => by
        have hv := p.valid i
        cases hpar : p.parents i with
        | none =>
          rw [liftClauseByParents_none p base i.1 i.2 hpar]
          exact hbase_mem i hpar
        | some trip =>
          rcases trip with ⟨i₁, i₂, v⟩
          rw [hpar] at hv
          dsimp only at hv
          have hm1 : (v, true) ∈ liftClauseByParents p base i₁.1 := by
            rw [← List.mem_toFinset, liftClauseByParents_toFinset p base hbase_fin i₁.1 i₁.2,
              List.mem_toFinset]
            exact hv.2.2.1
          have hm2 : (v, false) ∈ liftClauseByParents p base i₂.1 := by
            rw [← List.mem_toFinset, liftClauseByParents_toFinset p base hbase_fin i₂.1 i₂.2,
              List.mem_toFinset]
            exact hv.2.2.2.1
          refine ⟨hv.1, hv.2.1, hm1, hm2, ?_⟩
          exact liftClauseByParents_some p base i.1 i.2 hpar }
  have hq_ref : q.IsRefutation := by
    refine ⟨hp.1, ?_⟩
    have hfin : (q.clause ⟨p.size - 1, Nat.sub_lt hp.1 Nat.zero_lt_one⟩).toFinset = ∅ := by
      change (liftClauseByParents p base (p.size - 1)).toFinset = ∅
      rw [liftClauseByParents_toFinset p base hbase_fin _ (Nat.sub_lt hp.1 Nat.zero_lt_one), hp.2]
      simp
    exact (List.toFinset_eq_empty_iff _).1 hfin
  have hq_w : q.width = p.width := by
    refine le_antisymm ?_ ?_
    · rw [ResProof.width_le_iff]
      intro i
      change (liftClauseByParents p base i.1).toFinset.card ≤ p.width
      rw [liftClauseByParents_toFinset p base hbase_fin i.1 i.2]
      exact p.clause_width_le_width i
    · rw [ResProof.width_le_iff]
      intro i
      change (p.clause i).toFinset.card ≤ q.width
      rw [← liftClauseByParents_toFinset p base hbase_fin i.1 i.2]
      exact q.clause_width_le_width i
  have hq_nd : ∀ i : ℕ, q.nodeDepth i = p.nodeDepth i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < p.size
      · have hpar_eq : q.parents ⟨i, hi⟩ = p.parents ⟨i, hi⟩ := rfl
        cases hpar : p.parents ⟨i, hi⟩ with
        | none =>
          change q.nodeDepth (⟨i, hi⟩ : Fin q.size).1 = p.nodeDepth (⟨i, hi⟩ : Fin p.size).1
          rw [ResProof.nodeDepth_axiom (hpar_eq.trans hpar), ResProof.nodeDepth_axiom hpar]
        | some trip =>
          rcases trip with ⟨i₁, i₂, v⟩
          have hv := p.valid ⟨i, hi⟩
          rw [hpar] at hv
          dsimp only at hv
          change q.nodeDepth (⟨i, hi⟩ : Fin q.size).1 = p.nodeDepth (⟨i, hi⟩ : Fin p.size).1
          rw [ResProof.nodeDepth_resolve (hpar_eq.trans hpar), ResProof.nodeDepth_resolve hpar,
            ih i₁.1 hv.1, ih i₂.1 hv.2.1]
      · have hqi : ¬ i < q.size := hi
        rw [ResProof.nodeDepth_of_not_lt hqi, ResProof.nodeDepth_of_not_lt hi]
  have hq_dep : q.depth = p.depth := by
    by_cases hpos : 0 < p.size
    · have hqpos : 0 < q.size := hpos
      rw [ResProof.depth_eq_nodeDepth hqpos, ResProof.depth_eq_nodeDepth hpos]
      exact hq_nd _
    · have hqpos : ¬ 0 < q.size := hpos
      rw [ResProof.depth_eq_zero_of_not_pos hqpos, ResProof.depth_eq_zero_of_not_pos hpos]
  exact ⟨q, hq_ref, rfl, hq_w, hq_dep⟩

private theorem refutable_dedup_iff {V : Type*} [DecidableEq V] {φ : CNF V} {w h : ℕ} :
    ResProof.RefutableInWidthDepth (φ.map List.dedup) w h ↔
      ResProof.RefutableInWidthDepth φ w h := by
  classical
  constructor
  · rintro ⟨p, hp_ref, hp_w, hp_d⟩
    have hex : ∀ i : Fin p.size, p.parents i = none →
        ∃ cl ∈ φ, cl.dedup = p.clause i := fun i hi => by
      have hv := p.valid i
      rw [hi] at hv
      exact List.mem_map.1 hv
    let base : Fin p.size → Clause V := fun i =>
      if hi : p.parents i = none then Classical.choose (hex i hi) else []
    have hmem : ∀ i : Fin p.size, p.parents i = none → base i ∈ φ := fun i hi => by
      dsimp only [base]; split_ifs
      exact (Classical.choose_spec (hex i hi)).1
    have hfin : ∀ i : Fin p.size, p.parents i = none →
        (base i).toFinset = (p.clause i).toFinset := fun i hi => by
      dsimp only [base]; split_ifs
      have heq := (Classical.choose_spec (hex i hi)).2
      rw [← List.toFinset_dedup, heq]
    obtain ⟨q, hq_ref, _, hq_w, hq_d⟩ := resProof_transport_toFinset p base hmem hfin hp_ref
    exact ⟨q, hq_ref, hq_w ▸ hp_w, hq_d ▸ hp_d⟩
  · rintro ⟨p, hp_ref, hp_w, hp_d⟩
    let base : Fin p.size → Clause V := fun i => (p.clause i).dedup
    have hmem : ∀ i : Fin p.size, p.parents i = none → base i ∈ φ.map List.dedup := fun i hi => by
      have hv := p.valid i
      rw [hi] at hv
      exact List.mem_map.2 ⟨p.clause i, hv, rfl⟩
    have hfin : ∀ i : Fin p.size, p.parents i = none →
        (base i).toFinset = (p.clause i).toFinset := fun i _ => List.toFinset_dedup
    obtain ⟨q, hq_ref, _, hq_w, hq_d⟩ := resProof_transport_toFinset p base hmem hfin hp_ref
    exact ⟨q, hq_ref, hq_w ▸ hp_w, hq_d ▸ hp_d⟩

private theorem refutableSizeWidth_dedup {V : Type*} [DecidableEq V] {φ : CNF V} {S w : ℕ}
    (h : ResProof.RefutableInSizeWidth φ S w) :
    ResProof.RefutableInSizeWidth (φ.map List.dedup) S w := by
  obtain ⟨p, hp_ref, hp_s, hp_w⟩ := h
  let base : Fin p.size → Clause V := fun i => (p.clause i).dedup
  have hmem : ∀ i : Fin p.size, p.parents i = none → base i ∈ φ.map List.dedup := fun i hi => by
    have hv := p.valid i
    rw [hi] at hv
    exact List.mem_map.2 ⟨p.clause i, hv, rfl⟩
  have hfin : ∀ i : Fin p.size, p.parents i = none →
      (base i).toFinset = (p.clause i).toFinset := fun i _ => List.toFinset_dedup
  obtain ⟨q, hq_ref, hq_s, hq_w, _⟩ := resProof_transport_toFinset p base hmem hfin hp_ref
  exact ⟨q, hq_ref, hq_s ▸ hp_s, hq_w ▸ hp_w⟩

private theorem cnfLift_length_le {V : Type*} (φ : CNF V) {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool)
    {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k) :
    (cnfLift φ g).length ≤ φ.length * 2 ^ (k * ℓ) := by
  induction φ with
  | nil => simp [cnfLift_nil]
  | cons c cs ih =>
    simp only [cnfLift_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hc := (clauseLift_length_le c g).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ℓ (hk c List.mem_cons_self)))
    have hcs := ih fun d hd => hk d (List.mem_cons_of_mem _ hd)
    change (clauseLift c g).length + (cnfLift cs g).length ≤
      cs.length * 2 ^ (k * ℓ) + 2 ^ (k * ℓ)
    omega

private theorem cnfLift_clause_length_le {V : Type*} (φ : CNF V) {ℓ : ℕ}
    (g : (Fin ℓ → Bool) → Bool) {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k) :
    ∀ d ∈ cnfLift φ g, d.length ≤ k * ℓ := by
  intro d hd
  rw [mem_cnfLift_iff] at hd
  rcases hd with ⟨c, hcφ, hdc⟩
  exact (mem_clauseLift_length_le c g hdc).trans (Nat.mul_le_mul_right ℓ (hk c hcφ))

/-- **Theorem 27 (Theorem 2)**: For all `K ≥ 2` and `n ≥ 2` satisfying
`10 * K ^ 2 * (Nat.log 2 n + 1) ^ 3 ≤ n`, there exists a CNF formula `φ_{n, K}` over
`5 * K * n * Nat.log 2 n` variables that is `O(K * log^2 n)`-CNF of size `n^{O(K log n)}`,
admits a Resolution refutation of size `n^{O(K log n)}` and width `O(K * log^2 n)`, while every
`Res(⊕)` refutation of `φ_{n, K}` has either size at least `2 ^ (n / (40 * (Nat.log 2 n + 1)))`
or depth at least `K ^ 2 * n * Nat.log 2 n / 3200`. -/
theorem theorem27_bussThapen_lifted (K n : ℕ) (hK : 2 ≤ K) (hn : 2 ≤ n)
    (hfit : 10 * K ^ 2 * (Nat.log 2 n + 1) ^ 3 ≤ n) :
    let L := Nat.log 2 n + 1
    let s := K * Nat.log 2 n
    ∃ (φ : CNF ((Fin n × Fin s) × Fin 5)),
      Fintype.card ((Fin n × Fin s) × Fin 5) = 5 * K * n * Nat.log 2 n ∧
      (∀ cl ∈ φ, cl.width ≤ 20 * K * L ^ 2) ∧
      φ.length ≤ n ^ (52 * K * Nat.log 2 n) ∧
      ResProof.RefutableInSizeWidth φ (n ^ (98 * K * Nat.log 2 n)) (35 * K * L ^ 2) ∧
      ∀ p : ResXorProof φ, p.IsRefutation →
        2 ^ (n / (40 * L)) ≤ p.size ∨ K ^ 2 * n * Nat.log 2 n ≤ 3200 * p.depth := by
  intro L s
  obtain ⟨Ψ, hΨ_len, hΨ_w, ⟨p0, hp0_ref, hp0_sz, hp0_w⟩, hΨ_lb⟩ := corollary15_family n hn
  let Ψd := Ψ.map List.dedup
  let φ₁ := cnfLift Ψd (parityGadget s)
  let φ := cnfLift φ₁ maj5
  have hlog_pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  have h2L : 2 ^ L ≤ n ^ 2 := by
    have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ L = 2 * 2 ^ Nat.log 2 n := by simp [L, pow_succ, mul_comm]
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hpow_le
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := by ring
  have hΨd_cl : ∀ c ∈ Ψd, c.length ≤ 4 * L := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have hcard : c₀.dedup.length = Clause.width c₀ := by
      rw [Clause.width, ← List.toFinset_dedup]
      exact (List.toFinset_card_of_nodup c₀.nodup_dedup).symm
    exact hcard ▸ hΨ_w c₀ hc₀
  have hφ₁_cl : ∀ d ∈ φ₁, d.length ≤ 4 * L * s :=
    cnfLift_clause_length_le Ψd (parityGadget s) hΨd_cl
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_prod, Fintype.card_fin, s]; ring
  · have hφ_cl : ∀ d ∈ φ, d.length ≤ (4 * L * s) * 5 :=
      cnfLift_clause_length_le φ₁ maj5 hφ₁_cl
    intro cl hcl
    have hs_le : s ≤ K * L := Nat.mul_le_mul_left K (Nat.le_succ _)
    calc cl.width ≤ cl.length := Clause.width_le_length cl
      _ ≤ (4 * L * s) * 5 := hφ_cl cl hcl
      _ = 20 * L * s := by ring
      _ ≤ 20 * L * (K * L) := Nat.mul_le_mul_left _ hs_le
      _ = 20 * K * L ^ 2 := by ring
  · have hφ₁_len : φ₁.length ≤ Ψd.length * 2 ^ (4 * L * s) :=
      cnfLift_length_le Ψd (parityGadget s) hΨd_cl
    have hφ_len : φ.length ≤ φ₁.length * 2 ^ ((4 * L * s) * 5) :=
      cnfLift_length_le φ₁ maj5 hφ₁_cl
    have hΨd_len : Ψd.length ≤ n ^ 4 := by simp [Ψd, hΨ_len]
    calc φ.length
        ≤ (n ^ 4 * 2 ^ (4 * L * s)) * 2 ^ ((4 * L * s) * 5) :=
          hφ_len.trans (Nat.mul_le_mul_right _ (hφ₁_len.trans (Nat.mul_le_mul_right _ hΨd_len)))
      _ = n ^ 4 * (2 ^ L) ^ (24 * s) := by
          rw [mul_assoc, ← pow_add, show 4 * L * s + 4 * L * s * 5 = L * (24 * s) by ring, pow_mul]
      _ ≤ n ^ 4 * (n ^ 2) ^ (24 * s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L _)
      _ = n ^ (4 + 48 * K * Nat.log 2 n) := by
          rw [← pow_mul, ← pow_add]; congr 1; dsimp only [s]; ring
      _ ≤ n ^ (52 * K * Nat.log 2 n) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hKs : 1 ≤ K * Nat.log 2 n := Nat.mul_pos (by omega) hlog_pos
          nlinarith
  · have href0 : ResProof.RefutableInSizeWidth Ψd (n ^ 4) (5 * L) :=
      refutableSizeWidth_dedup ⟨p0, hp0_ref, hp0_sz, hp0_w⟩
    have href1 : ResProof.RefutableInSizeWidth φ₁ (n ^ 4 * 2 ^ ((5 * L + 1) * s + 1))
        ((5 * L + 1) * s) :=
      lemma6_lifted_resolution (parityGadget s) href0
    have href2 : ResProof.RefutableInSizeWidth φ
        ((n ^ 4 * 2 ^ ((5 * L + 1) * s + 1)) * 2 ^ (((5 * L + 1) * s + 1) * 5 + 1))
        (((5 * L + 1) * s + 1) * 5) :=
      lemma6_lifted_resolution maj5 href1
    rcases href2 with ⟨q, hq_ref, hq_sz, hq_w⟩
    refine ⟨q, hq_ref, hq_sz.trans ?_, hq_w.trans ?_⟩
    · have hs_pos : 1 ≤ s := Nat.mul_pos (by omega) hlog_pos
      have hexp : ((5 * L + 1) * s + 1) + (((5 * L + 1) * s + 1) * 5 + 1) ≤ L * (47 * s) := by
        have hL2 : 2 ≤ L := by omega
        nlinarith
      calc n ^ 4 * 2 ^ ((5 * L + 1) * s + 1) * 2 ^ (((5 * L + 1) * s + 1) * 5 + 1)
          = n ^ 4 * 2 ^ (((5 * L + 1) * s + 1) + (((5 * L + 1) * s + 1) * 5 + 1)) := by
            rw [mul_assoc, ← pow_add]
        _ ≤ n ^ 4 * 2 ^ (L * (47 * s)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
        _ = n ^ 4 * (2 ^ L) ^ (47 * s) := by rw [pow_mul]
        _ ≤ n ^ 4 * (n ^ 2) ^ (47 * s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L _)
        _ = n ^ (4 + 94 * K * Nat.log 2 n) := by
            rw [← pow_mul, ← pow_add]; congr 1; dsimp only [s]; ring
        _ ≤ n ^ (98 * K * Nat.log 2 n) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have hKs : 1 ≤ K * Nat.log 2 n := Nat.mul_pos (by omega) hlog_pos
            nlinarith
    · have hs_le : s ≤ K * L := Nat.mul_le_mul_left K (Nat.le_succ _)
      have hL1 : 1 ≤ L := by omega
      have hKL2 : 1 ≤ K * L ^ 2 := by nlinarith
      have hKL_sq : K * L ≤ K * L ^ 2 := by nlinarith
      nlinarith
  · intro p hp
    have hs2 : 2 ≤ s := by
      calc 2 ≤ K := hK
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * Nat.log 2 n := Nat.mul_le_mul_left K hlog_pos
    let w := n / (40 * L)
    let h := n ^ 2 / (400 * L ^ 2)
    have hL2 : 2 ≤ L := by omega
    have hw_pos : 1 ≤ w := by
      refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
      have hK4 : 4 ≤ K ^ 2 := by nlinarith
      have hL4 : 4 ≤ L ^ 2 := by nlinarith
      have h10_ge : 40 * L ≤ 10 * K ^ 2 * L ^ 3 := by
        calc 40 * L = 40 * 1 * L := by ring
          _ ≤ 10 * K ^ 2 * (L ^ 2 * L) := by
              refine Nat.mul_le_mul (by nlinarith) ?_
              calc L = 1 * L := (one_mul L).symm
                _ ≤ L ^ 2 * L := Nat.mul_le_mul_right L (by omega)
          _ = 10 * K ^ 2 * L ^ 3 := by ring
      simpa using h10_ge.trans hfit
    have hwh : w * s ^ 2 - w ≤ h := by
      have hs_le : s ≤ K * L := Nat.mul_le_mul_left K (Nat.le_succ _)
      have hw40 : 40 * L * w ≤ n := Nat.mul_div_le n (40 * L)
      have h400_le : 400 * L ^ 2 * (w * s ^ 2) ≤ n ^ 2 := by
        calc 400 * L ^ 2 * (w * s ^ 2)
            ≤ 400 * L ^ 2 * (w * (K * L) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left w (Nat.pow_le_pow_left hs_le 2))
          _ = (40 * L * w) * (10 * K ^ 2 * L ^ 3) := by ring
          _ ≤ n * n := Nat.mul_le_mul hw40 hfit
          _ = n ^ 2 := by ring
      have hn2_lt : n ^ 2 < 400 * L ^ 2 * (h + 1) :=
        (Nat.lt_div_mul_add (a := n ^ 2) (b := 400 * L ^ 2) (by positivity)).trans_eq (by ring)
      have hlt : w * s ^ 2 < h + 1 := by
        by_contra hge
        rw [not_lt] at hge
        have hmul := Nat.mul_le_mul_left (400 * L ^ 2) hge
        omega
      omega
    have hnot : ¬ ResProof.RefutableInWidthDepth Ψd w h := by
      rw [refutable_dedup_iff]
      rintro ⟨q, hq_ref, hq_w, hq_d⟩
      have hdep := hΨ_lb q hq_ref hq_w
      exact absurd hdep (Nat.not_lt.2 hq_d)
    rcases theorem25_tradeoff hs2 hwh hnot maj5_is_two_stifling p hp with hsz | hdep
    · exact Or.inl hsz
    · right
      have hn_lt : n < 40 * L * (w + 1) :=
        (Nat.lt_div_mul_add (a := n) (b := 40 * L) (by positivity)).trans_eq (by ring)
      have hn_le_80 : n ≤ 80 * L * w := by nlinarith
      have hL_le_2log : L ≤ 2 * Nat.log 2 n := by omega
      have hn_le_160 : n ≤ 160 * Nat.log 2 n * w := by nlinarith
      calc K ^ 2 * n * Nat.log 2 n
          ≤ K ^ 2 * (160 * Nat.log 2 n * w) * Nat.log 2 n := by gcongr
        _ = 160 * (w * s ^ 2) := by dsimp only [s]; ring
        _ ≤ 160 * (4 * 5 * p.depth) := Nat.mul_le_mul_left _ hdep
        _ = 3200 * p.depth := by ring

private theorem poly11_lt_two_pow (k : ℕ) (hk : 100 ≤ k) : (k + 1) ^ 11 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmul : 20 * (m + 2) ≤ 21 * (m + 1) := by omega
    have hpow : (20 * (m + 2)) ^ 11 ≤ (21 * (m + 1)) ^ 11 := Nat.pow_le_pow_left hmul 11
    have hconst : 21 ^ 11 < 2 * 20 ^ 11 := by norm_num
    have hlt : (m + 2) ^ 11 * 20 ^ 11 < (2 * (m + 1) ^ 11) * 20 ^ 11 := by
      calc (m + 2) ^ 11 * 20 ^ 11 = (20 * (m + 2)) ^ 11 := by ring
        _ ≤ (21 * (m + 1)) ^ 11 := hpow
        _ = 21 ^ 11 * (m + 1) ^ 11 := by ring
        _ < (2 * 20 ^ 11) * (m + 1) ^ 11 := by
            have hpos : 0 < (m + 1) ^ 11 := by positivity
            exact Nat.mul_lt_mul_of_pos_right hconst hpos
        _ = (2 * (m + 1) ^ 11) * 20 ^ 11 := by ring
    have hm11 : (m + 2) ^ 11 < 2 * (m + 1) ^ 11 :=
      Nat.lt_of_mul_lt_mul_right hlt
    calc (m + 1 + 1) ^ 11 = (m + 2) ^ 11 := by ring_nf
      _ < 2 * (m + 1) ^ 11 := hm11
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

private theorem poly10_lt_two_pow (B : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, B * (k + 1) ^ 10 < 2 ^ k := by
  refine ⟨max 100 B, fun k hk => ?_⟩
  have hk100 : 100 ≤ k := le_trans (le_max_left _ _) hk
  have hkB : B ≤ k := le_trans (le_max_right _ _) hk
  calc B * (k + 1) ^ 10 < (k + 1) * (k + 1) ^ 10 := by
        have hpos : 0 < (k + 1) ^ 10 := by positivity
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ = (k + 1) ^ 11 := by ring
    _ < 2 ^ k := poly11_lt_two_pow k hk100

private def cnfMapVars {α β : Type*} (e : α → β) (φ : CNF α) : CNF β :=
  φ.map (List.map fun l => (e l.1, l.2))

private theorem cnfMapVars_length {α β : Type*} (e : α → β) (φ : CNF α) :
    (cnfMapVars e φ).length = φ.length := by
  simp [cnfMapVars]

private theorem resProofMapVars {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {φ : CNF α} (p : ResProof φ) :
    ∃ q : ResProof (cnfMapVars e φ),
      (p.IsRefutation → q.IsRefutation) ∧ q.size = p.size ∧ q.width ≤ p.width := by
  let f : Literal α → Literal β := fun l => (e l.1, l.2)
  let q : ResProof (cnfMapVars e φ) :=
    { size := p.size
      clause := fun i => (p.clause i).map f
      parents := fun i => (p.parents i).map fun (i₁, i₂, v) => (i₁, i₂, e v)
      valid := fun i => by
        have hv := p.valid i
        cases hpar : p.parents i with
        | none =>
          rw [hpar] at hv
          simp only [Option.map_none]
          exact List.mem_map.2 ⟨p.clause i, hv, rfl⟩
        | some trip =>
          rcases trip with ⟨i₁, i₂, v⟩
          rw [hpar] at hv
          dsimp only at hv
          simp only [Option.map_some]
          refine ⟨hv.1, hv.2.1, List.mem_map.2 ⟨(v, true), hv.2.2.1, rfl⟩,
            List.mem_map.2 ⟨(v, false), hv.2.2.2.1, rfl⟩, ?_⟩
          have hfilt : ∀ (b : Bool) (c : Clause α),
              (c.filter fun l => decide (l ≠ (v, b))).map f =
                ((c.map f).filter fun l => decide (l ≠ (e v, b))) := by
            intro b c
            induction c with
            | nil => rfl
            | cons l ls ih =>
              simp only [List.filter_cons, List.map_cons]
              by_cases hl : l = (v, b)
              · subst hl; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                  ↓reduceIte, f, ih]
              · have hl' : f l ≠ (e v, b) := by
                  intro heq; apply hl
                  ext
                  · exact e.injective (congrArg (Prod.fst : Literal β → β) heq)
                  · exact congrArg (Prod.snd : Literal β → Bool) heq
                simp only [ne_eq, hl, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
                  hl', ih]
          rw [hv.2.2.2.2]
          simp only [Clause.resolvent, List.map_append]
          rw [hfilt true (p.clause i₁), hfilt false (p.clause i₂)] }
  have hq_ref : p.IsRefutation → q.IsRefutation := by
    intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    change (p.clause ⟨p.size - 1, _⟩).map f = []
    rw [h2]; rfl
  have hmap_card : ∀ l : Clause α, (l.map f).toFinset.card ≤ l.toFinset.card := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.toFinset_cons]
      by_cases ha : a ∈ as
      · have ha' : f a ∈ as.map f := List.mem_map.2 ⟨a, ha, rfl⟩
        rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha),
          Finset.insert_eq_of_mem (List.mem_toFinset.2 ha')]
        exact ih
      · rw [Finset.card_insert_of_notMem (mt List.mem_toFinset.1 ha)]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
  have hq_w : q.width ≤ p.width := by
    rw [ResProof.width_le_iff]
    intro i
    exact (hmap_card (p.clause i)).trans (p.clause_width_le_width i)
  exact ⟨q, hq_ref, rfl, hq_w⟩

private noncomputable def linearClauseMapVars {α β : Type*}
    (e : α ≃ β) (c : LinearClause α) : LinearClause β :=
  c.map fun eq => ⟨eq.form.mapDomain e, eq.rhs⟩

private theorem linearClause_eval_mapDomain {α β : Type*}
    (e : α ≃ β) (c : LinearClause β) (τ : α → ZMod 2) :
    (linearClauseMapVars e.symm c).eval τ = c.eval (fun b => τ (e.symm b)) := by
  induction c with
  | nil => simp [linearClauseMapVars]
  | cons eq eqs ih =>
    simp only [linearClauseMapVars, List.map_cons, LinearClause.eval_cons,
      LinearEq.eval_eq_decide, LinearForm.eval_mapDomain]
    congr 1

private theorem mem_linearClauseMapVars_iff {α β : Type*}
    (e : α ≃ β) (c : LinearClause β) (f : LinearForm β) (a : ZMod 2) :
    ⟨f.mapDomain e.symm, a⟩ ∈ linearClauseMapVars e.symm c ↔ ⟨f, a⟩ ∈ c := by
  simp only [linearClauseMapVars, List.mem_map]
  constructor
  · rintro ⟨eq', heq', heq⟩
    have hf : eq'.form.mapDomain e.symm = f.mapDomain e.symm := congrArg LinearEq.form heq
    have hr : eq'.rhs = a := congrArg LinearEq.rhs heq
    have heqf : eq'.form = f := by
      ext b
      have := congrFun (congrArg DFunLike.coe hf) (e.symm b)
      simpa [Finsupp.mapDomain_equiv_apply] using this
    rcases eq' with ⟨f', r'⟩
    simp only at heqf hr
    subst heqf hr
    exact heq'
  · intro hmem
    exact ⟨⟨f, a⟩, hmem, rfl⟩

private theorem linearClauseMapVars_resolvent {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (c₁ c₂ : LinearClause β) (f : LinearForm β) (a : ZMod 2) :
    linearClauseMapVars e.symm (c₁.resolvent c₂ f a) =
      (linearClauseMapVars e.symm c₁).resolvent (linearClauseMapVars e.symm c₂)
        (f.mapDomain e.symm) a := by
  let m : LinearEq β → LinearEq α := fun eq => ⟨eq.form.mapDomain e.symm, eq.rhs⟩
  have hm_inj : Function.Injective m := by
    intro eq₁ eq₂ h
    have hf : eq₁.form.mapDomain e.symm = eq₂.form.mapDomain e.symm :=
      congrArg (LinearEq.form : LinearEq α → _) h
    have hr : eq₁.rhs = eq₂.rhs := congrArg (LinearEq.rhs : LinearEq α → ZMod 2) h
    have heqf : eq₁.form = eq₂.form := by
      ext b
      have := congrFun (congrArg DFunLike.coe hf) (e.symm b)
      simpa [Finsupp.mapDomain_equiv_apply] using this
    cases eq₁; cases eq₂; simp_all
  have hfilt : ∀ (x₀ : LinearEq β) (cs : LinearClause β),
      (cs.filter fun x => decide (x ≠ x₀)).map m =
        ((cs.map m).filter fun x => decide (x ≠ m x₀)) := by
    intro x₀ cs
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons]
      by_cases hx : x = x₀
      · subst hx; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, ih]
      · have hx' : m x ≠ m x₀ := fun h => hx (hm_inj h)
        simp only [ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
          hx', ih]
  simp only [linearClauseMapVars, LinearClause.resolvent_eq, List.map_append]
  rw [hfilt ⟨f, a⟩ c₁, hfilt ⟨f, a + 1⟩ c₂]

private theorem clauseToLinear_mapVars {α β : Type*}
    (e : α ≃ β) (c : Clause α) :
    linearClauseMapVars e.symm (clauseToLinear (c.map fun l => (e l.1, l.2))) =
      clauseToLinear c := by
  classical
  induction c with
  | nil => simp [clauseToLinear_nil, linearClauseMapVars]
  | cons l ls ih =>
    simp only [List.map_cons, clauseToLinear_cons, linearClauseMapVars]
    congr 1
    · rcases l with ⟨v, b⟩
      simp [literalToLinearEq_eq, Finsupp.mapDomain_single]

private theorem resXorProof_pullback {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {φ : CNF α} (p : ResXorProof (cnfMapVars e φ)) :
    ∃ q : ResXorProof φ,
      (p.IsRefutation → q.IsRefutation) ∧ q.size = p.size ∧ q.depth = p.depth := by
  let q : ResXorProof φ :=
    { size := p.size
      clause := fun i => linearClauseMapVars e.symm (p.clause i)
      rule := fun i => match p.rule i with
        | .axiomClause c => .axiomClause (c.map fun l => (e.symm l.1, l.2))
        | .resolve i₁ i₂ f a => .resolve i₁ i₂ (f.mapDomain e.symm) a
        | .weaken i₁ => .weaken i₁
      valid := fun i => by
        have hv := p.valid i
        cases hr : p.rule i with
        | axiomClause c =>
          rw [hr] at hv
          dsimp only at hv ⊢
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hv.1
          have hcm : (List.map (fun l : α × Bool => (e l.1, l.2)) c₀).map
              (fun l : β × Bool => (e.symm l.1, l.2)) = c₀ := by
            simp [List.map_map, Function.comp_def]
          rw [hcm]
          refine ⟨hc₀, ?_⟩
          rw [hv.2]
          exact clauseToLinear_mapVars e c₀
        | resolve i₁ i₂ f a =>
          rw [hr] at hv
          dsimp only at hv ⊢
          rcases hv with ⟨hi₁, hi₂, hm1, hm2, hres⟩
          refine ⟨hi₁, hi₂, (mem_linearClauseMapVars_iff e _ f a).2 hm1,
            (mem_linearClauseMapVars_iff e _ f (a + 1)).2 hm2, ?_⟩
          rw [hres, linearClauseMapVars_resolvent]
        | weaken i₁ =>
          rw [hr] at hv
          dsimp only at hv ⊢
          rcases hv with ⟨hi₁, hsem, hvars⟩
          refine ⟨hi₁, fun τ hτ => ?_, fun g hg a ha => ?_⟩
          · rw [linearClause_eval_mapDomain] at hτ ⊢
            exact hsem (fun b => τ (e.symm b)) hτ
          · rw [LinearClause.mem_forms_iff] at hg
            obtain ⟨eq', heq_mem, rfl⟩ := hg
            obtain ⟨⟨f, r⟩, hfr_mem, rfl⟩ := List.mem_map.1 heq_mem
            have hf_form : f ∈ (p.clause i).forms :=
              LinearClause.mem_forms_iff.2 ⟨⟨f, r⟩, hfr_mem, rfl⟩
            have ha' : a ∈ (f.mapDomain e.symm).support := ha
            obtain ⟨b, hb_sup, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha')
            have hb_vars : b ∈ (cnfMapVars e φ).vars := hvars f hf_form b hb_sup
            dsimp only [CNF.vars, cnfMapVars] at hb_vars
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb_vars
            rw [List.mem_flatten] at hl
            obtain ⟨c, hc, hlc⟩ := hl
            obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
            obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hlc
            rw [Equiv.symm_apply_apply]
            exact List.mem_map.2 ⟨l₀, List.mem_flatten.2 ⟨c₀, hc₀, hl₀⟩, rfl⟩ }
  have hq_ref : p.IsRefutation → q.IsRefutation := by
    intro ⟨hp_pos, hp_nil⟩
    refine ⟨hp_pos, ?_⟩
    change linearClauseMapVars e.symm (p.clause ⟨p.size - 1, Nat.sub_lt hp_pos Nat.zero_lt_one⟩) =
      []
    rw [hp_nil]
    rfl
  have hq_nd : ∀ i : ℕ, q.nodeDepth i = p.nodeDepth i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < p.size
      · cases hr : p.rule ⟨i, hi⟩ with
        | axiomClause c =>
          have hqr : q.rule ⟨i, hi⟩ = .axiomClause (c.map fun l => (e.symm l.1, l.2)) := by
            simp [q, hr]
          change q.nodeDepth (⟨i, hi⟩ : Fin q.size).1 = p.nodeDepth (⟨i, hi⟩ : Fin p.size).1
          rw [ResXorProof.nodeDepth_axiom hqr, ResXorProof.nodeDepth_axiom hr]
        | weaken i₁ =>
          have hv := p.valid ⟨i, hi⟩; rw [hr] at hv; dsimp only at hv
          have hqr : q.rule ⟨i, hi⟩ = .weaken i₁ := by simp [q, hr]
          change q.nodeDepth (⟨i, hi⟩ : Fin q.size).1 = p.nodeDepth (⟨i, hi⟩ : Fin p.size).1
          rw [ResXorProof.nodeDepth_weaken hqr, ResXorProof.nodeDepth_weaken hr, ih i₁ hv.1]
        | resolve i₁ i₂ f a =>
          have hv := p.valid ⟨i, hi⟩; rw [hr] at hv; dsimp only at hv
          have hqr : q.rule ⟨i, hi⟩ = .resolve i₁ i₂ (f.mapDomain e.symm) a := by simp [q, hr]
          change q.nodeDepth (⟨i, hi⟩ : Fin q.size).1 = p.nodeDepth (⟨i, hi⟩ : Fin p.size).1
          rw [ResXorProof.nodeDepth_resolve hqr, ResXorProof.nodeDepth_resolve hr,
            ih i₁ hv.1, ih i₂ hv.2.1]
      · have hqi : ¬ i < q.size := hi
        rw [ResXorProof.nodeDepth_of_not_lt hqi, ResXorProof.nodeDepth_of_not_lt hi]
  have hq_dep : q.depth = p.depth := by
    by_cases hpos : 0 < p.size
    · have hqpos : 0 < q.size := hpos
      rw [ResXorProof.depth_eq_nodeDepth hqpos, ResXorProof.depth_eq_nodeDepth hpos]
      exact hq_nd _
    · have hqpos : ¬ 0 < q.size := hpos
      rw [ResXorProof.depth_eq_zero_of_not_pos hqpos, ResXorProof.depth_eq_zero_of_not_pos hpos]
  exact ⟨q, hq_ref, rfl, hq_dep⟩

private theorem cor28_size_exp_lt {n k K L C d B : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hkL : k ≤ L)
    (hB_def : B = 20000000 * (d + 1) ^ 2 + 20000 * (C + 1) ^ 2 + 1000)
    (hfit : 10 * K ^ 2 * L ^ 3 ≤ n) (hBn : B * L ^ 10 < n) :
    C + 1 + 98 * d * K * k ^ 2 < n / (40 * L) := by
  have hkL3 : L * (C + 1 + 98 * d * K * k ^ 2 + 1) ≤
      ((C + 1) + 98 * d + 1) * K * L ^ 3 := by
    have h1 : L ≤ K * L ^ 3 := by
      calc L = 1 * L * 1 := by ring
        _ ≤ K * L * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hK le_rfl) (Nat.one_le_pow 2 L hL)
        _ = K * L ^ 3 := by ring
    have ht1 : L * (C + 1) ≤ (C + 1) * K * L ^ 3 := by nlinarith
    have hk2 : k ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hkL 2
    have ht2 : L * (98 * d * K * k ^ 2) ≤ 98 * d * K * L ^ 3 := by
      calc L * (98 * d * K * k ^ 2) = 98 * d * K * (L * k ^ 2) := by ring
        _ ≤ 98 * d * K * (L * L ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left L hk2)
        _ = 98 * d * K * L ^ 3 := by ring
    calc L * (C + 1 + 98 * d * K * k ^ 2 + 1)
        = L * (C + 1) + L * (98 * d * K * k ^ 2) + L := by ring
      _ ≤ (C + 1) * K * L ^ 3 + 98 * d * K * L ^ 3 + K * L ^ 3 :=
          Nat.add_le_add (Nat.add_le_add ht1 ht2) h1
      _ = ((C + 1) + 98 * d + 1) * K * L ^ 3 := by ring
  have hcoef : (40 * ((C + 1) + 98 * d + 1)) ^ 2 ≤ 10 * B := by subst hB_def; nlinarith
  have hL13 : L ^ 6 ≤ L ^ 13 := Nat.pow_le_pow_right hL (by decide)
  have hsq_lt : (40 * L * (C + 1 + 98 * d * K * k ^ 2 + 1)) ^ 2 < n ^ 2 := by
    calc (40 * L * (C + 1 + 98 * d * K * k ^ 2 + 1)) ^ 2
        = (40 * (L * (C + 1 + 98 * d * K * k ^ 2 + 1))) ^ 2 := by ring
      _ ≤ (40 * (((C + 1) + 98 * d + 1) * K * L ^ 3)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 40 hkL3) 2
      _ = (40 * ((C + 1) + 98 * d + 1)) ^ 2 * K ^ 2 * L ^ 6 := by ring
      _ ≤ (10 * B) * K ^ 2 * L ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
      _ ≤ (10 * B) * K ^ 2 * L ^ 13 := Nat.mul_le_mul_left _ hL13
      _ = (B * L ^ 10) * (10 * K ^ 2 * L ^ 3) := by ring
      _ < n * (10 * K ^ 2 * L ^ 3) :=
          Nat.mul_lt_mul_of_pos_right hBn (by positivity)
      _ ≤ n * n := Nat.mul_le_mul_left n hfit
      _ = n ^ 2 := by ring
  have hmul_lt : 40 * L * (C + 1 + 98 * d * K * k ^ 2 + 1) < n := by
    by_contra hge
    rw [not_lt] at hge
    have h2 := Nat.mul_le_mul hge hge
    nlinarith
  have hle_div : C + 1 + 98 * d * K * k ^ 2 + 1 ≤ n / (40 * L) :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by nlinarith)
  omega

private theorem cor28_depth_contradiction {δ : ℝ} (hδ : 0 < δ)
    {n m k K L p_dep : ℕ} (hk : 100 ≤ k) (hL_le : L ≤ 2 * k) (hk_le_L : k ≤ L) (hK : 1 ≤ K)
    (hm_eq : m = 5 * K * n * k) (h2k_n : 2 ^ k ≤ m)
    (hfit : 10 * K ^ 2 * L ^ 3 ≤ n) (hn_lt_20K : n < 20 * K ^ 2 * L ^ 3)
    (hceil : Nat.ceil ((1600000 : ℝ) ^ δ⁻¹) ≤ k)
    (hdep_le : p_dep ≤ ⌊(m : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 m) ^ ((4 : ℝ) / 3 + δ)⌋₊)
    (hbig_dep : K ^ 2 * n * k ≤ 3200 * p_dep) : False := by
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos_nat
  have hL_pos : 0 < L := by omega
  have hn_pos_nat : 0 < n :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hK 2)) (pow_pos hL_pos 3)) hfit
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos_nat
  have hm_pos_nat : 0 < m := by
    rw [hm_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hn_pos_nat) hk_pos_nat
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos_nat
  have hm2_nat : 2 * m ^ 2 * k ≤ 5 * n ^ 3 := by
    have hm_sq : m ^ 2 = 25 * K ^ 2 * n ^ 2 * k ^ 2 := by rw [hm_eq]; ring
    have h10k3 : 10 * K ^ 2 * k ^ 3 ≤ n :=
      (Nat.mul_le_mul_left (10 * K ^ 2) (Nat.pow_le_pow_left hk_le_L 3)).trans hfit
    calc 2 * m ^ 2 * k = 5 * (10 * K ^ 2 * k ^ 3) * n ^ 2 := by rw [hm_sq]; ring
      _ ≤ 5 * n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 h10k3)
      _ = 5 * n ^ 3 := by ring
  have hm2_real : (m : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 3 / (k : ℝ) := by
    have hm2_r : 2 * (m : ℝ) ^ 2 * (k : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by exact_mod_cast hm2_nat
    rw [le_div_iff₀ hk_pos]; nlinarith
  have hm43_le : (m : ℝ) ^ ((4 : ℝ) / 3) ≤ 3 * (n : ℝ) ^ 2 / (k : ℝ) ^ ((2 : ℝ) / 3) := by
    have hr1 : (m : ℝ) ^ ((4 : ℝ) / 3) = ((m : ℝ) ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul (le_of_lt hm_pos)]; norm_num
    have hr2 : ((m : ℝ) ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) ≤
        (3 * (n : ℝ) ^ 3 / (k : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by simpa using hm2_real) (by norm_num)
    have hr3 : (3 * (n : ℝ) ^ 3 / (k : ℝ)) ^ ((2 : ℝ) / 3) =
        (3 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) ^ 3) ^ ((2 : ℝ) / 3) / (k : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [Real.div_rpow (by positivity) (le_of_lt hk_pos),
        Real.mul_rpow (by norm_num) (by positivity)]
    have h3_le : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 3)
    have hn3_eq : ((n : ℝ) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
    have hmul_le : (3 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 3 * (n : ℝ) ^ 2 := by
      rw [hn3_eq]; exact mul_le_mul_of_nonneg_right h3_le (by positivity)
    exact hr1.trans_le (hr2.trans (hr3.trans_le
      (div_le_div_of_nonneg_right hmul_le (by positivity))))
  have hlog_ge : (k : ℝ) ≤ Real.logb 2 m := by
    have h2k_le_m : ((2 : ℝ) ^ k) ≤ m := by exact_mod_cast h2k_n
    have hlog_2k : Real.logb 2 ((2 : ℝ) ^ k) = k := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact hlog_2k ▸ Real.logb_le_logb_of_le (by norm_num) (by positivity) h2k_le_m
  have hden_ge : (k : ℝ) ^ ((4 : ℝ) / 3 + δ) ≤ (Real.logb 2 m) ^ ((4 : ℝ) / 3 + δ) :=
    Real.rpow_le_rpow (le_of_lt hk_pos) hlog_ge (by linarith)
  have hden_pos : (0 : ℝ) < (Real.logb 2 m) ^ ((4 : ℝ) / 3 + δ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le hk_pos hlog_ge) _
  have hdep_le_real : (p_dep : ℝ) ≤
      (m : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 m) ^ ((4 : ℝ) / 3 + δ) :=
    (Nat.cast_le.2 hdep_le).trans (Nat.floor_le (div_nonneg (by positivity) hden_pos.le))
  have hdep_bound : (p_dep : ℝ) ≤ 3 * (n : ℝ) ^ 2 / (k : ℝ) ^ (2 + δ) := by
    have hradd : (k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((4 : ℝ) / 3 + δ) = (k : ℝ) ^ (2 + δ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    calc (p_dep : ℝ)
        ≤ (m : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 m) ^ ((4 : ℝ) / 3 + δ) := hdep_le_real
      _ ≤ (3 * (n : ℝ) ^ 2 / (k : ℝ) ^ ((2 : ℝ) / 3)) / (k : ℝ) ^ ((4 : ℝ) / 3 + δ) :=
          div_le_div₀ (by positivity) hm43_le (by positivity) hden_ge
      _ = 3 * (n : ℝ) ^ 2 / ((k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((4 : ℝ) / 3 + δ)) := by
        rw [div_div]
      _ = 3 * (n : ℝ) ^ 2 / (k : ℝ) ^ (2 + δ) := by rw [hradd]
  have hbig_dep_real : (K : ℝ) ^ 2 * n * k ≤ 3200 * p_dep := by exact_mod_cast hbig_dep
  have hk2d : (k : ℝ) ^ (2 + δ) = (k : ℝ) ^ 2 * (k : ℝ) ^ δ := by
    rw [Real.rpow_add hk_pos, Real.rpow_two]
  have hprod_le : (K : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) ^ δ ≤ 9600 * (n : ℝ) := by
    have hpos_kd : 0 < (k : ℝ) ^ (2 + δ) := Real.rpow_pos_of_pos hk_pos _
    have hmul : (K : ℝ) ^ 2 * n * k * (k : ℝ) ^ (2 + δ) ≤ 9600 * (n : ℝ) ^ 2 := by
      have hstep : 3200 * (p_dep : ℝ) ≤ 9600 * (n : ℝ) ^ 2 / (k : ℝ) ^ (2 + δ) := by
        calc 3200 * (p_dep : ℝ) ≤ 3200 * (3 * (n : ℝ) ^ 2 / (k : ℝ) ^ (2 + δ)) :=
              mul_le_mul_of_nonneg_left hdep_bound (by norm_num)
          _ = 9600 * (n : ℝ) ^ 2 / (k : ℝ) ^ (2 + δ) := by ring
      exact (le_div_iff₀ hpos_kd).1 (hbig_dep_real.trans hstep)
    have hmul' : ((K : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) ^ δ) * (n : ℝ) ≤
        (9600 * (n : ℝ)) * (n : ℝ) := by
      calc ((K : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) ^ δ) * (n : ℝ)
          = (K : ℝ) ^ 2 * (n : ℝ) * (k : ℝ) * ((k : ℝ) ^ 2 * (k : ℝ) ^ δ) := by ring
        _ = (K : ℝ) ^ 2 * (n : ℝ) * (k : ℝ) * (k : ℝ) ^ (2 + δ) := by rw [hk2d]
        _ ≤ 9600 * (n : ℝ) ^ 2 := hmul
        _ = (9600 * (n : ℝ)) * (n : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul' hn_pos
  have hn_lt_160 : (n : ℝ) < 160 * (K : ℝ) ^ 2 * (k : ℝ) ^ 3 := by
    have hnat : n < 160 * K ^ 2 * k ^ 3 := by
      calc n < 20 * K ^ 2 * L ^ 3 := hn_lt_20K
        _ ≤ 20 * K ^ 2 * (2 * k) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 3)
        _ = 160 * K ^ 2 * k ^ 3 := by ring
    exact_mod_cast hnat
  have hk_delta_ge : (1600000 : ℝ) ≤ (k : ℝ) ^ δ := by
    have hk1 : ((Nat.ceil ((1600000 : ℝ) ^ δ⁻¹) : ℕ) : ℝ) ≤ k := by exact_mod_cast hceil
    exact (Real.rpow_inv_le_iff_of_pos (by norm_num)
      (le_of_lt hk_pos) hδ).1 ((Nat.le_ceil _).trans hk1)
  have hlow : 1600000 * ((K : ℝ) ^ 2 * (k : ℝ) ^ 3) ≤
      (K : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) ^ δ :=
    (by ring : 1600000 * ((K : ℝ) ^ 2 * (k : ℝ) ^ 3) =
        (K : ℝ) ^ 2 * (k : ℝ) ^ 3 * 1600000).trans_le
      (mul_le_mul_of_nonneg_left hk_delta_ge (by positivity))
  have hpos_Kk : 0 < (K : ℝ) ^ 2 * (k : ℝ) ^ 3 := by positivity
  linarith

/-- **Corollary 28 (Corollary 3)**: For every `δ > 0`, `Depth-(m^{4/3} / log^{4/3 + δ} m) Res(⊕)`
does not `p`-simulate Resolution: for all `C, d, M : ℕ`, there exists an `m ≥ M` and a CNF
formula `φ` over `Fin m` admitting a polynomial-time/size-`S_res` Resolution refutation while
admitting no `Res(⊕)` refutation of depth `≤ m^{4/3} / log^{4/3 + δ} m` and size
`≤ C * S_res^d + C`. -/
theorem corollary28_depth_supercritical_separation
    (δ : ℝ) (hδ : 0 < δ) (C d M : ℕ) :
    ∃ (m : ℕ) (φ : CNF (Fin m)) (S_res w_res : ℕ),
      M ≤ m ∧ 2 ≤ m ∧
      φ.length ≤ S_res ∧
      ResProof.RefutableInSizeWidth φ S_res w_res ∧
      ¬ DepthResXorRefutable φ
        ⌊(m : ℝ) ^ ((4 : ℝ) / 3) / (Real.logb 2 m) ^ ((4 : ℝ) / 3 + δ)⌋₊
        (C * S_res ^ d + C) := by
  let B : ℕ := 20000000 * (d + 1) ^ 2 + 20000 * (C + 1) ^ 2 + 1000
  obtain ⟨k₀, hk₀⟩ := poly10_lt_two_pow B
  let k₁ : ℕ := Nat.ceil ((1600000 : ℝ) ^ δ⁻¹) + 1
  let k : ℕ := max (max k₀ k₁) (max 100 (M + 20))
  have hk_k₀ : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_k₁ : k₁ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk100 : 100 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hkM : M + 20 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  let n : ℕ := 2 ^ k
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlog_n : Nat.log 2 n = k := Nat.log_pow (by decide) k
  let L : ℕ := Nat.log 2 n + 1
  have hL_eq : L = k + 1 := by simp [L, hlog_n]
  have hBn : B * L ^ 10 < n := by rw [hL_eq]; exact hk₀ k hk_k₀
  let K : ℕ := Nat.sqrt (n / (10 * L ^ 3))
  have hK10 : 10 ≤ K := by
    refine (Nat.le_sqrt).2 ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    have hB1000 : 1000 * L ^ 3 ≤ B * L ^ 10 := by
      have hL7 : 1 ≤ L ^ 7 := Nat.one_le_pow 7 L (by omega)
      calc 1000 * L ^ 3 ≤ B * L ^ 3 := Nat.mul_le_mul_right _ (by dsimp [B]; omega)
        _ = B * L ^ 3 * 1 := by ring
        _ ≤ B * L ^ 3 * L ^ 7 := Nat.mul_le_mul_left _ hL7
        _ = B * L ^ 10 := by ring
    omega
  have hK2 : 2 ≤ K := by omega
  have hfit : 10 * K ^ 2 * L ^ 3 ≤ n := by
    have hsq : K ^ 2 ≤ n / (10 * L ^ 3) := by
      simpa [pow_two] using Nat.sqrt_le (n / (10 * L ^ 3))
    calc 10 * K ^ 2 * L ^ 3 = (10 * L ^ 3) * K ^ 2 := by ring
      _ ≤ (10 * L ^ 3) * (n / (10 * L ^ 3)) := Nat.mul_le_mul_left _ hsq
      _ ≤ n := Nat.mul_div_le n (10 * L ^ 3)
  have hn_lt_20K : n < 20 * K ^ 2 * L ^ 3 := by
    have hdiv_lt : n / (10 * L ^ 3) < (K + 1) ^ 2 := by
      simpa [K, pow_two] using Nat.lt_succ_sqrt (n / (10 * L ^ 3))
    have hK2_le : (K + 1) ^ 2 ≤ 2 * K ^ 2 := by nlinarith
    have hsucc : n / (10 * L ^ 3) + 1 ≤ 2 * K ^ 2 := by omega
    have hn_lt : n < (10 * L ^ 3) * (n / (10 * L ^ 3) + 1) :=
      (Nat.lt_div_mul_add (a := n) (b := 10 * L ^ 3) (by positivity)).trans_eq (by ring)
    exact hn_lt.trans_le ((Nat.mul_le_mul_left _ hsucc).trans_eq (by ring))
  obtain ⟨φ₀, hcard₀, _, hφ₀_len, ⟨p₀, hp₀_ref, hp₀_sz, hp₀_w⟩, hφ₀_lb⟩ :=
    theorem27_bussThapen_lifted K n hK2 hn2 hfit
  let s := K * Nat.log 2 n
  let m := Fintype.card ((Fin n × Fin s) × Fin 5)
  let e : ((Fin n × Fin s) × Fin 5) ≃ Fin m := Fintype.equivFin _
  let φ := cnfMapVars e φ₀
  let S_res := n ^ (98 * K * Nat.log 2 n)
  let w_res := 35 * K * L ^ 2
  have hm_eq : m = 5 * K * n * Nat.log 2 n := hcard₀
  have hnk : n ≤ m := by
    rw [hm_eq, hlog_n]
    have h5Kk : 1 ≤ 5 * K * k := by nlinarith
    calc n = 1 * n := (one_mul n).symm
      _ ≤ (5 * K * k) * n := Nat.mul_le_mul_right n h5Kk
      _ = 5 * K * n * k := by ring
  have hmM : M ≤ m := (by omega : M ≤ k).trans (Nat.lt_two_pow_self.le.trans hnk)
  have hm2 : 2 ≤ m := hn2.trans hnk
  have hφ_len : φ.length ≤ S_res := by
    rw [cnfMapVars_length]
    exact hφ₀_len.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have hres_sw : ResProof.RefutableInSizeWidth φ S_res w_res := by
    obtain ⟨q, hq_ref, hq_sz, hq_w⟩ := resProofMapVars e p₀
    exact ⟨q, hq_ref hp₀_ref, hq_sz ▸ hp₀_sz, hq_w.trans hp₀_w⟩
  refine ⟨m, φ, S_res, w_res, hmM, hm2, hφ_len, hres_sw, ?_⟩
  rintro ⟨q, hq_ref, hq_dep, hq_sz⟩
  obtain ⟨p, hp_ref, hp_sz, hp_dep⟩ := resXorProof_pullback e q
  rcases hφ₀_lb p (hp_ref hq_ref) with hbig_sz | hbig_dep
  · have hS_eq : S_res = 2 ^ (98 * K * k ^ 2) := by
      dsimp only [S_res, n]; rw [hlog_n, ← pow_mul]; congr 1; ring
    have hS_pos : 1 ≤ S_res := Nat.one_le_pow _ n (by omega)
    have hSd_pos : 1 ≤ S_res ^ d := Nat.one_le_pow d S_res hS_pos
    have hCS_le : C * S_res ^ d + C ≤ 2 ^ (C + 1 + 98 * d * K * k ^ 2) := by
      have hC_le : C ≤ C * S_res ^ d := Nat.le_mul_of_pos_right C hSd_pos
      have h2C_pow : 2 * C ≤ 2 ^ (C + 1) :=
        (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans_eq (by rw [pow_succ, mul_comm])
      calc C * S_res ^ d + C ≤ 2 * C * S_res ^ d := by linarith
        _ ≤ 2 ^ (C + 1) * (2 ^ (98 * K * k ^ 2)) ^ d := Nat.mul_le_mul h2C_pow (by rw [hS_eq])
        _ = 2 ^ (C + 1 + 98 * d * K * k ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hexp_lt : C + 1 + 98 * d * K * k ^ 2 < n / (40 * L) :=
      cor28_size_exp_lt (by omega) (by omega) (by omega) rfl hfit hBn
    have hpow_lt : 2 ^ (C + 1 + 98 * d * K * k ^ 2) < 2 ^ (n / (40 * L)) :=
      Nat.pow_lt_pow_right (by decide) hexp_lt
    have : p.size < p.size := calc
      p.size = q.size := hp_sz
      _ ≤ C * S_res ^ d + C := hq_sz
      _ ≤ 2 ^ (C + 1 + 98 * d * K * k ^ 2) := hCS_le
      _ < 2 ^ (n / (40 * L)) := hpow_lt
      _ ≤ p.size := hbig_sz
    exact Nat.lt_irrefl _ this
  · have hm_eq_k : m = 5 * K * n * k := by simpa [hlog_n] using hm_eq
    have hbig_k : K ^ 2 * n * k ≤ 3200 * p.depth := by simpa [hlog_n] using hbig_dep
    exact cor28_depth_contradiction hδ hk100 (by omega) (by omega) (by omega) hm_eq_k hnk
      hfit hn_lt_20K (by omega) (hp_dep ▸ hq_dep) hbig_k

/-- **Theorem 29 (Theorem 4)**: Lifting any `c₀`-CNF `ψ` requiring Resolution width `> w`
by `⊕_K ∘ Maj₅` (`K ≥ 2`) produces a `(5 K c₀)`-CNF `φ` of size `≤ |ψ| * 2^{6 K c₀}`
(and inheriting any Resolution size/width upper bound `(S, u)` of `ψ` up to
`S * 2^{6(u+1)K + 7}` and width `5(u+1)K + 5`) such that every `Res(⊕)` refutation of `φ`
has size `≥ 2^w` or depth `≥ w K^2 / 20`. -/
theorem theorem29_general_width_tradeoff {V : Type*} [Finite V] [DecidableEq V]
    (ψ : CNF V) (c₀ w K : ℕ) (hK : 2 ≤ K) (hc₀ : ∀ cl ∈ ψ, cl.width ≤ c₀)
    (h_width_lb : ∀ q : ResProof ψ, q.IsRefutation → w < q.width) :
    let φ : CNF ((V × Fin K) × Fin 5) :=
      cnfLift (cnfLift (ψ.map List.dedup) (parityGadget K)) maj5
    (∀ cl ∈ φ, cl.width ≤ 5 * K * c₀) ∧
    φ.length ≤ ψ.length * 2 ^ (6 * K * c₀) ∧
    (∀ S u, ResProof.RefutableInSizeWidth ψ S u →
      ResProof.RefutableInSizeWidth φ (S * 2 ^ (6 * (u + 1) * K + 7)) (5 * (u + 1) * K + 5)) ∧
    ∀ p : ResXorProof φ, p.IsRefutation →
      2 ^ w ≤ p.size ∨ w * K ^ 2 ≤ 20 * p.depth := by
  intro φ
  let ψd := ψ.map List.dedup
  let φ₁ := cnfLift ψd (parityGadget K)
  have hψd_cl : ∀ c ∈ ψd, c.length ≤ c₀ := by
    intro c hc
    obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 hc
    have hcard : c₁.dedup.length = Clause.width c₁ := by
      rw [Clause.width, ← List.toFinset_dedup]
      exact (List.toFinset_card_of_nodup c₁.nodup_dedup).symm
    rw [hcard]
    exact hc₀ c₁ hc₁
  have hφ₁_cl : ∀ d ∈ φ₁, d.length ≤ c₀ * K := cnfLift_clause_length_le ψd (parityGadget K) hψd_cl
  have hφ_cl : ∀ d ∈ φ, d.length ≤ (c₀ * K) * 5 := cnfLift_clause_length_le φ₁ maj5 hφ₁_cl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cl hcl
    calc cl.width ≤ cl.length := Clause.width_le_length cl
      _ ≤ (c₀ * K) * 5 := hφ_cl cl hcl
      _ = 5 * K * c₀ := by ring
  · have hφ₁_len : φ₁.length ≤ ψd.length * 2 ^ (c₀ * K) :=
      cnfLift_length_le ψd (parityGadget K) hψd_cl
    have hφ_len : φ.length ≤ φ₁.length * 2 ^ ((c₀ * K) * 5) :=
      cnfLift_length_le φ₁ maj5 hφ₁_cl
    have hψd_len : ψd.length ≤ ψ.length := by simp [ψd]
    calc φ.length
        ≤ (ψ.length * 2 ^ (c₀ * K)) * 2 ^ ((c₀ * K) * 5) :=
          hφ_len.trans (Nat.mul_le_mul_right _ (hφ₁_len.trans (Nat.mul_le_mul_right _ hψd_len)))
      _ = ψ.length * 2 ^ (c₀ * K + (c₀ * K) * 5) := by rw [mul_assoc, ← pow_add]
      _ = ψ.length * 2 ^ (6 * K * c₀) := by ring_nf
  · intro S u href
    have href_d : ResProof.RefutableInSizeWidth ψd S u := refutableSizeWidth_dedup href
    have href₁ := lemma6_lifted_resolution (parityGadget K) href_d
    have href₂ := lemma6_lifted_resolution maj5 href₁
    rcases href₂ with ⟨q, hq_ref, hq_sz, hq_w⟩
    refine ⟨q, hq_ref, hq_sz.trans_eq ?_, hq_w.trans_eq ?_⟩
    · rw [mul_assoc, ← pow_add]
      congr 2
      ring
    · ring
  · intro p hp
    have hnot : ¬ ResProof.RefutableInWidthDepth ψd w (w * K ^ 2) := by
      rw [refutable_dedup_iff]
      rintro ⟨q, hq_ref, hq_w, _⟩
      exact absurd hq_w (Nat.not_le.2 (h_width_lb q hq_ref))
    have hwh : w * K ^ 2 - w ≤ w * K ^ 2 := Nat.sub_le _ _
    simpa [φ, ψd, mul_assoc] using
      theorem25_tradeoff hK hwh hnot maj5_is_two_stifling p hp

/-- Joint non-vacuity witness for `theorem27_bussThapen_lifted` at `K = 2, n = 2^20`. -/
theorem theorem27_nonvacuity_witness :
    ∃ φ : CNF ((Fin (2 ^ 20) × Fin (2 * Nat.log 2 (2 ^ 20))) × Fin 5),
      φ.length ≤ (2 ^ 20) ^ (52 * 2 * Nat.log 2 (2 ^ 20)) ∧
      ResProof.RefutableInSizeWidth φ ((2 ^ 20) ^ (98 * 2 * Nat.log 2 (2 ^ 20)))
        (35 * 2 * (Nat.log 2 (2 ^ 20) + 1) ^ 2) := by
  have hfit : 10 * 2 ^ 2 * (Nat.log 2 (2 ^ 20) + 1) ^ 3 ≤ 2 ^ 20 := by
    rw [Nat.log_pow (by decide) 20]
    norm_num
  obtain ⟨φ, _, _, hlen, hsw, _⟩ :=
    theorem27_bussThapen_lifted 2 (2 ^ 20) (by decide) (by decide) hfit
  exact ⟨φ, hlen, hsw⟩

end Applications

end Papers.lipics_itcs_2026_81
