module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05572.ComposedNetwork
public import Papers.arxiv_2609_05572.GadgetCoupling
public import Papers.arxiv_2609_05572.SimplexHomeo

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Order.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform Total Variation Convergence and Continuity of Composed Networks

This module establishes the global Markov coupling, uniform total variation convergence bound,
pointwise error bound, supremum convergence as $w \to \infty$, and continuity on $(0, 1)^M$ for
the composed sigmoid belief networks `composedNet n p w`, following Section 2 (`main.tex` lines
490–512) and Section 3 (`main.tex` line 545) of Gleb Smirnov's paper
*Deep belief networks are exact* (`arXiv:2609.05572v1`).

## Main declarations

- `Papers.arxiv_2609_05572.idealDistPrefix`: prefix ideal sharing PMF starting at
  `PMF.pure (xZero n)` and applying the first `k` sharing kernels `shareKernel`.
- `Papers.arxiv_2609_05572.toProbDist_idealDistPrefix`: identification of
  `(idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp).toProbDist` with `iteratedSharing n p`.
- `Papers.arxiv_2609_05572.composedNet_coupling_spec`: coupling of
  `(composedNet n p w).visibleDist` and `idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp` with
  mismatch probability at most $(n + (2^n - 1)(3n + 2)) \sigma(-w)$.
- `Papers.arxiv_2609_05572.composedNet_tvDist_le`: uniform total variation bound
  $\|\Phi_w(p) - \Phi(p)\|_{\mathrm{TV}} \le (n + (2^n - 1)(3n + 2)) e^{-w}$.
- `Papers.arxiv_2609_05572.composedNet_dist_diff_le`: pointwise coordinate error bound
  $|\Phi_w(p)(x) - \Phi(p)(x)| \le (n + (2^n - 1)(3n + 2)) e^{-w}$.
- `Papers.arxiv_2609_05572.tendsto_iSup_composedNet_tvDist`: uniform convergence
  $\sup_{p \in (0, 1)^M} \|\Phi_w(p) - \Phi(p)\|_{\mathrm{TV}} \to 0$ as $w \to \infty$.
- `Papers.arxiv_2609_05572.continuousOn_composedNet_visibleDist`: continuity of
  $p \mapsto \Phi_w(p)$ on the open unit cube $(0, 1)^{2^n - 1}$.

## Verification and axioms

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 2 (, lines 490–512): `idealDistPrefix`, `toProbDist_idealDistPrefix`,
  `composedNet_coupling_spec`, `composedNet_tvDist_le`, `composedNet_dist_diff_le`,
  `tendsto_iSup_composedNet_tvDist`.
- Section 3 (, line 545): `continuousOn_composedNet_visibleDist`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### Ideal sharing Markov chain prefix -/

section IdealPrefix

/-- Prefix ideal sharing distribution after `k` probability-sharing transitions
(`0 ≤ k ≤ 2 ^ n - 1`) starting from the point mass `PMF.pure (xZero n)`. -/
noncomputable def idealDistPrefix (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) :
    (k : ℕ) → k ≤ 2 ^ n - 1 → p ∈ openCube (2 ^ n - 1) → PMF (Fin n → Bool)
  | 0, _, _ => PMF.pure (xZero n)
  | k + 1, hk, hp =>
      let hp_mem := mem_openCube_iff.mp hp ⟨k, hk⟩
      (idealDistPrefix n p k (Nat.le_of_succ_le hk) hp).bind
        (shareKernel (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) hp_mem.1.le hp_mem.2.le)

/-- Base case `k = 0` of `idealDistPrefix`. -/
@[simp]
lemma idealDistPrefix_zero (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (hk : 0 ≤ 2 ^ n - 1)
    (hp : p ∈ openCube (2 ^ n - 1)) :
    idealDistPrefix n p 0 hk hp = PMF.pure (xZero n) := by
  rw [idealDistPrefix]

/-- Recursive step `k + 1` of `idealDistPrefix`. -/
lemma idealDistPrefix_succ (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) {k : ℕ}
    (hk : k + 1 ≤ 2 ^ n - 1) (hp : p ∈ openCube (2 ^ n - 1)) :
    idealDistPrefix n p (k + 1) hk hp =
      (idealDistPrefix n p k (Nat.le_of_succ_le hk) hp).bind
        (shareKernel (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩)
          (mem_openCube_iff.mp hp ⟨k, hk⟩).1.le
          (mem_openCube_iff.mp hp ⟨k, hk⟩).2.le) := by
  rw [idealDistPrefix]

private lemma toProbDist_pure_eq_pi_single {α : Type*} [DecidableEq α] (a : α) :
    (PMF.pure a).toProbDist = Pi.single a (1 : ℝ) := by
  ext x
  rw [PMF.toProbDist_apply, PMF.pure_apply]
  by_cases h : x = a
  · subst h
    simp
  · simp [h]

private lemma toProbDist_idealDistPrefix_aux (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ)
    (hp : p ∈ openCube (2 ^ n - 1)) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n - 1),
      (idealDistPrefix n p k hk hp).toProbDist =
        Fin.foldl k
          (fun μ (i : Fin k) ↦
            shareStep (xZero n) (xTarget n ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
              (p ⟨i.1, lt_of_lt_of_le i.2 hk⟩) μ)
          (Pi.single (xZero n) 1)
  | 0, hk => by
    rw [idealDistPrefix_zero, toProbDist_pure_eq_pi_single, Fin.foldl_zero]
  | k + 1, hk => by
    rw [idealDistPrefix_succ,
      toProbDist_bind_shareKernel _ (xZero_ne_xTarget n ⟨k, hk⟩),
      toProbDist_idealDistPrefix_aux n p hp k (Nat.le_of_succ_le hk),
      Fin.foldl_succ_last]
    rfl

/-- After `2 ^ n - 1` sharing transitions, the real probability vector associated with
`idealDistPrefix` coincides with `iteratedSharing n p`. -/
theorem toProbDist_idealDistPrefix (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ)
    (hp : p ∈ openCube (2 ^ n - 1)) :
    (idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp).toProbDist = iteratedSharing n p := by
  rw [toProbDist_idealDistPrefix_aux n p hp (2 ^ n - 1) (le_refl _)]
  rfl

end IdealPrefix

/-! ### Global Markov coupling and uniform total variation error bound -/

section GlobalCoupling

private lemma sum_filter_map_toReal {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (P : β → Prop) [DecidablePred P] :
    ∑ a ∈ Finset.univ.filter (fun a ↦ P (f a)), (μ a).toReal =
      ∑ b ∈ Finset.univ.filter P, ((μ.map f) b).toReal := by
  classical
  have hpt : ∀ b : β,
      ((μ.map f) b).toReal =
        ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (μ a).toReal := by
    intro b
    rw [PMF.map_apply, tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha,
      ENNReal.toReal_sum]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : b = f a
      · simp [h]
      · simp [h, Ne.symm h]
    · intro a _
      split_ifs
      · exact PMF.apply_ne_top μ a
      · exact ENNReal.zero_ne_top
  simp_rw [hpt]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext a
    simp
  · intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 ↦ ?_
    exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)

private lemma toReal_bind_sum {α β : Type*} [Fintype α]
    (μ : PMF α) (K : α → PMF β) (S : Finset β) :
    ∑ b ∈ S, (μ.bind K b).toReal =
      ∑ a : α, (μ a).toReal * ∑ b ∈ S, (K a b).toReal := by
  have hpt : ∀ b : β, (μ.bind K b).toReal = ∑ a : α, (μ a).toReal * (K a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (K a) b)
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]

private lemma bind_bad_prob_le {α β : Type*} [Fintype α]
    (μ : PMF α) (K : α → PMF β) (good : α → Prop) [DecidablePred good]
    (S : Finset β) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (h₁ : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a), (μ a).toReal ≤ ε₁)
    (h₂ : ∀ a, good a → ∑ b ∈ S, (K a b).toReal ≤ ε₂) :
    ∑ b ∈ S, (μ.bind K b).toReal ≤ ε₁ + ε₂ := by
  rw [toReal_bind_sum]
  have hsplit :
      (∑ a : α, (μ a).toReal * ∑ b ∈ S, (K a b).toReal) =
        (∑ a ∈ Finset.univ.filter good, (μ a).toReal * ∑ b ∈ S, (K a b).toReal) +
          (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a),
            (μ a).toReal * ∑ b ∈ S, (K a b).toReal) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ good _).symm
  rw [hsplit]
  have hgood_part :
      (∑ a ∈ Finset.univ.filter good, (μ a).toReal * ∑ b ∈ S, (K a b).toReal) ≤ ε₂ := by
    calc ∑ a ∈ Finset.univ.filter good, (μ a).toReal * ∑ b ∈ S, (K a b).toReal
        ≤ ∑ a ∈ Finset.univ.filter good, (μ a).toReal * ε₂ := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (h₂ a (Finset.mem_filter.mp ha).2) ENNReal.toReal_nonneg
      _ = (∑ a ∈ Finset.univ.filter good, (μ a).toReal) * ε₂ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ε₂ := by
          refine mul_le_mul_of_nonneg_right ?_ hε₂
          calc ∑ a ∈ Finset.univ.filter good, (μ a).toReal
              ≤ ∑ a : α, (μ a).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ ENNReal.toReal_nonneg
            _ = 1 := PMF.sum_toReal_eq_one μ
      _ = ε₂ := one_mul ε₂
  have hbad_part :
      (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a),
        (μ a).toReal * ∑ b ∈ S, (K a b).toReal) ≤ ε₁ := by
    calc ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a),
          (μ a).toReal * ∑ b ∈ S, (K a b).toReal
        ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a), (μ a).toReal * 1 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hsub : ∑ b ∈ S, (K a b).toReal = (∑ b ∈ S, K a b).toReal := by
            rw [ENNReal.toReal_sum]
            intro b _
            exact PMF.apply_ne_top (K a) b
          rw [hsub]
          have hle1 : ∑ b ∈ S, K a b ≤ 1 := by
            calc ∑ b ∈ S, K a b ≤ ∑' b : β, K a b := sum_le_tsum S
              _ = 1 := PMF.tsum_coe (K a)
          exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
      _ = ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ good a), (μ a).toReal := by simp
      _ ≤ ε₁ := h₁
  linarith

private noncomputable def pmfBindCoupling {α β : Type*} [DecidableEq α]
    (γ : PMF (α × α)) (K₁ K₂ : α → PMF β) (κ : α → PMF (β × β)) : PMF (β × β) :=
  γ.bind fun pair ↦
    if pair.1 = pair.2 then κ pair.1
    else (K₁ pair.1).bind fun b₁ ↦ (K₂ pair.2).map fun b₂ ↦ (b₁, b₂)

private lemma pmf_bind_coupling_spec {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {μ₁ μ₂ : PMF α} (γ : PMF (α × α))
    (hγ1 : γ.map Prod.fst = μ₁) (hγ2 : γ.map Prod.snd = μ₂)
    {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hγ_err : ∑ pair ∈ Finset.univ.filter (fun pair : α × α ↦ pair.1 ≠ pair.2),
      (γ pair).toReal ≤ ε₁)
    (K₁ K₂ : α → PMF β)
    (hκ : ∀ x : α, ∃ κ : PMF (β × β),
      κ.map Prod.fst = K₁ x ∧ κ.map Prod.snd = K₂ x ∧
      ∑ pair ∈ Finset.univ.filter (fun pair : β × β ↦ pair.1 ≠ pair.2),
        (κ pair).toReal ≤ ε₂) :
    ∃ γ' : PMF (β × β),
      γ'.map Prod.fst = μ₁.bind K₁ ∧
      γ'.map Prod.snd = μ₂.bind K₂ ∧
      ∑ pair ∈ Finset.univ.filter (fun pair : β × β ↦ pair.1 ≠ pair.2),
        (γ' pair).toReal ≤ ε₁ + ε₂ := by
  choose κ hκ1 hκ2 hκ_err using hκ
  refine ⟨pmfBindCoupling γ K₁ K₂ κ, ?_, ?_, ?_⟩
  · rw [pmfBindCoupling, PMF.map_bind]
    have hstep : (fun pair : α × α ↦
        (if pair.1 = pair.2 then κ pair.1
          else (K₁ pair.1).bind fun b₁ ↦ (K₂ pair.2).map fun b₂ ↦ (b₁, b₂)).map Prod.fst) =
        fun pair : α × α ↦ K₁ pair.1 := by
      funext pair
      by_cases h : pair.1 = pair.2
      · simp only [h, ite_true, hκ1 pair.2]
      · simp only [h, ite_false, PMF.map_bind, PMF.map_comp]
        have hconst : ∀ b₁ : β,
            (K₂ pair.2).map (Prod.fst ∘ fun b₂ ↦ (b₁, b₂)) = PMF.pure b₁ :=
          fun b₁ ↦ PMF.map_const (K₂ pair.2) b₁
        simp_rw [hconst, PMF.bind_pure]
    rw [hstep]
    change γ.bind (K₁ ∘ Prod.fst) = μ₁.bind K₁
    rw [← PMF.bind_map, hγ1]
  · rw [pmfBindCoupling, PMF.map_bind]
    have hstep : (fun pair : α × α ↦
        (if pair.1 = pair.2 then κ pair.1
          else (K₁ pair.1).bind fun b₁ ↦ (K₂ pair.2).map fun b₂ ↦ (b₁, b₂)).map Prod.snd) =
        fun pair : α × α ↦ K₂ pair.2 := by
      funext pair
      by_cases h : pair.1 = pair.2
      · simp only [h, ite_true, hκ2 pair.2]
      · simp only [h, ite_false, PMF.map_bind, PMF.map_comp]
        have hid : ∀ b₁ : β,
            (K₂ pair.2).map (Prod.snd ∘ fun b₂ ↦ (b₁, b₂)) = K₂ pair.2 :=
          fun b₁ ↦ PMF.map_id (K₂ pair.2)
        simp_rw [hid, PMF.bind_const]
    rw [hstep]
    change γ.bind (K₂ ∘ Prod.snd) = μ₂.bind K₂
    rw [← PMF.bind_map, hγ2]
  · rw [pmfBindCoupling]
    refine bind_bad_prob_le γ _ (fun pair : α × α ↦ pair.1 = pair.2)
      (Finset.univ.filter (fun pair : β × β ↦ pair.1 ≠ pair.2)) hε₂ ?_ ?_
    · exact hγ_err
    · intro pair hp
      simp only [hp, ite_true]
      exact hκ_err pair.2

private lemma composedNetPrefix_coupling_spec (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) {w : ℝ}
    (hp : p ∈ openCube (2 ^ n - 1)) (hw : 0 ≤ w) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n - 1),
      ∃ γ : PMF ((Fin n → Bool) × (Fin n → Bool)),
        γ.map Prod.fst = (composedNetPrefix n p w k hk).visibleDist ∧
        γ.map Prod.snd = idealDistPrefix n p k hk hp ∧
        ∑ pair ∈ Finset.univ.filter
          (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
          (γ pair).toReal ≤
          ((n : ℝ) + (k : ℝ) * (3 * (n : ℝ) + 2)) * Real.sigmoid (-w)
  | 0, hk => by
    let μ := (initNet n w).visibleDist
    refine ⟨μ.map (fun x ↦ (x, xZero n)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id μ
    · rw [PMF.map_comp]
      exact PMF.map_const μ (xZero n)
    · have hsum :
          ∑ pair ∈ Finset.univ.filter
              (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
            ((μ.map (fun x ↦ (x, xZero n))) pair).toReal =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x ≠ xZero n),
            (μ x).toReal :=
        (sum_filter_map_toReal μ (fun x ↦ (x, xZero n))
          (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2)).symm
      rw [hsum]
      simpa using initNet_ne_xZero_prob_le n w
  | k + 1, hk => by
    have hk' : k ≤ 2 ^ n - 1 := Nat.le_of_succ_le hk
    obtain ⟨γ, hγ1, hγ2, hγ_err⟩ := composedNetPrefix_coupling_spec n p hp hw k hk'
    have hp_mem := mem_openCube_iff.mp hp ⟨k, hk⟩
    have hε₂ : 0 ≤ (3 * (n : ℝ) + 2) * Real.sigmoid (-w) :=
      mul_nonneg (by positivity) (Real.sigmoid_nonneg (-w))
    obtain ⟨γ', hγ'1, hγ'2, hγ'_err⟩ :=
      pmf_bind_coupling_spec γ hγ1 hγ2 hε₂ hγ_err
        (gadgetKernel n (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) w)
        (shareKernel (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) hp_mem.1.le hp_mem.2.le)
        (fun x ↦ gadgetCoupling_spec hp_mem hw x)
    refine ⟨γ', ?_, ?_, ?_⟩
    · change γ'.map Prod.fst =
        (appendGadget (composedNetPrefix n p w k hk')
          (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) w).visibleDist
      rw [appendGadget_visibleDist]
      exact hγ'1
    · rw [idealDistPrefix_succ]
      exact hγ'2
    · refine hγ'_err.trans_eq ?_
      rw [Nat.cast_succ]
      ring

/-- Existence of a coupling between `(composedNet n p w).visibleDist` and the ideal sharing
distribution `idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp` with mismatch probability at most
`(n + (2 ^ n - 1) * (3 * n + 2)) * σ(-w)`. -/
theorem composedNet_coupling_spec (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) {w : ℝ}
    (hp : p ∈ openCube (2 ^ n - 1)) (hw : 0 ≤ w) :
    ∃ γ : PMF ((Fin n → Bool) × (Fin n → Bool)),
      γ.map Prod.fst = (composedNet n p w).visibleDist ∧
      γ.map Prod.snd = idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp ∧
      ∑ pair ∈ Finset.univ.filter
        (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
        (γ pair).toReal ≤
        ((n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)) * Real.sigmoid (-w) :=
  composedNetPrefix_coupling_spec n p hp hw (2 ^ n - 1) (le_refl _)

/-- Uniform total variation error bound
$\|\Phi_w(p) - \Phi(p)\|_{\mathrm{TV}} \le [n + (2^n - 1)(3n + 2)] e^{-w}$
for all $p \in (0, 1)^{2^n - 1}$ and $w \ge 0$. -/
theorem composedNet_tvDist_le (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) {w : ℝ}
    (hp : p ∈ openCube (2 ^ n - 1)) (hw : 0 ≤ w) :
    ProbabilityTheory.finTvDist (composedNet n p w).visibleDist.toProbDist
        (iteratedSharing n p) ≤
      ((n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)) * Real.exp (-w) := by
  obtain ⟨γ, hγ1, hγ2, hγ_err⟩ := composedNet_coupling_spec n p hp hw
  rw [← toProbDist_idealDistPrefix n p hp]
  calc
    ProbabilityTheory.finTvDist (composedNet n p w).visibleDist.toProbDist
        (idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp).toProbDist
        ≤ ∑ pair ∈ Finset.univ.filter
            (fun pair : (Fin n → Bool) × (Fin n → Bool) ↦ pair.1 ≠ pair.2),
            (γ pair).toReal :=
          finTvDist_le_of_pmf_coupling γ hγ1 hγ2
    _ ≤ ((n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)) * Real.sigmoid (-w) := hγ_err
    _ ≤ ((n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)) * Real.exp (-w) := by
        refine mul_le_mul_of_nonneg_left (sigmoid_neg_le_exp_neg w) ?_
        positivity

/-- Uniform pointwise error bound
$|\Phi_w(p)(x) - \Phi(p)(x)| \le [n + (2^n - 1)(3n + 2)] e^{-w}$
for all $p \in (0, 1)^{2^n - 1}$, $w \ge 0$, and $x \in \{-1, 1\}^n$. -/
theorem composedNet_dist_diff_le (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) {w : ℝ}
    (hp : p ∈ openCube (2 ^ n - 1)) (hw : 0 ≤ w) (x : Fin n → Bool) :
    |((composedNet n p w).visibleDist x).toReal - iteratedSharing n p x| ≤
      ((n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)) * Real.exp (-w) := by
  rw [← PMF.toProbDist_apply, ← toProbDist_idealDistPrefix n p hp]
  have h1 : ProbabilityTheory.IsProbDist (composedNet n p w).visibleDist.toProbDist :=
    (composedNet n p w).visibleDist.isProbDist_toProbDist
  have h2 : ProbabilityTheory.IsProbDist
      (idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp).toProbDist :=
    (idealDistPrefix n p (2 ^ n - 1) (le_refl _) hp).isProbDist_toProbDist
  refine (ProbabilityTheory.IsProbDist.abs_sub_le_finTvDist h1 h2 x).trans ?_
  rw [toProbDist_idealDistPrefix n p hp]
  exact composedNet_tvDist_le n p hp hw

/-- Uniform total variation convergence
$\sup_{p \in (0, 1)^{2^n - 1}} \|\Phi_w(p) - \Phi(p)\|_{\mathrm{TV}} \to 0$ as $w \to \infty$. -/
theorem tendsto_iSup_composedNet_tvDist (n : ℕ) :
    Filter.Tendsto
      (fun w : ℝ ↦
        ⨆ p : openCube (2 ^ n - 1),
          ProbabilityTheory.finTvDist (composedNet n p.1 w).visibleDist.toProbDist
            (iteratedSharing n p.1))
      Filter.atTop (nhds 0) := by
  let C : ℝ := (n : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) * (3 * (n : ℝ) + 2)
  have hC : 0 ≤ C := by positivity
  have hlow :
      (fun _ : ℝ ↦ (0 : ℝ)) ≤
        fun w : ℝ ↦
          ⨆ p : openCube (2 ^ n - 1),
            ProbabilityTheory.finTvDist (composedNet n p.1 w).visibleDist.toProbDist
              (iteratedSharing n p.1) := by
    intro w
    exact Real.iSup_nonneg fun p ↦ ProbabilityTheory.finTvDist_nonneg _ _
  have hhigh :
      ∀ᶠ w : ℝ in Filter.atTop,
        (⨆ p : openCube (2 ^ n - 1),
          ProbabilityTheory.finTvDist (composedNet n p.1 w).visibleDist.toProbDist
            (iteratedSharing n p.1)) ≤ C * Real.exp (-w) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with w hw
    refine Real.iSup_le (fun p ↦ composedNet_tvDist_le n p.1 p.2 hw) ?_
    exact mul_nonneg hC (Real.exp_nonneg (-w))
  have hlim : Filter.Tendsto (fun w : ℝ ↦ C * Real.exp (-w)) Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun w : ℝ ↦ Real.exp (-w)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall hlow) hhigh

end GlobalCoupling

/-! ### Continuity of `p ↦ (composedNet n p w).visibleDist.toProbDist` on `(0, 1)^M` -/

section Continuity

private lemma continuousOn_finset_sum_fun {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (T : Set X) (hf : ∀ j ∈ s, ContinuousOn (f j) T) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) T)
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_composedNetPrefix_visibleDist (n : ℕ) (w : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n - 1) (y : Fin n → Bool),
      ContinuousOn
        (fun p : Fin (2 ^ n - 1) → ℝ ↦
          ((composedNetPrefix n p w k hk).visibleDist y).toReal)
        (openCube (2 ^ n - 1))
  | 0, _, y => by
    have hconst :
        (fun p : Fin (2 ^ n - 1) → ℝ ↦
          ((composedNetPrefix n p w 0 (Nat.zero_le _)).visibleDist y).toReal) =
        fun _ ↦ ((bernoulliVec (fun j ↦ w * spinVec (xZero n) j)) y).toReal := by
      ext p
      change ((initNet n w).visibleDist y).toReal = _
      rw [initNet_visibleDist]
    rw [hconst]
    exact continuousOn_const
  | k + 1, hk, y => by
    have hk' : k ≤ 2 ^ n - 1 := Nat.le_of_succ_le hk
    have ih := continuousOn_composedNetPrefix_visibleDist n w k hk'
    have hexpand :
        (fun p : Fin (2 ^ n - 1) → ℝ ↦
          ((composedNetPrefix n p w (k + 1) hk).visibleDist y).toReal) =
        fun p : Fin (2 ^ n - 1) → ℝ ↦
          ∑ x : Fin n → Bool,
            ((composedNetPrefix n p w k hk').visibleDist x).toReal *
              (gadgetKernel n (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) w x y).toReal := by
      ext p
      change ((appendGadget (composedNetPrefix n p w k hk')
        (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) w).visibleDist y).toReal = _
      rw [appendGadget_visibleDist, PMF.bind_apply,
        tsum_eq_sum fun x hx ↦ absurd (Finset.mem_univ x) hx, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ENNReal.toReal_mul]
      · intro x _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [hexpand]
    refine continuousOn_finset_sum_fun Finset.univ _ (openCube (2 ^ n - 1)) fun x _ ↦ ?_
    refine (ih x).mul ?_
    refine (continuousOn_gadgetKernel_apply n (xZero n) (xTarget n ⟨k, hk⟩) w x y).comp
      (continuous_apply (⟨k, hk⟩ : Fin (2 ^ n - 1))).continuousOn ?_
    intro p hp
    exact mem_openCube_iff.mp hp ⟨k, hk⟩

/-- For every fixed `n : ℕ` and `w : ℝ`, the visible distribution map
$p \mapsto \Phi_w(p) = (\mathrm{composedNet}\ n\ p\ w).\mathrm{visibleDist}.\mathrm{toProbDist}$
is continuous on the open unit cube $(0, 1)^{2^n - 1}$. -/
theorem continuousOn_composedNet_visibleDist (n : ℕ) (w : ℝ) :
    ContinuousOn
      (fun p : Fin (2 ^ n - 1) → ℝ ↦ (composedNet n p w).visibleDist.toProbDist)
      (openCube (2 ^ n - 1)) := by
  refine continuousOn_pi.mpr fun y ↦ ?_
  simp_rw [PMF.toProbDist_apply]
  exact continuousOn_composedNetPrefix_visibleDist n w (2 ^ n - 1) (le_refl _) y

end Continuity

end Papers.arxiv_2609_05572
