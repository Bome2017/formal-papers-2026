module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23669.ConvexReformulation

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Exact Dual Attainment for Corollary 1 Under Slater's Condition

This module formalizes **Sharp Repair B** for Corollary 1 of *Strategically Robust Aggregative
Games*
(`arXiv:2604.23669v1`), proving that on any real normed space $E$ (without
finite-dimensionality), exact dual attainment (`\min`) in `corollary1DualObjective` holds whenever
the concave cost $J^i(x^i, \cdot)$ is continuous, $\mathcal{X}_\sigma = \{f_k \le 0\}$ is
compact, and Slater's strict feasibility condition
$\exists \sigma_0,\; \forall k,\; f_k(\sigma_0) < 0$ holds with each $f_k$ locally bounded above
around $\sigma_0$ (which is automatic for continuous real-valued convex constraints
$f_k : E \to \mathbb{R}$).

## Main declarations

- `exists_nonneg_corollary1DualObjective_eq_augmentedCost`: dual attainment on general real normed
  spaces under Slater's condition and local upper boundedness.
- `isLeast_corollary1DualObjective`: exact `IsLeast` minimax formulation of Sharp Repair B.
- `exists_nonneg_corollary1DualObjective_eq_augmentedCost_of_coe`: specialization to continuous
  real-valued convex constraints $f_k : E \to \mathbb{R}$.

## Source correspondence

- `chapters/2_theory.tex`,
  `\label{eq:equivalent_game1:computational}` (Corollary 1, lines 186–210).

## Formalization Notes

See `README.md#formalization-notes` and `ConvexReformulation.lean`
(`corollary1_not_attained_without_slater`): Corollary 1 omits the constraint qualification needed
for attainment (`\min`); this module proves the general-normed-space Slater repair.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2604_23669

section Helpers

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, ((g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma ereal_coe_mul_iSup_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * (⨆ i, g i) = ⨆ i, (c : EReal) * g i := by
  refine le_antisymm ?_ (iSup_le fun i ↦
    mul_le_mul_of_nonneg_left (le_iSup g i) (EReal.coe_nonneg.2 hc.le))
  have hcinv : (c⁻¹ : ℝ) ≥ 0 := (inv_pos.2 hc).le
  have h1 : ⨆ i, g i ≤ ((c⁻¹ : ℝ) : EReal) * ⨆ i, (c : EReal) * g i := by
    refine iSup_le fun i ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (le_iSup (fun j ↦ (c : EReal) * g j) i)
      (EReal.coe_nonneg.2 hcinv)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul
  have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h2

private lemma fenchelConjugate_coe_mul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) {τ : ℝ} (hτ : 0 < τ) (z : StrongDual ℝ E) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun y ↦ (τ : EReal) * fk y) z =
      (τ : EReal) * TauCeti.fenchelConjugate TauCeti.strongDualPairing fk (τ⁻¹ • z) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply,
    ereal_coe_mul_iSup_of_pos hτ]
  refine iSup_congr fun y ↦ ?_
  simp only [TauCeti.strongDualPairing_apply, smul_apply, smul_eq_mul]
  induction hy : fk y with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hτ, EReal.sub_bot (EReal.coe_ne_bot _),
      EReal.sub_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos hτ]
  | top =>
    rw [EReal.coe_mul_top_of_pos hτ, EReal.sub_top, EReal.sub_top, EReal.coe_mul_bot_of_pos hτ]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_eq_coe_iff]
    field_simp [hτ.ne']

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f₁ f₂ : E → EReal} (hf₁_bot : ∀ y, f₁ y ≠ ⊥) (hf₂_bot : ∀ y, f₂ y ≠ ⊥)
    (hf₁_conv : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2})
    (hf₂_conv : Convex ℝ {p : E × ℝ | f₂ p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | f₁ p.1 + f₂ p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx₁ hx₂ ⊢
  have htop₁ (x : E) (r : ℝ) (hx : f₁ x + f₂ x ≤ (r : EReal)) : f₁ x ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r (top_le_iff.1 ((EReal.top_add_of_ne_bot (hf₂_bot x)).symm.trans_le
      (ht ▸ hx)))
  have htop₂ (x : E) (r : ℝ) (hx : f₁ x + f₂ x ≤ (r : EReal)) : f₂ x ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r (top_le_iff.1 ((EReal.add_top_of_ne_bot (hf₁_bot x)).symm.trans_le
      (ht ▸ hx)))
  have h1 := TauCeti.le_coe_of_convex_epigraph hf₁_conv (htop₁ x₁ r₁ hx₁) (htop₁ x₂ r₂ hx₂)
    ha hb hab
  have h2 := TauCeti.le_coe_of_convex_epigraph hf₂_conv (htop₂ x₁ r₁ hx₁) (htop₂ x₂ r₂ hx₂)
    ha hb hab
  refine (add_le_add h1 h2).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hle1 : (f₁ x₁).toReal + (f₂ x₁).toReal ≤ r₁ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal (htop₁ x₁ r₁ hx₁) (hf₁_bot x₁),
      EReal.coe_toReal (htop₂ x₁ r₁ hx₁) (hf₂_bot x₁)]
    exact hx₁
  have hle2 : (f₁ x₂).toReal + (f₂ x₂).toReal ≤ r₂ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal (htop₁ x₂ r₂ hx₂) (hf₁_bot x₂),
      EReal.coe_toReal (htop₂ x₂ r₂ hx₂) (hf₂_bot x₂)]
    exact hx₂
  nlinarith

private lemma convex_epigraph_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (h : ι → E → EReal)
    (h_bot : ∀ k ∈ s, ∀ y, h k y ≠ ⊥)
    (h_conv : ∀ k ∈ s, Convex ℝ {p : E × ℝ | h k p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | (∑ k ∈ s, h k p.1) ≤ p.2} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro _ hq₁ _ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    nlinarith
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact convex_epigraph_add
      (h_bot k (Finset.mem_insert_self k s))
      (fun y ↦ ereal_sum_ne_bot s fun j hj ↦ h_bot j (Finset.mem_insert_of_mem hj) y)
      (h_conv k (Finset.mem_insert_self k s))
      (ih (fun j hj ↦ h_bot j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h_conv j (Finset.mem_insert_of_mem hj)))

private lemma subdifferential_finset_sum_mem {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset (Fin K)) (h : Fin K → E → EReal) (σ₀ σ_star : E)
    (h_bot : ∀ k ∈ s, ∀ y, h k y ≠ ⊥)
    (h_conv : ∀ k ∈ s, Convex ℝ {p : E × ℝ | h k p.1 ≤ p.2})
    (h_ub : ∀ k ∈ s, ∃ U ∈ 𝓝 σ₀, ∃ M : ℝ, ∀ y ∈ U, h k y ≤ (M : EReal))
    (h_top : ∀ k ∈ s, h k σ₀ ≠ ⊤)
    (w : StrongDual ℝ E)
    (hw : w ∈ TauCeti.subdifferential TauCeti.strongDualPairing (fun y ↦ ∑ k ∈ s, h k y) σ_star) :
    ∃ z : Fin K → StrongDual ℝ E,
      (∀ k ∈ s, z k ∈ TauCeti.subdifferential TauCeti.strongDualPairing (h k) σ_star) ∧
        ∑ k ∈ s, z k = w := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp only [Finset.sum_empty] at hw ⊢
    refine ⟨fun _ ↦ 0, fun _ hk ↦ (Finset.notMem_empty _ hk).elim, ?_⟩
    ext d
    have h1 := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hw (σ_star + d)
    have h2 := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hw (σ_star - d)
    rw [TauCeti.strongDualPairing_apply] at h1 h2
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg] at h1 h2
    rw [← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    simp [le_antisymm (by linarith : w d ≤ 0) (by linarith : 0 ≤ w d)]
  | @insert k s hk ih =>
    have hsum_eq : (fun y ↦ ∑ j ∈ insert k s, h j y) =
        fun y ↦ h k y + ∑ j ∈ s, h j y := by
      ext y; exact Finset.sum_insert hk
    rw [hsum_eq] at hw
    have hk_mem := Finset.mem_insert_self k s
    have hs_sub : ∀ j ∈ s, j ∈ insert k s := fun _ hj ↦ Finset.mem_insert_of_mem hj
    have hconv_k := h_conv k hk_mem
    have hconv_s := convex_epigraph_finset_sum s h (fun j hj ↦ h_bot j (hs_sub j hj))
      (fun j hj ↦ h_conv j (hs_sub j hj))
    have hex (j : s) : ∃ p : Set E × ℝ, p.1 ∈ 𝓝 σ₀ ∧ ∀ y ∈ p.1, h j.1 y ≤ (p.2 : EReal) :=
      let ⟨U, hU, M, hM⟩ := h_ub j.1 (hs_sub j.1 j.2)
      ⟨(U, M), hU, hM⟩
    choose p hp using hex
    let U : Set E := ⋂ j : s, (p j).1
    have hU_nhds : U ∈ 𝓝 σ₀ := Filter.iInter_mem.2 fun j ↦ (hp j).1
    let M : ℝ := ∑ j : s, (p j).2
    have hM_ub : ∀ y ∈ U, (∑ j ∈ s, h j y) ≤ (M : EReal) := by
      intro y hy
      rw [← Finset.sum_coe_sort s, show (M : EReal) = ∑ j : s, ((p j).2 : EReal) from
        ereal_coe_finset_sum Finset.univ _]
      exact ereal_sum_le_sum Finset.univ fun j _ ↦ (hp j).2 y (Set.mem_iInter.1 hy j)
    have hq : TauCeti.HasFenchelQualification (h k) (fun y ↦ ∑ j ∈ s, h j y)
        (ContinuousLinearMap.id ℝ E) :=
      TauCeti.hasFenchelQualification_iff.2
        ⟨h_bot k hk_mem, fun y ↦ ereal_sum_ne_bot s fun j hj ↦ h_bot j (hs_sub j hj) y,
          σ₀, U, M, by simpa using hU_nhds, h_top k hk_mem, hM_ub⟩
    have hsub := hq.subdifferential_add_eq hconv_k hconv_s σ_star
    rw [hsub] at hw
    rcases Set.mem_add.1 hw with ⟨z_k, hz_k, w', hw', rfl⟩
    obtain ⟨z', hz', hw'_eq⟩ := ih
      (fun j hj ↦ h_bot j (hs_sub j hj))
      (fun j hj ↦ h_conv j (hs_sub j hj))
      (fun j hj ↦ h_ub j (hs_sub j hj))
      (fun j hj ↦ h_top j (hs_sub j hj)) w' hw'
    refine ⟨Function.update z' k z_k, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · simpa using hz_k
      · have hne : j ≠ k := fun heq ↦ hk (heq ▸ hjs)
        simpa [hne] using hz' j hjs
    · rw [Finset.sum_insert hk, Function.update_self,
        show ∑ j ∈ s, Function.update z' k z_k j = ∑ j ∈ s, z' j from
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (fun heq : j = k ↦ hk (heq ▸ hj)) _ _]
      rw [hw'_eq]

end Helpers

section SharpRepairB

variable {N K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sharp Repair B for Corollary 1**: on any real normed space $E$ (without
finite-dimensionality), if the concave cost $J^i(x^i, \cdot)$ is continuous,
$\mathcal{X}_\sigma = \{f_k \le 0\}$ is compact, and there exists a Slater point $\sigma_0$ with
$f_k(\sigma_0) < 0$ around which each $f_k$ is locally bounded above, then `corollary1DualObjective`
attains `augmentedCost` at some dual variables $(v, z, \tau \ge 0)$. -/
theorem exists_nonneg_corollary1DualObjective_eq_augmentedCost
    (G : AggregativeGame N E) (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_comp : IsCompact (convexConstraintAggregateSpace f))
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (i : Fin N) (x_i : E)
    (hJ_conc : ConcaveOn ℝ Set.univ (fun σ' : E ↦ G.cost i x_i σ'))
    (hJ_cont : Continuous (fun σ' : E ↦ G.cost i x_i σ'))
    (hsl : ∃ σ₀ : E, (∀ k : Fin K, f k σ₀ < 0) ∧
      ∀ k : Fin K, ∃ U ∈ 𝓝 σ₀, ∃ M : ℝ, ∀ y ∈ U, f k y ≤ (M : EReal))
    {lam : ℝ} (hlam : 0 ≤ lam) (σ : E) :
    ∃ (v : StrongDual ℝ E) (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ),
      (∀ k, 0 ≤ τ k) ∧
        corollary1DualObjective G f p ε i x_i lam σ v z τ =
          (G.augmentedCost (convexConstraintAggregateSpace f) p ε i (x_i, lam) σ : EReal) := by
  classical
  obtain ⟨σ₀, hσ₀_lt, hσ₀_ub⟩ := hsl
  let Xσ : Set E := convexConstraintAggregateSpace f
  have hσ₀_mem : σ₀ ∈ Xσ := mem_convexConstraintAggregateSpace_iff.2 fun k ↦ (hσ₀_lt k).le
  have hXσ_ne : Xσ.Nonempty := ⟨σ₀, hσ₀_mem⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hJ_neg_conv : ConvexOn ℝ Set.univ (fun σ' : E ↦ -G.cost i x_i σ') := hJ_conc.neg
  have hnorm_conv : ConvexOn ℝ Set.univ (fun σ' : E ↦ lam * ‖σ - σ'‖ ^ p) := by
    refine ConvexOn.smul hlam ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖σ - (a • x + b • y)‖ ≤ a * ‖σ - x‖ + b * ‖σ - y‖ := by
      calc ‖σ - (a • x + b • y)‖ = ‖a • (σ - x) + b • (σ - y)‖ := by
            congr 1
            calc σ - (a • x + b • y) = (a + b) • σ - (a • x + b • y) := by rw [hab, one_smul]
              _ = a • (σ - x) + b • (σ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
        _ ≤ ‖a • (σ - x)‖ + ‖b • (σ - y)‖ := norm_add_le _ _
        _ = a * ‖σ - x‖ + b * ‖σ - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hp_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p) := convexOn_rpow hp
    calc ‖σ - (a • x + b • y)‖ ^ p
        ≤ (a * ‖σ - x‖ + b * ‖σ - y‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
      _ ≤ a * ‖σ - x‖ ^ p + b * ‖σ - y‖ ^ p :=
          hp_conv.2 (norm_nonneg _) (norm_nonneg _) ha hb hab
  have hnorm_cont : Continuous (fun σ' : E ↦ lam * ‖σ - σ'‖ ^ p) :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
      fun _ ↦ Or.inr hp_pos.le)
  let f₀ : E → ℝ := fun σ' ↦ -G.cost i x_i σ' + lam * ‖σ - σ'‖ ^ p
  have hf₀_conv : ConvexOn ℝ Set.univ f₀ := hJ_neg_conv.add hnorm_conv
  have hf₀_cont : Continuous f₀ := hJ_cont.neg.add hnorm_cont
  obtain ⟨σ_star, hσ_star_mem, hσ_star_min⟩ :=
    hXσ_comp.exists_isMinOn hXσ_ne hf₀_cont.continuousOn
  have haug_val : G.augmentedCost Xσ p ε i (x_i, lam) σ = -f₀ σ_star + lam * ε ^ p := by
    rw [AggregativeGame.augmentedCost_def]
    have hsup : sSup ((fun σ_hat : E ↦ G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p) '' Xσ) =
        -f₀ σ_star := by
      refine le_antisymm (csSup_le (hXσ_ne.image _) ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩
        have hm : f₀ σ_star ≤ f₀ s := hσ_star_min hs
        dsimp only [f₀] at hm; linarith
      · refine le_csSup ((hXσ_comp.image (hJ_cont.sub hnorm_cont)).bddAbove)
          ⟨σ_star, hσ_star_mem, by dsimp only [f₀]; ring⟩
    rw [hsup]
  let D : Set E := {y : E | ∀ k : Fin K, f k y ≠ ⊤}
  have hD_conv : Convex ℝ D := by
    have heq : D = ⋂ k : Fin K, {y : E | f k y ≠ ⊤} := by ext y; simp [D]
    rw [heq]; exact convex_iInter fun k ↦ TauCeti.convex_setOf_ne_top (hf_conv k)
  let g : Fin K → E → ℝ := fun k y ↦ (f k y).toReal
  have hg_conv (k : Fin K) : ConvexOn ℝ D (g k) :=
    (TauCeti.convexOn_toReal (hf_conv k) (hf_bot k)).subset (fun _ hy ↦ hy k) hD_conv
  have hfeas_eq : TauCeti.ineqFeasibleSet D g = Xσ := by
    ext y
    simp only [TauCeti.mem_ineqFeasibleSet_iff, D, Xσ, mem_convexConstraintAggregateSpace_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hyD, hy_le⟩ k
      rw [← EReal.coe_toReal (hyD k) (hf_bot k y), ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact hy_le k
    · intro hy
      have hyD : ∀ k, f k y ≠ ⊤ := fun k ↦ ne_top_of_le_ne_top (EReal.coe_ne_top 0) (hy k)
      refine ⟨hyD, fun k ↦ ?_⟩
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hyD k) (hf_bot k y), EReal.coe_zero]
      exact hy k
  have hsl_D : TauCeti.HasSlaterCondition D g := by
    have hσ₀D : σ₀ ∈ D := fun k ↦ (lt_of_lt_of_le (hσ₀_lt k) le_top).ne
    refine TauCeti.hasSlaterCondition_iff.2 ⟨σ₀, hσ₀D, fun k ↦ ?_⟩
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hσ₀D k) (hf_bot k σ₀), EReal.coe_zero]
    exact hσ₀_lt k
  have hσ_star_mem_feas : σ_star ∈ TauCeti.ineqFeasibleSet D g := by
    rw [hfeas_eq]; exact hσ_star_mem
  have hσ_star_min_feas : IsMinOn f₀ (TauCeti.ineqFeasibleSet D g) σ_star := by
    rw [hfeas_eq]; exact hσ_star_min
  obtain ⟨τ, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition hD_conv
    (hf₀_conv.subset (Set.subset_univ D) hD_conv) hg_conv hsl_D hσ_star_mem_feas
    hσ_star_min_feas
  obtain ⟨-, hτ_nn, hcompl, hL_min⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  let h : Fin K → E → EReal := fun k y ↦
    if τ k = 0 then TauCeti.erealIndicator {s : E | f k s ≠ ⊤} y else (τ k : EReal) * f k y
  have hh_bot (k : Fin K) (y : E) : h k y ≠ ⊥ := by
    dsimp only [h]; split_ifs with hk
    · exact TauCeti.erealIndicator_ne_bot _ y
    · exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hf_bot k y),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hτ_nn k))⟩
  have hh_conv (k : Fin K) : Convex ℝ {q : E × ℝ | h k q.1 ≤ q.2} := by
    dsimp only [h]; split_ifs with hk
    · have hC : Convex ℝ {s : E | f k s ≠ ⊤} := TauCeti.convex_setOf_ne_top (hf_conv k)
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      by_cases h1 : q₁.1 ∈ {s : E | f k s ≠ ⊤} <;>
        by_cases h2 : q₂.1 ∈ {s : E | f k s ≠ ⊤}
      · have h12 : a • q₁.1 + b • q₂.1 ∈ {s : E | f k s ≠ ⊤} := hC h1 h2 ha hb hab
        simp only [Set.mem_ofPred_eq, TauCeti.erealIndicator_of_mem h1,
          TauCeti.erealIndicator_of_mem h2, TauCeti.erealIndicator_of_mem h12,
          Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
        nlinarith
      · simp [TauCeti.erealIndicator_of_notMem h2] at hq₂
      · simp [TauCeti.erealIndicator_of_notMem h1] at hq₁
      · simp [TauCeti.erealIndicator_of_notMem h1] at hq₁
    · have hτ_pos : 0 < τ k := lt_of_le_of_ne (hτ_nn k) (Ne.symm hk)
      exact (TauCeti.convex_epigraph_coe_mul_iff hτ_pos (f k)).2 (hf_conv k)
  have hh_ub (k : Fin K) : ∃ U ∈ 𝓝 σ₀, ∃ M : ℝ, ∀ y ∈ U, h k y ≤ (M : EReal) := by
    obtain ⟨U, hU, M, hM⟩ := hσ₀_ub k
    dsimp only [h]; split_ifs with hk
    · refine ⟨U, hU, 0, fun y hy ↦ ?_⟩
      have hy_top : f k y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM y hy)
      rw [TauCeti.erealIndicator_of_mem hy_top]; rfl
    · refine ⟨U, hU, τ k * M, fun y hy ↦ ?_⟩
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hM y hy) (EReal.coe_nonneg.2 (hτ_nn k))
  have hh_top (k : Fin K) : h k σ₀ ≠ ⊤ := by
    have hσ₀D : f k σ₀ ≠ ⊤ := (lt_of_lt_of_le (hσ₀_lt k) le_top).ne
    dsimp only [h]; split_ifs with hk
    · simp [hσ₀D]
    · exact (EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hf_bot k σ₀),
        .inl (EReal.coe_ne_top _), .inr hσ₀D⟩
  have hh_val (k : Fin K) {y : E} (hy : f k y ≠ ⊤) :
      h k y = ((τ k * g k y : ℝ) : EReal) := by
    dsimp only [h]; split_ifs with hk
    · simp [hk, hy]
    · rw [← EReal.coe_toReal hy (hf_bot k y), ← EReal.coe_mul]
  have hh_star (k : Fin K) : h k σ_star = 0 := by
    have hσ_starD : f k σ_star ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0)
      (mem_convexConstraintAggregateSpace_iff.1 hσ_star_mem k)
    rw [hh_val k hσ_starD, hcompl k, EReal.coe_zero]
  let F₁ : E → EReal := fun y ↦ ((-G.cost i x_i y : ℝ) : EReal)
  let F₂ : E → EReal := fun y ↦ ((lam * ‖σ - y‖ ^ p : ℝ) : EReal)
  let Fh : E → EReal := fun y ↦ ∑ k : Fin K, h k y
  have h0_sub : (0 : StrongDual ℝ E) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (fun y ↦ F₁ y + F₂ y + Fh y) σ_star := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨?_, ?_, fun y ↦ ?_⟩
    · exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩,
        ereal_sum_ne_bot _ fun k _ ↦ hh_bot k σ_star⟩
    · have hFh_star : Fh σ_star = 0 := Finset.sum_eq_zero fun k _ ↦ hh_star k
      rw [hFh_star, add_zero]
      exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
    · have hFh_star : Fh σ_star = 0 := Finset.sum_eq_zero fun k _ ↦ hh_star k
      simp only [TauCeti.strongDualPairing_apply, zero_apply, EReal.coe_zero,
        add_zero, hFh_star]
      by_cases hy : y ∈ D
      · have hL := hL_min y hy
        simp only [TauCeti.ineqLagrangian_def, hcompl, Finset.sum_const_zero, add_zero] at hL
        have hFh_y : Fh y = ((∑ k : Fin K, τ k * g k y : ℝ) : EReal) := by
          dsimp only [Fh]
          simp_rw [fun k ↦ hh_val k (hy k)]
          exact (ereal_coe_finset_sum Finset.univ _).symm
        rw [hFh_y]
        simp only [F₁, F₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hL
      · simp only [D, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hy
        obtain ⟨k₀, hk₀_top⟩ := hy
        have hk₀_h_top : h k₀ y = ⊤ := by
          dsimp only [h]; split_ifs with hk
          · simp [TauCeti.erealIndicator_of_notMem, hk₀_top]
          · have hτ_pos : 0 < τ k₀ := lt_of_le_of_ne (hτ_nn k₀) (Ne.symm hk)
            rw [hk₀_top, EReal.coe_mul_top_of_pos hτ_pos]
        have hFh_top : Fh y = ⊤ := by
          dsimp only [Fh]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀_h_top]
          exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun k _ ↦ hh_bot k y)
        rw [hFh_top, EReal.add_top_of_ne_bot
          (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩)]
        exact le_top
  have hF₁_conv : Convex ℝ {q : E × ℝ | F₁ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, F₁, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have h' := hJ_neg_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at h'; nlinarith
  have hF₂_conv : Convex ℝ {q : E × ℝ | F₂ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, F₂, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have h' := hnorm_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at h'; nlinarith
  have hF₁₂_conv := convex_epigraph_add (f₁ := F₁) (f₂ := F₂)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hF₁_conv hF₂_conv
  have hFh_conv : Convex ℝ {q : E × ℝ | Fh q.1 ≤ q.2} :=
    convex_epigraph_finset_sum Finset.univ h (fun k _ ↦ hh_bot k) (fun k _ ↦ hh_conv k)
  have hex_h (k : Fin K) :
      ∃ p : Set E × ℝ, p.1 ∈ 𝓝 σ₀ ∧ ∀ y ∈ p.1, h k y ≤ (p.2 : EReal) :=
    let ⟨U, hU, M, hM⟩ := hh_ub k
    ⟨(U, M), hU, hM⟩
  choose p_h hp_h using hex_h
  let U_Fh : Set E := ⋂ k : Fin K, (p_h k).1
  have hU_Fh : U_Fh ∈ 𝓝 σ₀ := Filter.iInter_mem.2 fun k ↦ (hp_h k).1
  have hM_Fh : ∀ y ∈ U_Fh, Fh y ≤ ((∑ k : Fin K, (p_h k).2 : ℝ) : EReal) := fun y hy ↦ by
    rw [ereal_coe_finset_sum]
    exact ereal_sum_le_sum Finset.univ fun k _ ↦ (hp_h k).2 y (Set.mem_iInter.1 hy k)
  have hq₁ : TauCeti.HasFenchelQualification (fun y ↦ F₁ y + F₂ y) Fh
      (ContinuousLinearMap.id ℝ E) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨fun y ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩,
        fun y ↦ ereal_sum_ne_bot _ fun k _ ↦ hh_bot k y,
        σ₀, U_Fh, ∑ k : Fin K, (p_h k).2, by simpa using hU_Fh,
        EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _), hM_Fh⟩
  have hsub₁ := hq₁.subdifferential_add_eq hF₁₂_conv hFh_conv σ_star
  rw [hsub₁] at h0_sub
  rcases Set.mem_add.1 h0_sub with ⟨w₁₂, hw₁₂, w_h, hw_h, hw_sum⟩
  let M₂ : ℝ := lam * ‖σ - σ₀‖ ^ p + 1
  have hU₂ : (fun y : E ↦ lam * ‖σ - y‖ ^ p) ⁻¹' Set.Iio M₂ ∈ 𝓝 σ₀ :=
    hnorm_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
  have hq₂ : TauCeti.HasFenchelQualification F₁ F₂ (ContinuousLinearMap.id ℝ E) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _,
        σ₀, _, M₂, by simpa using hU₂, EReal.coe_ne_top _, fun y hy ↦ by
          simp only [F₂, EReal.coe_le_coe_iff]; exact le_of_lt hy⟩
  have hsub₂ := hq₂.subdifferential_add_eq hF₁_conv hF₂_conv σ_star
  rw [hsub₂] at hw₁₂
  rcases Set.mem_add.1 hw₁₂ with ⟨v, hv, v₂, hv₂, rfl⟩
  obtain ⟨z, hz, hz_sum⟩ := subdifferential_finset_sum_mem Finset.univ h σ₀ σ_star
    (fun k _ ↦ hh_bot k) (fun k _ ↦ hh_conv k) (fun k _ ↦ hh_ub k) (fun k _ ↦ hh_top k) w_h hw_h
  rw [← hz_sum] at hw_sum
  have hv₂_eq : v₂ = -(v + ∑ k : Fin K, z k) := by
    apply eq_neg_of_add_eq_zero_left
    calc v₂ + (v + ∑ k : Fin K, z k) = v + v₂ + ∑ k : Fin K, z k := by abel
      _ = 0 := hw_sum
  have hpart_val : G.partialCostConjugate i x_i v =
      ((v σ_star + G.cost i x_i σ_star : ℝ) : EReal) := by
    have hF₁_eq : (fun s : E ↦ (-G.cost i x_i s : EReal)) = F₁ :=
      funext fun s ↦ (EReal.coe_neg _).symm
    rw [AggregativeGame.partialCostConjugate_def, hF₁_eq,
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing hv,
      TauCeti.strongDualPairing_apply]
    dsimp only [F₁]
    rw [← EReal.coe_sub, sub_neg_eq_add]
  have hnorm_val : ((-(v + ∑ k : Fin K, z k) σ : ℝ) : EReal) +
      dualNormOptPenalty p lam (-(v + ∑ k : Fin K, z k)) =
      ((v₂ σ_star - lam * ‖σ - σ_star‖ ^ p : ℝ) : EReal) := by
    have hF₂_eq : (fun σ_hat : E ↦ ((lam * ‖σ_hat - σ‖ ^ p : ℝ) : EReal)) = F₂ :=
      funext fun s ↦ by dsimp only [F₂]; rw [norm_sub_rev]
    rw [show -(v + ∑ k : Fin K, z k) σ = (-(v + ∑ k : Fin K, z k)) σ from (neg_apply _ _).symm,
      ← fenchelConjugate_mul_norm_sub_eq_dualNormOptPenalty hp hlam σ (-(v + ∑ k : Fin K, z k)),
      ← hv₂_eq, hF₂_eq, TauCeti.fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing
        hv₂, TauCeti.strongDualPairing_apply]
    dsimp only [F₂]
    rw [← EReal.coe_sub]
  have hpersp_val (k : Fin K) :
      perspectiveConjugateEReal (f k) (τ k) (z k) = (z k σ_star : EReal) := by
    have hzk := hz k (Finset.mem_univ k)
    rcases eq_or_lt_of_le (hτ_nn k) with hk0 | hk_pos
    · have hk_ind : h k = TauCeti.erealIndicator {s : E | f k s ≠ ⊤} := by
        dsimp only [h]; ext y; rw [ite_eq_left hk0.symm]
      rw [hk_ind] at hzk
      refine le_antisymm ?_
        (apply_le_perspectiveConjugateEReal (hf_bot k) (hf_conv k) (hf_lsc k)
          (mem_convexConstraintAggregateSpace_iff.1 hσ_star_mem k) (hτ_nn k) (z k))
      rw [← hk0, perspectiveConjugateEReal_zero, TauCeti.recessionFun_le_iff]
      intro w₀ hw₀_top hw₀_bot t ht
      have hconj_le : TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k) (w₀ + t • z k) ≤
          TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k) w₀ +
            ((t * z k σ_star : ℝ) : EReal) := by
        refine TauCeti.fenchelConjugate_le _ fun y ↦ ?_
        by_cases hy_top : f k y = ⊤
        · rw [hy_top, EReal.sub_top]; exact bot_le
        · have hy_mem : y ∈ {s : E | f k s ≠ ⊤} := hy_top
          have hsub_y := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hzk y
          have hσ_star_top : f k σ_star ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0)
            (mem_convexConstraintAggregateSpace_iff.1 hσ_star_mem k)
          rw [TauCeti.erealIndicator_of_mem hσ_star_top, TauCeti.erealIndicator_of_mem hy_mem,
            zero_add, TauCeti.strongDualPairing_apply, map_sub, ← EReal.coe_zero,
            EReal.coe_le_coe_iff] at hsub_y
          have hzk_le : z k y ≤ z k σ_star := by linarith
          have hw₀_le := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (f k) y w₀
          rw [TauCeti.strongDualPairing_apply] at hw₀_le ⊢
          have hterm : ((w₀ y + t * z k y : ℝ) : EReal) - f k y ≤
              ((w₀ y : EReal) - f k y) + ((t * z k σ_star : ℝ) : EReal) := by
            rw [← EReal.coe_toReal hy_top (hf_bot k y), ← EReal.coe_sub, ← EReal.coe_sub,
              ← EReal.coe_add, EReal.coe_le_coe_iff]
            nlinarith
          exact hterm.trans (add_le_add hw₀_le (le_refl _))
      rw [← EReal.coe_toReal hw₀_top hw₀_bot] at hconj_le
      have hsub := EReal.sub_le_sub hconj_le
        (le_refl ((TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k) w₀).toReal : EReal))
      have hsub2 : ((TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k) w₀).toReal : EReal) +
          ((t * z k σ_star : ℝ) : EReal) -
          ((TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k) w₀).toReal : EReal) =
          ((t * z k σ_star : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring
      rw [hsub2] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
      exact hmul.trans_eq (by rw [← EReal.coe_mul, inv_mul_cancel_left₀ ht.ne'])
    · have hk_mul : h k = fun y ↦ (τ k : EReal) * f k y := by
        dsimp only [h]; ext y; rw [ite_eq_right hk_pos.ne']
      rw [hk_mul] at hzk
      have hk_at : (τ k : EReal) * f k σ_star = h k σ_star := congrFun hk_mul.symm σ_star
      rw [perspectiveConjugateEReal_of_pos (f k) hk_pos,
        ← fenchelConjugate_coe_mul_of_pos (f k) hk_pos (z k),
        TauCeti.fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing hzk,
        hk_at, hh_star k, sub_zero, TauCeti.strongDualPairing_apply]
  refine ⟨v, z, τ, hτ_nn, ?_⟩
  rw [corollary1DualObjective_def, hpart_val]
  simp_rw [hpersp_val]
  rw [← ereal_coe_finset_sum Finset.univ _,
    add_assoc (((v σ_star + G.cost i x_i σ_star : ℝ) : EReal) +
      ((∑ k : Fin K, z k σ_star : ℝ) : EReal)),
    hnorm_val]
  dsimp only [Xσ] at haug_val
  rw [haug_val]
  simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
  have hdual_sum : v σ_star + (∑ k : Fin K, z k σ_star) + v₂ σ_star = 0 := by
    have hev := congrArg (fun φ : StrongDual ℝ E ↦ φ σ_star) hw_sum
    simp only [add_apply, sum_apply, zero_apply] at hev
    linarith
  dsimp only [f₀]; linarith

/-- **Exact minimax (`IsLeast`) formulation of Sharp Repair B**: under Slater's condition and
local upper boundedness around the Slater point, `G.augmentedCost` is the exact minimum of
`corollary1DualObjective` over $(v, z, \tau \ge 0)$ on any real normed space. -/
theorem isLeast_corollary1DualObjective
    (G : AggregativeGame N E) (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_comp : IsCompact (convexConstraintAggregateSpace f))
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (i : Fin N) (x_i : E)
    (hJ_conc : ConcaveOn ℝ Set.univ (fun σ' : E ↦ G.cost i x_i σ'))
    (hJ_cont : Continuous (fun σ' : E ↦ G.cost i x_i σ'))
    (hsl : ∃ σ₀ : E, (∀ k : Fin K, f k σ₀ < 0) ∧
      ∀ k : Fin K, ∃ U ∈ 𝓝 σ₀, ∃ M : ℝ, ∀ y ∈ U, f k y ≤ (M : EReal))
    {lam : ℝ} (hlam : 0 ≤ lam) (σ : E) :
    IsLeast
      {val : EReal | ∃ (v : StrongDual ℝ E) (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ),
        (∀ k, 0 ≤ τ k) ∧ val = corollary1DualObjective G f p ε i x_i lam σ v z τ}
      (G.augmentedCost (convexConstraintAggregateSpace f) p ε i (x_i, lam) σ : EReal) := by
  have ⟨σ₀, hσ₀_lt, _⟩ := hsl
  have hXσ_ne : (convexConstraintAggregateSpace f).Nonempty :=
    ⟨σ₀, mem_convexConstraintAggregateSpace_iff.2 fun k ↦ (hσ₀_lt k).le⟩
  obtain ⟨v, z, τ, hτ, heq⟩ :=
    exists_nonneg_corollary1DualObjective_eq_augmentedCost G f hf_bot hf_conv hf_lsc hXσ_comp
      hp ε i x_i hJ_conc hJ_cont hsl hlam σ
  exact ⟨⟨v, z, τ, hτ, heq.symm⟩, fun _ ⟨v', z', τ', _, hval⟩ ↦
    hval ▸ augmentedCost_le_corollary1DualObjective G f hf_bot hf_conv hf_lsc hXσ_ne hp ε i x_i
      hlam σ v' z' τ'⟩

/-- Convenience specialization of Sharp Repair B to real-valued continuous convex constraints
$f_k : E \to \mathbb{R}$ satisfying Slater's condition $\exists \sigma_0,\; \forall k,\;
f_k(\sigma_0) < 0$. -/
theorem exists_nonneg_corollary1DualObjective_eq_augmentedCost_of_coe
    (G : AggregativeGame N E) (f : Fin K → E → ℝ)
    (hf_conv : ∀ k, ConvexOn ℝ Set.univ (f k))
    (hf_cont : ∀ k, Continuous (f k))
    (hXσ_comp : IsCompact (convexConstraintAggregateSpace (fun k σ' ↦ (f k σ' : EReal))))
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (i : Fin N) (x_i : E)
    (hJ_conc : ConcaveOn ℝ Set.univ (fun σ' : E ↦ G.cost i x_i σ'))
    (hJ_cont : Continuous (fun σ' : E ↦ G.cost i x_i σ'))
    (hsl : ∃ σ₀ : E, ∀ k : Fin K, f k σ₀ < 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (σ : E) :
    ∃ (v : StrongDual ℝ E) (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ),
      (∀ k, 0 ≤ τ k) ∧
        corollary1DualObjective G (fun k σ' ↦ (f k σ' : EReal)) p ε i x_i lam σ v z τ =
          (G.augmentedCost (convexConstraintAggregateSpace (fun k σ' ↦ (f k σ' : EReal)))
            p ε i (x_i, lam) σ : EReal) := by
  let fE : Fin K → E → EReal := fun k σ' ↦ (f k σ' : EReal)
  have hfE_conv (k : Fin K) : Convex ℝ {q : E × ℝ | fE k q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, fE, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have h' := (hf_conv k).2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at h'; nlinarith
  have hfE_lsc (k : Fin K) : LowerSemicontinuous (fE k) :=
    (continuous_coe_real_ereal.comp (hf_cont k)).lowerSemicontinuous
  obtain ⟨σ₀, hσ₀⟩ := hsl
  refine exists_nonneg_corollary1DualObjective_eq_augmentedCost G fE
    (fun _ _ ↦ EReal.coe_ne_bot _) hfE_conv hfE_lsc hXσ_comp hp ε i x_i hJ_conc hJ_cont
    ⟨σ₀, fun k ↦ EReal.coe_lt_coe_iff.2 (hσ₀ k), fun k ↦
      ⟨(f k) ⁻¹' Set.Iio (f k σ₀ + 1),
        (hf_cont k).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith)),
        f k σ₀ + 1, fun y hy ↦ EReal.coe_le_coe_iff.2 (le_of_lt hy)⟩⟩ hlam σ

end SharpRepairB

end Papers.arxiv_2604_23669

end

end
