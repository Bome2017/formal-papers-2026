module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40261.AllowedSteps

import TauCeti.GroupTheory.Perm.Basic

/-!
# Preservation of Special Rotational Schemes under Allowed Induction Steps

This module proves the neighbor-side characterizations of allowed induction steps on rotational
schemes of special type, proves that every allowed elementary induction step preserves rotational
schemes of special type with the same stationary elements, and establishes that the dual step is
automatically allowed on the stepped dual scheme under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.allowed_rb_apply_e_snd`,
  `Papers.arxiv_2609_40261.allowed_lb_symm_e_snd`,
  `Papers.arxiv_2609_40261.allowed_re_symm_b_snd`,
  `Papers.arxiv_2609_40261.allowed_le_apply_b_snd`
* `Papers.arxiv_2609_40261.IsSpecialRotationalScheme.applyIRStep`,
  `Papers.arxiv_2609_40261.IsAllowedIRStep.dual_dualIRScheme_applyIRStep`,
  `Papers.arxiv_2609_40261.isAllowedIRStep_and_dual_iff`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 3.2
  (`\label{subsect:prohibited}`, lines 351, 377--385) and Subsection 5.1 (lines 972--974).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics

/-! ### 3. Preservation of special rotational schemes and dual step allowedness -/

section SpecialPreservation

private lemma perm_apply_inv {X : Type*} (τ : Equiv.Perm X) (x : X) : τ (τ⁻¹ x) = x := by simp
private lemma perm_inv_apply {X : Type*} (τ : Equiv.Perm X) (x : X) : τ⁻¹ (τ x) = x := by simp

private lemma pure_b_loop_of_close_topArc {𝒜 : Type*} [Finite 𝒜] {σ σ' : IRScheme 𝒜}
    {c : Quotient (Equiv.Perm.SameCycle.setoid σ)} (hc : IsTwoArcIRCycle σ c)
    (hclose : σ' (cycleLastB σ c) = cycleFirstB σ c)
    (hkeep : ∀ u : IRLabel 𝒜, u.2 = .b → (σ u).2 = .b → u ≠ cycleLastB σ c → σ' u = σ u) :
    ¬ IsPositiveIRScheme σ' := by
  set as := cycleTopArc σ c; set m := as.length
  have hm : 0 < m := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)
  have hpow : ∀ k ≤ m, (σ' ^ k) (cycleFirstB σ c) =
      if hk : k < m then (as[k]'hk, .b) else cycleFirstB σ c := fun k hkm ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, hm, ↓reduceDIte]
      exact (Prod.ext (cycleTopArc_getElem_zero hc) (cycleFirstB_snd hc).symm).symm
    | succ k ih =>
      have hk : k < m := Nat.lt_of_succ_le hkm
      rw [pow_succ', Equiv.Perm.mul_apply, ih hk.le, dite_eq_left hk]
      by_cases hk1 : k + 1 < m
      · have hne_last : (as[k]'hk, IRSide.b) ≠ cycleLastB σ c := fun heq ↦ by
          have hlast : as[m - 1]'(Nat.sub_lt hm Nat.one_pos) = as[k]'hk :=
            (cycleTopArc_getElem_last hc).trans (congrArg Prod.fst heq).symm
          have := (List.Nodup.getElem_inj_iff (nodup_cycleTopArc hc)).mp hlast; omega
        rw [dite_eq_left hk1,
          hkeep _ rfl (by rw [cycleTopArc_step hc hk1]) hne_last, cycleTopArc_step hc hk1]
      · have hlast : (as[k]'hk, IRSide.b) = cycleLastB σ c := by
          simp_rw [show k = m - 1 by omega]
          exact Prod.ext (cycleTopArc_getElem_last hc) (cycleLastB_snd hc).symm
        rw [dite_eq_right hk1, hlast, hclose]
  rintro ⟨x, hx⟩
  have hlt : ∀ k, 0 < k → k ≤ m → x (cycleFirstB σ c) < x ((σ' ^ k) (cycleFirstB σ c)) := by
    intro k hk hkm; induction k with
    | zero => omega
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hkm
      have hstep : x ((σ' ^ k) (cycleFirstB σ c)) < x ((σ' ^ (k + 1)) (cycleFirstB σ c)) := by
        rw [pow_succ', Equiv.Perm.mul_apply, hpow k hk_lt.le, dite_eq_left hk_lt]
        exact (hx.endpointPositive _).1
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hstep
      · exact lt_trans (ih hkpos hk_lt.le) hstep
  have hloop : (σ' ^ m) (cycleFirstB σ c) = cycleFirstB σ c := by simpa using hpow m le_rfl
  exact lt_irrefl _ (hloop ▸ hlt m hm le_rfl)

section NeighborSides
variable {𝒜 : Type*} [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜}

/-- For an allowed `rb` step on a special rotational scheme `σ`, `σ (β, .e)` is an ending label
distinct from `(β, .e)`. -/
theorem allowed_rb_apply_e_snd {α β : 𝒜} {hne : α ≠ β}
    (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat ⟨.rb, α, β, hne⟩) :
    (σ (β, .e)).2 = .e ∧ (σ (β, .e)).1 ≠ β := by
  have hdef : σ (α, .b) = (β, .e) := hall.defined
  have hsnd : (σ (β, .e)).2 = .e := by
    by_contra hne_e
    have hb : (σ (β, .e)).2 = .b := by cases h : (σ (β, .e)).2 <;> simp_all
    obtain ⟨h1, -, -, h4⟩ := applyIRStep_rb_ne (hne := hne) hdef (fun h ↦ by rw [h] at hb; cases hb)
    let c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (β, .e)
    have hc := hspec.isTwoArcIRScheme c
    have hlast : cycleLastB σ c = (α, .b) :=
      cycleLastB_eq hc (Quotient.sound ⟨1, by simpa using hdef⟩) rfl (by rw [hdef])
    have hfirst : cycleFirstB σ c = σ (β, .e) :=
      cycleFirstB_eq hc (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩)) hb (by simp)
    refine pure_b_loop_of_close_topArc hc (by rw [hlast, hfirst, h1]) (fun u hub hσub hu ↦ ?_)
      hall.isPositiveIRScheme_apply
    exact h4 u (by rwa [← hlast]) (fun h ↦ by rw [h] at hub; cases hub)
      (fun h ↦ by
        cases hσub.symm.trans (congrArg Prod.snd ((congrArg σ h).trans (perm_apply_inv σ _))))
  exact ⟨hsnd, fun hfst ↦ absurd (σ.injective (hdef.trans (Prod.ext hfst hsnd).symm)) (by simp)⟩

/-- For an allowed `lb` step on a special rotational scheme `σ`, `σ⁻¹ (β, .e)` is an ending label
distinct from `(β, .e)`. -/
theorem allowed_lb_symm_e_snd {α β : 𝒜} {hne : α ≠ β}
    (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat ⟨.lb, α, β, hne⟩) :
    (σ⁻¹ (β, .e)).2 = .e ∧ (σ⁻¹ (β, .e)).1 ≠ β := by
  have hdef : σ (β, .e) = (α, .b) := hall.defined
  have hinv : σ⁻¹ (α, .b) = (β, .e) := Equiv.Perm.inv_eq_iff_eq.mpr hdef.symm
  have hsnd : (σ⁻¹ (β, .e)).2 = .e := by
    by_contra hne_e
    have hb : (σ⁻¹ (β, .e)).2 = .b := by cases h : (σ⁻¹ (β, .e)).2 <;> simp_all
    have hnt : σ (α, .e) ≠ (β, .e) := fun h ↦ by
      rw [Equiv.Perm.inv_eq_iff_eq.mpr h.symm] at hb; cases hb
    obtain ⟨h1, -, -, h4⟩ := applyIRStep_lb_ne (hne := hne) hdef hnt
    let c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (β, .e)
    have hc := hspec.isTwoArcIRScheme c
    have hlast : cycleLastB σ c = σ⁻¹ (β, .e) :=
      cycleLastB_eq hc (Quotient.sound ⟨1, by simp⟩) hb (by simp)
    have hfirst : cycleFirstB σ c = (α, .b) := cycleFirstB_eq hc
      (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simpa using hdef⟩)) rfl (by rw [hinv])
    refine pure_b_loop_of_close_topArc hc (by rw [hlast, hfirst, h1]) (fun u hub _ hu ↦ ?_)
      hall.isPositiveIRScheme_apply
    exact h4 u (by rwa [← hlast]) (fun h ↦ by rw [h] at hub; cases hub)
      (fun h ↦ by rw [h] at hub; cases hub)
  refine ⟨hsnd, fun hfst ↦ ?_⟩
  have : (β, IRSide.e) = (α, .b) := (Equiv.Perm.inv_eq_iff_eq.mp (Prod.ext hfst hsnd)).trans hdef
  cases this

/-- For an allowed `re` step on a special rotational scheme `σ`, `σ⁻¹ (α, .b)` is a beginning label
distinct from `(α, .b)`. -/
theorem allowed_re_symm_b_snd {α β : 𝒜} {hne : α ≠ β}
    (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat ⟨.re, α, β, hne⟩) :
    (σ⁻¹ (α, .b)).2 = .b ∧ (σ⁻¹ (α, .b)).1 ≠ α := by
  have hdef : σ (α, .b) = (β, .e) := hall.defined
  have hsnd : (σ⁻¹ (α, .b)).2 = .b := by
    by_contra hne_b
    have he : (σ⁻¹ (α, .b)).2 = .e := by cases h : (σ⁻¹ (α, .b)).2 <;> simp_all
    let c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)
    have hc := hspec.isTwoArcIRScheme c
    have hs : cycleTopArc σ c = [α] :=
      cycleTopArc_eq_of_steps hc (by simp) rfl he (fun _ hi ↦ by simp at hi) (by simp [hdef])
    have hmem := (mem_cycleTopArc_iff hc).mpr (cycleStationary_mk hspec c)
    rw [hs, List.mem_singleton] at hmem
    have hst := cycleStationary_mem hspec c; rw [hmem] at hst; exact hall.not_prohibited hst
  refine ⟨hsnd, fun hfst ↦ ?_⟩
  have : (α, IRSide.b) = (β, .e) := (Equiv.Perm.inv_eq_iff_eq.mp (Prod.ext hfst hsnd)).trans hdef
  cases this

/-- For an allowed `le` step on a special rotational scheme `σ`, `σ (α, .b)` is a beginning label
distinct from `(α, .b)`. -/
theorem allowed_le_apply_b_snd {α β : 𝒜} {hne : α ≠ β}
    (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat ⟨.le, α, β, hne⟩) :
    (σ (α, .b)).2 = .b ∧ (σ (α, .b)).1 ≠ α := by
  have hdef : σ (β, .e) = (α, .b) := hall.defined
  have hinv : σ⁻¹ (α, .b) = (β, .e) := Equiv.Perm.inv_eq_iff_eq.mpr hdef.symm
  have hsnd : (σ (α, .b)).2 = .b := by
    by_contra hne_b
    have he : (σ (α, .b)).2 = .e := by cases h : (σ (α, .b)).2 <;> simp_all
    let c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)
    have hc := hspec.isTwoArcIRScheme c
    have hs : cycleTopArc σ c = [α] :=
      cycleTopArc_eq_of_steps hc (by simp) rfl (by simp [hinv]) (fun _ hi ↦ by simp at hi) he
    have hmem := (mem_cycleTopArc_iff hc).mpr (cycleStationary_mk hspec c)
    rw [hs, List.mem_singleton] at hmem
    have hst := cycleStationary_mem hspec c; rw [hmem] at hst
    exact hall.not_prohibited (Or.inl hst)
  exact ⟨hsnd, fun hfst ↦ absurd (σ.injective (hdef.trans (Prod.ext hfst hsnd).symm)) (by simp)⟩

end NeighborSides

private lemma zpow_eq_self_of_apply_eq {X : Type*} {τ : Equiv.Perm X} {m : X} (hm : τ m = m) :
    ∀ k : ℤ, (τ ^ k) m = m := by
  have hnat (n : ℕ) : (τ ^ n) m = m := by
    induction n with | zero => rfl | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hm]
  intro k; cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    exact (τ ^ (n + 1)).injective (by
      rw [hnat (n + 1), ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
      change (τ ^ ((n + 1 : ℤ) + -(n + 1 : ℤ))) m = m; simp)

private lemma splice_preserves_twoArc_and_stat {𝒜 : Type*} [Finite 𝒜] {τ τ' : IRScheme 𝒜}
    {stat : Set 𝒜} {m a : IRLabel 𝒜} (htwo : IsTwoArcIRScheme τ)
    (hstat : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid τ),
      ∃! ω : 𝒜, ω ∈ stat ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (ω, .b) = c)
    (hma : m ≠ a) (hmb : m ≠ τ a)
    (h1 : τ' (τ⁻¹ m) = τ m) (h2 : τ' a = m) (h3 : τ' m = τ a)
    (h4 : ∀ ξ : IRLabel 𝒜, ξ ≠ τ⁻¹ m → ξ ≠ a → ξ ≠ m → τ' ξ = τ ξ)
    (hm_nb : (τ⁻¹ m).2 = m.2 ∨ (τ m).2 = m.2) (ha_nb : a.2 = m.2 ∨ (τ a).2 = m.2)
    (hm_stat : m.2 = .b → m.1 ∉ stat) :
    IsTwoArcIRScheme τ' ∧
      ∀ c' : Quotient (Equiv.Perm.SameCycle.setoid τ'),
        ∃! ω : 𝒜, ω ∈ stat ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid τ') (ω, .b) = c' := by
  classical
  have hq_ne_m : τ m ≠ m := fun hfix ↦ by
    obtain ⟨⟨x, hx, hxb⟩, ⟨y, hy, hye⟩, -⟩ := htwo (Quotient.mk (Equiv.Perm.SameCycle.setoid τ) m)
    obtain ⟨kx, rfl⟩ := (Quotient.exact hx).symm; obtain ⟨ky, rfl⟩ := (Quotient.exact hy).symm
    rw [zpow_eq_self_of_apply_eq hfix] at hxb hye; exact absurd (hxb.symm.trans hye) (by decide)
  have hp_ne_m : τ⁻¹ m ≠ m := fun hc ↦ hq_ne_m (by simpa using (congrArg τ hc).symm)
  let skipM : IRLabel 𝒜 → IRLabel 𝒜 := fun x ↦ if x = m then τ m else x
  let skipM' : IRLabel 𝒜 → IRLabel 𝒜 := fun x ↦ if x = m then τ a else x
  have hstep1 (x : IRLabel 𝒜) : τ'.SameCycle (skipM x) (skipM (τ x)) := by
    by_cases hxm : x = m
    · subst x; simp only [skipM, ↓reduceIte, hq_ne_m]; exact Equiv.Perm.SameCycle.refl _ _
    · by_cases hxp : x = τ⁻¹ m
      · subst x; simp only [skipM, hp_ne_m, ↓reduceIte, perm_apply_inv]
        exact ⟨1, by simpa using h1⟩
      · by_cases hxa : x = a
        · subst x; simp only [skipM, hma.symm, hmb.symm, ↓reduceIte]
          exact ⟨2, by change τ' (τ' a) = τ a; rw [h2, h3]⟩
        · have hτx : τ x ≠ m := fun hc ↦ hxp (by rw [← hc]; simp)
          simp only [skipM, hxm, hτx, ↓reduceIte]; exact ⟨1, by simpa using h4 x hxp hxa hxm⟩
  have hstep2 (x : IRLabel 𝒜) : τ.SameCycle (skipM' x) (skipM' (τ' x)) := by
    by_cases hxm : x = m
    · subst x; simp only [skipM', ↓reduceIte, h3, hmb.symm]; exact Equiv.Perm.SameCycle.refl _ _
    · by_cases hxa : x = a
      · subst x; simp only [skipM', hma.symm, h2, ↓reduceIte]; exact ⟨1, rfl⟩
      · by_cases hxp : x = τ⁻¹ m
        · subst x; simp only [skipM', hp_ne_m, h1, hq_ne_m, ↓reduceIte]
          exact ⟨2, by change τ (τ (τ⁻¹ m)) = τ m; simp⟩
        · have hτx : τ x ≠ m := fun hc ↦ hxp (by rw [← hc]; simp)
          simp only [skipM', hxm, h4 x hxp hxa hxm, hτx, ↓reduceIte]; exact ⟨1, rfl⟩
  have hpow1 {x} (k : ℕ) : τ'.SameCycle (skipM x) (skipM ((τ ^ k) x)) := by
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih => exact ih.trans (by rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep1 _)
  have hpow2 {x} (k : ℕ) : τ.SameCycle (skipM' x) (skipM' ((τ' ^ k) x)) := by
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih => exact ih.trans (by rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep2 _)
  let Φ : Quotient (Equiv.Perm.SameCycle.setoid τ) → Quotient (Equiv.Perm.SameCycle.setoid τ') :=
    Quotient.lift (fun x ↦ Quotient.mk _ (skipM x)) fun x y hxy ↦ by
      obtain ⟨k, -, rfl⟩ := hxy.exists_pos_pow_eq_of_mem_periodicPts (τ.injective.mem_periodicPts x)
      exact Quotient.sound (hpow1 k)
  let Ψ : Quotient (Equiv.Perm.SameCycle.setoid τ') → Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.lift (fun x ↦ Quotient.mk _ (skipM' x)) fun x y hxy ↦ by
      obtain ⟨k, -, rfl⟩ :=
        hxy.exists_pos_pow_eq_of_mem_periodicPts (τ'.injective.mem_periodicPts x)
      exact Quotient.sound (hpow2 k)
  have hΦΨ (c') : Φ (Ψ c') = c' := by
    induction c' using Quotient.inductionOn with
    | _ x =>
      by_cases hxm : x = m
      · subst x; simp only [Φ, Ψ, Quotient.lift_mk, skipM', skipM, hmb.symm, ↓reduceIte]
        exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h3⟩)
      · simp [Φ, Ψ, skipM', skipM, hxm]
  have hmk_iff {z : IRLabel 𝒜} (hz : z ≠ m) (c') :
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ') z = c' ↔
        Quotient.mk (Equiv.Perm.SameCycle.setoid τ) z = Ψ c' :=
    ⟨fun h ↦ by rw [← h]; simp [Ψ, skipM', hz], fun h ↦ by
      have := congrArg Φ h
      rwa [hΦΨ, show Φ (Quotient.mk _ z) = Quotient.mk _ z by simp [Φ, skipM, hz]] at this⟩
  refine ⟨fun c' ↦ ?_, fun c' ↦ ?_⟩
  · rw [isTwoArcIRCycle_iff_existsUnique_transition]
    cases hm_side : m.2 with
    | e =>
      have htr (u : IRLabel 𝒜) : (u.2 = .b ∧ (τ' u).2 = .e) ↔ (u.2 = .b ∧ (τ u).2 = .e) := by
        by_cases hum : u = m
        · subst u; simp [hm_side]
        · by_cases hup : u = τ⁻¹ m
          · subst u; rw [h1, perm_apply_inv, hm_side]
            rcases hm_nb with h_nb | h_nb <;> simp_all
          · by_cases hua : u = a
            · subst u; rw [h2, hm_side]; rcases ha_nb with h_nb | h_nb <;> simp_all
            · rw [h4 u hup hua hum]
      obtain ⟨u₀, hu₀, huniq⟩ := (htwo (Ψ c')).2.2
      have hu₀_ne : u₀ ≠ m := fun hc ↦ by rw [hc, hm_side] at hu₀; cases hu₀.2.1
      refine ⟨u₀, ⟨(hmk_iff hu₀_ne c').mpr hu₀.1, (htr u₀).mpr hu₀.2⟩, fun u hu ↦ ?_⟩
      have hu_ne : u ≠ m := fun hc ↦ by rw [hc, hm_side] at hu; cases hu.2.1
      exact huniq u ⟨(hmk_iff hu_ne c').mp hu.1, (htr u).mp hu.2⟩
    | b =>
      have hinv (w : IRLabel 𝒜) :
          (w.2 = .e ∧ (τ'⁻¹ w).2 = .b) ↔ (w.2 = .e ∧ (τ⁻¹ w).2 = .b) := by
        by_cases hwm : w = m
        · subst w; simp [hm_side]
        · by_cases hwq : w = τ m
          · subst w; rw [Equiv.Perm.inv_eq_iff_eq.mpr h1.symm, perm_inv_apply]
            rcases hm_nb with h_nb | h_nb <;> simp_all
          · by_cases hwb : w = τ a
            · subst w; rw [Equiv.Perm.inv_eq_iff_eq.mpr h3.symm, perm_inv_apply, hm_side]
              rcases ha_nb with h_nb | h_nb <;> simp_all
            · have hsame : τ'⁻¹ w = τ⁻¹ w := Equiv.Perm.inv_eq_iff_eq.mpr
                ((h4 (τ⁻¹ w) (fun hc ↦ hwm (by simpa using congrArg τ hc))
                  (fun hc ↦ hwb (by simpa using congrArg τ hc))
                  (fun hc ↦ hwq (by simpa using congrArg τ hc))).trans
                    (perm_apply_inv τ w)).symm
              rw [hsame]
      have hc := htwo (Ψ c'); let w₀ := cycleRightE τ (Ψ c')
      have hw₀_ne : w₀ ≠ m := fun h ↦ by
        have hs := cycleRightE_snd hc; change w₀.2 = .e at hs; rw [h, hm_side] at hs; cases hs
      have hw₀_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid τ') w₀ = c' :=
        (hmk_iff hw₀_ne c').mpr (cycleRightE_mk hc)
      have hw₀_tr : w₀.2 = .e ∧ (τ'⁻¹ w₀).2 = .b :=
        (hinv w₀).mpr ⟨cycleRightE_snd hc, by rw [symm_cycleRightE]; exact cycleLastB_snd hc⟩
      refine ⟨τ'⁻¹ w₀, ⟨by rw [← hw₀_mk]; exact Quotient.sound ⟨1, by simp⟩, hw₀_tr.2,
          by simpa using hw₀_tr.1⟩, fun u ⟨humk, hub, hue⟩ ↦ ?_⟩
      have hwu_ne : τ' u ≠ m := fun h ↦ by rw [h, hm_side] at hue; cases hue
      have hwu_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (τ' u) = Ψ c' :=
        (hmk_iff hwu_ne c').mp (by rw [← humk]; exact Quotient.sound (.symm ⟨1, rfl⟩))
      have hwu_tr := (hinv (τ' u)).mp ⟨hue, by simpa using hub⟩
      exact Equiv.Perm.inv_eq_iff_eq.mpr (cycleRightE_eq hc hwu_mk hwu_tr.1 hwu_tr.2) ▸ rfl
  · obtain ⟨ω₀, ⟨hω₀_mem, hω₀_mk⟩, hω₀_uniq⟩ := hstat (Ψ c')
    have hne_stat {ω : 𝒜} (hω : ω ∈ stat) : (ω, IRSide.b) ≠ m := fun hc ↦
      hm_stat (congrArg Prod.snd hc).symm ((congrArg Prod.fst hc) ▸ hω)
    exact ⟨ω₀, ⟨hω₀_mem, (hmk_iff (hne_stat hω₀_mem) c').mpr hω₀_mk⟩,
      fun ω ⟨hω, hmk⟩ ↦ hω₀_uniq ω ⟨hω, (hmk_iff (hne_stat hω) c').mp hmk⟩⟩

private lemma cswap_target_splice {X : Type*} [DecidableEq X] {τ : Equiv.Perm X}
    {src tgt srcImg tgtImg : X} (h_st : src ≠ tgt) (h_id : srcImg ≠ tgtImg)
    (h_tgt : τ tgt = tgtImg) (h_nd : τ src ≠ srcImg) :
    let τ' := Equiv.swap srcImg tgtImg * τ * Equiv.swap src tgt
    τ' tgt = τ src ∧ τ' src = srcImg ∧ τ' (τ⁻¹ srcImg) = tgtImg ∧
      ∀ ξ, ξ ≠ tgt → ξ ≠ src → ξ ≠ τ⁻¹ srcImg → τ' ξ = τ ξ := by
  have hc_t : τ⁻¹ srcImg ≠ tgt := fun hc ↦ h_id (by rw [← h_tgt, ← hc]; simp)
  have hc_s : τ⁻¹ srcImg ≠ src := fun hc ↦ h_nd (by rw [← hc]; simp)
  have hs_d : τ src ≠ tgtImg := fun hc ↦ h_st (τ.injective (hc.trans h_tgt.symm))
  refine ⟨by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h_nd hs_d],
    by simp [Equiv.Perm.mul_apply, h_tgt],
    by change Equiv.swap srcImg tgtImg (τ (Equiv.swap src tgt (τ⁻¹ srcImg))) = tgtImg
       rw [Equiv.swap_apply_of_ne_of_ne hc_s hc_t, perm_apply_inv,
         Equiv.swap_apply_left], fun ξ h1 h2 h3 ↦ ?_⟩
  have hξ1 : τ ξ ≠ srcImg := fun hc ↦ h3 (by rw [← hc]; simp)
  have hξ2 : τ ξ ≠ tgtImg := fun hc ↦ h1 (τ.injective (hc.trans h_tgt.symm))
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h1,
    Equiv.swap_apply_of_ne_of_ne hξ1 hξ2]

section MainPreservation
variable {𝒜 : Type*} [Fintype 𝒜] {σ : IRScheme 𝒜} {stat : Set 𝒜} {s : IRElemStep 𝒜}

/-- Any allowed elementary induction step transforms a rotational scheme of special type into a
rotational scheme of special type with the same stationary set `stat`. -/
theorem IsSpecialRotationalScheme.applyIRStep (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat s) :
    IsSpecialRotationalScheme (Dynamics.applyIRStep s σ) stat := by
  classical
  have hpos_dual' : IsPositiveIRScheme (dualIRScheme (Dynamics.applyIRStep s σ)) := by
    obtain ⟨y, hy⟩ := hspec.1.2.1
    have htgt := (isTargetIRStep_dual_dualIRScheme_iff s σ).mpr hall.defined
    have hinv_eq : invApplyIRStep s.dual (dualIRScheme σ) =
        dualIRScheme (Dynamics.applyIRStep s σ) := by
      rw [invApplyIRStep_eq_dual_applyIRStep_dual, IRElemStep.dual_dual, dualIRScheme_dualIRScheme]
    exact hinv_eq ▸ ⟨_, IsPositiveIRE.invStepLinearEndpoints htgt hy⟩
  have hfwd : IsTwoArcIRScheme (Dynamics.applyIRStep s σ) ∧
      ∀ c' : Quotient (Equiv.Perm.SameCycle.setoid (Dynamics.applyIRStep s σ)),
        ∃! ω : 𝒜, ω ∈ stat ∧
          Quotient.mk (Equiv.Perm.SameCycle.setoid (Dynamics.applyIRStep s σ)) (ω, .b) = c' := by
    by_cases htgt : IsTargetIRStep s σ
    · rw [(applyIRStep_eq_self_iff hall.defined).mpr htgt]
      exact ⟨hspec.isTwoArcIRScheme, hspec.2.2.1⟩
    · rcases s with ⟨k, α, β, hne⟩; cases k
      · have hdef : σ (α, .b) = (β, .e) := hall.defined
        obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_rb_ne (hne := hne) hdef htgt
        have hinv : σ⁻¹ (β, .e) = (α, .b) := Equiv.Perm.inv_eq_iff_eq.mpr hdef.symm
        exact splice_preserves_twoArc_and_stat (m := (β, .e)) (a := σ⁻¹ (α, .e))
          hspec.isTwoArcIRScheme hspec.2.2.1
          (fun hc ↦ htgt ((congrArg σ hc).trans (perm_apply_inv σ _)))
          (by rw [perm_apply_inv]; simp [hne.symm]) (by rwa [hinv]) h3
          (h2.trans (perm_apply_inv σ _).symm)
          (fun ξ hp ha hm ↦ h4 ξ (by rwa [← hinv]) hm ha)
          (Or.inr (allowed_rb_apply_e_snd hspec hall).1)
          (Or.inr (by rw [perm_apply_inv])) (by simp)
      · obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_re_ne (hne := hne) hall.defined htgt
        exact splice_preserves_twoArc_and_stat (m := (α, .b)) (a := (β, .b))
          hspec.isTwoArcIRScheme hspec.2.2.1 (by simp [hne]) (Ne.symm htgt)
          (h1.trans hall.defined.symm) h2 h3 h4
          (Or.inl (allowed_re_symm_b_snd hspec hall).1) (Or.inl rfl) (fun _ ↦ hall.not_prohibited)
      · obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_lb_ne (hne := hne) hall.defined htgt
        exact splice_preserves_twoArc_and_stat (m := (β, .e)) (a := (α, .e))
          hspec.isTwoArcIRScheme hspec.2.2.1 (by simp [hne.symm]) (Ne.symm htgt)
          (h1.trans hall.defined.symm) h2 h3 h4
          (Or.inl (allowed_lb_symm_e_snd hspec hall).1) (Or.inl rfl) (by simp)
      · have hdef : σ (β, .e) = (α, .b) := hall.defined
        obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_le_ne (hne := hne) hdef htgt
        have hinv : σ⁻¹ (α, .b) = (β, .e) := Equiv.Perm.inv_eq_iff_eq.mpr hdef.symm
        exact splice_preserves_twoArc_and_stat (m := (α, .b)) (a := σ⁻¹ (β, .b))
          hspec.isTwoArcIRScheme hspec.2.2.1
          (fun hc ↦ htgt ((congrArg σ hc).trans (perm_apply_inv σ _)))
          (by rw [perm_apply_inv]; simp [hne]) (by rwa [hinv]) h3
          (h2.trans (perm_apply_inv σ _).symm)
          (fun ξ hp ha hm ↦ h4 ξ (by rwa [← hinv]) hm ha)
          (Or.inr (allowed_le_apply_b_snd hspec hall).1)
          (Or.inr (by rw [perm_apply_inv]))
          (fun _ hα ↦ hall.not_prohibited (Or.inl hα))
  have hdual : IsTwoArcIRScheme (dualIRScheme (Dynamics.applyIRStep s σ)) ∧
      ∀ z' : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme (Dynamics.applyIRStep s σ))),
        ∃! ω : 𝒜, ω ∈ stat ∧ Quotient.mk
          (Equiv.Perm.SameCycle.setoid (dualIRScheme (Dynamics.applyIRStep s σ))) (ω, .b) = z' := by
    let τ := dualIRScheme σ
    have hτ'_eq : dualIRScheme (Dynamics.applyIRStep s σ) = invApplyIRStep s.dual τ := by
      rw [invApplyIRStep_eq_dual_applyIRStep_dual, IRElemStep.dual_dual, dualIRScheme_dualIRScheme]
    rw [hτ'_eq]
    have htgt : IsTargetIRStep s.dual τ :=
      (isTargetIRStep_dual_dualIRScheme_iff s σ).mpr hall.defined
    by_cases hdef_d : IsDefinedIRStep s.dual τ
    · rw [invApplyIRStep_eq_applyIRStep, (applyIRStep_eq_self_iff hdef_d).mpr htgt]
      exact ⟨hspec.isTwoArcIRScheme_dual, hspec.2.2.2⟩
    · rcases s with ⟨k, α, β, hne⟩; cases k
      · obtain ⟨h1, h2, h3, h4⟩ := cswap_target_splice (τ := τ) (src := (β, .b)) (tgt := (α, .e))
          (srcImg := (α, .e)) (tgtImg := (β, .e)) (by simp) (by simp [hne]) htgt hdef_d
        rw [IRElemStep.dual_rb, invApplyIRStep_eq_applyIRStep, applyIRStep_rb_eq_swap_mul_swap]
        exact splice_preserves_twoArc_and_stat (m := (α, .e)) (a := (β, .b))
          hspec.isTwoArcIRScheme_dual hspec.2.2.2 (by simp) (Ne.symm hdef_d)
          (h3.trans htgt.symm) h2 h1 (fun ξ hp ha hm ↦ h4 ξ hm ha hp)
          (Or.inr (by rw [show τ (α, .e) = (β, .e) from htgt]))
          (Or.inr (allowed_rb_apply_e_snd hspec hall).1) (by simp)
      · obtain ⟨h1, h2, h3, h4⟩ := cswap_target_splice (τ := τ) (src := (β, .e)) (tgt := (α, .e))
          (srcImg := (α, .b)) (tgtImg := (β, .e)) (by simp [hne.symm]) (by simp) htgt hdef_d
        rw [IRElemStep.dual_re, invApplyIRStep_eq_applyIRStep, applyIRStep_lb_eq_swap_mul_swap]
        have hinv : τ⁻¹ (β, .e) = (α, .e) := Equiv.Perm.inv_eq_iff_eq.mpr htgt.symm
        have ha_s : (τ⁻¹ (α, .b)).2 = .e := by
          rw [symm_dualIRScheme_apply, (allowed_re_symm_b_snd hspec hall).1]; rfl
        exact splice_preserves_twoArc_and_stat (m := (β, .e)) (a := τ⁻¹ (α, .b))
          hspec.isTwoArcIRScheme_dual hspec.2.2.2
          (fun hc ↦ hdef_d ((congrArg τ hc).trans (perm_apply_inv τ _)))
          (by change _ ≠ τ (τ⁻¹ _); rw [perm_apply_inv]; simp)
          (by rwa [hinv]) h3 (h2.trans (perm_apply_inv τ _).symm)
          (fun ξ hp ha hm ↦ h4 ξ (by rwa [← hinv]) hm ha)
          (Or.inl (by rw [hinv])) (Or.inl ha_s) (by simp)
      · obtain ⟨h1, h2, h3, h4⟩ := cswap_target_splice (τ := τ) (src := (α, .b)) (tgt := (β, .b))
          (srcImg := (β, .e)) (tgtImg := (α, .b)) (by simp [hne]) (by simp) htgt hdef_d
        rw [IRElemStep.dual_lb, invApplyIRStep_eq_applyIRStep, applyIRStep_re_eq_swap_mul_swap]
        have hinv : τ⁻¹ (α, .b) = (β, .b) := Equiv.Perm.inv_eq_iff_eq.mpr htgt.symm
        have ha_s : (τ⁻¹ (β, .e)).2 = .b := by
          rw [symm_dualIRScheme_apply, (allowed_lb_symm_e_snd hspec hall).1]; rfl
        exact splice_preserves_twoArc_and_stat (m := (α, .b)) (a := τ⁻¹ (β, .e))
          hspec.isTwoArcIRScheme_dual hspec.2.2.2
          (fun hc ↦ hdef_d ((congrArg τ hc).trans (perm_apply_inv τ _)))
          (by change _ ≠ τ (τ⁻¹ _); rw [perm_apply_inv]; simp)
          (by rwa [hinv]) h3 (h2.trans (perm_apply_inv τ _).symm)
          (fun ξ hp ha hm ↦ h4 ξ (by rwa [← hinv]) hm ha)
          (Or.inl (by rw [hinv])) (Or.inl ha_s) (fun _ ↦ hall.not_prohibited)
      · obtain ⟨h1, h2, h3, h4⟩ := cswap_target_splice (τ := τ) (src := (α, .e)) (tgt := (β, .b))
          (srcImg := (β, .b)) (tgtImg := (α, .b)) (by simp) (by simp [hne.symm]) htgt hdef_d
        rw [IRElemStep.dual_le, invApplyIRStep_eq_applyIRStep, applyIRStep_le_eq_swap_mul_swap]
        exact splice_preserves_twoArc_and_stat (m := (β, .b)) (a := (α, .e))
          hspec.isTwoArcIRScheme_dual hspec.2.2.2 (by simp) (Ne.symm hdef_d)
          (h3.trans htgt.symm) h2 h1 (fun ξ hp ha hm ↦ h4 ξ hm ha hp)
          (Or.inr (by rw [show τ (β, .b) = (α, .b) from htgt]))
          (Or.inr (allowed_le_apply_b_snd hspec hall).1)
          (fun _ hβ ↦ hall.not_prohibited (Or.inr hβ))
  exact ⟨⟨⟨hall.isPositiveIRScheme_apply, hfwd.1⟩, ⟨hpos_dual', hdual.1⟩⟩,
    hspec.2.1, hfwd.2, hdual.2⟩

/-- Whenever `s` is allowed for a special rotational scheme `(σ, stat)`, the dual step `s.dual` is
automatically allowed for `(dualIRScheme (applyIRStep s σ), stat)`. -/
theorem IsAllowedIRStep.dual_dualIRScheme_applyIRStep (hspec : IsSpecialRotationalScheme σ stat)
    (hall : IsAllowedIRStep σ stat s) :
    IsAllowedIRStep (dualIRScheme (applyIRStep s σ)) stat s.dual :=
  ⟨isDefinedIRStep_dual_iff.mp hall.defined,
    mt (isProhibitedStep_dual_iff stat s).mp hall.not_prohibited,
    not_isRuiningPositivityStep_dual hspec.1.2.1⟩

/-- On a rotational scheme of special type, joint allowedness of `s` on `σ` and `s.dual` on
`dualIRScheme (applyIRStep s σ)` is equivalent to allowedness of `s` on `σ` alone. -/
theorem isAllowedIRStep_and_dual_iff (hspec : IsSpecialRotationalScheme σ stat)
    (s : IRElemStep 𝒜) :
    (IsAllowedIRStep σ stat s ∧ IsAllowedIRStep (dualIRScheme (applyIRStep s σ)) stat s.dual) ↔
      IsAllowedIRStep σ stat s :=
  ⟨And.left, fun hall ↦ ⟨hall, hall.dual_dualIRScheme_applyIRStep hspec⟩⟩

end MainPreservation
end SpecialPreservation

end Papers.arxiv_2609_40261

end
