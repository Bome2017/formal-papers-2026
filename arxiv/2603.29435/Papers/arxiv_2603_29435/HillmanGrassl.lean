module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29435.HillmanGrasslWalks

/-!
# Content-refined Hillman–Grassl correspondence for reverse plane partitions

This module formalizes Gansner's content-refined Hillman–Grassl correspondence for reverse plane
partitions of arbitrary Young diagram shape `μ`, unconditionally under standard Lean axioms,
together with the multivariable content generating series, the bivariate arm/leg refined generating
series, the cocontent statistical weight, and the unrefined univariate generating series.

## Main declarations

* `hillmanGrasslEquiv`, `hillmanGrasslEquivFinset`: the explicit bijections
  `ReversePlanePartition μ ≃ (μ.cells → ℕ)` and `ReversePlanePartition μ ≃ (μ.cells →₀ ℕ)`,
  together with `rppContentExp_eq_sum_hillmanGrassl`, `size_eq_sum_hillmanGrassl`, and
  `hillmanGrasslEquiv_symm_eq`.
* `rppRefinedStat`, `cellCocontent_intFoot_sub_intHand_sub_one`,
  `remark23_cocontent_counterexample`: Gansner's cocontent statistical weight and verification
  of the cocontent hand/foot sign.
* `hasSum_rppContentExp_eq_prod_hookContentFactor`, `rppRefinedExp`,
  `hasSum_rppRefinedExp_eq_prod_refinedHookFactor`,
  `hasSum_rppRefined_X_pow_eq_prod_refinedHookFactor`,
  `hasSum_rpp_X_pow_size_eq_prod_unrefinedHookFactor`: formal generating series identities.

## Source correspondence

* §2.2, first identity of `prop: gen series unrefined multiv` (Gansner [Gansner 1981, Thm. 5.1]):
  `hillmanGrasslEquiv`, `rppContentExp_eq_sum_hillmanGrassl`,
  `hasSum_rppContentExp_eq_prod_hookContentFactor`.
* §2.2, Remark 2.3: `rppRefinedStat`, `rppRefinedExp`,
  `hasSum_rppRefinedExp_eq_prod_refinedHookFactor`,
  `hasSum_rppRefined_X_pow_eq_prod_refinedHookFactor`.

## Formalization Notes

In Remark 2.3 (`main.tex:319, 323`), the cocontent weight per hook is written as
`coc(hand(□)) - coc(foot(□)) - 1`, which evaluates to `a(□) - ℓ(□) - 1` rather than
`ℓ(□) - a(□) - 1`. On `λ = (2)` at `□ = (0, 0)`, `coc(hand) - coc(foot) - 1 = 0` whereas
`ℓ - a - 1 = -2` (`remark23_cocontent_counterexample`); swapping hand and foot gives
`coc(foot(□)) - coc(hand(□)) - 1 = ℓ(□) - a(□) - 1` (`cellCocontent_intFoot_sub_intHand_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2603_29435

private theorem intHand_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    intHand μ c = (c.1, μ.rowLen c.1 - 1) := rfl

private theorem intFoot_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    intFoot μ c = (μ.colLen c.2 - 1, c.2) := rfl

private theorem hgInsertMeas_eq (μ : YoungDiagram) (c p : ℕ × ℕ) :
    hgInsertMeas μ c p = (μ.colLen c.2 - p.1) + p.2 := rfl

private theorem hgPeelMeas_eq (μ : YoungDiagram) (p : ℕ × ℕ) :
    hgPeelMeas μ p = p.1 + (μ.rowLen 0 - p.2) := rfl

private theorem hgPeelPath_eq {μ : YoungDiagram} (m : ReversePlanePartition μ) (hm : m ≠ ⊥) :
    hgPeelPath m hm =
      hgPeelWalk m (μ.colLen (hgStartCol m hm) - 1) (hgStartCol m hm) (hgStartCell_mem m hm) := rfl

private theorem hookContentMonomial_eq (R : Type*) [CommRing R] (μ : YoungDiagram) (c : ℕ × ℕ) :
    hookContentMonomial R μ c =
      MvPowerSeries.monomial (contentExpOfFinset (boxHook μ c)) (1 : R) := rfl

private theorem hookContentFactor_eq (R : Type*) [CommRing R] (μ : YoungDiagram) (c : ℕ × ℕ) :
    hookContentFactor R μ c = (1 - hookContentMonomial R μ c).invOfUnit 1 := rfl

private theorem refinedHookFactor_eq (R : Type*) [CommRing R] (a ℓ : ℕ) :
    refinedHookFactor R a ℓ = (1 - refinedHookMonomial R a ℓ).invOfUnit 1 := rfl

private theorem unrefinedHookFactor_def' (R : Type*) [CommRing R] (h : ℕ) (hh : 0 < h) :
    unrefinedHookFactor R h hh = (1 - (PowerSeries.X : PowerSeries R) ^ h).invOfUnit 1 := rfl

private theorem unrefinedHookFactor_eq (R : Type*) [CommRing R] (h : ℕ) (hh : 0 < h) :
    unrefinedHookFactor R h hh =
      (1 - MvPowerSeries.monomial (Finsupp.single () h) (1 : R)).invOfUnit 1 := by
  rw [unrefinedHookFactor_def', PowerSeries.X_pow_eq]; rfl

/-! ### Exact inversion between `hgPeelStep` and `hgInsertStep` -/

private def HGInsertInv {μ : YoungDiagram} (c : μ.cells) (m : ReversePlanePartition μ) : Prop :=
  (∀ i j, j < c.1.2 → m.entry i j = 0) ∧
    (∀ hm : m ≠ ⊥, c.1.2 < hgStartCol m hm ∨
      (hgStartCol m hm = c.1.2 ∧ (hgPeelStep m hm).1.1.1 ≤ c.1.1))

private theorem hgInsertInv_bot {μ : YoungDiagram} (c : μ.cells) :
    HGInsertInv c (⊥ : ReversePlanePartition μ) := ⟨fun _ _ _ ↦ rfl, fun h ↦ absurd rfl h⟩

private theorem hgInsertInv_of_order {μ : YoungDiagram} {c₁ c₂ : μ.cells}
    {m : ReversePlanePartition μ} (hinv : HGInsertInv c₁ m)
    (hord : c₂.1.2 < c₁.1.2 ∨ (c₁.1.2 = c₂.1.2 ∧ c₁.1.1 < c₂.1.1)) :
    HGInsertInv c₂ m := by
  rcases hord with hlt | ⟨heq, hlt⟩
  · refine ⟨fun i j hj ↦ hinv.1 i j (by omega), fun hm ↦ Or.inl ?_⟩
    rcases hinv.2 hm with h1 | ⟨h1, _⟩ <;> omega
  · refine ⟨fun i j hj ↦ hinv.1 i j (heq ▸ hj), fun hm ↦ ?_⟩
    rcases hinv.2 hm with h1 | ⟨h1, h2⟩
    · exact Or.inl (heq ▸ h1)
    · exact Or.inr ⟨h1.trans heq, by omega⟩

private theorem hgInsertWalk_step_or_stop {μ : YoungDiagram} (c : ℕ × ℕ)
    (m : ReversePlanePartition μ) (i₀ j₀ : ℕ) (hij₀ : (i₀, j₀) ∈ μ) (hj₀ : c.2 ≤ j₀)
    (hi₀ : i₀ < μ.colLen c.2) {x y : ℕ}
    (hxy : (x, y) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) :
    (x = μ.colLen c.2 - 1 ∧ y = c.2) ∨
      ((x + 1, y) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀ ∧
        (y = c.2 ∨ ((x + 1, y) ∈ μ ∧ m.entry (x + 1) y = m.entry x y))) ∨
      ((x, y - 1) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀ ∧
        0 < y ∧ ¬ (y = c.2 ∨ ((x + 1, y) ∈ μ ∧ m.entry (x + 1) y = m.entry x y))) := by
  rcases hgIterWalk_step_or_end (hgInsertNext μ c m) (fun p ↦ c.2 ≤ p.2 ∧ p.1 < μ.colLen c.2)
    (hgInsertMeas μ c) (fun _ _ hp hpq ↦ (hgInsertNext_inv hp hpq).1)
    (fun _ _ hp hpq ↦ (hgInsertNext_inv hp hpq).2) (hgInsertMeas μ c (i₀, j₀)) (i₀, j₀)
    ⟨hj₀, hi₀⟩ le_rfl hxy with ⟨hlast, _⟩ | ⟨q, hq, hq_mem⟩
  · left
    have hgl := hgInsertWalk_getLast c m i₀ j₀ hij₀ hj₀ hi₀
    change (hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀).getLast _ = _ at hgl
    exact Prod.mk.inj (hlast.trans hgl)
  · right; rw [hgInsertNext_def] at hq; split_ifs at hq with hstop hdown
    · left; exact ⟨(Option.some.inj hq) ▸ hq_mem, hdown⟩
    · right
      have hy_pos : 0 < y := by
        have := (mem_bounds_of_mem_hgInsertWalk hxy).2.2.1
        by_contra hle; exact hdown (Or.inl (by omega))
      exact ⟨(Option.some.inj hq) ▸ hq_mem, hy_pos, hdown⟩

private theorem hgInsertWalk_mono_idx {μ : YoungDiagram} {c : ℕ × ℕ}
    {m : ReversePlanePartition μ} {i₀ j₀ : ℕ} {hij₀ : (i₀, j₀) ∈ μ} {hj₀ : c.2 ≤ j₀}
    {hi₀ : i₀ < μ.colLen c.2} {a b : ℕ}
    (hb : b < (hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀).length) (hab : a ≤ b) :
    (hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀)[a].1 ≤ (hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀)[b].1 ∧
      (hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀)[b].2 ≤ (hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀)[a].2 :=
  hgIterWalk_getElem_trans (hgInsertNext μ c m) (fun p ↦ c.2 ≤ p.2 ∧ p.1 < μ.colLen c.2)
    (hgInsertMeas μ c) (fun _ _ hp hpq ↦ (hgInsertNext_inv hp hpq).1)
    (fun _ _ hp hpq ↦ (hgInsertNext_inv hp hpq).2) (fun p q ↦ p.1 ≤ q.1 ∧ q.2 ≤ p.2)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun p q hpq ↦ by
      rw [hgInsertNext_def] at hpq; split_ifs at hpq <;>
        (have hq := Option.some.inj hpq; subst hq; exact ⟨by omega, by omega⟩))
    (hgInsertMeas μ c (i₀, j₀)) (i₀, j₀) ⟨hj₀, hi₀⟩ le_rfl a b hb hab

private theorem hgInsertWalk_pred_col {μ : YoungDiagram} (c : ℕ × ℕ)
    (m : ReversePlanePartition μ) (i₀ j₀ : ℕ) (hij₀ : (i₀, j₀) ∈ μ) (hj₀ : c.2 ≤ j₀)
    (hi₀ : i₀ < μ.colLen c.2) {a v : ℕ}
    (hav : (a, v) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) (hv : v < j₀) :
    ∃ a' ≤ a, (a', v + 1) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀ ∧
      ((a' + 1, v + 1) ∉ μ ∨ m.entry a' (v + 1) < m.entry (a' + 1) (v + 1)) := by
  suffices h : ∀ n p₁ p₂, (hp : (p₁, p₂) ∈ μ) → c.2 ≤ p₂ → p₁ < μ.colLen c.2 →
      hgInsertMeas μ c (p₁, p₂) ≤ n → v < p₂ →
      (a, v) ∈ hgIterWalk (hgInsertNext μ c m) (p₁, p₂) n →
      ∃ a' ≤ a, (a', v + 1) ∈ hgIterWalk (hgInsertNext μ c m) (p₁, p₂) n ∧
        ((a' + 1, v + 1) ∉ μ ∨ m.entry a' (v + 1) < m.entry (a' + 1) (v + 1)) from
    h (hgInsertMeas μ c (i₀, j₀)) i₀ j₀ hij₀ hj₀ hi₀ le_rfl hv hav
  intro n; induction n with
  | zero =>
    intro p₁ p₂ _ _ _ _ hv' hm0; simp only [hgIterWalk_zero, List.mem_singleton] at hm0
    have := Prod.mk.inj hm0; omega
  | succ n ih =>
    intro p₁ p₂ hp hcp hpc hmn hv' hm'; simp only [hgIterWalk_succ] at hm' ⊢
    rcases hnp : hgInsertNext μ c m (p₁, p₂) with _ | q <;> simp only [hnp] at hm' ⊢
    · simp only [List.mem_singleton] at hm'
      have := Prod.mk.inj hm'; omega
    · rw [List.mem_cons] at hm'
      rcases hm' with h1 | hm'
      · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; omega
      · have hinv := hgInsertNext_inv (p := (p₁, p₂)) ⟨hcp, hpc⟩ hnp
        rw [hgInsertNext_def] at hnp; split_ifs at hnp with hstop hdown
        · have hq := Option.some.inj hnp; subst hq
          have hmem' : (p₁ + 1, p₂) ∈ μ := by
            rcases hdown with hcol | ⟨hm'', _⟩
            · dsimp only at hcol; rw [hcol]; exact YoungDiagram.mem_iff_lt_colLen.mpr hinv.1.2
            · exact hm''
          have hmn' : hgInsertMeas μ c (p₁ + 1, p₂) ≤ n := by
            dsimp only at hinv; have := hinv.2; omega
          obtain ⟨a', ha', hm1, hlt⟩ := ih (p₁ + 1) p₂ hmem' hinv.1.1 hinv.1.2 hmn' hv' hm'
          exact ⟨a', ha', List.mem_cons_of_mem _ hm1, hlt⟩
        · have hq := Option.some.inj hnp; subst hq
          have hlt_j : c.2 < p₂ := by by_contra hle; exact hdown (Or.inl (by omega))
          have hmem' : (p₁, p₂ - 1) ∈ μ := mem_left_pred hp (by omega)
          have hmn' : hgInsertMeas μ c (p₁, p₂ - 1) ≤ n := by
            dsimp only at hinv; have := hinv.2; omega
          rcases eq_or_lt_of_le (by omega : v + 1 ≤ p₂) with rfl | hlt_v
          · have hle_a := hgIterWalk_induct (hgInsertNext μ c m) (fun p ↦ p₁ ≤ p.1)
              (fun p q' h1 h2 ↦ by
                rw [hgInsertNext_def] at h2; split_ifs at h2 <;>
                  (have hq' := Option.some.inj h2; subst hq'; omega))
              n (p₁, v) le_rfl (a, v) hm'
            refine ⟨p₁, hle_a, List.mem_cons_self, ?_⟩
            by_cases hb : (p₁ + 1, v + 1) ∈ μ
            · right; have hne : m.entry (p₁ + 1) (v + 1) ≠ m.entry p₁ (v + 1) :=
                fun heq ↦ hdown (Or.inr ⟨hb, heq⟩)
              have hle := m.monotone_mem hp hb ⟨Nat.le_succ p₁, le_rfl⟩
              dsimp only at hle; omega
            · exact Or.inl hb
          · obtain ⟨a', ha', hm1, hlt⟩ :=
              ih p₁ (p₂ - 1) hmem' hinv.1.1 hinv.1.2 hmn' (by omega) hm'
            exact ⟨a', ha', List.mem_cons_of_mem _ hm1, hlt⟩

private theorem hgInsertInv_barrier {μ : YoungDiagram} {c : μ.cells}
    {m : ReversePlanePartition μ} (hinv : HGInsertInv c m) {r k : ℕ}
    (hr : (r, c.1.2) ∈ hgInsertPath c m) (hrk : r ≤ k) (hk1 : (k + 1, c.1.2) ∈ μ)
    (hlt : m.entry k c.1.2 < m.entry (k + 1) c.1.2) : False := by
  have hm_ne : m ≠ ⊥ := by intro h; subst h; simp at hlt
  have hstart : hgStartCol m hm_ne = c.1.2 ∧ (hgPeelStep m hm_ne).1.1.1 ≤ c.1.1 := by
    rcases hinv.2 hm_ne with hgt | h
    · have hz := entry_eq_zero_of_lt_hgStartCol m hm_ne (i := k + 1) hgt; omega
    · exact h
  have hrow := YoungDiagram.mem_iff_lt_rowLen.mp c.2
  have hhand : (c.1.1, μ.rowLen c.1.1 - 1) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    have hlt1 : 0 < μ.rowLen c.1.1 := lt_of_le_of_lt (Nat.zero_le _) hrow
    omega
  have hi_col := YoungDiagram.mem_iff_lt_colLen.mp c.2
  have hr_ge : c.1.1 ≤ r := (mem_bounds_of_mem_hgInsertWalk hr).2.1
  have hc_lt_row : c.1.2 ≤ μ.rowLen c.1.1 - 1 := by
    change c.1.2 < μ.rowLen c.1.1 at hrow; omega
  have hP_below : ∀ n p, p ∈ μ → hgPeelMeas μ p ≤ n →
      c.1.2 ≤ p.2 → p.2 ≤ μ.rowLen c.1.1 - 1 →
      (if p.2 = c.1.2 then k < p.1 else
        ∃ a', c.1.1 ≤ a' ∧ a' ≤ r ∧ a' < p.1 ∧ (a', p.2) ∈ hgInsertPath c m ∧
          ((a' + 1, p.2) ∉ μ ∨ m.entry a' p.2 < m.entry (a' + 1) p.2)) →
      c.1.1 < ((hgIterWalk (hgPeelNext μ m) p n).getLast (hgIterWalk_ne_nil _ _ _)).1 := by
    intro n; induction n with
    | zero =>
      intro p _ _ _ _ hstep; simp only [hgIterWalk_zero, List.getLast_singleton]
      by_cases hv : p.2 = c.1.2
      · rw [ite_eq_left hv] at hstep; omega
      · rw [ite_eq_right hv] at hstep; rcases hstep with ⟨a', ha1, _, ha3, _⟩; omega
    | succ n ih =>
      intro p hp hmn hj_lo hj_hi hstep
      rcases hnp : hgPeelNext μ m p with _ | q <;> simp only [hgIterWalk_succ, hnp]
      · simp only [List.getLast_singleton]
        by_cases hv : p.2 = c.1.2
        · rw [ite_eq_left hv] at hstep; omega
        · rw [ite_eq_right hv] at hstep; rcases hstep with ⟨a', ha1, _, ha3, _⟩; omega
      · rw [List.getLast_cons (hgIterWalk_ne_nil _ _ _)]
        have hmq : hgPeelMeas μ q ≤ n := by have := hgPeelMeas_lt hnp; omega
        have hq_mem := hgPeelNext_mem hp hnp
        rw [hgPeelNext_def] at hnp; split_ifs at hnp with hup hr_m
        · have h1 := Option.some.inj hnp; subst h1
          refine ih (p.1 - 1, p.2) hq_mem hmq hj_lo hj_hi ?_
          dsimp only; by_cases hv : p.2 = c.1.2
          · rw [ite_eq_left hv] at hstep ⊢
            by_contra hle; have hu_eq : p.1 - 1 = k := by omega
            have : m.entry k c.1.2 = m.entry (k + 1) c.1.2 := by
              have := hup.2; rw [hv, hu_eq] at this; convert this using 2; omega
            omega
          · rw [ite_eq_right hv] at hstep ⊢
            rcases hstep with ⟨a', ha1, ha2, ha3, ha4, hnot | hlt_y⟩
            · exact absurd (μ.up_left_mem ha3 le_rfl hp) hnot
            · have hu_gt : a' < p.1 - 1 := by
                by_contra hle; have hu_eq : p.1 - 1 = a' := by omega
                have : m.entry a' p.2 = m.entry (a' + 1) p.2 := by
                  have := hup.2; rw [hu_eq] at this; convert this using 2; omega
                omega
              exact ⟨a', ha1, ha2, hu_gt, ha4, Or.inr hlt_y⟩
        · have h1 := Option.some.inj hnp; subst h1
          have hu_ge : c.1.1 < p.1 := by
            by_cases hv : p.2 = c.1.2
            · rw [ite_eq_left hv] at hstep; omega
            · rw [ite_eq_right hv] at hstep; rcases hstep with ⟨a', ha1, _, ha3, _⟩; omega
          have hv1_hi : p.2 + 1 ≤ μ.rowLen c.1.1 - 1 := by
            have := YoungDiagram.mem_iff_lt_rowLen.mp hr_m
            have := μ.rowLen_anti c.1.1 p.1 hu_ge.le; omega
          refine ih (p.1, p.2 + 1) hq_mem hmq (by dsimp only; omega) hv1_hi ?_
          dsimp only; rw [ite_eq_right (by omega : p.2 + 1 ≠ c.1.2)]
          rcases eq_or_lt_of_le hj_lo with hp_col | hv_gt
          · rw [ite_eq_left hp_col.symm] at hstep
            obtain ⟨a', ha', hmem', hlt'⟩ := hgInsertWalk_pred_col c.1 m c.1.1 (μ.rowLen c.1.1 - 1)
              hhand (by omega) hi_col hr (by omega)
            have ha_lo := (mem_bounds_of_mem_hgInsertWalk hmem').2.1
            have hmem2 : (a', p.2 + 1) ∈ hgInsertPath c m := by
              rw [hgInsertPath_def, ← hp_col]; exact hmem'
            have hlt'' : (a' + 1, p.2 + 1) ∉ μ ∨
                m.entry a' (p.2 + 1) < m.entry (a' + 1) (p.2 + 1) := by
              rw [← hp_col]; exact hlt'
            exact ⟨a', ha_lo, ha', by omega, hmem2, hlt''⟩
          · rw [ite_eq_right (by omega : p.2 ≠ c.1.2)] at hstep
            rcases hstep with ⟨a_v, _, hav2, hav3, hav4, _⟩
            obtain ⟨a', ha', hmem', hlt'⟩ := hgInsertWalk_pred_col c.1 m c.1.1 (μ.rowLen c.1.1 - 1)
              hhand (by omega) hi_col hav4 (by omega)
            have ha_lo := (mem_bounds_of_mem_hgInsertWalk hmem').2.1
            exact ⟨a', ha_lo, le_trans ha' hav2, by omega, hmem', hlt'⟩
  have hhend : c.1.1 < (hgPeelStep m hm_ne).1.1.1 := by
    refine hP_below (hgPeelMeas μ (μ.colLen (hgStartCol m hm_ne) - 1, hgStartCol m hm_ne))
      _ (hgStartCell_mem m hm_ne) le_rfl (by omega) (by omega) ?_
    rw [ite_eq_left hstart.1, hstart.1]
    have := YoungDiagram.mem_iff_lt_colLen.mp hk1; omega
  omega

private theorem hgInsertWalk_col_const_above {μ : YoungDiagram} {c : ℕ × ℕ}
    {m : ReversePlanePartition μ} {i₀ j₀ : ℕ} {hij₀ : (i₀, j₀) ∈ μ} {hj₀ : c.2 ≤ j₀}
    {hi₀ : i₀ < μ.colLen c.2} {i j : ℕ} (hj_gt : c.2 < j)
    (hmem : (i, j) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) :
    ∃ r ≤ i, (r, j) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀ ∧
      (r = i₀ ∧ j = j₀ ∨ (r, j + 1) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) ∧
      m.entry r j = m.entry i j := by
  suffices h : ∀ n a b, (hab : (a, b) ∈ μ) → c.2 ≤ b → a < μ.colLen c.2 →
      hgInsertMeas μ c (a, b) ≤ n →
      (i, j) ∈ hgIterWalk (hgInsertNext μ c m) (a, b) n →
      ∃ r ≤ i, (r, j) ∈ hgIterWalk (hgInsertNext μ c m) (a, b) n ∧
        (r = a ∧ j = b ∨ (r, j + 1) ∈ hgIterWalk (hgInsertNext μ c m) (a, b) n) ∧
        m.entry r j = m.entry i j from
    h (hgInsertMeas μ c (i₀, j₀)) i₀ j₀ hij₀ hj₀ hi₀ le_rfl hmem
  intro n; induction n with
  | zero =>
    intro a b _ _ _ _ hm0; simp only [hgIterWalk_zero, List.mem_singleton] at hm0
    rcases Prod.mk.inj hm0 with ⟨rfl, rfl⟩
    exact ⟨i, le_rfl, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
  | succ n ih =>
    intro a b hab hcb hac hmn hm'; simp only [hgIterWalk_succ] at hm' ⊢
    rcases hnp : hgInsertNext μ c m (a, b) with _ | q <;> simp only [hnp] at hm' ⊢
    · simp only [List.mem_singleton] at hm'; rcases Prod.mk.inj hm' with ⟨rfl, rfl⟩
      exact ⟨i, le_rfl, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · rw [List.mem_cons] at hm'; rcases hm' with h1 | hm'
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact ⟨i, le_rfl, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · have hinv := hgInsertNext_inv (p := (a, b)) ⟨hcb, hac⟩ hnp
        rw [hgInsertNext_def] at hnp; split_ifs at hnp with hstop hdown
        · have hq := Option.some.inj hnp; subst hq
          have hmem' : (a + 1, b) ∈ μ := by
            rcases hdown with hcol | ⟨hm'', _⟩
            · dsimp only at hcol; rw [hcol]; exact YoungDiagram.mem_iff_lt_colLen.mpr hinv.1.2
            · exact hm''
          have hmn' : hgInsertMeas μ c (a + 1, b) ≤ n := by
            dsimp only at hinv; have := hinv.2; omega
          obtain ⟨r, hri, hrm, hsrc, heq⟩ := ih (a + 1) b hmem' hinv.1.1 hinv.1.2 hmn' hm'
          rcases hsrc with ⟨rfl, rfl⟩ | hright
          · have heq_a : m.entry (a + 1) j = m.entry a j := by
              rcases hdown with hcol | ⟨_, heq'⟩ <;> [omega; exact heq']
            exact ⟨a, by omega, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩, heq_a.symm.trans heq⟩
          · exact ⟨r, hri, List.mem_cons_of_mem _ hrm,
              Or.inr (List.mem_cons_of_mem _ hright), heq⟩
        · have hq := Option.some.inj hnp; subst hq
          have hlt_b : c.2 < b := by by_contra hle; exact hdown (Or.inl (by omega))
          have hmem' : (a, b - 1) ∈ μ := mem_left_pred hab (by omega)
          have hmn' : hgInsertMeas μ c (a, b - 1) ≤ n := by
            dsimp only at hinv; have := hinv.2; omega
          obtain ⟨r, hri, hrm, hsrc, heq⟩ := ih a (b - 1) hmem' hinv.1.1 hinv.1.2 hmn' hm'
          rcases hsrc with ⟨rfl, hcol⟩ | hright
          · have hb_eq : j + 1 = b := by omega
            exact ⟨r, hri, List.mem_cons_of_mem _ hrm,
              Or.inr (by rw [hb_eq]; exact List.mem_cons_self), heq⟩
          · exact ⟨r, hri, List.mem_cons_of_mem _ hrm,
              Or.inr (List.mem_cons_of_mem _ hright), heq⟩

private theorem hgInsertWalk_split_left {μ : YoungDiagram} {c : ℕ × ℕ}
    {m : ReversePlanePartition μ} {i₀ j₀ : ℕ} {hij₀ : (i₀, j₀) ∈ μ} {hj₀ : c.2 ≤ j₀}
    {hi₀ : i₀ < μ.colLen c.2} {x y : ℕ}
    (hxy : (x, y) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀)
    (hleft : (x, y - 1) ∈ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) (hy : 0 < y) :
    (∀ u, x < u → (u, y) ∉ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) ∧
      (∀ u, u < x → (u, y - 1) ∉ hgInsertWalk c m i₀ j₀ hij₀ hj₀ hi₀) := by
  rw [List.mem_iff_getElem] at hxy hleft
  obtain ⟨a, ha, ha_eq⟩ := hxy; obtain ⟨b, hb, hb_eq⟩ := hleft
  have hab : a < b := by
    by_contra hle; have := (hgInsertWalk_mono_idx ha (by omega : b ≤ a)).2
    rw [ha_eq, hb_eq] at this; omega
  refine ⟨fun u hxu hu ↦ ?_, fun u hux hu ↦ ?_⟩
  · rw [List.mem_iff_getElem] at hu; obtain ⟨d, hd, hd_eq⟩ := hu
    have hdb : d < b := by
      by_contra hle; have := (hgInsertWalk_mono_idx hd (by omega : b ≤ d)).2
      rw [hb_eq, hd_eq] at this; omega
    have hda : a < d := by
      by_contra hle; have := (hgInsertWalk_mono_idx ha (by omega : d ≤ a)).1
      rw [ha_eq, hd_eq] at this; omega
    have := (hgInsertWalk_mono_idx hb hdb.le).1; rw [hb_eq, hd_eq] at this; omega
  · rw [List.mem_iff_getElem] at hu; obtain ⟨d, hd, hd_eq⟩ := hu
    have hdb : d < b := by
      by_contra hle; have := (hgInsertWalk_mono_idx hd (by omega : b ≤ d)).1
      rw [hb_eq, hd_eq] at this; omega
    have had : a < d := by
      by_contra hle; have := (hgInsertWalk_mono_idx ha (by omega : d ≤ a)).2
      rw [ha_eq, hd_eq] at this; omega
    have := (hgInsertWalk_mono_idx hd had.le).1; rw [ha_eq, hd_eq] at this; omega

private theorem hgInsertTable_monotone_of_inv {μ : YoungDiagram} {c : μ.cells}
    {m : ReversePlanePartition μ} (hinv : HGInsertInv c m) :
    ∀ c₁ c₂, c₁ ∈ μ → c₂ ∈ μ → c₁ ≤ c₂ →
      hgInsertTable c m c₁.1 c₁.2 ≤ hgInsertTable c m c₂.1 c₂.2 := by
  intro c₁ c₂ _ hc₂ hle; refine monotone_mem_of_adjacent (hgInsertTable c m) ?_ ?_ hc₂ hle
  · intro i j hij hij1
    by_cases h1 : (i, j + 1) ∈ hgInsertPath c m
    · simp only [hgInsertTable_apply, h1, ↓reduceIte]
      have hle_m := m.monotone_mem hij hij1 ⟨le_rfl, Nat.le_succ j⟩; dsimp only at hle_m
      split_ifs <;> omega
    · by_cases h0 : (i, j) ∈ hgInsertPath c m
      · simp only [hgInsertTable_apply, h0, h1, ↓reduceIte, add_zero]
        have hlt_m : m.entry i j < m.entry i (j + 1) := by
          have hle_m := m.monotone_mem hij hij1 ⟨le_rfl, Nat.le_succ j⟩; dsimp only at hle_m
          refine lt_of_le_of_ne hle_m fun heq ↦ ?_
          rw [hgInsertPath_def] at h0 h1
          have hrow := YoungDiagram.mem_iff_lt_rowLen.mp c.2
          have hhand : (c.1.1, μ.rowLen c.1.1 - 1) ∈ μ := by
            rw [YoungDiagram.mem_iff_lt_rowLen]
            have hlt1 : 0 < μ.rowLen c.1.1 := lt_of_le_of_lt (Nat.zero_le _) hrow
            omega
          have hb0 := (mem_bounds_of_mem_hgInsertWalk h0).2
          have hj_hi : j + 1 ≤ μ.rowLen c.1.1 - 1 := by
            have := YoungDiagram.mem_iff_lt_rowLen.mp hij1
            have := μ.rowLen_anti c.1.1 i hb0.1; omega
          rcases eq_or_lt_of_le hb0.2.1 with hj_eq | hj_gt
          · obtain ⟨r, hri, hr_mem, hnot_or_lt⟩ := hgInsertWalk_pred_col c.1 m c.1.1
              (μ.rowLen c.1.1 - 1) hhand (by change c.1.2 < μ.rowLen c.1.1 at hrow; omega)
              (YoungDiagram.mem_iff_lt_colLen.mp c.2) h0 (by omega)
            have hr_lt : r < i := by
              rcases eq_or_lt_of_le hri with rfl | hlt_r <;> [exact absurd hr_mem h1; exact hlt_r]
            have hr_lt_m : m.entry r (j + 1) < m.entry (r + 1) (j + 1) := by
              rcases hnot_or_lt with hnot_r | hlt_r
              · exact absurd (μ.up_left_mem (by omega) le_rfl hij1) hnot_r
              · exact hlt_r
            have hm_ri : m.entry r j < m.entry i j := by
              have h1' := m.monotone_mem
                (μ.up_left_mem (i1 := r) (by omega) le_rfl hij)
                (mem_bounds_of_mem_hgInsertWalk hr_mem).1 ⟨le_rfl, Nat.le_succ j⟩
              have h2' := m.monotone_mem
                (μ.up_left_mem (i1 := r + 1) (by omega) le_rfl hij1) hij1
                ⟨by omega, le_rfl⟩
              dsimp only at h1' h2'; rw [heq]; omega
            have hex_k : ∃ k, r ≤ k ∧ k < i ∧ m.entry k j < m.entry (k + 1) j := by
              by_contra hno; push Not at hno
              have : ∀ t, r + t ≤ i → m.entry (r + t) j ≤ m.entry r j := by
                intro t ht; induction t with
                | zero => simp
                | succ t iht =>
                  have := iht (by omega)
                  have hk := hno (r + t) (by omega) (by omega)
                  rw [← Nat.add_assoc r t 1]; omega
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr_lt.le
              have := this t ht.symm.le; rw [← ht] at this; omega
            obtain ⟨k, hrk, _, hk_lt⟩ := hex_k
            have hr_left : (r, c.1.2) ∈ hgInsertPath c m := by
              rcases hgInsertWalk_step_or_stop c.1 m c.1.1 (μ.rowLen c.1.1 - 1) hhand
                (by change c.1.2 < μ.rowLen c.1.1 at hrow; omega)
                (YoungDiagram.mem_iff_lt_colLen.mp c.2) hr_mem with
                ⟨_, heq'⟩ | ⟨_, hdc⟩ | ⟨hl, _, _⟩
              · omega
              · rcases hdc with heq' | ⟨_, heq'⟩ <;> omega
              · rw [hj_eq]; exact hl
            exact hgInsertInv_barrier hinv hr_left hrk
              (hj_eq ▸ μ.up_left_mem (by omega) le_rfl hij) (by rw [hj_eq]; exact hk_lt)
          · obtain ⟨r, hri, hr_mem, hsrc, heq_r⟩ := hgInsertWalk_col_const_above hj_gt h0
            rcases hsrc with ⟨rfl, rfl⟩ | hright
            · have := YoungDiagram.mem_iff_lt_rowLen.mp hij1; omega
            · have hr_lt : r < i := by
                rcases eq_or_lt_of_le hri with rfl | hlt_r <;> [exact absurd hright h1; exact hlt_r]
              have hno_d := (hgInsertWalk_split_left hright hr_mem (Nat.succ_pos j)).1 (r + 1)
                (Nat.lt_succ_self r)
              rcases hgInsertWalk_step_or_stop c.1 m c.1.1 (μ.rowLen c.1.1 - 1) hhand (by omega)
                (YoungDiagram.mem_iff_lt_colLen.mp c.2) hright with
                ⟨_, heq'⟩ | ⟨hd, _⟩ | ⟨_, _, hnd⟩
              · omega
              · exact absurd hd hno_d
              · have hr1_mem : (r + 1, j + 1) ∈ μ := μ.up_left_mem (by omega) le_rfl hij1
                have hne : m.entry (r + 1) (j + 1) ≠ m.entry r (j + 1) :=
                  fun heq' ↦ hnd (Or.inr ⟨hr1_mem, heq'⟩)
                have hle1 := m.monotone_mem (mem_bounds_of_mem_hgInsertWalk hr_mem).1
                  (mem_bounds_of_mem_hgInsertWalk hright).1 ⟨le_rfl, Nat.le_succ j⟩
                have hle2 := m.monotone_mem (mem_bounds_of_mem_hgInsertWalk hright).1 hr1_mem
                  ⟨Nat.le_succ r, le_rfl⟩
                have hle3 := m.monotone_mem hr1_mem hij1 ⟨by omega, le_rfl⟩
                dsimp only at hle1 hle2 hle3 heq_r; omega
        omega
      · simp only [hgInsertTable_apply, h0, h1, ↓reduceIte, add_zero]
        exact m.monotone_mem hij hij1 ⟨le_rfl, Nat.le_succ j⟩
  · intro i j hij hi1j
    by_cases h1 : (i + 1, j) ∈ hgInsertPath c m
    · simp only [hgInsertTable_apply, h1, ↓reduceIte]
      have hle_m := m.monotone_mem hij hi1j ⟨Nat.le_succ i, le_rfl⟩; dsimp only at hle_m
      split_ifs <;> omega
    · by_cases h0 : (i, j) ∈ hgInsertPath c m
      · simp only [hgInsertTable_apply, h0, h1, ↓reduceIte, add_zero]
        have hlt_m : m.entry i j < m.entry (i + 1) j := by
          rw [hgInsertPath_def] at h0 h1
          have hrow : c.1.2 < μ.rowLen c.1.1 := YoungDiagram.mem_iff_lt_rowLen.mp c.2
          have hrow_pos : 0 < μ.rowLen c.1.1 := lt_of_le_of_lt (Nat.zero_le _) hrow
          have hhand : (c.1.1, μ.rowLen c.1.1 - 1) ∈ μ := by
            rw [YoungDiagram.mem_iff_lt_rowLen]; omega
          have hrow_le : c.1.2 ≤ μ.rowLen c.1.1 - 1 := by omega
          have hi_col' : c.1.1 < μ.colLen c.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c.2
          rcases hgInsertWalk_step_or_stop c.1 m c.1.1 (μ.rowLen c.1.1 - 1) hhand hrow_le
            hi_col' h0 with ⟨hi_end, _⟩ | ⟨hd, _⟩ | ⟨_, _, hnd⟩
          · have : i + 1 < μ.colLen c.1.2 :=
              (YoungDiagram.mem_iff_lt_colLen.mp hi1j).trans_le
                (μ.colLen_anti c.1.2 j (mem_bounds_of_mem_hgInsertWalk h0).2.2.1)
            omega
          · exact absurd hd h1
          · have hne : m.entry (i + 1) j ≠ m.entry i j := fun heq ↦ hnd (Or.inr ⟨hi1j, heq⟩)
            have hle_m := m.monotone_mem hij hi1j ⟨Nat.le_succ i, le_rfl⟩
            dsimp only at hle_m; omega
        omega
      · simp only [hgInsertTable_apply, h0, h1, ↓reduceIte, add_zero]
        exact m.monotone_mem hij hi1j ⟨Nat.le_succ i, le_rfl⟩

private theorem hgPeelStep_hgInsertStep_of_inv {μ : YoungDiagram} (c : μ.cells)
    (m : ReversePlanePartition μ) (hinv : HGInsertInv c m) :
    ∃ hm₁ : hgInsertStep c m ≠ ⊥,
      (hgPeelStep (hgInsertStep c m) hm₁).1 = c ∧
      (hgPeelStep (hgInsertStep c m) hm₁).2 = m ∧
      HGInsertInv c (hgInsertStep c m) := by
  have hm₁_entry : ∀ i j,
      (hgInsertStep c m).entry i j = m.entry i j + if (i, j) ∈ hgInsertPath c m then 1 else 0 :=
    hgInsertStep_eq_of_monotone (hgInsertTable_monotone_of_inv hinv)
  have hfoot_mem := intFoot_mem_hgInsertPath c m
  rw [intFoot_eq] at hfoot_mem
  have hm₁ : hgInsertStep c m ≠ ⊥ := by
    intro h
    have := congrArg (fun x : ReversePlanePartition μ ↦ x.entry (μ.colLen c.1.2 - 1) c.1.2) h
    rw [hm₁_entry, ReversePlanePartition.bot_entry, ite_eq_left hfoot_mem] at this; omega
  have hj₀ : hgStartCol (hgInsertStep c m) hm₁ = c.1.2 := by
    rw [hgStartCol_def, Nat.find_eq_iff]
    have hcol_le : μ.colLen c.1.2 ≤ μ.colLen 0 := μ.colLen_anti 0 c.1.2 (Nat.zero_le _)
    have hcol_c : c.1.1 < μ.colLen c.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c.2
    refine ⟨⟨μ.colLen c.1.2 - 1, Finset.mem_range.mpr (by omega),
      by rw [hm₁_entry, ite_eq_left hfoot_mem]; omega⟩, fun j hj ↦ ?_⟩
    push Not; intro i _
    have hnot_Q : (i, j) ∉ hgInsertPath c m := fun hmem ↦ by
      rw [hgInsertPath_def] at hmem
      have := (mem_bounds_of_mem_hgInsertWalk hmem).2.2.1; omega
    rw [hm₁_entry, hinv.1 i j hj, ite_eq_right hnot_Q]
  have hrow : c.1.2 < μ.rowLen c.1.1 := YoungDiagram.mem_iff_lt_rowLen.mp c.2
  have hrow_pos : 0 < μ.rowLen c.1.1 := lt_of_le_of_lt (Nat.zero_le _) hrow
  have hhand : (c.1.1, μ.rowLen c.1.1 - 1) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen]; omega
  have hrow_le : c.1.2 ≤ μ.rowLen c.1.1 - 1 := by omega
  have hi_col' : c.1.1 < μ.colLen c.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c.2
  set Q := hgInsertPath c m
  have hnone : hgPeelNext μ (hgInsertStep c m) (Q.head (hgInsertPath_ne_nil c m)) = none := by
    have hhead : Q.head (hgInsertPath_ne_nil c m) = (c.1.1, μ.rowLen c.1.1 - 1) :=
      hgInsertWalk_head _ _ _ _ _ _ _
    rw [hhead, hgPeelNext_def]
    have hnot_up : ¬ (0 < c.1.1 ∧
        (hgInsertStep c m).entry (c.1.1 - 1) (μ.rowLen c.1.1 - 1) =
          (hgInsertStep c m).entry c.1.1 (μ.rowLen c.1.1 - 1)) := by
      rintro ⟨hc_pos, heq_u⟩
      have hnot_u : (c.1.1 - 1, μ.rowLen c.1.1 - 1) ∉ Q := fun hm' ↦ by
        dsimp only [Q] at hm'; rw [hgInsertPath_def] at hm'
        have := (mem_bounds_of_mem_hgInsertWalk hm').2.1; omega
      have hhand_mem := intHand_mem_hgInsertPath c m
      rw [intHand_eq] at hhand_mem
      rw [hm₁_entry, hm₁_entry, ite_eq_right hnot_u, ite_eq_left hhand_mem] at heq_u
      have hle_m := m.monotone_mem (mem_up_pred hhand hc_pos) hhand ⟨Nat.sub_le c.1.1 1, le_rfl⟩
      dsimp only at hle_m heq_u
      omega
    have hnot_r : (c.1.1, μ.rowLen c.1.1 - 1 + 1) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    rw [ite_eq_right hnot_up, ite_eq_right hnot_r]
  have hstep : ∀ k (hk : k + 1 < Q.length),
      hgPeelNext μ (hgInsertStep c m) Q[k + 1] = some Q[k] := by
    intro k hk
    set pk := Q[k]'(by omega)
    set pk1 := Q[k + 1]'hk
    have hq := (hgInsertWalk_chain c.1 m c.1.1 (μ.rowLen c.1.1 - 1) hhand hrow_le hi_col').1 k hk
    change hgInsertNext μ c.1 m pk = some pk1 at hq
    have hmem_k : pk ∈ Q := List.getElem_mem (by omega)
    have hmem_k1 : pk1 ∈ Q := List.getElem_mem hk
    change hgPeelNext μ (hgInsertStep c m) pk1 = some pk
    rw [hgInsertNext_def] at hq; split_ifs at hq with hstop hdown
    · have hk1_eq := Option.some.inj hq
      have hmem_k_mu := mem_of_mem_hgInsertPath hmem_k
      have hmem_k1_mu := mem_of_mem_hgInsertPath hmem_k1
      have heq_m : m.entry pk1.1 pk1.2 = m.entry pk.1 pk.2 := by
        rcases hdown with hy_col | ⟨_, heq_m⟩
        · by_contra hne
          have hle_m := m.monotone_mem hmem_k_mu hmem_k1_mu
            ⟨by rw [← hk1_eq]; exact Nat.le_succ _, by rw [← hk1_eq]⟩
          rw [← hk1_eq] at hne hle_m hmem_k1_mu
          dsimp only at hne hle_m
          exact hgInsertInv_barrier hinv (hy_col ▸ hmem_k) le_rfl (hy_col ▸ hmem_k1_mu)
            (by rw [← hy_col]; omega)
        · rw [← hk1_eq]; exact heq_m
      have hup : 0 < pk1.1 ∧
          (hgInsertStep c m).entry (pk1.1 - 1) pk1.2 =
            (hgInsertStep c m).entry pk1.1 pk1.2 := by
        refine ⟨by rw [← hk1_eq]; exact Nat.succ_pos _, ?_⟩
        have hpred1 : pk1.1 - 1 = pk.1 := by rw [← hk1_eq]; dsimp only; omega
        have hpred2 : pk1.2 = pk.2 := by rw [← hk1_eq]
        have hmem_k1' : (pk1.1, pk.2) ∈ Q := by rw [← hpred2]; exact hmem_k1
        have heq_m' : m.entry pk1.1 pk.2 = m.entry pk.1 pk.2 := hpred2 ▸ heq_m
        rw [hm₁_entry, hm₁_entry, hpred1, hpred2,
          ite_eq_left hmem_k, ite_eq_left hmem_k1', heq_m']
      rw [hgPeelNext_def, ite_eq_left hup]
      exact congrArg some (Prod.ext (by rw [← hk1_eq]; dsimp only; omega) (by rw [← hk1_eq]))
    · have hk1_eq := Option.some.inj hq
      have h1 : pk.1 = pk1.1 := (Prod.mk.inj hk1_eq).1
      have h2 : pk.2 - 1 = pk1.2 := (Prod.mk.inj hk1_eq).2
      have hy_pos : 0 < pk.2 := by
        have := (mem_bounds_of_mem_hgInsertWalk hmem_k).2.2.1
        by_contra hle; exact hdown (Or.inl (by omega))
      have hnot_up : ¬ (0 < pk1.1 ∧
          (hgInsertStep c m).entry (pk1.1 - 1) pk1.2 =
            (hgInsertStep c m).entry pk1.1 pk1.2) := by
        rintro ⟨hq1_pos, heq_u⟩
        have hnot_u : (pk1.1 - 1, pk1.2) ∉ Q := by
          have hmk : (pk.1, pk.2) ∈
              hgInsertWalk c.1 m c.1.1 (μ.rowLen c.1.1 - 1) (hgInsertPath_hand_mem c)
                (hgInsertPath_hj c) (YoungDiagram.mem_iff_lt_colLen.mp c.2) := by
            rw [← hgInsertPath_def c m]; exact hmem_k
          have hmk1 : (pk.1, pk.2 - 1) ∈
              hgInsertWalk c.1 m c.1.1 (μ.rowLen c.1.1 - 1) (hgInsertPath_hand_mem c)
                (hgInsertPath_hj c) (YoungDiagram.mem_iff_lt_colLen.mp c.2) := by
            rw [← hgInsertPath_def c m, hk1_eq]; exact hmem_k1
          have hu := (hgInsertWalk_split_left hmk hmk1 hy_pos).2 (pk1.1 - 1) (by omega)
          dsimp only [Q]; rw [hgInsertPath_def c m, ← h2]; exact hu
        rw [hm₁_entry, hm₁_entry, ite_eq_right hnot_u, ite_eq_left hmem_k1] at heq_u
        have hle_m : m.entry (pk1.1 - 1) pk1.2 ≤ m.entry pk1.1 pk1.2 :=
          m.monotone_mem (mem_up_pred (mem_of_mem_hgInsertPath hmem_k1) hq1_pos)
            (mem_of_mem_hgInsertPath hmem_k1) ⟨Nat.sub_le _ 1, le_rfl⟩
        omega
      have hright : (pk1.1, pk1.2 + 1) ∈ μ := by
        have : (pk1.1, pk1.2 + 1) = pk := Prod.ext h1.symm (by omega)
        rw [this]; exact mem_of_mem_hgInsertPath hmem_k
      rw [hgPeelNext_def, ite_eq_right hnot_up, ite_eq_left hright]
      exact congrArg some (Prod.ext h1.symm (by omega))
  have hpeel_path : hgPeelPath (hgInsertStep c m) hm₁ = Q.reverse := by
    rw [hgPeelPath_def, hgPeelWalk_def]
    have hlast_eq : Q.getLast (hgInsertPath_ne_nil c m) = (μ.colLen c.1.2 - 1, c.1.2) :=
      hgInsertWalk_getLast _ _ _ _ _ _ _
    have hwalk := hgIterWalk_eq_reverse_of_chain (hgPeelNext μ (hgInsertStep c m))
      (fun _ ↦ True) (hgPeelMeas μ) (fun _ _ _ ↦ hgPeelMeas_lt) Q (hgInsertPath_ne_nil c m)
      (fun _ _ ↦ trivial) hnone hstep (hgPeelMeas μ (Q.getLast (hgInsertPath_ne_nil c m))) le_rfl
    have hcongr : hgIterWalk (hgPeelNext μ (hgInsertStep c m))
          (μ.colLen (hgStartCol (hgInsertStep c m) hm₁) - 1, hgStartCol (hgInsertStep c m) hm₁)
          (hgPeelMeas μ (μ.colLen (hgStartCol (hgInsertStep c m) hm₁) - 1,
            hgStartCol (hgInsertStep c m) hm₁)) =
        hgIterWalk (hgPeelNext μ (hgInsertStep c m)) (Q.getLast (hgInsertPath_ne_nil c m))
          (hgPeelMeas μ (Q.getLast (hgInsertPath_ne_nil c m))) := by
      congr 1 <;> rw [hj₀, hlast_eq]
    rw [hcongr, hwalk]
  have hpeel_fst : (hgPeelStep (hgInsertStep c m) hm₁).1 = c := by
    ext1; apply Prod.ext
    · have hget : ((hgPeelPath (hgInsertStep c m) hm₁).getLast (hgPeelPath_ne_nil _ hm₁)).1 =
          c.1.1 := by
        simp only [hpeel_path, List.getLast_reverse]
        have hhead : Q.head (hgInsertPath_ne_nil c m) = (c.1.1, μ.rowLen c.1.1 - 1) :=
          hgInsertWalk_head _ _ _ _ _ _ _
        rw [hhead]
      exact hget
    · exact hj₀
  have hpeel_snd : (hgPeelStep (hgInsertStep c m) hm₁).2 = m := by
    apply ReversePlanePartition.ext_of_mem; rintro ⟨i, j⟩ _
    simp only [hgPeelStep_snd_entry, hm₁_entry, hpeel_path, List.mem_reverse]
    split_ifs <;> omega
  refine ⟨hm₁, hpeel_fst, hpeel_snd, ⟨fun i j hj ↦ ?_, fun _ ↦ Or.inr ⟨hj₀, ?_⟩⟩⟩
  · exact entry_eq_zero_of_lt_hgStartCol (hgInsertStep c m) hm₁ (i := i) (hj₀ ▸ hj)
  · rw [hpeel_fst]

private theorem hgInsertWalk_eq_reverse_hgPeelWalk {μ : YoungDiagram}
    (m : ReversePlanePartition μ) (hm : m ≠ ⊥) :
    hgInsertPath (hgPeelStep m hm).1 (hgPeelStep m hm).2 = (hgPeelPath m hm).reverse := by
  set step := hgPeelStep m hm; set c := step.1; set m' := step.2; set P := hgPeelPath m hm
  have hnone : hgInsertNext μ c.1 m' (P.head (hgPeelPath_ne_nil m hm)) = none := by
    have hhead : P.head (hgPeelPath_ne_nil m hm) = (μ.colLen c.1.2 - 1, c.1.2) :=
      hgPeelWalk_head m _ _ _
    rw [hhead, hgInsertNext_def, ite_eq_left ⟨rfl, rfl⟩]
  have hstep : ∀ k (hk : k + 1 < P.length), hgInsertNext μ c.1 m' P[k + 1] = some P[k] := by
    intro k hk
    have hp := (hgIterWalk_chain (hgPeelNext μ m) (fun _ ↦ True) (hgPeelMeas μ)
      (fun _ _ _ _ ↦ trivial) (fun _ _ _ ↦ hgPeelMeas_lt)
      (hgPeelMeas μ (μ.colLen (hgStartCol m hm) - 1, hgStartCol m hm)) _ trivial le_rfl).1 k hk
    change hgPeelNext μ m P[k] = some P[k + 1] at hp
    have hmem_k : P[k] ∈ P := List.getElem_mem (by omega)
    have hmem_k1 : P[k + 1] ∈ P := List.getElem_mem hk
    have hne_stop : ¬ (P[k + 1].1 = μ.colLen c.1.2 - 1 ∧ P[k + 1].2 = c.1.2) := by
      intro ⟨h1, h2⟩
      have heq_p : P[k + 1] = P[0] := by
        have h0 : P[0] = (μ.colLen c.1.2 - 1, c.1.2) := by
          rw [← List.head_eq_getElem (hgPeelPath_ne_nil m hm)]; exact hgPeelWalk_head m _ _ _
        rw [h0]; exact Prod.ext h1 h2
      have := (hgPeelPath_nodup m hm).getElem_inj_iff.mp heq_p; omega
    rw [hgPeelNext_def] at hp; split_ifs at hp with hup hr
    · have hk1_eq := Option.some.inj hp
      have h1 : P[k + 1].1 = P[k].1 - 1 := by rw [← hk1_eq]
      have h2 : P[k + 1].2 = P[k].2 := by rw [← hk1_eq]
      have hadd : (P[k + 1].1 + 1, P[k + 1].2) = P[k] := by ext <;> [omega; exact h2]
      have hdown : P[k + 1].2 = c.1.2 ∨
          ((P[k + 1].1 + 1, P[k + 1].2) ∈ μ ∧
            m'.entry (P[k + 1].1 + 1) P[k + 1].2 = m'.entry P[k + 1].1 P[k + 1].2) := by
        right; refine ⟨hadd ▸ mem_of_mem_hgPeelPath hmem_k, ?_⟩
        change (hgPeelStep m hm).2.entry (P[k + 1].1 + 1) P[k + 1].2 =
          (hgPeelStep m hm).2.entry P[k + 1].1 P[k + 1].2
        rw [hgPeelStep_snd_entry, hgPeelStep_snd_entry, ite_eq_left (hadd ▸ hmem_k),
          ite_eq_left hmem_k1, h1, h2, Nat.sub_add_cancel hup.1, hup.2]
      rw [hgInsertNext_def, ite_eq_right hne_stop, ite_eq_left hdown]; exact congrArg some hadd
    · have hk1_eq := Option.some.inj hp
      have h1 : P[k + 1].1 = P[k].1 := by rw [← hk1_eq]
      have h2 : P[k + 1].2 = P[k].2 + 1 := by rw [← hk1_eq]
      have hnot_down : ¬ (P[k + 1].2 = c.1.2 ∨
          ((P[k + 1].1 + 1, P[k + 1].2) ∈ μ ∧
            m'.entry (P[k + 1].1 + 1) P[k + 1].2 = m'.entry P[k + 1].1 P[k + 1].2)) := by
        rintro (hcol | ⟨hbelow, heq_b⟩)
        · have := (mem_bounds_of_mem_hgPeelWalk hmem_k).2.2; change hgStartCol m hm ≤ P[k].2 at this
          rw [h2] at hcol; change P[k].2 + 1 = hgStartCol m hm at hcol; omega
        · have hnot_below : (P[k + 1].1 + 1, P[k + 1].2) ∉ P := by
            have := hgPeelWalk_no_below_of_right hmem_k (hk1_eq ▸ hmem_k1) (P[k].1 + 1)
              (Nat.lt_succ_self _)
            rwa [h1, h2]
          have hpos_k1 := entry_pos_of_mem_hgPeelPath (hm := hm) hmem_k1
          change (hgPeelStep m hm).2.entry (P[k + 1].1 + 1) P[k + 1].2 =
            (hgPeelStep m hm).2.entry P[k + 1].1 P[k + 1].2 at heq_b
          rw [hgPeelStep_snd_entry, hgPeelStep_snd_entry, ite_eq_right hnot_below,
            ite_eq_left hmem_k1, Nat.sub_zero] at heq_b
          have hle_m := m.monotone_mem (mem_of_mem_hgPeelPath hmem_k1) hbelow
            ⟨Nat.le_succ _, le_rfl⟩
          dsimp only at hle_m; omega
      rw [hgInsertNext_def, ite_eq_right hne_stop, ite_eq_right hnot_down]
      exact congrArg some (Prod.ext h1 (by dsimp only; omega))
  have hlast_eq : P.getLast (hgPeelPath_ne_nil m hm) = intHand μ c.1 :=
    hgPeelStep_end_eq_intHand m hm
  have hP_inv : ∀ x ∈ P, c.1.2 ≤ x.2 ∧ x.1 < μ.colLen c.1.2 := by
    intro x hx; have hb := (mem_bounds_of_mem_hgPeelWalk hx).2
    have hcol_pos := YoungDiagram.mem_iff_lt_colLen.mp (hgStartCell_mem m hm)
    change x.1 ≤ μ.colLen (hgStartCol m hm) - 1 ∧ hgStartCol m hm ≤ x.2 at hb
    exact ⟨hb.2, by change x.1 < μ.colLen (hgStartCol m hm); omega⟩
  have hwalk := hgIterWalk_eq_reverse_of_chain (hgInsertNext μ c.1 m')
    (fun p ↦ c.1.2 ≤ p.2 ∧ p.1 < μ.colLen c.1.2) (hgInsertMeas μ c.1)
    (fun _ _ hp hpq ↦ (hgInsertNext_inv hp hpq).2) P (hgPeelPath_ne_nil m hm) hP_inv hnone hstep
    (hgInsertMeas μ c.1 (P.getLast (hgPeelPath_ne_nil m hm))) le_rfl
  refine (hgInsertPath_def c m').trans ((hgInsertWalk_def c.1 m' c.1.1 (μ.rowLen c.1.1 - 1)
    (hgInsertPath_hand_mem c) (hgInsertPath_hj c)
    (YoungDiagram.mem_iff_lt_colLen.mp c.2)).trans ?_)
  have hcongr : hgIterWalk (hgInsertNext μ c.1 m') (c.1.1, μ.rowLen c.1.1 - 1)
        (hgInsertMeas μ c.1 (c.1.1, μ.rowLen c.1.1 - 1)) =
      hgIterWalk (hgInsertNext μ c.1 m') (P.getLast (hgPeelPath_ne_nil m hm))
        (hgInsertMeas μ c.1 (P.getLast (hgPeelPath_ne_nil m hm))) := by
    congr 1 <;> rw [hlast_eq, intHand_eq]
  rw [hcongr, hwalk]

private theorem hgInsertStep_hgPeelStep {μ : YoungDiagram} (m : ReversePlanePartition μ)
    (hm : m ≠ ⊥) : hgInsertStep (hgPeelStep m hm).1 (hgPeelStep m hm).2 = m := by
  have hpath := hgInsertWalk_eq_reverse_hgPeelWalk m hm
  have hval : ∀ c ∈ μ, hgInsertTable (hgPeelStep m hm).1 (hgPeelStep m hm).2 c.1 c.2 =
      m.entry c.1 c.2 := by
    intro c _; simp only [hgInsertTable_apply, hgPeelStep_snd_entry, hpath, List.mem_reverse]
    split_ifs with hmem
    · have := entry_pos_of_mem_hgPeelPath (hm := hm) hmem; dsimp only at this; omega
    · omega
  have hmono : ∀ c₁ c₂, c₁ ∈ μ → c₂ ∈ μ → c₁ ≤ c₂ →
      hgInsertTable (hgPeelStep m hm).1 (hgPeelStep m hm).2 c₁.1 c₁.2 ≤
        hgInsertTable (hgPeelStep m hm).1 (hgPeelStep m hm).2 c₂.1 c₂.2 := by
    intro c₁ c₂ hc₁ hc₂ hle; rw [hval c₁ hc₁, hval c₂ hc₂]; exact m.monotone_mem hc₁ hc₂ hle
  apply ReversePlanePartition.ext_of_mem; intro c hc
  rw [hgInsertStep_eq_of_monotone hmono]; exact hval c hc

/-! ### Global bijection theorems (`hillmanGrasslEquiv`) -/

private theorem hgPeelCounts_iterate_hgInsertStep {μ : YoungDiagram} (c : μ.cells)
    (m : ReversePlanePartition μ) (hinv : HGInsertInv c m) (k : ℕ) :
    (∀ d, hgPeelCounts μ ((hgInsertStep c)^[k] m) d =
      hgPeelCounts μ m d + if d = c then k else 0) ∧
    HGInsertInv c ((hgInsertStep c)^[k] m) := by
  induction k generalizing m with
  | zero => exact ⟨fun _ ↦ by simp, hinv⟩
  | succ k ih =>
    obtain ⟨hm₁, hc₁, hm_eq, hinv₁⟩ := hgPeelStep_hgInsertStep_of_inv c m hinv
    obtain ⟨hcnt, hinv_k⟩ := ih (hgInsertStep c m) hinv₁
    refine ⟨fun d ↦ ?_, by simpa [Function.iterate_succ_apply] using hinv_k⟩
    rw [Function.iterate_succ_apply, hcnt d, hgPeelCounts_of_ne_bot _ hm₁ d, hc₁, hm_eq]
    split_ifs <;> omega

private theorem hgPeelCounts_hgBuildCounts_aux {μ : YoungDiagram} (counts : μ.cells → ℕ)
    (L : List μ.cells) (hnd : L.Nodup)
    (hpw : L.Pairwise fun a b ↦ b.1.2 < a.1.2 ∨ (a.1.2 = b.1.2 ∧ a.1.1 < b.1.1)) :
    (∀ d, hgPeelCounts μ (L.foldl (fun acc c ↦ (hgInsertStep c)^[counts c] acc) ⊥) d =
      if d ∈ L then counts d else 0) ∧
    (∀ c, (∀ a ∈ L, c.1.2 < a.1.2 ∨ (a.1.2 = c.1.2 ∧ a.1.1 < c.1.1)) →
      HGInsertInv c (L.foldl (fun acc d ↦ (hgInsertStep d)^[counts d] acc) ⊥)) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨fun d ↦ by simp, fun c _ ↦ hgInsertInv_bot c⟩
  | append_singleton L₀ c ih =>
    rw [List.nodup_append] at hnd
    have hpw₀ := (List.pairwise_append.mp hpw).1
    have hlt_c : ∀ a ∈ L₀, c.1.2 < a.1.2 ∨ (a.1.2 = c.1.2 ∧ a.1.1 < c.1.1) := fun a ha ↦
      (List.pairwise_append.mp hpw).2.2 a ha c (List.mem_singleton.mpr rfl)
    obtain ⟨ih_cnt, ih_inv⟩ := ih hnd.1 hpw₀
    set m₀ := L₀.foldl (fun acc d ↦ (hgInsertStep d)^[counts d] acc) ⊥
    have hfold : (L₀ ++ [c]).foldl (fun acc d ↦ (hgInsertStep d)^[counts d] acc) ⊥ =
        (hgInsertStep c)^[counts c] m₀ := by simp [m₀]
    obtain ⟨hcnt_c, hinv_c'⟩ := hgPeelCounts_iterate_hgInsertStep c m₀ (ih_inv c hlt_c) (counts c)
    refine ⟨fun d ↦ ?_, fun c' hc' ↦ ?_⟩
    · rw [hfold, hcnt_c d, ih_cnt d]
      have hc_not : c ∉ L₀ := fun hm ↦ hnd.2.2 c hm c (List.mem_singleton.mpr rfl) rfl
      simp only [List.mem_append, List.mem_singleton]
      by_cases hd : d = c <;> [subst hd; skip] <;> simp [*]
    · rw [hfold]; exact hgInsertInv_of_order hinv_c' (hc' c (by simp))

theorem hgPeelCounts_hgBuildCounts_eq {μ : YoungDiagram} (counts : μ.cells → ℕ) :
    hgPeelCounts μ (hgBuildCounts μ counts) = counts := by
  ext c
  have h := (hgPeelCounts_hgBuildCounts_aux counts (hgOrderedCells μ)
    (hgOrderedCells_nodup μ) (hgOrderedCells_pairwise μ)).1 c
  rw [hgBuildCounts_def, h, ite_eq_left (mem_hgOrderedCells c)]

private theorem hgPeelCounts_eq_zero_of_lt {μ : YoungDiagram} (m : ReversePlanePartition μ)
    (hm : m ≠ ⊥) (d : μ.cells)
    (hord : d.1.2 < (hgPeelStep m hm).1.1.2 ∨
      (d.1.2 = (hgPeelStep m hm).1.1.2 ∧ (hgPeelStep m hm).1.1.1 < d.1.1)) :
    hgPeelCounts μ m d = 0 := by
  rw [hgPeelCounts_of_ne_bot m hm d]
  have hne : d ≠ (hgPeelStep m hm).1 := fun h ↦ by subst h; omega
  rw [ite_eq_right hne, add_zero]
  by_cases hm' : (hgPeelStep m hm).2 = ⊥
  · rw [hm', hgPeelCounts_bot]; rfl
  · have hstep := hgPeelStep_order m hm hm'
    have hlt_sz := hgPeelStep_size_lt m hm
    refine hgPeelCounts_eq_zero_of_lt (hgPeelStep m hm).2 hm' d ?_
    rcases hord with h1 | ⟨h1, h2⟩ <;> rcases hstep with h3 | ⟨h3, h4⟩ <;> omega
termination_by m.size

private theorem hgPeelCounts_injective (μ : YoungDiagram) :
    Function.Injective (hgPeelCounts μ) := by
  suffices h : ∀ n (m₁ m₂ : ReversePlanePartition μ),
      m₁.size + m₂.size ≤ n → hgPeelCounts μ m₁ = hgPeelCounts μ m₂ → m₁ = m₂ from
    fun m₁ m₂ heq ↦ h _ m₁ m₂ le_rfl heq
  intro n; induction n with
  | zero =>
    intro m₁ m₂ hle _
    rw [(ReversePlanePartition.size_eq_zero_iff m₁).mp (by omega),
      (ReversePlanePartition.size_eq_zero_iff m₂).mp (by omega)]
  | succ n ih =>
    intro m₁ m₂ hle heq
    by_cases hm₁ : m₁ = ⊥
    · subst hm₁; by_contra hm₂
      have hm₂' : m₂ ≠ ⊥ := Ne.symm hm₂
      have hcnt := congrFun heq (hgPeelStep m₂ hm₂').1
      rw [hgPeelCounts_bot, hgPeelCounts_of_ne_bot m₂ hm₂'] at hcnt; simp at hcnt
    · by_cases hm₂ : m₂ = ⊥
      · subst hm₂
        have hcnt := congrFun heq (hgPeelStep m₁ hm₁).1
        rw [hgPeelCounts_bot, hgPeelCounts_of_ne_bot m₁ hm₁] at hcnt; simp at hcnt
      · set c₁ := (hgPeelStep m₁ hm₁).1; set c₂ := (hgPeelStep m₂ hm₂).1
        have hc₁_pos : 0 < hgPeelCounts μ m₂ c₁ := by
          rw [← heq, hgPeelCounts_of_ne_bot m₁ hm₁, ite_eq_left rfl]; omega
        have hc₂_pos : 0 < hgPeelCounts μ m₁ c₂ := by
          rw [heq, hgPeelCounts_of_ne_bot m₂ hm₂, ite_eq_left rfl]; omega
        have hnot1 : ¬ (c₁.1.2 < c₂.1.2 ∨ (c₁.1.2 = c₂.1.2 ∧ c₂.1.1 < c₁.1.1)) :=
          fun hord ↦ by have := hgPeelCounts_eq_zero_of_lt m₂ hm₂ c₁ hord; omega
        have hnot2 : ¬ (c₂.1.2 < c₁.1.2 ∨ (c₂.1.2 = c₁.1.2 ∧ c₁.1.1 < c₂.1.1)) :=
          fun hord ↦ by have := hgPeelCounts_eq_zero_of_lt m₁ hm₁ c₂ hord; omega
        have hc_eq : c₁ = c₂ := by ext1; apply Prod.ext <;> omega
        have heq' :
            hgPeelCounts μ (hgPeelStep m₁ hm₁).2 = hgPeelCounts μ (hgPeelStep m₂ hm₂).2 := by
          ext d; have hd := congrFun heq d
          rw [hgPeelCounts_of_ne_bot m₁ hm₁, hgPeelCounts_of_ne_bot m₂ hm₂] at hd
          change hgPeelCounts μ (hgPeelStep m₁ hm₁).2 d + (if d = c₁ then 1 else 0) =
            hgPeelCounts μ (hgPeelStep m₂ hm₂).2 d + (if d = c₂ then 1 else 0) at hd
          rw [hc_eq] at hd; omega
        have hm_eq := ih (hgPeelStep m₁ hm₁).2 (hgPeelStep m₂ hm₂).2
          (by have := hgPeelStep_size_lt m₁ hm₁; have := hgPeelStep_size_lt m₂ hm₂; omega) heq'
        rw [← hgInsertStep_hgPeelStep m₁ hm₁, ← hgInsertStep_hgPeelStep m₂ hm₂]
        change hgInsertStep c₁ (hgPeelStep m₁ hm₁).2 = hgInsertStep c₂ (hgPeelStep m₂ hm₂).2
        rw [hc_eq, hm_eq]

theorem hgBuildCounts_hgPeelCounts_eq {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    hgBuildCounts μ (hgPeelCounts μ m) = m :=
  hgPeelCounts_injective μ (hgPeelCounts_hgBuildCounts_eq (hgPeelCounts μ m))

/-- Gansner's content-refined Hillman–Grassl bijection between reverse plane partitions of
shape `μ` and nonnegative integer multiplicities on the internal cells of `μ`. -/
noncomputable def hillmanGrasslEquiv (μ : YoungDiagram) :
    ReversePlanePartition μ ≃ (μ.cells → ℕ) where
  toFun := hgPeelCounts μ
  invFun := hgBuildCounts μ
  left_inv := hgBuildCounts_hgPeelCounts_eq
  right_inv := hgPeelCounts_hgBuildCounts_eq

/-- Equivalence between reverse plane partitions of shape `μ` and finitely supported
nonnegative integer multiplicities on `μ.cells`. -/
noncomputable def hillmanGrasslEquivFinset (μ : YoungDiagram) :
    ReversePlanePartition μ ≃ (μ.cells →₀ ℕ) :=
  (hillmanGrasslEquiv μ).trans Finsupp.equivFunOnFinite.symm

theorem hillmanGrasslEquiv_apply {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    hillmanGrasslEquiv μ m = hgPeelCounts μ m := rfl

theorem hillmanGrasslEquiv_symm_eq {μ : YoungDiagram} (counts : μ.cells → ℕ) :
    (hillmanGrasslEquiv μ).symm counts = hgBuildCounts μ counts := rfl

@[simp]
theorem hillmanGrasslEquiv_bot (μ : YoungDiagram) : hillmanGrasslEquiv μ ⊥ = 0 := hgPeelCounts_bot μ

theorem rppContentExp_eq_sum_hillmanGrassl {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    rppContentExp m =
      ∑ c ∈ μ.cells.attach,
        (hillmanGrasslEquiv μ m c) • contentExpOfFinset (internalHook μ c.1) := by
  by_cases hm : m = ⊥
  · subst hm; simp [rppContentExp_eq_sum]
  · have hlt := hgPeelStep_size_lt m hm
    have ih := rppContentExp_eq_sum_hillmanGrassl (hgPeelStep m hm).2
    rw [rppContentExp_hgPeelStep m hm, ih]
    have hsplit : ∑ c ∈ μ.cells.attach, (hillmanGrasslEquiv μ m c) •
          contentExpOfFinset (internalHook μ c.1) =
        ∑ c ∈ μ.cells.attach,
          ((hillmanGrasslEquiv μ (hgPeelStep m hm).2 c) •
              contentExpOfFinset (internalHook μ c.1) +
            if c = (hgPeelStep m hm).1 then
              contentExpOfFinset (internalHook μ c.1) else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [hillmanGrasslEquiv_apply, hgPeelCounts_of_ne_bot m hm]
      split_ifs <;> simp [add_smul]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' μ.cells.attach (hgPeelStep m hm).1
      (fun c ↦ contentExpOfFinset (internalHook μ c.1)), ite_eq_left (Finset.mem_attach _ _)]
termination_by m.size

theorem size_eq_sum_hillmanGrassl {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    m.size = ∑ c ∈ μ.cells.attach, (hillmanGrasslEquiv μ m c) * μ.hookLength c.1 := by
  by_cases hm : m = ⊥
  · subst hm; simp
  · have hlt := hgPeelStep_size_lt m hm
    have ih := size_eq_sum_hillmanGrassl (hgPeelStep m hm).2
    rw [hgPeelStep_size m hm, ih]
    have hsplit : ∑ c ∈ μ.cells.attach, (hillmanGrasslEquiv μ m c) * μ.hookLength c.1 =
        ∑ c ∈ μ.cells.attach,
          ((hillmanGrasslEquiv μ (hgPeelStep m hm).2 c) * μ.hookLength c.1 +
            if c = (hgPeelStep m hm).1 then μ.hookLength c.1 else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [hillmanGrasslEquiv_apply, hgPeelCounts_of_ne_bot m hm]
      split_ifs <;> simp [add_mul]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' μ.cells.attach (hgPeelStep m hm).1
      (fun c ↦ μ.hookLength c.1), ite_eq_left (Finset.mem_attach _ _)]
termination_by m.size

/-! ### Cocontent statistical weight, Remark 2.3 sign check, and generating series -/

/-- Gansner's statistical weight `f(m)` for a reverse plane partition `m` of shape `μ`, expressed
via the cocontents of the feet and hands of its Hillman–Grassl hook decomposition. -/
noncomputable def rppRefinedStat {μ : YoungDiagram} (m : ReversePlanePartition μ) : ℤ :=
  ∑ c ∈ μ.cells.attach, ((hillmanGrasslEquiv μ m c : ℤ)) *
    (cellCocontent (intFoot μ c.1) - cellCocontent (intHand μ c.1) - 1)

theorem cellCocontent_intFoot_sub_intHand_sub_one {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    cellCocontent (intFoot μ c) - cellCocontent (intHand μ c) - 1 =
      (μ.legLength c : ℤ) - (μ.armLength c : ℤ) - 1 := by
  have hrow := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hcol := YoungDiagram.mem_iff_lt_colLen.mp hc
  simp only [intFoot_eq, intHand_eq, cellCocontent_mk, YoungDiagram.legLength_def,
    YoungDiagram.armLength_def]
  omega

/-- On `λ = (2)` at `□ = (0, 0)`, the literal expression `coc(hand(□)) - coc(foot(□)) - 1`
in Remark 2.3 evaluates to `0`, whereas `ℓ(□) - a(□) - 1 = -2`. -/
theorem remark23_cocontent_counterexample :
    let lam : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
    (0, 0) ∈ lam ∧
      cellCocontent (intHand lam (0, 0)) - cellCocontent (intFoot lam (0, 0)) - 1 = 0 ∧
      (lam.legLength (0, 0) : ℤ) - (lam.armLength (0, 0) : ℤ) - 1 = -2 := by
  intro lam
  have hmem : (0, 0) ∈ lam := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
  have hrow0 : lam.rowLen 0 = 2 := by
    simpa [lam] using YoungDiagram.rowLen_ofRowLens (w := [2]) (hw := by decide) ⟨0, by decide⟩
  have hcol0 : lam.colLen 0 = 1 := by
    rw [YoungDiagram.colLen, Nat.find_eq_iff]
    refine ⟨by simp [lam, YoungDiagram.mem_ofRowLens], fun n hn ↦ ?_⟩
    have : n = 0 := by omega
    subst this; rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
    exact fun h ↦ h ⟨by decide, by decide⟩
  refine ⟨hmem, ?_, ?_⟩
  · simp [intHand_eq, intFoot_eq, cellCocontent_mk, hrow0, hcol0]
  · simp [YoungDiagram.legLength_def, YoungDiagram.armLength_def, hrow0, hcol0]

section GeneratingSeries

open scoped MvPowerSeries.WithPiTopology

private theorem hasSum_monomial_sum_eq_prod_invOfUnit {α σ R : Type*}
    [CommRing R] [TopologicalSpace R]
    (S : Finset α) (w : α → (σ →₀ ℕ)) (hw : ∀ a ∈ S, w a ≠ 0) :
    HasSum (fun f : S → ℕ ↦ MvPowerSeries.monomial (∑ a ∈ S.attach, f a • w a.1) (1 : R))
      (∏ a ∈ S, (1 - MvPowerSeries.monomial (w a) (1 : R)).invOfUnit 1) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; set K := d.degree
  let T : Finset (S → ℕ) := Fintype.piFinset fun _ : S ↦ Finset.range (K + 1)
  have hvanish : ∀ f : S → ℕ, f ∉ T →
      MvPowerSeries.coeff d (MvPowerSeries.monomial (∑ a ∈ S.attach, f a • w a.1) (1 : R)) = 0 := by
    intro f hf; rw [Fintype.mem_piFinset, not_forall] at hf; obtain ⟨a, ha⟩ := hf
    rw [Finset.mem_range, not_lt] at ha
    have hdeg_pos : 0 < (w a.1).degree := by
      by_contra hle
      exact hw a.1 a.2 ((Finsupp.degree_eq_zero_iff (w a.1)).mp (Nat.eq_zero_of_not_pos hle))
    have hle_sum : K < (∑ b ∈ S.attach, f b • w b.1).degree := by
      have h1 : K < (f a • w a.1).degree := by
        rw [map_nsmul, smul_eq_mul]
        exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hdeg_pos)
      have h2 : (f a • w a.1).degree ≤ (∑ b ∈ S.attach, f b • w b.1).degree := by
        rw [map_sum]; exact Finset.single_le_sum (f := fun b : S ↦ (f b • w b.1).degree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ _)
      omega
    have hne : d ≠ ∑ b ∈ S.attach, f b • w b.1 := fun heq ↦ by rw [← heq] at hle_sum; omega
    rw [MvPowerSeries.coeff_monomial, ite_eq_right hne]
  suffices hcoeff_sum :
      MvPowerSeries.coeff d (∏ a ∈ S, (1 - MvPowerSeries.monomial (w a) (1 : R)).invOfUnit 1) =
        ∑ f ∈ T, MvPowerSeries.coeff d
          (MvPowerSeries.monomial (∑ a ∈ S.attach, f a • w a.1) (1 : R)) by
    rw [hcoeff_sum]; exact hasSum_sum_of_ne_finset_zero hvanish
  let p : α → MvPowerSeries σ R := fun a ↦ MvPowerSeries.monomial (w a) (1 : R)
  have hprod_sum :
      ∑ f ∈ T, MvPowerSeries.monomial (∑ a ∈ S.attach, f a • w a.1) (1 : R) =
        ∏ a ∈ S, ∑ k ∈ Finset.range (K + 1), p a ^ k := by
    have hterm : ∀ f : S → ℕ, MvPowerSeries.monomial (∑ a ∈ S.attach, f a • w a.1) (1 : R) =
        ∏ a ∈ S.attach, p a.1 ^ f a := fun f ↦ by
      have hprod : ∏ a ∈ S.attach, p a.1 ^ f a =
          ∏ a ∈ S.attach, MvPowerSeries.monomial (f a • w a.1) (1 : R) :=
        Finset.prod_congr rfl fun a _ ↦ by
          dsimp only [p]; rw [MvPowerSeries.monomial_pow, one_pow]
      rw [hprod, MvPowerSeries.prod_monomial, Finset.prod_const_one]
    rw [Finset.sum_congr rfl (fun f _ ↦ hterm f),
      Finset.prod_sum S (fun _ ↦ Finset.range (K + 1)) (fun a k ↦ p a ^ k)]
    refine Finset.sum_bij (fun f _ a ha ↦ f ⟨a, ha⟩)
      (fun f hf ↦ Finset.mem_pi.mpr fun a ha ↦ Fintype.mem_piFinset.mp hf ⟨a, ha⟩)
      (fun f₁ _ f₂ _ h ↦ funext fun a ↦ congrFun (congrFun h a.1) a.2)
      (fun g hg ↦ ⟨fun a ↦ g a.1 a.2,
        Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_pi.mp hg a.1 a.2, rfl⟩)
      (fun _ _ ↦ rfl)
  let A : MvPowerSeries σ R := ∏ a ∈ S, ∑ k ∈ Finset.range (K + 1), p a ^ k
  let B : MvPowerSeries σ R := ∏ a ∈ S, (1 - p a).invOfUnit 1
  let C : MvPowerSeries σ R := ∏ a ∈ S, (1 - p a)
  have hCB : C * B = 1 := by
    dsimp only [B, C]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a ha ↦ MvPowerSeries.mul_invOfUnit _ 1 (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, MvPowerSeries.coeff_one,
        ite_eq_left rfl, MvPowerSeries.coeff_monomial, ite_eq_right (hw a ha).symm, sub_zero]
      rfl)
  have hAB : A = B * ∏ a ∈ S, (1 - p a ^ (K + 1)) := by
    have hAC : A * C = ∏ a ∈ S, (1 - p a ^ (K + 1)) := by
      dsimp only [A, C]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ geom_sum_mul_neg (p a) (K + 1)
    calc A = A * (C * B) := by rw [hCB, mul_one]
      _ = B * (A * C) := by rw [← mul_assoc, mul_comm]
      _ = B * _ := by rw [hAC]
  have horder : ∀ a ∈ S, (d.degree : ℕ∞) < (p a ^ (K + 1)).order := by
    intro a ha
    have h1 : (1 : ℕ∞) ≤ (p a).order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      dsimp only [p]
      rw [MvPowerSeries.coeff_monomial, ite_eq_right (hw a ha).symm])
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self K))
      (le_trans (by simpa using nsmul_le_nsmul_right h1 (K + 1)) (MvPowerSeries.le_order_pow _))
  have hcoeff : MvPowerSeries.coeff d A = MvPowerSeries.coeff d B := by
    rw [hAB]; exact MvPowerSeries.coeff_mul_prod_one_sub_of_lt_order d S B _ horder
  dsimp only [A, B, p] at hcoeff
  rw [← hcoeff, ← hprod_sum, map_sum]

/-- Multivariable content generating series of reverse plane partitions (first identity of
Proposition 2.2 / Gansner [Gansner 1981, Thm. 5.1]). -/
theorem hasSum_rppContentExp_eq_prod_hookContentFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] (μ : YoungDiagram) :
    HasSum (fun m : ReversePlanePartition μ ↦ MvPowerSeries.monomial (rppContentExp m) (1 : R))
      (∏ c ∈ μ.cells, hookContentFactor R μ c) := by
  have heq : (fun m : ReversePlanePartition μ ↦ MvPowerSeries.monomial (rppContentExp m) (1 : R)) ∘
      (hillmanGrasslEquiv μ).symm =
      fun f : μ.cells → ℕ ↦
        MvPowerSeries.monomial (∑ c ∈ μ.cells.attach, f c • contentExpOfFinset (internalHook μ c.1))
          (1 : R) := by
    funext f; simp only [Function.comp_apply]
    have h1 := rppContentExp_eq_sum_hillmanGrassl ((hillmanGrasslEquiv μ).symm f)
    rw [Equiv.apply_symm_apply] at h1; rw [h1]
  rw [← (hillmanGrasslEquiv μ).symm.hasSum_iff, heq]
  have hprod : ∏ c ∈ μ.cells, hookContentFactor R μ c =
      ∏ c ∈ μ.cells,
        (1 - MvPowerSeries.monomial (contentExpOfFinset (internalHook μ c)) (1 : R)).invOfUnit 1 :=
    Finset.prod_congr rfl fun c hc ↦ by
      rw [hookContentFactor_eq, hookContentMonomial_eq, boxHook_of_mem hc]
  rw [hprod]
  exact hasSum_monomial_sum_eq_prod_invOfUnit μ.cells
    (fun c ↦ contentExpOfFinset (internalHook μ c)) fun c hc ↦
      contentExpOfFinset_ne_zero_of_nonempty ⟨c, mem_internalHook.mpr ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩⟩

/-- `tsum` form of `hasSum_rppContentExp_eq_prod_hookContentFactor` over a `T2Space R`. -/
theorem tsum_rppContentExp_eq_prod_hookContentFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (μ : YoungDiagram) :
    (∑' m : ReversePlanePartition μ, MvPowerSeries.monomial (rppContentExp m) (1 : R)) =
      ∏ c ∈ μ.cells, hookContentFactor R μ c :=
  (hasSum_rppContentExp_eq_prod_hookContentFactor R μ).tsum_eq

/-- Refined two-variable `(x, y)` exponent vector `∑ c, count c • ((a(c) + 1) e₀ + ℓ(c) e₁)`
associated with a reverse plane partition `m` via `hillmanGrasslEquiv`. -/
noncomputable def rppRefinedExp {μ : YoungDiagram} (m : ReversePlanePartition μ) : Fin 2 →₀ ℕ :=
  ∑ c ∈ μ.cells.attach,
    (hillmanGrasslEquiv μ m c) •
      (Finsupp.single (0 : Fin 2) (μ.armLength c.1 + 1) +
        Finsupp.single (1 : Fin 2) (μ.legLength c.1))

private theorem rppRefinedExp_apply {μ : YoungDiagram} (m : ReversePlanePartition μ) (i : Fin 2) :
    rppRefinedExp m i = ∑ c ∈ μ.cells.attach,
      (hillmanGrasslEquiv μ m c) *
        (if i = 0 then μ.armLength c.1 + 1 else μ.legLength c.1) := by
  rw [rppRefinedExp]
  have hadd : ∀ c : μ.cells,
      ((hillmanGrasslEquiv μ m c) •
          (Finsupp.single (0 : Fin 2) (μ.armLength c.1 + 1) +
            Finsupp.single (1 : Fin 2) (μ.legLength c.1))) i =
        (hillmanGrasslEquiv μ m c) *
          (if i = 0 then μ.armLength c.1 + 1 else μ.legLength c.1) := by
    intro c
    simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finsupp.single_apply]
    fin_cases i <;> simp
  induction μ.cells.attach using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, hadd a, ih]

theorem rppRefinedExp_zero_add_one {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    rppRefinedExp m 0 + rppRefinedExp m 1 = m.size := by
  rw [rppRefinedExp_apply, rppRefinedExp_apply, ← Finset.sum_add_distrib,
    size_eq_sum_hillmanGrassl m]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), YoungDiagram.hookLength_def]; ring

theorem rppRefinedExp_one_sub_zero {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    (rppRefinedExp m 1 : ℤ) - (rppRefinedExp m 0 : ℤ) = rppRefinedStat m := by
  rw [rppRefinedExp_apply, rppRefinedExp_apply, rppRefinedStat]
  push_cast; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [cellCocontent_intFoot_sub_intHand_sub_one c.2]; ring

theorem two_mul_rppRefinedExp_zero {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    2 * (rppRefinedExp m 0 : ℤ) = (m.size : ℤ) - rppRefinedStat m := by
  have h1 := rppRefinedExp_zero_add_one m; have h2 := rppRefinedExp_one_sub_zero m; omega

theorem two_mul_rppRefinedExp_one {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    2 * (rppRefinedExp m 1 : ℤ) = (m.size : ℤ) + rppRefinedStat m := by
  have h1 := rppRefinedExp_zero_add_one m; have h2 := rppRefinedExp_one_sub_zero m; omega

/-- Refined two-variable generating series identity of Remark 2.3 in `MvPowerSeries (Fin 2) R`. -/
theorem hasSum_rppRefinedExp_eq_prod_refinedHookFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] (μ : YoungDiagram) :
    HasSum (fun m : ReversePlanePartition μ ↦ MvPowerSeries.monomial (rppRefinedExp m) (1 : R))
      (∏ c ∈ μ.cells, refinedHookFactor R (μ.armLength c) (μ.legLength c)) := by
  have heq : (fun m : ReversePlanePartition μ ↦ MvPowerSeries.monomial (rppRefinedExp m) (1 : R)) ∘
      (hillmanGrasslEquiv μ).symm =
      fun f : μ.cells → ℕ ↦
        MvPowerSeries.monomial (∑ c ∈ μ.cells.attach, f c •
          (Finsupp.single (0 : Fin 2) (μ.armLength c.1 + 1) +
            Finsupp.single (1 : Fin 2) (μ.legLength c.1))) (1 : R) := by
    funext f; simp only [Function.comp_apply, rppRefinedExp, Equiv.apply_symm_apply]
  rw [← (hillmanGrasslEquiv μ).symm.hasSum_iff, heq]
  have hprod : ∏ c ∈ μ.cells, refinedHookFactor R (μ.armLength c) (μ.legLength c) =
      ∏ c ∈ μ.cells,
        (1 - MvPowerSeries.monomial
          (Finsupp.single (0 : Fin 2) (μ.armLength c + 1) +
            Finsupp.single (1 : Fin 2) (μ.legLength c)) (1 : R)).invOfUnit 1 :=
    Finset.prod_congr rfl fun c _ ↦ by rw [refinedHookFactor_eq, refinedHookMonomial_eq_monomial]
  rw [hprod]
  exact hasSum_monomial_sum_eq_prod_invOfUnit μ.cells
    (fun c ↦ Finsupp.single (0 : Fin 2) (μ.armLength c + 1) +
      Finsupp.single (1 : Fin 2) (μ.legLength c))
    fun c _ h ↦ by
      have := DFunLike.congr_fun h 0
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
        Pi.zero_apply] at this
      omega

/-- Explicit `X 0 ^ ... * X 1 ^ ...` form of `hasSum_rppRefinedExp_eq_prod_refinedHookFactor`. -/
theorem hasSum_rppRefined_X_pow_eq_prod_refinedHookFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] (μ : YoungDiagram) :
    HasSum (fun m : ReversePlanePartition μ ↦
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ (rppRefinedExp m 0) *
          (MvPowerSeries.X (1 : Fin 2)) ^ (rppRefinedExp m 1))
      (∏ c ∈ μ.cells, refinedHookFactor R (μ.armLength c) (μ.legLength c)) := by
  have heq : (fun m : ReversePlanePartition μ ↦
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ (rppRefinedExp m 0) *
          (MvPowerSeries.X (1 : Fin 2)) ^ (rppRefinedExp m 1)) =
      fun m : ReversePlanePartition μ ↦ MvPowerSeries.monomial (rppRefinedExp m) (1 : R) := by
    funext m
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      mul_one]
    refine congrArg (fun e ↦ MvPowerSeries.monomial e (1 : R)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp
  rw [heq]; exact hasSum_rppRefinedExp_eq_prod_refinedHookFactor R μ

/-- Unrefined univariate hook-length generating series for reverse plane partitions in
`PowerSeries R`. -/
theorem hasSum_rpp_X_pow_size_eq_prod_unrefinedHookFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] (μ : YoungDiagram) :
    HasSum (fun m : ReversePlanePartition μ ↦ (PowerSeries.X : PowerSeries R) ^ m.size)
      (∏ c ∈ μ.cells.attach, unrefinedHookFactor R (μ.hookLength c.1)
        (YoungDiagram.hookLength_pos μ c.1)) := by
  have heq : (fun m : ReversePlanePartition μ ↦ (PowerSeries.X : PowerSeries R) ^ m.size) ∘
      (hillmanGrasslEquiv μ).symm =
      fun f : μ.cells → ℕ ↦
        MvPowerSeries.monomial (∑ c ∈ μ.cells.attach, f c • Finsupp.single () (μ.hookLength c.1))
          (1 : R) := by
    funext f; simp only [Function.comp_apply]
    have h1 := size_eq_sum_hillmanGrassl ((hillmanGrasslEquiv μ).symm f)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, PowerSeries.X_pow_eq]
    change MvPowerSeries.monomial
        (Finsupp.single () (∑ c ∈ μ.cells.attach, f c * μ.hookLength c.1)) (1 : R) =
      MvPowerSeries.monomial
        (∑ c ∈ μ.cells.attach, f c • Finsupp.single () (μ.hookLength c.1)) (1 : R)
    refine congrArg (fun e ↦ MvPowerSeries.monomial e (1 : R)) (Finsupp.ext fun u ↦ ?_)
    cases u; rw [Finsupp.single_eq_same]
    induction μ.cells.attach using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul]
  rw [← (hillmanGrasslEquiv μ).symm.hasSum_iff, heq]
  have hprod : ∏ c ∈ μ.cells.attach, unrefinedHookFactor R (μ.hookLength c.1)
        (YoungDiagram.hookLength_pos μ c.1) =
      ∏ c ∈ μ.cells,
        (1 - MvPowerSeries.monomial (Finsupp.single () (μ.hookLength c)) (1 : R)).invOfUnit 1 := by
    rw [← Finset.prod_attach μ.cells]
    exact Finset.prod_congr rfl fun c _ ↦ unrefinedHookFactor_eq R (μ.hookLength c.1)
      (YoungDiagram.hookLength_pos μ c.1)
  rw [hprod]
  exact hasSum_monomial_sum_eq_prod_invOfUnit μ.cells (fun c ↦ Finsupp.single () (μ.hookLength c))
    fun c _ h ↦ by
      have := DFunLike.congr_fun h ()
      simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
      exact (YoungDiagram.hookLength_pos μ c).ne' this

end GeneratingSeries

/-! ### Concrete sanity witnesses on `(2, 2)` and `fig1Shape` -/

/-- The `2 × 2` square Young diagram `(2, 2)`. -/
def box22 : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)

private theorem mem_box22_iff (i j : ℕ) : (i, j) ∈ box22 ↔ i < 2 ∧ j < 2 := by
  rw [box22, YoungDiagram.mem_ofRowLens]
  simp only [List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hi, hj⟩; refine ⟨by omega, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact hj
  · rintro ⟨hi, hj⟩; refine ⟨by omega, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact hj

/-- Witness on `2 × 2`: `[[0, 1], [1, 1]]` maps to multiplicity `1` at `(0, 0)` and `0` elsewhere,
and `[[1, 1], [2, 2]]` maps to multiplicity `1` at `(0, 0)`, `(1, 0)`, and `(1, 1)`. -/
theorem example_hillmanGrassl_box22 :
    ∃ (m₁ m₂ : ReversePlanePartition box22)
      (h00 : (0, 0) ∈ box22) (h01 : (0, 1) ∈ box22)
      (h10 : (1, 0) ∈ box22) (h11 : (1, 1) ∈ box22),
      hillmanGrasslEquiv box22 m₁ ⟨(0, 0), h00⟩ = 1 ∧
      hillmanGrasslEquiv box22 m₁ ⟨(0, 1), h01⟩ = 0 ∧
      hillmanGrasslEquiv box22 m₁ ⟨(1, 0), h10⟩ = 0 ∧
      hillmanGrasslEquiv box22 m₁ ⟨(1, 1), h11⟩ = 0 ∧
      hillmanGrasslEquiv box22 m₂ ⟨(0, 0), h00⟩ = 1 ∧
      hillmanGrasslEquiv box22 m₂ ⟨(0, 1), h01⟩ = 0 ∧
      hillmanGrasslEquiv box22 m₂ ⟨(1, 0), h10⟩ = 1 ∧
      hillmanGrasslEquiv box22 m₂ ⟨(1, 1), h11⟩ = 1 := by
  have hc00 : (0, 0) ∈ box22 := (mem_box22_iff 0 0).mpr ⟨by decide, by decide⟩
  have hc01 : (0, 1) ∈ box22 := (mem_box22_iff 0 1).mpr ⟨by decide, by decide⟩
  have hc10 : (1, 0) ∈ box22 := (mem_box22_iff 1 0).mpr ⟨by decide, by decide⟩
  have hc11 : (1, 1) ∈ box22 := (mem_box22_iff 1 1).mpr ⟨by decide, by decide⟩
  let f₁ : box22.cells → ℕ := fun c ↦ if c = ⟨(0, 0), hc00⟩ then 1 else 0
  let f₂ : box22.cells → ℕ := fun c ↦
    if c = ⟨(0, 0), hc00⟩ ∨ c = ⟨(1, 0), hc10⟩ ∨ c = ⟨(1, 1), hc11⟩ then 1 else 0
  let m₁ := (hillmanGrasslEquiv box22).symm f₁
  let m₂ := (hillmanGrasslEquiv box22).symm f₂
  have h₁ : hillmanGrasslEquiv box22 m₁ = f₁ := (hillmanGrasslEquiv box22).apply_symm_apply f₁
  have h₂ : hillmanGrasslEquiv box22 m₂ = f₂ := (hillmanGrasslEquiv box22).apply_symm_apply f₂
  refine ⟨m₁, m₂, hc00, hc01, hc10, hc11, ?_⟩
  simp [h₁, h₂, f₁, f₂]

/-- Witness on `fig1Shape`: there exists a reverse plane partition of `fig1Shape` of size `21`
whose `hillmanGrasslEquiv` counts sum (weighted by hook lengths) to `21`. -/
theorem example_hillmanGrassl_fig1Shape :
    ∃ m : ReversePlanePartition fig1Shape, m.size = 21 ∧
      ∑ c ∈ fig1Shape.cells.attach, (hillmanGrasslEquiv fig1Shape m c) * fig1Shape.hookLength c.1 =
        21 := by
  obtain ⟨m, _, _, hm, _⟩ := example_fig1_witnesses
  exact ⟨m, hm, (size_eq_sum_hillmanGrassl m).symm.trans hm⟩

end Papers.arxiv_2603_29435
