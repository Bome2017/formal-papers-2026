module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.CentroidReveal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reveal Path Charge Bounds, Terminal Stability, and Linear Variance Bounds

Halving potential-drop bounds along every path of the deterministic centroid reveal process,
terminal stability estimates $\mathbb{E}(M - \mu)^2 = O(n b^{a - 1})$ and
$\mathbb{E}|S - \sigma^2| = O(n^a + n b^{a - 1})$, and the uniform two-sided linear variance
bounds $c n \le \sigma^2 \le C n$ across finite forests and $\lambda \in [1/4, 12]$.

## Main declarations

- `Papers.arxiv_2609_20961.revealTree_pathSizes_sum_le`: halving charge inequalities along
  every root-to-leaf path in `t.pathSizes`.
- `Papers.arxiv_2609_20961.exists_reveal_stability_bounds`: uniform terminal mean and variance
  stability bounds $\mathbb{E}(M - \mu)^2 \le C_1 n b^{a - 1}$ and
  $\mathbb{E}|S - \sigma^2| \le C_2 (n^a + n b^{a - 1})$.
- `Papers.arxiv_2609_20961.exists_acyclic_hardCoreVar_upper_bound`,
  `Papers.arxiv_2609_20961.exists_linear_variance_bounds`: uniform linear variance upper and
  two-sided bounds $c n \le \sigma^2 \le C n$ for finite forests over `fugacityInterval`.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 5, Equations , ,
  , and the upper variance bound proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. Halving Potential Bounds and Terminal Stability -/

section TerminalStability

private lemma list_sum_map_mul_left' {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a ↦ c * f a).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih, mul_add]

private lemma list_sum_map_add' {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a ↦ f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

private lemma list_sum_map_le' {α : Type*} (l : List α) {f g : α → ℝ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma outcomeVar_with' {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    (p : ℝ) (k : ℕ) (lam : ℝ) :
    outcomeVar F { prob := p, occupiedOffset := k, active := o.active } lam =
      outcomeVar F o lam := by simp only [outcomeVar_def]

private lemma walk_reachable_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : ∀ z ∈ p.support, G.Reachable a z := by
  induction p with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; rfl
  | @cons a x b hadj q ih =>
    intro z hz; rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · rfl
    · exact (Adj.reachable hadj).trans (ih z hzq)

private lemma reachable_of_walk_on_pred {α β : Type*} {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    (P : α → Prop) (f : ∀ a, P a → β)
    (hf : ∀ {u v} (hu : P u) (hv : P v), H₁.Adj u v → H₂.Adj (f u hu) (f v hv))
    {a b : α} (p : H₁.Walk a b) (hp : ∀ z ∈ p.support, P z) (ha : P a) (hb : P b) :
    H₂.Reachable (f a ha) (f b hb) := by
  induction p with
  | nil => rfl
  | @cons a x b hadj q ih =>
    have hx := hp x (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr q.start_mem_support)
    exact (hf ha hx hadj).reachable.trans
      (ih (fun z hz ↦ hp z (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hz)) hx hb)

section PotentialDrop

private lemma potential_split_drop_of {V : Type*} {F : SimpleGraph V}
    {U U' : Finset V} {v : V} (hv : v ∈ U) (hU'sub : U' ⊆ U) (hv_not : v ∉ U')
    (hother_sub : ∀ c : (F.induce (U : Set V)).ConnectedComponent,
      c ≠ (F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩ → ∀ x ∈ c.supp, x.1 ∈ U')
    (hcent : CentroidCond F U v hv) (P : ℕ → ℝ) (B : ℝ)
    (hdrop : ∀ (D₀ : Finset (F.induce (U' : Set V)).ConnectedComponent),
      (∀ d ∈ D₀, d.supp.ncard ≤
        ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard / 2) →
      (∑ d ∈ D₀, d.supp.ncard) ≤
        ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard →
      B + ∑ d ∈ D₀, P d.supp.ncard ≤
        P ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard) :
    by classical exact B + ∑ d : (F.induce (U' : Set V)).ConnectedComponent, P d.supp.ncard ≤
      ∑ c : (F.induce (U : Set V)).ConnectedComponent, P c.supp.ncard := by
  classical
  let G := F.induce (U : Set V); let G' := F.induce (U' : Set V)
  let c₀ := G.connectedComponentMk ⟨v, hv⟩
  let inc : G' →g G := ⟨fun x ↦ ⟨x.1, hU'sub x.2⟩, fun h ↦ h⟩
  let φ : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map inc
  let D₀ := Finset.univ.filter fun d : G'.ConnectedComponent ↦ φ d = c₀
  let D₁ := Finset.univ.filter fun d : G'.ConnectedComponent ↦ φ d ≠ c₀
  have hlift : ∀ {d : G'.ConnectedComponent} (_ : φ d ≠ c₀) {y₀ : ↥U'} (_ : y₀ ∈ d.supp)
      {z : ↥U} (_ : z ∈ (φ d).supp), ∃ hz' : z.1 ∈ U', (⟨z.1, hz'⟩ : ↥U') ∈ d.supp := by
    intro d hd y₀ hy₀ z hz
    have hyφ : G.connectedComponentMk (inc y₀) = φ d :=
      (ConnectedComponent.map_mk inc y₀).symm.trans (congrArg φ hy₀)
    obtain ⟨p⟩ : G.Reachable (inc y₀) z := by rw [← ConnectedComponent.eq, hyφ]; exact hz.symm
    have hp : ∀ w ∈ p.support, w.1 ∈ U' := fun w hw ↦
      hother_sub (φ d) hd w ((ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.eq.mpr (walk_reachable_mem_support p w hw)).symm.trans hyφ))
    exact ⟨hother_sub (φ d) hd z hz, (ConnectedComponent.eq.mpr
      (reachable_of_walk_on_pred (fun w : ↥U ↦ w.1 ∈ U')
        (fun w hw ↦ (⟨w.1, hw⟩ : ↥U')) (fun _ _ h ↦ h) p hp y₀.2 _)).symm.trans hy₀⟩
  have hD₁_eq : (∑ d ∈ D₁, P d.supp.ncard) = ∑ c ∈ Finset.univ.erase c₀, P c.supp.ncard := by
    refine Finset.sum_bij (fun d _ ↦ φ d)
      (fun d hd ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hd).2, Finset.mem_univ _⟩)
      (fun d₁ hd₁ d₂ _ heq ↦ ?_) (fun c hc ↦ ?_) (fun d hd ↦ ?_)
    · obtain ⟨y₁, hy₁⟩ := d₁.nonempty_supp; obtain ⟨y₂, hy₂⟩ := d₂.nonempty_supp
      have hz₂ : inc y₂ ∈ (φ d₁).supp := by
        rw [heq]; exact (ConnectedComponent.map_mk inc y₂).symm.trans (congrArg φ hy₂)
      exact (hlift (Finset.mem_filter.mp hd₁).2 hy₁ hz₂).2.symm.trans hy₂
    · obtain ⟨x, hx⟩ := c.nonempty_supp
      have hφ : φ (G'.connectedComponentMk ⟨x.1, hother_sub c (Finset.mem_erase.mp hc).1 x hx⟩) =
          c := (ConnectedComponent.map_mk inc _).trans hx
      exact ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hφ]; exact (Finset.mem_erase.mp hc).1⟩, hφ⟩
    · obtain ⟨y₀, hy₀⟩ := d.nonempty_supp
      let e : ↥(componentFinset d) ≃ ↥(componentFinset (φ d)) :=
        { toFun := fun y ↦ ⟨inc y.1, mem_componentFinset.mpr
            ((ConnectedComponent.map_mk inc y.1).symm.trans
              (congrArg φ (mem_componentFinset.mp y.2)))⟩,
          invFun := fun z ↦
            let hz := hlift (Finset.mem_filter.mp hd).2 hy₀ (mem_componentFinset.mp z.2)
            ⟨⟨z.1.1, hz.1⟩, mem_componentFinset.mpr hz.2⟩,
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl),
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      rw [← card_componentFinset d, ← card_componentFinset (φ d),
        ← Fintype.card_coe (componentFinset d), ← Fintype.card_coe (componentFinset (φ d)),
        Fintype.card_congr e]
  have hD₀_card : (∑ d ∈ D₀, d.supp.ncard) ≤ c₀.supp.ncard := by
    let f : (Σ d : D₀, ↥(componentFinset d.1)) → ↥(componentFinset c₀) := fun ⟨d, y⟩ ↦
      ⟨inc y.1, mem_componentFinset.mpr ((ConnectedComponent.map_mk inc y.1).symm.trans
        ((congrArg φ (mem_componentFinset.mp y.2)).trans (Finset.mem_filter.mp d.2).2))⟩
    have hfinj : Function.Injective f := by
      rintro ⟨⟨d₁, hd₁⟩, y₁⟩ ⟨⟨d₂, hd₂⟩, y₂⟩ h
      have hy : y₁.1 = y₂.1 := Subtype.ext (congrArg (fun z ↦ (z.1 : ↥U).1) h)
      obtain rfl : d₁ = d₂ :=
        ((mem_componentFinset.mp y₁.2).symm.trans (by rw [hy])).trans (mem_componentFinset.mp y₂.2)
      exact congrArg (Sigma.mk _) (Subtype.ext hy)
    calc (∑ d ∈ D₀, d.supp.ncard)
        = ∑ d : D₀, Fintype.card ↥(componentFinset d.1) := by
          rw [← Finset.sum_coe_sort D₀]; exact Finset.sum_congr rfl fun d _ ↦ by
            rw [Fintype.card_coe, card_componentFinset]
      _ = Fintype.card (Σ d : D₀, ↥(componentFinset d.1)) := (Fintype.card_sigma).symm
      _ ≤ Fintype.card ↥(componentFinset c₀) := Fintype.card_le_of_injective f hfinj
      _ = c₀.supp.ncard := by rw [Fintype.card_coe, card_componentFinset]
  have hD₀_half : ∀ d ∈ D₀, d.supp.ncard ≤ c₀.supp.ncard / 2 := fun d hd ↦ by
    let T₀ := G.induce (componentFinset c₀ : Set ↥U)
    let v₀ : ↥(componentFinset c₀ : Set ↥U) := ⟨⟨v, hv⟩, Finset.mem_coe.mpr
      (mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem)⟩
    let H₀ := T₀.induce ({v₀}ᶜ : Set _); obtain ⟨y₀, hy₀⟩ := d.nonempty_supp
    have hym : ∀ y : ↥U', y ∈ d.supp → inc y ∈ c₀.supp ∧ y.1 ≠ v := fun y hy ↦
      ⟨(ConnectedComponent.mem_supp_iff _ _).mpr ((ConnectedComponent.map_mk inc y).symm.trans
        ((congrArg φ hy).trans (Finset.mem_filter.mp hd).2)), fun h ↦ hv_not (h ▸ y.2)⟩
    let liftSub : ∀ z : ↥U', inc z ∈ c₀.supp ∧ z.1 ≠ v →
        ↥({v₀}ᶜ : Set ↥(componentFinset c₀ : Set ↥U)) := fun z hz ↦
      ⟨⟨inc z, Finset.mem_coe.mpr (mem_componentFinset.mpr hz.1)⟩,
        fun h ↦ hz.2 (congrArg Subtype.val (congrArg Subtype.val h))⟩
    let liftV : ↥(componentFinset d) → ↥({v₀}ᶜ : Set ↥(componentFinset c₀ : Set ↥U)) :=
      fun y ↦ liftSub y.1 (hym y.1 (mem_componentFinset.mp y.2))
    let C : H₀.ConnectedComponent := H₀.connectedComponentMk (liftSub y₀ (hym y₀ hy₀))
    have himg : ∀ y : ↥(componentFinset d), liftV y ∈ componentFinset C := fun y ↦ by
      obtain ⟨p⟩ : G'.Reachable y₀ y.1 := by
        rw [← ConnectedComponent.eq, hy₀, mem_componentFinset.mp y.2]
      exact mem_componentFinset.mpr (ConnectedComponent.eq.mpr
        (reachable_of_walk_on_pred (fun z : ↥U' ↦ inc z ∈ c₀.supp ∧ z.1 ≠ v)
          liftSub (fun _ _ h ↦ h) p (fun z hz ↦ hym z ((ConnectedComponent.mem_supp_iff _ _).mpr
            ((ConnectedComponent.eq.mpr (walk_reachable_mem_support p z hz)).symm.trans hy₀)))
          (hym y₀ hy₀) (hym y.1 (mem_componentFinset.mp y.2)))).symm
    have hinj : Function.Injective fun y : ↥(componentFinset d) ↦
        (⟨liftV y, himg y⟩ : ↥(componentFinset C)) := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥(componentFinset C) ↦ z.1.1.1.1) h))
    calc d.supp.ncard = Fintype.card ↥(componentFinset d) := by
          rw [Fintype.card_coe, card_componentFinset]
      _ ≤ Fintype.card ↥(componentFinset C) := Fintype.card_le_of_injective _ hinj
      _ = C.supp.ncard := by rw [Fintype.card_coe, card_componentFinset]
      _ ≤ c₀.supp.ncard / 2 := by rw [centroidCond_def] at hcent; exact hcent C
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : G'.ConnectedComponent ↦ φ d = c₀)
      (fun d ↦ P d.supp.ncard),
    hD₁_eq, ← Finset.add_sum_erase Finset.univ (fun c : G.ConnectedComponent ↦ P c.supp.ncard)
      (Finset.mem_univ c₀)]
  linarith [hdrop D₀ hD₀_half hD₀_card]

private lemma revealAbsentSet_other_sub {V : Type*} [Fintype V] {F : SimpleGraph V}
    {U : Finset V} {v : V} (hv : v ∈ U) (c : (F.induce (U : Set V)).ConnectedComponent)
    (hc : c ≠ (F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩) :
    ∀ x ∈ c.supp, x.1 ∈ revealAbsentSet U v := fun x hx ↦
  mem_revealAbsentSet.mpr ⟨x.2, fun h ↦ hc (hx.symm.trans (congrArg _ (Subtype.ext h)))⟩

private lemma revealOccupiedSet_other_sub {V : Type*} [Fintype V] {F : SimpleGraph V}
    {U : Finset V} {v : V} (hv : v ∈ U) (c : (F.induce (U : Set V)).ConnectedComponent)
    (hc : c ≠ (F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩) :
    ∀ x ∈ c.supp, x.1 ∈ revealOccupiedSet F U v := fun x hx ↦
  mem_revealOccupiedSet.mpr ⟨x.2, fun h ↦ hc (hx.symm.trans (congrArg _ (Subtype.ext h))),
    fun hadj ↦ hc ((ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (F.induce (U : Set V)).Adj ⟨v, hv⟩ x from hadj)).trans hx).symm⟩

private noncomputable def pot₁ (a : ℝ) (b m : ℕ) : ℝ :=
  if m ≤ b then 0
  else ((b : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1))) * (m : ℝ) -
    ((2 : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1))) * (m : ℝ) ^ a

private noncomputable def potential₁ {V : Type*} (F : SimpleGraph V) (a : ℝ) (b : ℕ)
    (U : Finset V) : ℝ := by
  classical exact ∑ c : (F.induce (U : Set V)).ConnectedComponent, pot₁ a b c.supp.ncard

private lemma potential₁_eq_sum {V : Type*} (F : SimpleGraph V) (a : ℝ) (b : ℕ) (U : Finset V)
    [Fintype (F.induce (U : Set V)).ConnectedComponent] :
    potential₁ F a b U =
      ∑ c : (F.induce (U : Set V)).ConnectedComponent, pot₁ a b c.supp.ncard :=
  Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl

private noncomputable def pot₂ (a : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (2 * a) / (1 - (2 : ℝ) ^ (-(2 * a - 1)))

private noncomputable def potential₂ {V : Type*} (F : SimpleGraph V) (a : ℝ) (U : Finset V) :
    ℝ := by
  classical exact ∑ c : (F.induce (U : Set V)).ConnectedComponent, pot₂ a c.supp.ncard

private lemma potential₂_eq_sum {V : Type*} (F : SimpleGraph V) (a : ℝ) (U : Finset V)
    [Fintype (F.induce (U : Set V)).ConnectedComponent] :
    potential₂ F a U =
      ∑ c : (F.induce (U : Set V)).ConnectedComponent, pot₂ a c.supp.ncard :=
  Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl

private lemma one_sub_two_rpow_pos {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    0 < 1 - (2 : ℝ) ^ (a - 1) := by
  simpa using sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [ha.2] : a - 1 < 0))

private lemma one_sub_two_rpow_neg_pos {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    0 < 1 - (2 : ℝ) ^ (-(2 * a - 1)) := by
  simpa using sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [ha.1] : -(2 * a - 1) < 0))

private lemma pot₁_nonneg {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    0 ≤ pot₁ a b m ∧ pot₁ a b m ≤ ((b : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1))) * (m : ℝ) := by
  have hd₁ := one_sub_two_rpow_pos ha; have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hmb : m ≤ b
  · simp only [pot₁, hmb, ↓reduceIte]
    exact ⟨le_rfl,
      mul_nonneg (div_nonneg (Real.rpow_nonneg hb_pos.le _) hd₁.le) (Nat.cast_nonneg _)⟩
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt (Nat.lt_of_not_ge hmb)
    have hrpow : (2 * (m : ℝ)) ^ (a - 1) ≤ (b : ℝ) ^ (a - 1) :=
      Real.rpow_le_rpow_of_nonpos hb_pos
        (by linarith [show (b : ℝ) < m from by exact_mod_cast Nat.lt_of_not_ge hmb])
        (by linarith [ha.2])
    have hmul : (2 : ℝ) ^ (a - 1) * (m : ℝ) ^ a = (2 * (m : ℝ)) ^ (a - 1) * (m : ℝ) := by
      rw [Real.mul_rpow zero_le_two hm_pos.le, mul_assoc, ← Real.rpow_add_one hm_pos.ne']; ring_nf
    simp only [pot₁, hmb, ↓reduceIte]
    refine ⟨?_, sub_le_self _ (mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) hd₁.le)
      (Real.rpow_nonneg hm_pos.le _))⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, hmul]
    exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hrpow hm_pos.le)) hd₁.le

private lemma potential₁_nonneg {V : Type*} (F : SimpleGraph V) {a : ℝ}
    (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) {b : ℕ} (hb : 1 ≤ b) (U : Finset V) :
    0 ≤ potential₁ F a b U := by
  classical
  rw [potential₁_eq_sum]; exact Finset.sum_nonneg fun c _ ↦ (pot₁_nonneg ha hb c.supp.ncard).1

private lemma potential₂_nonneg {V : Type*} (F : SimpleGraph V) {a : ℝ}
    (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) (U : Finset V) : 0 ≤ potential₂ F a U := by
  classical
  rw [potential₂_eq_sum]; exact Finset.sum_nonneg fun c _ ↦
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (one_sub_two_rpow_neg_pos ha).le

private lemma sum_ncard_connectedComponent_univ {V : Type*} [Fintype V] (F : SimpleGraph V) :
    by classical exact
      ∑ c : (F.induce ((Finset.univ : Finset V) : Set V)).ConnectedComponent, c.supp.ncard =
        Fintype.card V := by
  classical
  have h1 : ∑ c : (F.induce ((Finset.univ : Finset V) : Set V)).ConnectedComponent, c.supp.ncard =
      Fintype.card ↥((Finset.univ : Finset V) : Set V) := by
    rw [← sum_card_componentFinset (F.induce ((Finset.univ : Finset V) : Set V))]
    exact Finset.sum_congr rfl fun c _ ↦ (card_componentFinset c).symm
  exact h1.trans (Fintype.card_congr (induceUnivIso F).toEquiv)

private lemma potential₁_univ_le {V : Type*} [Fintype V] (F : SimpleGraph V) {a : ℝ}
    (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) {b : ℕ} (hb : 1 ≤ b) :
    potential₁ F a b Finset.univ ≤
      (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1)) := by
  classical
  rw [potential₁_eq_sum]
  have hsum : ∑ c : (F.induce ((Finset.univ : Finset V) : Set V)).ConnectedComponent,
      (c.supp.ncard : ℝ) = Fintype.card V := by exact_mod_cast sum_ncard_connectedComponent_univ F
  calc ∑ c : (F.induce ((Finset.univ : Finset V) : Set V)).ConnectedComponent, pot₁ a b c.supp.ncard
      ≤ ∑ c : (F.induce ((Finset.univ : Finset V) : Set V)).ConnectedComponent,
          ((b : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1))) * (c.supp.ncard : ℝ) :=
        Finset.sum_le_sum fun c _ ↦ (pot₁_nonneg ha hb c.supp.ncard).2
    _ = (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1)) := by
        rw [← Finset.mul_sum, hsum]; ring

private lemma potential₂_univ_le {V : Type*} [Fintype V] (F : SimpleGraph V) {a : ℝ}
    (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    potential₂ F a Finset.univ ≤
      (Fintype.card V : ℝ) ^ (2 * a) / (1 - (2 : ℝ) ^ (-(2 * a - 1))) := by
  classical
  let G := F.induce ((Finset.univ : Finset V) : Set V)
  have hd₂ := one_sub_two_rpow_neg_pos ha; have hsum_card := sum_ncard_connectedComponent_univ F
  have hsum_rpow : ∑ c : G.ConnectedComponent, (c.supp.ncard : ℝ) ^ (2 * a) ≤
      (Fintype.card V : ℝ) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
    · have h0 : ∀ c : G.ConnectedComponent, c.supp.ncard = 0 := fun c ↦ by
        have hle := Finset.single_le_sum (f := fun d : G.ConnectedComponent ↦ d.supp.ncard)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
        rw [hsum_card, hn0] at hle; exact Nat.eq_zero_of_le_zero hle
      simp [hn0, h0, Real.zero_rpow (by linarith [ha.1] : 2 * a ≠ 0)]
    · have hn_r : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn_pos
      have hle : ∀ c : G.ConnectedComponent, (c.supp.ncard : ℝ) ^ (2 * a) ≤
          (Fintype.card V : ℝ) ^ (2 * a - 1) * (c.supp.ncard : ℝ) := fun c ↦ by
        have hcp : (0 : ℝ) < c.supp.ncard := by
          exact_mod_cast (card_componentFinset c).symm ▸ card_componentFinset_pos c
        have hcm : (c.supp.ncard : ℝ) ≤ Fintype.card V := by
          exact_mod_cast (Finset.single_le_sum (f := fun d : G.ConnectedComponent ↦ d.supp.ncard)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans hsum_card.le
        rw [show (c.supp.ncard : ℝ) ^ (2 * a) = (c.supp.ncard : ℝ) ^ (2 * a - 1) * c.supp.ncard
          by rw [← Real.rpow_add_one hcp.ne']; ring_nf]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hcp.le hcm (by linarith [ha.1])) hcp.le
      refine (Finset.sum_le_sum fun c _ ↦ hle c).trans_eq ?_
      rw [← Finset.mul_sum, show ∑ c : G.ConnectedComponent, (c.supp.ncard : ℝ) =
          Fintype.card V from by exact_mod_cast hsum_card, ← Real.rpow_add_one hn_r.ne']; ring_nf
  rw [potential₂_eq_sum]
  simpa [pot₂, ← Finset.sum_div] using div_le_div_of_nonneg_right hsum_rpow hd₂.le

private lemma pot₁_split_drop_aux {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) {b m₀ : ℕ}
    (hb : 1 ≤ b) (hm₀ : b < m₀) {ι : Type*} (D₀ : Finset ι) (sz : ι → ℕ)
    (hsz_half : ∀ d ∈ D₀, sz d ≤ m₀ / 2) (hsz_sum : ∑ d ∈ D₀, sz d ≤ m₀) :
    (m₀ : ℝ) ^ a + ∑ d ∈ D₀, pot₁ a b (sz d) ≤ pot₁ a b m₀ := by
  have hd₁ := one_sub_two_rpow_pos ha; have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hm₀_pos : (0 : ℝ) < m₀ := by exact_mod_cast Nat.zero_lt_of_lt hm₀
  have hbm₀ : (m₀ : ℝ) ^ (a - 1) ≤ (b : ℝ) ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hb_pos (by exact_mod_cast hm₀.le) (by linarith [ha.2])
  have hterm : ∀ d ∈ D₀, pot₁ a b (sz d) ≤
      (((b : ℝ) ^ (a - 1) - (m₀ : ℝ) ^ (a - 1)) / (1 - (2 : ℝ) ^ (a - 1))) * (sz d : ℝ) := by
    intro d hd
    by_cases hdb : sz d ≤ b
    · simp only [pot₁, hdb, ↓reduceIte]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hbm₀) hd₁.le) (Nat.cast_nonneg _)
    · have hd_pos : (0 : ℝ) < sz d := by exact_mod_cast Nat.zero_lt_of_lt (Nat.lt_of_not_ge hdb)
      have h2le : 2 * (sz d : ℝ) ≤ m₀ := by
        exact_mod_cast (by have := hsz_half d hd; omega : 2 * sz d ≤ m₀)
      have hrpow2 : (m₀ : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ (a - 1) * (sz d : ℝ) ^ (a - 1) := by
        have h : (m₀ : ℝ) ^ (a - 1) ≤ (2 * (sz d : ℝ)) ^ (a - 1) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two hd_pos) h2le (by linarith [ha.2])
        rwa [Real.mul_rpow zero_le_two hd_pos.le] at h
      simp only [pot₁, hdb, ↓reduceIte]
      have h2a : (2 : ℝ) ^ (a - 1) * (sz d : ℝ) ^ a =
          (2 : ℝ) ^ (a - 1) * (sz d : ℝ) ^ (a - 1) * (sz d : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add_one hd_pos.ne']; ring_nf
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, h2a, div_mul_eq_mul_div,
        sub_mul, div_le_div_iff_of_pos_right hd₁]
      nlinarith [Nat.cast_nonneg (α := ℝ) (sz d)]
  have hm₀_pow : (m₀ : ℝ) ^ a = (m₀ : ℝ) ^ (a - 1) * (m₀ : ℝ) := by
    rw [← Real.rpow_add_one hm₀_pos.ne']; ring_nf
  calc (m₀ : ℝ) ^ a + ∑ d ∈ D₀, pot₁ a b (sz d)
      ≤ (m₀ : ℝ) ^ a + (((b : ℝ) ^ (a - 1) - (m₀ : ℝ) ^ (a - 1)) /
          (1 - (2 : ℝ) ^ (a - 1))) * ∑ d ∈ D₀, (sz d : ℝ) := by
        rw [Finset.mul_sum]; exact add_le_add_right (Finset.sum_le_sum hterm) _
    _ ≤ (m₀ : ℝ) ^ a + (((b : ℝ) ^ (a - 1) - (m₀ : ℝ) ^ (a - 1)) /
          (1 - (2 : ℝ) ^ (a - 1))) * (m₀ : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hsz_sum)
          (div_nonneg (sub_nonneg.mpr hbm₀) hd₁.le)) _
    _ = pot₁ a b m₀ := by
        simp only [pot₁, Nat.not_le_of_gt hm₀, ↓reduceIte]; rw [hm₀_pow]; field_simp [hd₁.ne']; ring

private lemma pot₂_split_drop_aux {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) {m₀ : ℕ}
    (hm₀ : 0 < m₀) {ι : Type*} (D₀ : Finset ι) (sz : ι → ℕ)
    (hsz_half : ∀ d ∈ D₀, sz d ≤ m₀ / 2) (hsz_sum : ∑ d ∈ D₀, sz d ≤ m₀) :
    (m₀ : ℝ) ^ (2 * a) + ∑ d ∈ D₀, pot₂ a (sz d) ≤ pot₂ a m₀ := by
  have hd₂ := one_sub_two_rpow_neg_pos ha; have hm₀_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hterm : ∀ d ∈ D₀, (sz d : ℝ) ^ (2 * a) ≤ ((m₀ : ℝ) / 2) ^ (2 * a - 1) * (sz d : ℝ) := by
    intro d hd
    have hd_half : (sz d : ℝ) ≤ (m₀ : ℝ) / 2 := by
      have : (2 : ℝ) * (sz d : ℝ) ≤ m₀ := by
        exact_mod_cast (by have := hsz_half d hd; omega : 2 * sz d ≤ m₀)
      linarith
    rcases Nat.eq_zero_or_pos (sz d) with hd0 | hd_pos
    · simp [hd0, Real.zero_rpow (by linarith [ha.1] : 2 * a ≠ 0)]
    · have hd_r : (0 : ℝ) < sz d := by exact_mod_cast hd_pos
      rw [show (sz d : ℝ) ^ (2 * a) = (sz d : ℝ) ^ (2 * a - 1) * (sz d : ℝ) by
        rw [← Real.rpow_add_one hd_r.ne']; ring_nf]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd_r.le hd_half (by linarith [ha.1])) hd_r.le
  have hrpow_div : ((m₀ : ℝ) / 2) ^ (2 * a - 1) * (m₀ : ℝ) =
      (2 : ℝ) ^ (-(2 * a - 1)) * (m₀ : ℝ) ^ (2 * a) := by
    rw [div_eq_mul_inv, Real.mul_rpow hm₀_pos.le (by norm_num),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      mul_right_comm, ← Real.rpow_add_one hm₀_pos.ne']; ring_nf
  calc (m₀ : ℝ) ^ (2 * a) + ∑ d ∈ D₀, pot₂ a (sz d)
      = (m₀ : ℝ) ^ (2 * a) + (∑ d ∈ D₀, (sz d : ℝ) ^ (2 * a)) /
          (1 - (2 : ℝ) ^ (-(2 * a - 1))) := by simp [pot₂, ← Finset.sum_div]
    _ ≤ (m₀ : ℝ) ^ (2 * a) + (((m₀ : ℝ) / 2) ^ (2 * a - 1) * ∑ d ∈ D₀, (sz d : ℝ)) /
          (1 - (2 : ℝ) ^ (-(2 * a - 1))) := by
        gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (m₀ : ℝ) ^ (2 * a) + (((m₀ : ℝ) / 2) ^ (2 * a - 1) * (m₀ : ℝ)) /
          (1 - (2 : ℝ) ^ (-(2 * a - 1))) := by gcongr; exact_mod_cast hsz_sum
    _ = pot₂ a m₀ := by rw [hrpow_div, pot₂]; field_simp [hd₂.ne']; ring

private lemma node_potential_drops {V : Type*} [Fintype V] {F : SimpleGraph V}
    {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) {b : ℕ} (hb : 1 ≤ b)
    {U : Finset V} {v : V} (hv : v ∈ U)
    (hlarge : b < ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard)
    (hcent : CentroidCond F U v hv) :
    let m₀ := ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard
    ((m₀ : ℝ) ^ a + potential₁ F a b (revealAbsentSet U v) ≤ potential₁ F a b U ∧
      (m₀ : ℝ) ^ a + potential₁ F a b (revealOccupiedSet F U v) ≤ potential₁ F a b U) ∧
    ((m₀ : ℝ) ^ (2 * a) + potential₂ F a (revealAbsentSet U v) ≤ potential₂ F a U ∧
      (m₀ : ℝ) ^ (2 * a) + potential₂ F a (revealOccupiedSet F U v) ≤ potential₂ F a U) := by
  classical
  rw [potential₁_eq_sum, potential₁_eq_sum, potential₁_eq_sum,
    potential₂_eq_sum, potential₂_eq_sum, potential₂_eq_sum]
  have hm₀ := Nat.lt_of_le_of_lt (Nat.zero_le b) hlarge
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact potential_split_drop_of hv (revealAbsentSet_subset U v)
      (fun h ↦ (mem_revealAbsentSet.mp h).2 rfl) (revealAbsentSet_other_sub hv) hcent (pot₁ a b) _
      fun D₀ hh hs ↦ pot₁_split_drop_aux ha hb hlarge D₀ (fun d ↦ d.supp.ncard) hh hs
  · exact potential_split_drop_of hv (revealOccupiedSet_subset F U v)
      (fun h ↦ (mem_revealOccupiedSet.mp h).2.1 rfl) (revealOccupiedSet_other_sub hv) hcent
      (pot₁ a b) _ fun D₀ hh hs ↦ pot₁_split_drop_aux ha hb hlarge D₀ (fun d ↦ d.supp.ncard) hh hs
  · exact potential_split_drop_of hv (revealAbsentSet_subset U v)
      (fun h ↦ (mem_revealAbsentSet.mp h).2 rfl) (revealAbsentSet_other_sub hv) hcent (pot₂ a) _
      fun D₀ hh hs ↦ pot₂_split_drop_aux ha hm₀ D₀ (fun d ↦ d.supp.ncard) hh hs
  · exact potential_split_drop_of hv (revealOccupiedSet_subset F U v)
      (fun h ↦ (mem_revealOccupiedSet.mp h).2.1 rfl) (revealOccupiedSet_other_sub hv) hcent
      (pot₂ a) _ fun D₀ hh hs ↦ pot₂_split_drop_aux ha hm₀ D₀ (fun d ↦ d.supp.ncard) hh hs

end PotentialDrop

/-- Halving charge bounds along every root-to-leaf reveal history (`eq:centroid-sums`):
for $a \in (2/3, 1)$, $b \ge 1$, and any reveal tree on $n$ vertices, every path's split sizes
$n_j$ satisfy $\sum_j n_j^a \le n b^{a - 1} / (1 - 2^{a - 1})$ and
$\sum_j n_j^{2a} \le n^{2a} / (1 - 2^{-(2a - 1)})$. -/
theorem revealTree_pathSizes_sum_le {V : Type*} [Fintype V] (F : SimpleGraph V) {b : ℕ}
    (hb : 1 ≤ b) (t : RevealTree F b Finset.univ) {a : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    ∀ ns ∈ t.pathSizes,
      (ns.map fun m : ℕ ↦ (m : ℝ) ^ a).sum ≤
          (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1) / (1 - (2 : ℝ) ^ (a - 1)) ∧
        (ns.map fun m : ℕ ↦ (m : ℝ) ^ (2 * a)).sum ≤
          (Fintype.card V : ℝ) ^ (2 * a) / (1 - (2 : ℝ) ^ (-(2 * a - 1))) := by
  have hgen : ∀ {U : Finset V} (t : RevealTree F b U), ∀ ns ∈ t.pathSizes,
      (ns.map fun m : ℕ ↦ (m : ℝ) ^ a).sum ≤ potential₁ F a b U ∧
        (ns.map fun m : ℕ ↦ (m : ℝ) ^ (2 * a)).sum ≤ potential₂ F a U := by
    intro U t; induction t with
    | leaf U _ =>
      intro ns hns; simp only [RevealTree.pathSizes_leaf, List.mem_singleton] at hns; subst hns
      exact ⟨by simpa using potential₁_nonneg F ha hb U, by simpa using potential₂_nonneg F ha U⟩
    | node U v hv hlarge hcent left right ihl ihr =>
      intro ns hns; simp only [RevealTree.pathSizes_node, List.mem_append, List.mem_map] at hns
      have hd := node_potential_drops ha hb hv hlarge hcent
      rcases hns with ⟨ns', hns', rfl⟩ | ⟨ns', hns', rfl⟩
      · exact ⟨by simp only [List.map_cons, List.sum_cons]; linarith [(ihl ns' hns').1, hd.1.1],
          by simp only [List.map_cons, List.sum_cons]; linarith [(ihl ns' hns').2, hd.2.1]⟩
      · exact ⟨by simp only [List.map_cons, List.sum_cons]; linarith [(ihr ns' hns').1, hd.1.2],
          by simp only [List.map_cons, List.sum_cons]; linarith [(ihr ns' hns').2, hd.2.2]⟩
  intro ns hns
  exact ⟨(hgen t ns hns).1.trans (potential₁_univ_le F ha hb),
    (hgen t ns hns).2.trans (potential₂_univ_le F ha)⟩

private noncomputable def outcomesWithDrift {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ} :
    {U : Finset V} → RevealTree F b U → ℝ → List (RevealOutcome V × ℝ)
  | U, .leaf _ _, _ => [({ prob := 1, occupiedOffset := 0, active := U }, 0)]
  | U, .node _ v hv _ _ left right, lam =>
      let G := F.induce (U : Set V)
      let q := hardCoreOccProb G lam ⟨v, hv⟩
      let step := q * (1 - q) * rootMeanDiff G ⟨v, hv⟩ lam ^ 2
      (outcomesWithDrift left lam).map (fun p ↦
        ({ p.1 with prob := (1 - q) * p.1.prob }, p.2 + step)) ++
        (outcomesWithDrift right lam).map (fun p ↦
          ({ p.1 with prob := q * p.1.prob, occupiedOffset := p.1.occupiedOffset + 1 },
            p.2 + step))

private lemma outcomesWithDrift_map_fst {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) (lam : ℝ) :
    (outcomesWithDrift t lam).map Prod.fst = t.outcomes lam := by
  induction t with
  | leaf U _ => rw [RevealTree.outcomes_leaf]; rfl
  | node U v hv _ _ left right ihl ihr =>
    simp only [outcomesWithDrift, RevealTree.outcomes_node, List.map_append, List.map_map,
      Function.comp_def]
    rw [← ihl, ← ihr]; simp [List.map_map, Function.comp_def]

private lemma outcomesWithDrift_prob_sum_one {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) (lam : ℝ) :
    ((outcomesWithDrift t lam).map (fun p ↦ p.1.prob)).sum = 1 := by
  rw [show (outcomesWithDrift t lam).map (fun p ↦ p.1.prob) = (t.outcomes lam).map (·.prob) by
    rw [← outcomesWithDrift_map_fst t lam, List.map_map]; rfl, sum_prob_outcomes_eq_one]

private lemma drift_bounds_of_mem {V : Type*} [Fintype V] {F : SimpleGraph V}
    {a C lam : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) (hC : 0 ≤ C) (hlam0 : 0 ≤ lam)
    (hstep : ∀ {U : Finset V} (v : V) (hv : v ∈ U),
      hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩ *
          (1 - hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩) *
          rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam ^ 2 ≤
        C * (((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard : ℝ) ^ a)
    {b : ℕ} (hb : 1 ≤ b) {U : Finset V} (t : RevealTree F b U) :
    ∀ p ∈ outcomesWithDrift t lam, 0 ≤ p.2 ∧ p.2 ≤ C * potential₁ F a b U := by
  induction t with
  | leaf U _ =>
    intro p hp; simp only [outcomesWithDrift, List.mem_singleton] at hp; subst hp
    exact ⟨le_rfl, mul_nonneg hC (potential₁_nonneg F ha hb U)⟩
  | node U v hv hlarge hcent left right ihl ihr =>
    intro p hp
    have hstep0 : 0 ≤ hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩ *
        (1 - hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩) *
        rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam ^ 2 :=
      mul_nonneg (hardCoreOccProb_mul_one_sub_nonneg _ _ hlam0) (sq_nonneg _)
    have hstepC := hstep v hv; have hd := (node_potential_drops ha hb hv hlarge hcent).1
    simp only [outcomesWithDrift, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · exact ⟨add_nonneg (ihl p' hp').1 hstep0, by nlinarith [(ihl p' hp').2, hstepC, hd.1]⟩
    · exact ⟨add_nonneg (ihr p' hp').1 hstep0, by nlinarith [(ihr p' hp').2, hstepC, hd.2]⟩

private lemma meanSqDev_le_potential₁ {V : Type*} [Fintype V] {F : SimpleGraph V}
    {a C lam : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) (hC : 0 ≤ C) (hlam0 : 0 ≤ lam)
    (hstep : ∀ {U : Finset V} (v : V) (hv : v ∈ U),
      hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩ *
          (1 - hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩) *
          rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam ^ 2 ≤
        C * (((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard : ℝ) ^ a)
    {b : ℕ} (hb : 1 ≤ b) {U : Finset V} (t : RevealTree F b U) :
    meanSqDev t lam ≤ C * potential₁ F a b U := by
  induction t with
  | leaf U _ =>
    rw [meanSqDev_def, RevealTree.outcomes_leaf]
    simp only [outcomeMean_def, List.map_singleton, List.sum_singleton, Nat.cast_zero, zero_add,
      sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg hC (potential₁_nonneg F ha hb U)
  | node U v hv hlarge hcent left right ihl ihr =>
    have hq0 := hardCoreOccProb_nonneg (F.induce (U : Set V)) ⟨v, hv⟩ hlam0
    have hq1 := one_sub_hardCoreOccProb_nonneg (F.induce (U : Set V)) ⟨v, hv⟩ hlam0
    have hstepC := hstep v hv; have hd := (node_potential_drops ha hb hv hlarge hcent).1
    have h1 := mul_le_mul_of_nonneg_left ihl hq1; have h2 := mul_le_mul_of_nonneg_left ihr hq0
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.1 hC) hq1
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.2 hC) hq0
    rw [meanSqDev_node F b U v hv hlarge hcent left right hlam0]; linarith

private lemma sum_var_add_drift_eq_hardCoreVar {V : Type*} [Fintype V] (F : SimpleGraph V)
    (b : ℕ) {U : Finset V} (t : RevealTree F b U) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((outcomesWithDrift t lam).map fun p ↦ p.1.prob * (outcomeVar F p.1 lam + p.2)).sum =
      hardCoreVar (F.induce (U : Set V)) lam := by
  induction t with
  | leaf U _ => simp [outcomesWithDrift, outcomeVar_def]
  | node U v hv _ _ left right ihl ihr =>
    let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
    let step := q * (1 - q) * rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam ^ 2
    obtain ⟨_, _, _, hv_eq⟩ := step_moments_induce F U v hv hlam
    simp only [outcomesWithDrift, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, outcomeVar_with']
    rw [show (fun p : RevealOutcome V × ℝ ↦
          (1 - q) * p.1.prob * (outcomeVar F p.1 lam + (p.2 + step))) =
          fun p ↦ (1 - q) * (p.1.prob * (outcomeVar F p.1 lam + p.2) + step * p.1.prob) by
        ext p; ring,
      show (fun p : RevealOutcome V × ℝ ↦
          q * p.1.prob * (outcomeVar F p.1 lam + (p.2 + step))) =
          fun p ↦ q * (p.1.prob * (outcomeVar F p.1 lam + p.2) + step * p.1.prob) by
        ext p; ring,
      list_sum_map_mul_left', list_sum_map_mul_left', list_sum_map_add', list_sum_map_add',
      list_sum_map_mul_left', list_sum_map_mul_left',
      outcomesWithDrift_prob_sum_one left lam, outcomesWithDrift_prob_sum_one right lam,
      ihl, ihr, hv_eq]; ring

private lemma varDriftSqDev_le_potential₂ {V : Type*} [Fintype V] {F : SimpleGraph V}
    {a C lam : ℝ} (ha : a ∈ Set.Ioo (2 / 3 : ℝ) 1) (hC : 0 ≤ C) (hlam0 : 0 ≤ lam)
    (hstep : ∀ {U : Finset V} (v : V) (hv : v ∈ U),
      hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩ *
          (1 - hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩) *
          rootVarDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam ^ 2 ≤
        C * (((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard : ℝ) ^ (2 * a))
    {b : ℕ} (hb : 1 ≤ b) {U : Finset V} (t : RevealTree F b U) :
    ((outcomesWithDrift t lam).map fun p ↦
        p.1.prob * (outcomeVar F p.1 lam + p.2 - hardCoreVar (F.induce (U : Set V)) lam) ^ 2).sum ≤
      C * potential₂ F a U := by
  induction t with
  | leaf U _ =>
    simp only [outcomesWithDrift, outcomeVar_def, List.map_singleton, List.sum_singleton, add_zero,
      sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg hC (potential₂_nonneg F ha U)
  | node U v hv hlarge hcent left right ihl ihr =>
    let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
    let σ := hardCoreVar (F.induce (U : Set V)) lam
    let σ₀ := hardCoreVar (F.induce (revealAbsentSet U v : Set V)) lam
    let σ₁ := hardCoreVar (F.induce (revealOccupiedSet F U v : Set V)) lam
    let γ := rootVarDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam
    let step := q * (1 - q) * rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam ^ 2
    obtain ⟨_, hγ0, _, hσ_eq0⟩ := step_moments_induce F U v hv hlam0
    have hγ : γ = σ₁ - σ₀ := hγ0
    have hσ_eq : σ = σ₀ + q * γ + step := by
      dsimp only [σ, σ₀, σ₁, γ, step, q] at hγ hσ_eq0 ⊢; rw [hσ_eq0, hγ]; ring
    have hsplit : ((outcomesWithDrift (RevealTree.node U v hv hlarge hcent left right) lam).map
        fun p ↦ p.1.prob * (outcomeVar F p.1 lam + p.2 - σ) ^ 2).sum =
        (1 - q) * ((outcomesWithDrift left lam).map fun p ↦
            p.1.prob * (outcomeVar F p.1 lam + p.2 - σ₀) ^ 2).sum +
          q * ((outcomesWithDrift right lam).map fun p ↦
            p.1.prob * (outcomeVar F p.1 lam + p.2 - σ₁) ^ 2).sum + q * (1 - q) * γ ^ 2 := by
      simp only [outcomesWithDrift, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, outcomeVar_with']
      simpa only [add_assoc] using split_centered_sq_sum
        (outcomesWithDrift left lam) (outcomesWithDrift right lam)
        (fun p ↦ p.1.prob) (fun p ↦ p.1.prob)
        (fun p ↦ outcomeVar F p.1 lam + p.2) (fun p ↦ outcomeVar F p.1 lam + p.2)
        q σ₀ σ₁ σ step step γ (outcomesWithDrift_prob_sum_one left lam)
        (outcomesWithDrift_prob_sum_one right lam) (sum_var_add_drift_eq_hardCoreVar F b left hlam0)
        (sum_var_add_drift_eq_hardCoreVar F b right hlam0)
        (by rw [hσ_eq]; ring) (by rw [hσ_eq, hγ]; ring)
    have hq0 := hardCoreOccProb_nonneg (F.induce (U : Set V)) ⟨v, hv⟩ hlam0
    have hq1 := one_sub_hardCoreOccProb_nonneg (F.induce (U : Set V)) ⟨v, hv⟩ hlam0
    have hstepγ := hstep v hv; have hd := (node_potential_drops ha hb hv hlarge hcent).2
    have h1 := mul_le_mul_of_nonneg_left ihl hq1; have h2 := mul_le_mul_of_nonneg_left ihr hq0
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.1 hC) hq1
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.2 hC) hq0
    rw [show hardCoreVar (F.induce (U : Set V)) lam = σ from rfl, hsplit]
    dsimp only [q, γ, σ₀, σ₁] at h1 h2 hm1 hm2 hstepγ ⊢; linarith

private lemma sq_sum_mul_abs_le_sum_mul_sq {α : Type*} (l : List α) (w x : α → ℝ)
    (hw : ∀ a ∈ l, 0 ≤ w a) :
    (l.map fun a ↦ w a * |x a|).sum ^ 2 ≤ (l.map w).sum * (l.map fun a ↦ w a * x a ^ 2).sum := by
  have hcross : ∀ (c : ℝ) (t : List α), (∀ a ∈ t, 0 ≤ w a) →
      2 * c * (t.map fun a ↦ w a * |x a|).sum ≤
        c ^ 2 * (t.map w).sum + (t.map fun a ↦ w a * x a ^ 2).sum := by
    intro c t ht; induction t with
    | nil => simp
    | cons y t ih =>
      have hwy := ht y List.mem_cons_self
      have iht := ih fun a ha ↦ ht a (List.mem_cons_of_mem y ha)
      have h2 : 2 * c * (w y * |x y|) ≤ w y * (c ^ 2 + x y ^ 2) := by
        nlinarith [sq_nonneg (c - |x y|), sq_abs (x y)]
      simp only [List.map_cons, List.sum_cons] at iht ⊢; linarith
  induction l with
  | nil => simp
  | cons y l ih =>
    have hwy := hw y List.mem_cons_self
    have hwl : ∀ a ∈ l, 0 ≤ w a := fun a ha ↦ hw a (List.mem_cons_of_mem y ha)
    have hwcr := mul_le_mul_of_nonneg_left (hcross |x y| l hwl) hwy; rw [sq_abs] at hwcr
    have hsq : (w y * |x y|) ^ 2 = w y ^ 2 * x y ^ 2 := by rw [mul_pow, sq_abs]
    simp only [List.map_cons, List.sum_cons] at hwcr ⊢; linarith [ih hwl]

section UniverseBound

universe u

private lemma node_root_moment_bounds {V : Type u} {F : SimpleGraph V}
    (hF : F.IsAcyclic) {a C : ℝ}
    (hbound : ∀ {W : Type u} [Fintype W] (T : SimpleGraph W), T.IsTree →
      ∀ (w : W) (lam : ℝ), lam ∈ fugacityInterval →
        hardCoreOccProb T lam w * (1 - hardCoreOccProb T lam w) * rootMeanDiff T w lam ^ 2 ≤
          C * (Fintype.card W : ℝ) ^ a ∧
        hardCoreOccProb T lam w * (1 - hardCoreOccProb T lam w) * rootVarDiff T w lam ^ 2 ≤
          C * (Fintype.card W : ℝ) ^ (2 * a))
    {U : Finset V} (v : V) (hv : v ∈ U) {lam : ℝ} (hlam : lam ∈ fugacityInterval) :
    let G := F.induce (U : Set V)
    let vU : ↥U := ⟨v, hv⟩
    let m₀ := (G.connectedComponentMk vU).supp.ncard
    hardCoreOccProb G lam vU * (1 - hardCoreOccProb G lam vU) * rootMeanDiff G vU lam ^ 2 ≤
        C * (m₀ : ℝ) ^ a ∧
      hardCoreOccProb G lam vU * (1 - hardCoreOccProb G lam vU) * rootVarDiff G vU lam ^ 2 ≤
        C * (m₀ : ℝ) ^ (2 * a) := by
  let G := F.induce (U : Set V); let vU : ↥U := ⟨v, hv⟩
  let c₀ := G.connectedComponentMk vU; let T₀ := G.induce (componentFinset c₀ : Set ↥U)
  let v₀ : ↥(componentFinset c₀ : Set ↥U) :=
    ⟨vU, Finset.mem_coe.mpr (mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem)⟩
  have hG_acyc : G.IsAcyclic := hF.comap (Embedding.induce (G := F) (U : Set V)).toHom
    (Embedding.induce (G := F) (U : Set V)).injective
  have hiso := root_quantities_induce_component G vU (nonneg_of_mem_fugacityInterval hlam)
  have hcard : Fintype.card ↥(componentFinset c₀ : Set ↥U) = c₀.supp.ncard := by
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using card_componentFinset c₀
  have hb := hbound T₀ (acyclic_induce_component_isTree hG_acyc c₀) v₀ lam hlam
  have h1 : hardCoreOccProb G lam vU = hardCoreOccProb T₀ lam v₀ := by
    have h := hiso.1; dsimp only [T₀, v₀, c₀, G, vU] at h ⊢; convert h
  have h2 : rootMeanDiff G vU lam = rootMeanDiff T₀ v₀ lam := by
    have h := hiso.2.1; dsimp only [T₀, v₀, c₀, G, vU] at h ⊢; convert h
  have h3 : rootVarDiff G vU lam = rootVarDiff T₀ v₀ lam := by
    have h := hiso.2.2; dsimp only [T₀, v₀, c₀, G, vU] at h ⊢; convert h
  exact ⟨by rw [h1, h2]; exact hb.1.trans_eq (by rw [hcard]),
    by rw [h1, h3]; exact hb.2.trans_eq (by rw [hcard])⟩

/-- Terminal mean and variance stability bounds along the deterministic centroid reveal process
(`eq:terminal-stability`): there exist $a \in (2/3, 1)$ and $C_1, C_2 > 0$ such that for every
finite forest $F$ on $n$ vertices, every $b \ge 1$, and every $\lambda \in [1/4, 12]$,
$\mathbb{E}(M - \mu)^2 \le C_1 n b^{a - 1}$ and
$\mathbb{E}|S - \sigma^2| \le C_2 (n^a + n b^{a - 1})$. -/
theorem exists_reveal_stability_bounds :
    ∃ a ∈ Set.Ioo (2 / 3 : ℝ) 1, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {V : Type u} [Fintype V] (F : SimpleGraph V) (hF : F.IsAcyclic)
        (b : ℕ), 1 ≤ b → ∀ (lam : ℝ), lam ∈ fugacityInterval →
          let t := buildRevealTree F hF b Finset.univ
          ((t.outcomes lam).map fun o ↦
              o.prob * (outcomeMean F o lam - hardCoreMean F lam) ^ 2).sum ≤
            C₁ * (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1) ∧
          ((t.outcomes lam).map fun o ↦
              o.prob * |outcomeVar F o lam - hardCoreVar F lam|).sum ≤
            C₂ * ((Fintype.card V : ℝ) ^ a +
              (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1)) := by
  obtain ⟨a, ha, C₀, hC₀, hbound⟩ := exists_root_moment_bounds.{u}
  have hd₁ := one_sub_two_rpow_pos ha; have hd₂ := one_sub_two_rpow_neg_pos ha
  let C₁ : ℝ := C₀ / (1 - (2 : ℝ) ^ (a - 1))
  let C₂ : ℝ := max (Real.sqrt (C₀ / (1 - (2 : ℝ) ^ (-(2 * a - 1))))) C₁
  have hC₁ : 0 < C₁ := div_pos hC₀ hd₁
  refine ⟨a, ha, C₁, C₂, hC₁, lt_of_lt_of_le hC₁ (le_max_right _ _),
    fun {V} _ F hF b hb lam hlam ↦ ?_⟩
  have hlam0 := nonneg_of_mem_fugacityInterval hlam
  let t := buildRevealTree F hF b Finset.univ
  let σU := hardCoreVar (F.induce ((Finset.univ : Finset V) : Set V)) lam
  let Dmax := C₁ * (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1)
  have hstep₁ : ∀ {U : Finset V} (v : V) (hv : v ∈ U), _ :=
    fun v hv ↦ (node_root_moment_bounds hF hbound v hv hlam).1
  have hstep₂ : ∀ {U : Finset V} (v : V) (hv : v ∈ U), _ :=
    fun v hv ↦ (node_root_moment_bounds hF hbound v hv hlam).2
  have hmean_stab : ((t.outcomes lam).map fun o ↦
      o.prob * (outcomeMean F o lam - hardCoreMean F lam) ^ 2).sum ≤ Dmax := by
    rw [← hardCoreMean_iso (induceUnivIso F) hlam0, ← meanSqDev_def]
    exact (meanSqDev_le_potential₁ ha hC₀.le hlam0 hstep₁ hb t).trans
      ((mul_le_mul_of_nonneg_left (potential₁_univ_le F ha hb) hC₀.le).trans_eq
        (by dsimp [C₁, Dmax]; ring))
  have hw_nn : ∀ p ∈ outcomesWithDrift t lam, 0 ≤ p.1.prob := fun p hp ↦
    prob_nonneg_of_mem_outcomes t hlam0 p.1
      (outcomesWithDrift_map_fst t lam ▸ List.mem_map_of_mem hp)
  have hcs := sq_sum_mul_abs_le_sum_mul_sq (outcomesWithDrift t lam) (fun p ↦ p.1.prob)
    (fun p ↦ outcomeVar F p.1 lam + p.2 - σU) hw_nn
  rw [outcomesWithDrift_prob_sum_one t lam, one_mul] at hcs
  have hvar2 := (varDriftSqDev_le_potential₂ ha hC₀.le hlam0 hstep₂ hb t).trans
    (mul_le_mul_of_nonneg_left (potential₂_univ_le F ha) hC₀.le)
  have hsqrt_le : ((outcomesWithDrift t lam).map fun p ↦
      p.1.prob * |outcomeVar F p.1 lam + p.2 - σU|).sum ≤
      Real.sqrt (C₀ / (1 - (2 : ℝ) ^ (-(2 * a - 1)))) * (Fintype.card V : ℝ) ^ a := by
    refine (Real.le_sqrt_of_sq_le (hcs.trans hvar2)).trans ?_
    have hmul : C₀ * ((Fintype.card V : ℝ) ^ (2 * a) / (1 - (2 : ℝ) ^ (-(2 * a - 1)))) =
        (C₀ / (1 - (2 : ℝ) ^ (-(2 * a - 1)))) * ((Fintype.card V : ℝ) ^ a) ^ 2 := by
      rw [← Real.rpow_natCast ((Fintype.card V : ℝ) ^ a) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf
    rw [hmul, Real.sqrt_mul (div_nonneg hC₀.le hd₂.le),
      Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hsum_tri : ((outcomesWithDrift t lam).map fun p ↦
      p.1.prob * |outcomeVar F p.1 lam - σU|).sum ≤
      ((outcomesWithDrift t lam).map fun p ↦
        p.1.prob * |outcomeVar F p.1 lam + p.2 - σU|).sum + Dmax := by
    have hpt : ∀ p ∈ outcomesWithDrift t lam, p.1.prob * |outcomeVar F p.1 lam - σU| ≤
        p.1.prob * |outcomeVar F p.1 lam + p.2 - σU| + Dmax * p.1.prob := fun p hp ↦ by
      have hd := drift_bounds_of_mem ha hC₀.le hlam0 hstep₁ hb t p hp
      have hd1 : p.2 ≤ Dmax := hd.2.trans
        ((mul_le_mul_of_nonneg_left (potential₁_univ_le F ha hb) hC₀.le).trans_eq
          (by dsimp [C₁, Dmax]; ring))
      have htri : |outcomeVar F p.1 lam - σU| ≤ |outcomeVar F p.1 lam + p.2 - σU| + p.2 := by
        simpa [sub_eq_add_neg, add_assoc, abs_neg, abs_of_nonneg hd.1] using
          abs_add_le (outcomeVar F p.1 lam + p.2 - σU) (-p.2)
      nlinarith [hw_nn p hp]
    calc ((outcomesWithDrift t lam).map fun p ↦ p.1.prob * |outcomeVar F p.1 lam - σU|).sum
        ≤ ((outcomesWithDrift t lam).map fun p ↦
            p.1.prob * |outcomeVar F p.1 lam + p.2 - σU| + Dmax * p.1.prob).sum :=
          list_sum_map_le' _ hpt
      _ = _ := by rw [list_sum_map_add', list_sum_map_mul_left',
          outcomesWithDrift_prob_sum_one t lam, mul_one]
  have hmap_lhs :
      ((t.outcomes lam).map fun o ↦ o.prob * |outcomeVar F o lam - hardCoreVar F lam|).sum =
      ((outcomesWithDrift t lam).map fun p ↦ p.1.prob * |outcomeVar F p.1 lam - σU|).sum := by
    rw [← outcomesWithDrift_map_fst t lam, List.map_map,
      ← hardCoreVar_iso (induceUnivIso F) hlam0]; rfl
  refine ⟨hmean_stab, ?_⟩; rw [hmap_lhs]
  refine hsum_tri.trans ((add_le_add hsqrt_le le_rfl).trans ?_)
  have hn_nn : 0 ≤ (Fintype.card V : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnb_nn : 0 ≤ (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc Real.sqrt (C₀ / (1 - (2 : ℝ) ^ (-(2 * a - 1)))) * (Fintype.card V : ℝ) ^ a + Dmax
      ≤ C₂ * (Fintype.card V : ℝ) ^ a + C₂ * ((Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_nn)
          (by dsimp [Dmax]; rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnb_nn)
    _ = C₂ * ((Fintype.card V : ℝ) ^ a + (Fintype.card V : ℝ) * (b : ℝ) ^ (a - 1)) := by ring

end UniverseBound

end TerminalStability

/-! ### 2. Uniform Linear Variance Bounds -/

section LinearVariance

/-- Uniform linear variance upper bound $\sigma^2 \le C n$ for finite forests over all fugacities
in `fugacityInterval`. -/
theorem exists_acyclic_hardCoreVar_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] (F : SimpleGraph V),
      F.IsAcyclic → ∀ lam ∈ fugacityInterval,
        hardCoreVar F lam ≤ C * (Fintype.card V : ℝ) := by
  obtain ⟨a, _, C₁, _, hC₁, _, hstab⟩ := exists_reveal_stability_bounds
  refine ⟨1 / 4 + C₁, by linarith, fun {V} _ F hF lam hlam ↦ ?_⟩
  have hlam0 := nonneg_of_mem_fugacityInterval hlam
  let t := buildRevealTree F hF 1 Finset.univ
  have hvar := hardCoreVar_eq_expected_terminal_add_meanVar F 1 t hlam0
  have hm := (hstab F hF 1 le_rfl lam hlam).1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hm
  have hS_le : ((t.outcomes lam).map fun o ↦ o.prob * outcomeVar F o lam).sum ≤
      (Fintype.card V : ℝ) / 4 := by
    have hpt : ∀ o ∈ t.outcomes lam, o.prob * outcomeVar F o lam ≤
        ((Fintype.card V : ℝ) / 4) * o.prob := fun o ho ↦ by
      have hcard : Fintype.card ↥(o.active : Set V) ≤ Fintype.card V := by
        simpa only [Finset.coe_sort_coe, Fintype.card_coe] using Finset.card_le_univ o.active
      have hvar_o : outcomeVar F o lam ≤ (Fintype.card V : ℝ) / 4 := by
        rw [outcomeVar_def]
        exact (hardCoreVar_le_of_hasSmallComponents_one (F.induce (o.active : Set V))
          (hasSmallComponents_of_mem_outcomes t lam o ho) hlam0).trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num))
      nlinarith [prob_nonneg_of_mem_outcomes t hlam0 o ho]
    simpa [list_sum_map_mul_left', sum_prob_outcomes_eq_one t lam] using
      list_sum_map_le' (t.outcomes lam) hpt
  linarith

/-- Uniform two-sided linear variance bounds $c n \le \sigma^2 \le C n$ (`eq:linear-variance`) for
all finite forests $F$ on $n$ vertices and all fugacities $\lambda \in [1/4, 12]$. -/
theorem exists_linear_variance_bounds :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ {V : Type*} [Fintype V] (F : SimpleGraph V),
      F.IsAcyclic → ∀ lam ∈ fugacityInterval,
        c * (Fintype.card V : ℝ) ≤ hardCoreVar F lam ∧
          hardCoreVar F lam ≤ C * (Fintype.card V : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := exists_acyclic_hardCoreVar_lower_bound
  obtain ⟨C₀, _, hhigh⟩ := exists_acyclic_hardCoreVar_upper_bound
  refine ⟨c, max C₀ (c + 1), hc, lt_of_lt_of_le (by linarith) (le_max_right _ _),
    fun {V} _ F hF lam hlam ↦ ⟨hlow F hF lam hlam, (hhigh F hF lam hlam).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)

end LinearVariance

end Papers.arxiv_2609_20961
