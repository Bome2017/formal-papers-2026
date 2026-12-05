module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.BranchBounds
public import Papers.arxiv_2604_06818.Corona
public import Papers.arxiv_2604_06818.TreeBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Characterizations for Strong Roman $k$-Domination

Complete characterization of extremal trees for all `k ≥ 2` and extremal connected graphs for
`k ∈ {2, 4, 6}` achieving the sharp upper bound of Theorem `\label{3.3}` and Corollary
`\label{3.5}`, with explicit `C_4 ∘ K_1` counterexamples for odd `k ≥ 3` and even `k ≥ 8`.

## Main declarations

- **Tree characterizations**:
  `strongRomanDominationNumber_eq_iff_isP5BranchTree`,
  `strongRomanDominationNumber_eight_eq_iff_isP45BranchTree`,
  `strongRomanDominationNumber_eq_iff_isP4BranchTree`,
  `strongRomanDominationNumber_eq_iff_of_isTree`,
  `strongRomanDominationNumber_rat_eq_iff_of_isTree`.
- **Connected graph characterization for `k ∈ {2, 4, 6}` and unified `←` for `k ≥ 2`**:
  `strongRomanDominationNumber_eq_iff_cycleFive_or_isP5BranchGraph`,
  `strongRomanDominationNumber_rat_eq_iff_cycleFive_or_isP5BranchGraph`,
  `strongRomanDominationNumber_eq_of_branch_or_cycleFive`,
  `strongRomanDominationNumber_rat_eq_of_branch_or_cycleFive`.
- **Standing-hypothesis witness and literal refutation**:
  `nonvacuity_standing_hypotheses`, `not_strongRomanDominationNumber_eq_iff_branch_or_cycleFive`,
  `strongRomanDominationNumber_cycleGraph_four_corona_bot_counterexample`.

## Source correspondence

Anchored to `manuscript.tex`:
Theorem `\label{3.7}` (lines 490–498, proof lines 499–760).

## Formalization Notes

See `Papers/arxiv_2604_06818/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the `C_4 ∘ K_1` counterexamples refuting the non-tree `→` direction of `\label{3.7}` when
`k ≥ 3` is odd or `k ≥ 8` is even.
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Sector-Attachment Rooted-Product Helpers -/

section RootedAttachment

private def isP4Two : ∀ {b : Bool}, p45Type b → Prop
  | false, x => x = 2
  | true, _ => False

private theorem exists_adj_of_connected {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.Connected)
    (hm : 2 ≤ m) (i₀ : Fin m) : ∃ j₁ : Fin m, H.Adj i₀ j₁ ∧ j₁ ≠ i₀ := by
  obtain ⟨i₁, _, hi₁_ne⟩ :=
    Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin m))) (by simp; omega) i₀
  obtain ⟨w⟩ := hH i₀ i₁
  cases w with
  | nil => exact absurd rfl hi₁_ne.symm
  | @cons _ j₁ _ hadj _ => exact ⟨j₁, hadj, H.ne_of_adj hadj.symm⟩

private def attachZeroGraph {m : ℕ} (H : SimpleGraph (Fin m)) (i₀ : Fin m) :
    SimpleGraph (Fin (m + 1)) where
  Adj a b :=
    (∃ i j : Fin m, a = i.succ ∧ b = j.succ ∧ H.Adj i j) ∨
      (a = 0 ∧ b = i₀.succ) ∨ (a = i₀.succ ∧ b = 0)
  symm := ⟨by
    rintro a b (⟨i, j, rfl, rfl, hij⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨j, i, rfl, rfl, hij.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    rintro a (⟨i, j, rfl, h2, hij⟩ | ⟨rfl, h2⟩ | ⟨h1, rfl⟩)
    · obtain rfl := Fin.succ_inj.mp h2; exact H.loopless.irrefl i hij
    · exact Fin.succ_ne_zero i₀ h2.symm
    · exact Fin.succ_ne_zero i₀ h1.symm⟩

private theorem connected_attachZeroGraph {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.Connected)
    (i₀ : Fin m) : (attachZeroGraph H i₀).Connected := by
  let emb : H ↪g attachZeroGraph H i₀ :=
    { toFun := Fin.succ, inj' := Fin.succ_injective m
      map_rel_iff' := fun {a b} ↦ ⟨by
        rintro (⟨i, j, hi, hj, hij⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · obtain rfl := Fin.succ_inj.mp hi; obtain rfl := Fin.succ_inj.mp hj; exact hij
        · exact absurd h1 (Fin.succ_ne_zero _)
        · exact absurd h2 (Fin.succ_ne_zero _), fun h ↦ Or.inl ⟨a, b, rfl, rfl, h⟩⟩ }
  have to_i₀ : ∀ a : Fin (m + 1), (attachZeroGraph H i₀).Reachable a i₀.succ :=
    Fin.cases (Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun i ↦ (hH i i₀).map emb.toHom)
  exact ⟨fun a b ↦ (to_i₀ a).trans (to_i₀ b).symm⟩

private theorem false_of_isP4Two : ∀ {b : Bool} {x : p45Type b}, isP4Two x → b = false
  | false, _, _ => rfl
  | true, _, h => False.elim h

private theorem attach_p45_sector {V : Type*} {T : SimpleGraph V} {S : Set V}
    {u p : V} (hu : u ∈ S) (hp : p ∈ (Sᶜ : Set V))
    (hcross : ∀ (a : S) (b : (Sᶜ : Set V)), T.Adj a.1 b.1 ↔ a.1 = u ∧ b.1 = p)
    {m : ℕ} {H : SimpleGraph (Fin m)} {idx : Fin m → Bool}
    (e'' : T.induce (Sᶜ : Set V) ≃g
      rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i)))
    {i₀ : Fin m} (he''p : e'' ⟨p, hp⟩ = ⟨i₀, p45Root (idx i₀)⟩)
    {b₀ : Bool} (e' : T.induce S ≃g p45Graph b₀) (he'u : e' ⟨u, hu⟩ = p45Root b₀) :
    Nonempty (T ≃g rootedProduct (attachZeroGraph H i₀)
      (fun j ↦ p45Graph (Fin.cases b₀ idx j)) (fun j ↦ p45Root (Fin.cases b₀ idx j))) := by
  classical
  let idx' : Fin (m + 1) → Bool := Fin.cases b₀ idx
  let P' := rootedProduct (attachZeroGraph H i₀)
    (fun j ↦ p45Graph (idx' j)) (fun j ↦ p45Root (idx' j))
  let toF : V → (j : Fin (m + 1)) × p45Type (idx' j) := fun v ↦
    if hv : v ∈ S then ⟨0, e' ⟨v, hv⟩⟩ else ⟨(e'' ⟨v, hv⟩).1.succ, (e'' ⟨v, hv⟩).2⟩
  let invF : ((j : Fin (m + 1)) × p45Type (idx' j)) → V := fun ⟨j, x⟩ ↦
    Fin.cases (motive := fun j ↦ p45Type (idx' j) → V)
      (fun x ↦ (e'.symm x).1) (fun i x ↦ (e''.symm ⟨i, x⟩).1) j x
  have hA0 : ∀ k : Fin m, (attachZeroGraph H i₀).Adj 0 k.succ ↔ k = i₀ := fun k ↦ by
    refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨rfl, congrArg Fin.succ h⟩)⟩
    rintro (⟨i, _, hi, _⟩ | ⟨_, hk⟩ | ⟨h0, _⟩)
    · exact absurd hi.symm (Fin.succ_ne_zero i)
    · exact Fin.succ_inj.mp hk
    · exact absurd h0.symm (Fin.succ_ne_zero i₀)
  have cross_iff : ∀ (a b : V) (ha : a ∈ S) (hb : b ∉ S), T.Adj a b ↔ P'.Adj (toF a) (toF b) := by
    intro a b ha hb
    simp only [toF, ha, hb, ↓reduceDIte]
    rw [hcross ⟨a, ha⟩ ⟨b, hb⟩, rootedProduct_adj_of_fst_ne _ _ _ (Fin.succ_ne_zero _).symm,
      hA0]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      rw [he'u, he''p]; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨hi1, ha_eq, hb_eq⟩
      have ha' : (⟨a, ha⟩ : S) = ⟨u, hu⟩ := e'.injective (ha_eq.trans he'u.symm)
      have hb' : (⟨b, hb⟩ : (Sᶜ : Set V)) = ⟨p, hp⟩ := e''.injective <| by
        rcases hq : e'' ⟨b, hb⟩ with ⟨j, y⟩
        rw [hq] at hi1 hb_eq
        dsimp only at hi1 hb_eq
        subst hi1
        have hy : y = p45Root (idx j) := hb_eq
        subst hy
        exact he''p.symm
      exact ⟨congrArg Subtype.val ha', congrArg Subtype.val hb'⟩
  refine ⟨{
    toFun := toF, invFun := invF
    left_inv := fun v ↦ by
      by_cases hv : v ∈ S <;> simp [toF, invF, hv]
    right_inv := fun ⟨j, x⟩ ↦ by
      refine Fin.cases (fun x ↦ ?_) (fun i x ↦ ?_) j x
      · have hmem : (e'.symm x).1 ∈ S := (e'.symm x).2
        simp only [invF, toF, Fin.cases_zero, hmem, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (e'.apply_symm_apply x))
      · have hmem : (e''.symm ⟨i, x⟩).1 ∉ S := (e''.symm ⟨i, x⟩).2
        simp only [invF, toF, Fin.cases_succ, hmem, ↓reduceDIte]
        rw [e''.apply_symm_apply]
    map_rel_iff' := fun {a b} ↦ by
      simp only [Equiv.coe_fn_mk]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp only [toF, ha, hb, ↓reduceDIte]
        exact rootedProduct_adj_mk_same.trans e'.map_adj_iff
      · exact (cross_iff a b ha hb).symm
      · rw [T.adj_comm, P'.adj_comm]; exact (cross_iff b a hb ha).symm
      · simp only [toF, ha, hb, ↓reduceDIte]
        have hT_iff :
            (rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i))).Adj
              (e'' ⟨a, ha⟩) (e'' ⟨b, hb⟩) ↔ T.Adj a b := by
          simpa using e''.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
        rw [← hT_iff]
        have hpair : ∀ (qa qb : (i : Fin m) × p45Type (idx i)),
            P'.Adj ⟨qa.1.succ, qa.2⟩ ⟨qb.1.succ, qb.2⟩ ↔
              (rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i))).Adj
                qa qb := by
          rintro ⟨ia, xa⟩ ⟨ib, xb⟩
          by_cases hij : ia = ib
          · subst hij
            simp [P', idx']
          · rw [rootedProduct_adj_of_fst_ne _ _ _ (Fin.succ_inj.ne.mpr hij),
              rootedProduct_adj_of_fst_ne _ _ _ hij]
            simp [attachZeroGraph, Fin.succ_ne_zero, Fin.succ_inj, idx']
        exact hpair (e'' ⟨a, ha⟩) (e'' ⟨b, hb⟩) }⟩

private theorem sector_treeParent_notMem_and_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} (hur : u ≠ r) :
    hT.treeParent r u ∈ ((hT.sector r u)ᶜ : Set V) ∧
      ∀ (a : hT.sector r u) (b : ((hT.sector r u)ᶜ : Set V)),
        T.Adj a.1 b.1 ↔ a.1 = u ∧ b.1 = hT.treeParent r u := by
  refine ⟨fun hmem ↦ ?_, fun a b ↦ sector_compl_adj_iff hT hur a.2 b.2⟩
  have h1 := (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hur)).2
  have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hmem
  omega

private theorem reverse_single_p4_root {V : Type*} {T : SimpleGraph V}
    {H : SimpleGraph (Fin 1)} {idx : Fin 1 → Bool}
    (e'' : T ≃g rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i)))
    {v : V} {x₀ : p45Type (idx 0)} (hv : e'' v = ⟨0, x₀⟩) (hx₀2 : isP4Two x₀) :
    ∃ e''₁ : T ≃g rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i)),
      e''₁ v = ⟨0, p45Root (idx 0)⟩ := by
  have hidx_eq : idx = fun _ ↦ false :=
    funext fun i ↦ Subsingleton.elim i 0 ▸ false_of_isP4Two hx₀2
  subst hidx_eq
  obtain rfl : x₀ = 2 := hx₀2
  let uIso := rootedProductUniqueIso H (fun _ : Fin 1 ↦ pathGraph 4) (fun _ ↦ 1)
  refine ⟨e''.trans (uIso.trans ((TauCeti.pathGraphRevIso 4).trans uIso.symm)), ?_⟩
  simp only [RelIso.trans_apply, hv]; change uIso.symm (TauCeti.pathGraphRevIso 4 2) = ⟨0, 1⟩
  have h3 : TauCeti.pathGraphRevIso 4 2 = 1 := by rw [TauCeti.pathGraphRevIso_apply]; decide
  rw [h3]; rfl

end RootedAttachment

/-! ### 2. Perturbation Tables & Non-Root Tree Attachment -/

section TreePerturbations

private def p5NonRootBase (x₀ x : Fin 5) : ℕ :=
  if x₀ = 0 then (if x = 1 then 1 else if x = 3 then 2 else 0)
  else if x₀ = 1 then (if x = 0 then 1 else if x = 3 then 2 else 0)
  else if x₀ = 3 then (if x = 1 then 2 else if x = 4 then 1 else 0)
  else if x₀ = 4 then (if x = 1 then 2 else if x = 3 then 1 else 0)
  else 0

private theorem p5NonRootBase_spec :
    ∀ x₀ : Fin 5, x₀ ≠ 2 → (∑ x : Fin 5, p5NonRootBase x₀ x = 3) ∧
      (∀ x : Fin 5, p5NonRootBase x₀ x ≤ 2) ∧
      (∀ x : Fin 5, x ≠ x₀ → p5NonRootBase x₀ x = 0 →
        ∃ y : Fin 5, (pathGraph 5).Adj x y ∧ p5NonRootBase x₀ y = 2) := by decide

private def p4NonRootBase (x₀ x : Fin 4) : ℕ :=
  if x₀ = 0 then (if x = 1 ∨ x = 3 then 1 else 0)
  else if x₀ = 2 then (if x = 0 ∨ x = 3 then 1 else 0)
  else (if x = 0 ∨ x = 2 then 1 else 0)

private theorem p4NonRootBase_spec (x₀ : Fin 4) (hx₀ : x₀ ≠ 1) :
    (∑ x : Fin 4, p4NonRootBase x₀ x = 2) ∧ (∀ x : Fin 4, p4NonRootBase x₀ x ≤ 1) ∧
      (∀ x : Fin 4, x ≠ x₀ → p4NonRootBase x₀ x = 0 →
        (x₀ = 2 ∧ x = 1 ∧ p4NonRootBase x₀ 0 = 1) ∨
          ∃ a c : Fin 4, a ≠ c ∧ (pathGraph 4).Adj x a ∧ (pathGraph 4).Adj x c ∧
            p4NonRootBase x₀ a = 1 ∧ p4NonRootBase x₀ c = 1) := by
  fin_cases x₀
  · exact ⟨by decide, by decide, fun x hx h0 ↦ by
      fin_cases x <;> [exact absurd rfl hx; exact absurd h0 (by decide);
        exact Or.inr ⟨1, 3, by decide⟩; exact absurd h0 (by decide)]⟩
  · exact absurd rfl hx₀
  · exact ⟨by decide, by decide, fun x hx h0 ↦ by
      fin_cases x <;> [exact absurd h0 (by decide); exact Or.inl ⟨rfl, rfl, rfl⟩;
        exact absurd rfl hx; exact absurd h0 (by decide)]⟩
  · exact ⟨by decide, by decide, fun x hx h0 ↦ by
      fin_cases x <;> [exact absurd h0 (by decide); exact Or.inr ⟨0, 2, by decide⟩;
        exact absurd h0 (by decide); exact absurd rfl hx]⟩

private def p45OptFun (k : ℕ) : ∀ b : Bool, p45Type b → ℕ
  | false => fun x ↦ p4BranchFun k (TauCeti.pathGraphRevIso 4 x)
  | true => if k = 8 then p5EightBranchFun else p5EvenBranchFun k

private theorem p45OptFun_isStrong {k : ℕ} (b : Bool)
    (ht : b = true → k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    (p45Graph b).IsStrongRomanDomFunc k (p45OptFun k b) := by
  cases b with
  | false =>
    exact Iso.isStrongRomanDomFunc_comp_iff (TauCeti.pathGraphRevIso 4) |>.mpr
      (isStrongRomanDomFunc_p4BranchFun k)
  | true =>
    rcases show (k = 2 ∨ k = 4 ∨ k = 6) ∨ k = 8 from by have := ht rfl; tauto with hk246 | rfl
    · have hev : Even k := by rcases hk246 with rfl | rfl | rfl <;> decide
      have hne : k ≠ 8 := by rcases hk246 with rfl | rfl | rfl <;> omega
      simp only [p45OptFun, hne, ↓reduceIte]; exact isStrongRomanDomFunc_p5EvenBranchFun hev
    · simp only [p45OptFun, ↓reduceIte]; exact isStrongRomanDomFunc_p5EightBranchFun

private theorem exists_p45_nonroot_local {b₀ b₁ : Bool} {k : ℕ}
    (ht : b₁ = true → k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)
    (hf : b₁ = false → (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8)
    (x₀ : p45Type b₁) (hx₀ : x₀ ≠ p45Root b₁) :
    ∃ loc : p45Type b₁ → ℕ,
      strongRomanDen k * ((if b₀ then 2 * k else (3 * k + 1) / 2) + ∑ x, loc x) <
        strongRomanNumer k * ((if b₀ then 5 else 4) + Fintype.card (p45Type b₁)) ∧
      (∀ x, loc x ≤ k) ∧
      ∀ x, 2 * loc x < k → x = x₀ ∨
        (isP4Two x₀ ∧ x = p45Root b₁ ∧
          ∃ y : p45Type b₁, (p45Graph b₁).Adj x y ∧ k < 2 * loc y ∧
            k ≤ (k / 2 + 1) + loc y) ∨
        ∃ S₀ : Finset (p45Type b₁),
          (∀ y ∈ S₀, (p45Graph b₁).Adj x y ∧ k < 2 * loc y) ∧ k ≤ loc x + ∑ y ∈ S₀, loc y := by
  cases b₁ with
  | false =>
    have hk_f := hf rfl
    let h := k / 2 + 1
    obtain ⟨hsum_b, hle_b, hdom_b⟩ := p4NonRootBase_spec x₀ hx₀
    have hk2 : 2 ≤ k := by rcases hk_f with ⟨_, h10⟩ | ⟨_, h3⟩ | rfl <;> omega
    refine ⟨fun x ↦ h * p4NonRootBase x₀ x, ?_, fun x ↦ ?_, fun x hlt ↦ ?_⟩
    · rw [show (∑ x : Fin 4, h * p4NonRootBase x₀ x) = 2 * h by rw [← Finset.mul_sum, hsum_b]; ring]
      have hc4 : Fintype.card (p45Type false) = 4 := by decide
      rw [hc4]
      have hne246 : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
        rcases hk_f with ⟨_, h10⟩ | ⟨ho, _⟩ | rfl
        · omega
        · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
        · decide
      obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hne246
      rw [hnum, hden]
      rcases hk_f with ⟨he, _⟩ | ⟨ho, _⟩ | rfl
      · rw [romanUpperNum_of_even he]
        cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [h] <;> omega
      · rw [romanUpperNum_of_odd ho]
        cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [h] <;> omega
      · rw [romanUpperNum_of_even (by decide)]; cases b₀ <;> decide
    · have := hle_b x; have hh_le : h ≤ k := by dsimp only [h]; omega
      nlinarith
    · by_cases hxx₀ : x = x₀
      · exact Or.inl hxx₀
      · have hx0 : p4NonRootBase x₀ x = 0 := by
          by_contra hne
          have hpos : 1 ≤ p4NonRootBase x₀ x := Nat.pos_of_ne_zero hne
          have hlt2 : k < 2 * h := by dsimp only [h]; omega
          nlinarith
        rcases hdom_b x hxx₀ hx0 with ⟨hx₀2, hx1, hb0⟩ | ⟨a, c, hac, hadja, hadjc, hba, hbc⟩
        · exact Or.inr (Or.inl ⟨hx₀2, hx1, 0, by rw [hx1]; decide,
            by dsimp only; rw [hb0]; dsimp only [h]; omega,
            by dsimp only; rw [hb0]; dsimp only [h]; omega⟩)
        · refine Or.inr (Or.inr ⟨{a, c}, ?_, ?_⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
              hba, hbc]
            exact ⟨⟨hadja, by dsimp only [h]; omega⟩, ⟨hadjc, by dsimp only [h]; omega⟩⟩
          · rw [Finset.sum_pair hac, hba, hbc]; dsimp only [h]; omega
  | true =>
    obtain ⟨q, rfl, hq1, hq4⟩ : ∃ q : ℕ, k = 2 * q ∧ 1 ≤ q ∧ q ≤ 4 := by
      rcases ht rfl with rfl | rfl | rfl | rfl <;>
        [exact ⟨1, rfl, by omega, by omega⟩; exact ⟨2, rfl, by omega, by omega⟩;
         exact ⟨3, rfl, by omega, by omega⟩; exact ⟨4, rfl, by omega, by omega⟩]
    obtain ⟨hsum5, hle5, hdom5⟩ := p5NonRootBase_spec x₀ hx₀
    refine ⟨fun x ↦ q * p5NonRootBase x₀ x, ?_, fun x ↦ by have := hle5 x; nlinarith,
      fun x hlt ↦ ?_⟩
    · rw [show (∑ x : Fin 5, q * p5NonRootBase x₀ x) = 3 * q by
        rw [← Finset.mul_sum, hsum5]; ring]
      have hc5 : Fintype.card (p45Type true) = 5 := by decide
      rw [hc5]
      rcases show (q = 1 ∨ q = 2 ∨ q = 3) ∨ q = 4 from by omega with hq123 | rfl
      · have hk246 : 2 * q = 2 ∨ 2 * q = 4 ∨ 2 * q = 6 := by
          rcases hq123 with rfl | rfl | rfl <;> tauto
        obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk246
        rw [hnum, hden]; cases b₀ <;> rcases hq123 with rfl | rfl | rfl <;> decide
      · obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
        rw [hnum, hden, romanUpperNum_of_even (by decide)]; cases b₀ <;> decide
    · by_cases hxx₀ : x = x₀
      · exact Or.inl hxx₀
      · have hx0 : p5NonRootBase x₀ x = 0 := by
          by_contra hne; have := Nat.pos_of_ne_zero hne; nlinarith
        obtain ⟨y, hadj5, hy2⟩ := hdom5 x hxx₀ hx0
        exact Or.inr (Or.inr ⟨{y}, fun w hw ↦ by
          rw [Finset.mem_singleton.mp hw]; dsimp only; rw [hy2]; exact ⟨hadj5, by omega⟩,
          by rw [Finset.sum_singleton]; dsimp only; rw [hy2]; omega⟩)

private theorem sum_neighborFinset_map_le {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (emb : W ↪ V) {x : W} (hsub : ∀ y, H.Adj x y → G.Adj (emb x) (emb y))
    (w : W → ℕ) (g : V → ℕ) (hwg : ∀ y ∈ H.neighborFinset x, w y = g (emb y)) :
    ∑ y ∈ H.neighborFinset x, w y ≤ ∑ z ∈ G.neighborFinset (emb x), g z := by
  rw [show ∑ y ∈ H.neighborFinset x, w y = ∑ z ∈ (H.neighborFinset x).map emb, g z by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun y hy ↦ hwg y hy]
  refine Finset.sum_le_sum_of_subset fun z hz ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  exact (mem_neighborFinset _ _ _).mpr (hsub y ((mem_neighborFinset _ _ _).mp hy))

private theorem attach_nonroot_impossible {V : Type*} [Fintype V] {T : SimpleGraph V}
    {S : Set V} {u p : V} (hu : u ∈ S) (hp : p ∈ (Sᶜ : Set V))
    (hcross : ∀ (a : S) (b : (Sᶜ : Set V)), T.Adj a.1 b.1 ↔ a.1 = u ∧ b.1 = p)
    {k : ℕ} (hk : 2 ≤ k)
    {b₀ : Bool} (e' : T.induce S ≃g p45Graph b₀) (he'u : e' ⟨u, hu⟩ = p45Root b₀)
    (hb₀ : b₀ = true → Even k)
    {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.Connected) {idx : Fin m → Bool}
    (e'' : T.induce (Sᶜ : Set V) ≃g
      rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i)))
    (hidx_t : ∀ i, idx i = true → k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)
    (hidx_f : ∀ i, idx i = false → (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8)
    {i₀ : Fin m} {x₀ : p45Type (idx i₀)} (he''p : e'' ⟨p, hp⟩ = ⟨i₀, x₀⟩)
    (hx₀ : x₀ ≠ p45Root (idx i₀)) (hm_ge : isP4Two x₀ → 2 ≤ m) :
    strongRomanDen k * T.strongRomanDominationNumber k <
      strongRomanNumer k * Fintype.card V := by
  classical
  let P := rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i))
  have hadj_up : T.Adj u p := (hcross ⟨u, hu⟩ ⟨p, hp⟩).mpr ⟨rfl, rfl⟩
  let fS : S → ℕ := match b₀, e', he'u with
    | false, e', _ => fun z ↦ p4BranchFun k (TauCeti.pathGraphRevIso 4 (e' z))
    | true, e', _ => fun z ↦ p5EvenBranchFun k (e' z)
  have hfS_dom : (T.induce S).IsStrongRomanDomFunc k fS := by
    cases b₀ with
    | false =>
      exact Iso.isStrongRomanDomFunc_comp_iff (e'.trans (TauCeti.pathGraphRevIso 4)) |>.mpr
        (isStrongRomanDomFunc_p4BranchFun k)
    | true =>
      exact Iso.isStrongRomanDomFunc_comp_iff e' |>.mpr
        (isStrongRomanDomFunc_p5EvenBranchFun (hb₀ rfl))
  have hfS_u : fS ⟨u, hu⟩ = k := by
    cases b₀ with
    | false =>
      dsimp only [fS]; rw [he'u]
      have hrev : TauCeti.pathGraphRevIso 4 1 = 2 := by rw [TauCeti.pathGraphRevIso_apply]; decide
      change p4BranchFun k (TauCeti.pathGraphRevIso 4 1) = k; rw [hrev]; simp
    | true => dsimp only [fS]; rw [he'u]; change p5EvenBranchFun k 2 = k; simp
  have hfS_sum : ∑ z : S, fS z = if b₀ then 2 * k else (3 * k + 1) / 2 := by
    cases b₀ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fS]
      exact (Fintype.sum_equiv (e'.trans (TauCeti.pathGraphRevIso 4)).toEquiv
        _ _ (fun _ ↦ rfl)).trans (sum_p4BranchFun k)
    | true =>
      simp only [↓reduceIte, fS]
      exact (Fintype.sum_equiv e'.toEquiv _ _ (fun _ ↦ rfl)).trans (sum_p5EvenBranchFun (hb₀ rfl))
  have hsum_V : Fintype.card V =
      (if b₀ then 5 else 4) + ∑ i : Fin m, Fintype.card (p45Type (idx i)) := by
    have h1 := Fintype.card_congr (Equiv.Set.sumCompl S)
    rw [Fintype.card_sum, Fintype.card_congr e'.toEquiv,
      Fintype.card_congr e''.toEquiv, Fintype.card_sigma] at h1
    have hb : Fintype.card (p45Type b₀) = if b₀ then 5 else 4 := by cases b₀ <;> decide
    omega
  have hbranch_le : ∀ i : Fin m, i ≠ i₀ →
      strongRomanDen k * (∑ x : p45Type (idx i), p45OptFun k (idx i) x) ≤
        strongRomanNumer k * Fintype.card (p45Type (idx i)) := fun i _ ↦ by
    cases hi : idx i with
    | false =>
      have hne246 : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
        rcases hidx_f i hi with ⟨_, h10⟩ | ⟨ho, _⟩ | rfl
        · omega
        · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
        · decide
      obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hne246
      have hcard4 : Fintype.card (p45Type false) = 4 := by decide
      have hsum4 : ∑ x : Fin 4, p45OptFun k false x = (3 * k + 1) / 2 :=
        (Fintype.sum_equiv (TauCeti.pathGraphRevIso 4).toEquiv _ _ (fun _ ↦ rfl)).trans
          (sum_p4BranchFun k)
      have := two_mul_add_one_div_two_eq_romanUpperNum k
      rw [hnum, hden, hcard4]; change 8 * (∑ x : Fin 4, p45OptFun k false x) ≤ _
      rw [hsum4]; omega
    | true =>
      have hcard5 : Fintype.card (p45Type true) = 5 := by decide
      rw [hcard5]
      rcases show (k = 2 ∨ k = 4 ∨ k = 6) ∨ k = 8 from by have := hidx_t i hi; tauto
        with hk246 | rfl
      · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk246
        have hev : Even k := by rcases hk246 with rfl | rfl | rfl <;> decide
        have hne : k ≠ 8 := by rcases hk246 with rfl | rfl | rfl <;> omega
        rw [hnum, hden]; simp only [p45OptFun, hne, ↓reduceIte, sum_p5EvenBranchFun hev]; omega
      · obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
        rw [hnum, hden, romanUpperNum_of_even (by decide)]
        simp only [p45OptFun, ↓reduceIte, sum_p5EightBranchFun]; decide
  obtain ⟨loc, hlt_pair, hle_loc, hdom_loc⟩ :=
    exists_p45_nonroot_local (b₀ := b₀) (hidx_t i₀) (hidx_f i₀) x₀ hx₀
  let fP : (i : Fin m) × p45Type (idx i) → ℕ := fun w ↦
    if hj : w.1 = i₀ then loc (hj ▸ w.2) else p45OptFun k (idx w.1) w.2
  let f : V → ℕ := fun v ↦ if hv : v ∈ S then fS ⟨v, hv⟩ else fP (e'' ⟨v, hv⟩)
  have hf_sc : ∀ y : (Sᶜ : Set V), f y.1 = fP (e'' y) := fun y ↦ by
    have hy : y.1 ∉ S := y.2; simp [f, hy]
  have hdom_i₀ : ∀ x : p45Type (idx i₀), 2 * fP ⟨i₀, x⟩ < k →
      x = x₀ ∨ ∃ T₀ : Finset ((j : Fin m) × p45Type (idx j)),
        (∀ w ∈ T₀, P.Adj ⟨i₀, x⟩ w ∧ k < 2 * fP w) ∧ k ≤ fP ⟨i₀, x⟩ + ∑ w ∈ T₀, fP w := by
    intro x hlt
    simp only [fP, ↓reduceDIte] at hlt ⊢
    rcases hdom_loc x hlt with rfl | ⟨hx₀2, hxr, y, hadjy, hgt_y, hsum_y⟩ | ⟨S₀, hS₀_adj, hS₀_sum⟩
    · exact Or.inl rfl
    · obtain ⟨j₁, hj₁, hj₁_ne⟩ := exists_adj_of_connected hH (hm_ge hx₀2) i₀
      have hroot_val : k / 2 + 1 ≤ p45OptFun k (idx j₁) (p45Root (idx j₁)) := by
        have hk_f := hidx_f i₀ (false_of_isP4Two hx₀2)
        cases hjb : idx j₁ with
        | false =>
          have hrev : TauCeti.pathGraphRevIso 4 1 = 2 := by
            rw [TauCeti.pathGraphRevIso_apply]; decide
          change k / 2 + 1 ≤ p4BranchFun k (TauCeti.pathGraphRevIso 4 1)
          rw [hrev]; simp [p4BranchFun_apply]; omega
        | true =>
          have hk8 : k = 8 := by
            rcases hidx_t j₁ hjb with rfl | rfl | rfl | rfl <;>
              rcases hk_f with ⟨_, h10⟩ | ⟨ho, _⟩ | _ <;>
              first | rfl | omega | exact absurd ho (by decide)
          subst hk8; simp [p45OptFun]
      have hne_pair : (⟨i₀, y⟩ : (j : Fin m) × p45Type (idx j)) ≠ ⟨j₁, p45Root (idx j₁)⟩ :=
        fun heq ↦ hj₁_ne (congrArg Sigma.fst heq).symm
      refine Or.inr ⟨{⟨i₀, y⟩, ⟨j₁, p45Root (idx j₁)⟩}, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          hj₁_ne, ↓reduceDIte]
        exact ⟨⟨by rw [rootedProduct_adj_mk_same]; exact hadjy, hgt_y⟩,
          ⟨by rw [hxr, rootedProduct_adj_roots]; exact hj₁, by omega⟩⟩
      · rw [Finset.sum_pair hne_pair]; simp only [hj₁_ne, ↓reduceDIte]; omega
    · let embS : p45Type (idx i₀) ↪ (j : Fin m) × p45Type (idx j) :=
        ⟨fun y ↦ ⟨i₀, y⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
      refine Or.inr ⟨S₀.map embS, fun w hw ↦ ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
        change P.Adj ⟨i₀, x⟩ ⟨i₀, y⟩ ∧ k < 2 * fP ⟨i₀, y⟩
        rw [rootedProduct_adj_mk_same]; simp only [fP, ↓reduceDIte]; exact hS₀_adj y hy
      · rw [Finset.sum_map]
        have hsum_eq : ∑ y ∈ S₀, fP (embS y) = ∑ y ∈ S₀, loc y :=
          Finset.sum_congr rfl fun y _ ↦ by change fP ⟨i₀, y⟩ = loc y; simp [fP]
        rw [hsum_eq]; exact hS₀_sum
  have hf : T.IsStrongRomanDomFunc k f := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨fun v ↦ ?_, fun v hv_lt ↦ ?_⟩
    · by_cases hv : v ∈ S
      · simp only [f, hv, ↓reduceDIte]; exact hfS_dom.le ⟨v, hv⟩
      · simp only [f, hv, ↓reduceDIte]
        rcases e'' ⟨v, hv⟩ with ⟨j, x⟩
        by_cases hj : j = i₀
        · subst hj; simp only [fP, ↓reduceDIte]; exact hle_loc x
        · simp only [fP, hj, ↓reduceDIte]; exact (p45OptFun_isStrong (idx j) (hidx_t j)).le x
    · by_cases hv : v ∈ S
      · simp only [f, hv, ↓reduceDIte] at hv_lt
        rw [show f v = fS ⟨v, hv⟩ by simp [f, hv]]
        refine ((isStrongRomanDomFunc_iff.mp hfS_dom).2 ⟨v, hv⟩ hv_lt).trans
          (Nat.add_le_add_left (sum_neighborFinset_map_le ⟨Subtype.val, Subtype.val_injective⟩
            (fun _ h ↦ h) _ _ (fun y _ ↦ by simp [f, y.2])) _)
      · simp only [f, hv, ↓reduceDIte] at hv_lt
        rcases hq_eq : e'' ⟨v, hv⟩ with ⟨j, x⟩
        rw [hq_eq] at hv_lt
        by_cases hi : j = i₀
        · subst hi
          rcases hdom_i₀ x hv_lt with rfl | ⟨T₀, hT₀_adj, hT₀_sum⟩
          · have hvp : (⟨v, hv⟩ : (Sᶜ : Set V)) = ⟨p, hp⟩ := e''.injective (hq_eq.trans he''p.symm)
            rcases congrArg Subtype.val hvp with rfl
            have hu_mem : u ∈ T.neighborFinset v := (mem_neighborFinset _ _ _).mpr hadj_up.symm
            have hfu : (if k < 2 * f u then f u else 0) = k := by simp [f, hu, hfS_u]; omega
            calc
              k ≤ f v + (if k < 2 * f u then f u else 0) := by rw [hfu]; omega
              _ ≤ f v + ∑ z ∈ T.neighborFinset v, (if k < 2 * f z then f z else 0) :=
                Nat.add_le_add_left (Finset.single_le_sum
                  (fun z _ ↦ Nat.zero_le (if k < 2 * f z then f z else 0)) hu_mem) (f v)
          · let emb : ((i : Fin m) × p45Type (idx i)) ↪ V :=
              ⟨fun w ↦ (e''.symm w).1, fun _ _ h ↦ e''.symm.injective (Subtype.ext h)⟩
            have hsub_t : T₀.map emb ⊆ T.neighborFinset v := by
              intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz; rw [mem_neighborFinset]
              exact (e''.map_adj_iff (v := ⟨v, hv⟩) (w := e''.symm w)).mp
                (by rw [hq_eq, e''.apply_symm_apply]; exact (hT₀_adj w hw).1)
            rw [show f v = fP ⟨j, x⟩ by simp [f, hv, hq_eq]]
            refine hT₀_sum.trans (Nat.add_le_add_left ?_ _)
            rw [show ∑ w ∈ T₀, fP w = ∑ z ∈ T₀.map emb, (if k < 2 * f z then f z else 0) by
              rw [Finset.sum_map]; refine Finset.sum_congr rfl fun w hw ↦ ?_
              have hfw : f (emb w) = fP w :=
                (hf_sc (e''.symm w)).trans (congrArg fP (e''.apply_symm_apply w))
              simp only [hfw, (hT₀_adj w hw).2, ↓reduceIte]]
            exact Finset.sum_le_sum_of_subset hsub_t
        · rw [show f v = fP ⟨j, x⟩ by simp [f, hv, hq_eq], show fP ⟨j, x⟩ = p45OptFun k (idx j) x by
            simp [fP, hi]]
          simp only [fP, hi, ↓reduceDIte] at hv_lt
          let emb : p45Type (idx j) ↪ V :=
            ⟨fun y ↦ (e''.symm ⟨j, y⟩).1, fun _ _ h ↦ by
              simpa using e''.symm.injective (Subtype.ext h)⟩
          have hv_eq : emb x = v := by
            change (e''.symm ⟨j, x⟩).1 = v; rw [← hq_eq, e''.symm_apply_apply]
          rw [← hv_eq]
          refine ((isStrongRomanDomFunc_iff.mp (p45OptFun_isStrong (idx j) (hidx_t j))).2 x
            hv_lt).trans (Nat.add_le_add_left (sum_neighborFinset_map_le emb
              (fun y hy ↦ (e''.map_adj_iff (v := e''.symm ⟨j, x⟩) (w := e''.symm ⟨j, y⟩)).mp
                (by rw [e''.apply_symm_apply, e''.apply_symm_apply, rootedProduct_adj_mk_same]
                    exact hy))
              _ _ (fun y _ ↦ by
                have hfy : f (emb y) = fP ⟨j, y⟩ :=
                  (hf_sc (e''.symm ⟨j, y⟩)).trans (congrArg fP (e''.apply_symm_apply _))
                simp [hfy, fP, hi])) _)
  have hsum_f : ∑ v : V, f v = ((if b₀ then 2 * k else (3 * k + 1) / 2) + ∑ x, loc x) +
      ∑ i ∈ Finset.univ.erase i₀, ∑ x : p45Type (idx i), p45OptFun k (idx i) x := by
    rw [sum_induce_compl_add S fS (fun y ↦ fP (e'' y)), hfS_sum,
      Fintype.sum_equiv e''.toEquiv (fun y ↦ fP (e'' y)) fP (fun _ ↦ rfl),
      Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_assoc]
    simp only [fP, ↓reduceDIte]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun x _ ↦ by
      simp [Finset.ne_of_mem_erase hi]
  have hle_sum := Nat.mul_le_mul_left (strongRomanDen k)
    ((strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq hsum_f)
  have hrest_le : strongRomanDen k *
      (∑ i ∈ Finset.univ.erase i₀, ∑ x : p45Type (idx i), p45OptFun k (idx i) x) ≤
      strongRomanNumer k * (∑ i ∈ Finset.univ.erase i₀, Fintype.card (p45Type (idx i))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hbranch_le i (Finset.ne_of_mem_erase hi)
  have hcard_split := (Finset.add_sum_erase _ (fun i ↦ Fintype.card (p45Type (idx i)))
    (Finset.mem_univ i₀)).symm
  rw [Nat.mul_add] at hle_sum
  have hdist_r : strongRomanNumer k * Fintype.card V =
      strongRomanNumer k * ((if b₀ then 5 else 4) + Fintype.card (p45Type (idx i₀))) +
      strongRomanNumer k * (∑ i ∈ Finset.univ.erase i₀, Fintype.card (p45Type (idx i))) := by
    rw [hsum_V, hcard_split]; ring
  omega

end TreePerturbations

/-! ### 3. Extremal Tree Characterizations -/

section TreeExtremal

private def HasP45Decomp {W : Type*} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (idx : Fin m → Bool),
    H.Connected ∧
    (∀ i, idx i = true → k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∧
    (∀ i, idx i = false → (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8) ∧
    Nonempty (T ≃g rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i)))

private theorem extremal_tree_p45_decomp.{u} :
    ∀ (n : ℕ) (W : Type u) [Fintype W] (T : SimpleGraph W), T.IsTree →
      Fintype.card W = n → 3 ≤ n → ∀ {k : ℕ}, 2 ≤ k →
        strongRomanDen k * T.strongRomanDominationNumber k =
          strongRomanNumer k * Fintype.card W → HasP45Decomp T k := by
  intro n
  refine Nat.strong_induction_on n fun n ih W _ T hT hn h3n k hk heq ↦ ?_
  classical
  rcases strongRomanDominationNumber_eq_tree_decomp hT (hn ▸ h3n) hk heq with
    ⟨hk4, ⟨e₄⟩⟩ | ⟨hk5, ⟨e₅⟩⟩ | ⟨r, u, hur, hstep⟩
  · exact ⟨1, (⊥ : SimpleGraph (Fin 1)), fun _ ↦ false,
      ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩, by simp, fun _ _ ↦ hk4,
      ⟨e₄.trans (rootedProductUniqueIso (⊥ : SimpleGraph (Fin 1))
        (fun _ ↦ pathGraph 4) (fun _ ↦ 1)).symm⟩⟩
  · exact ⟨1, (⊥ : SimpleGraph (Fin 1)), fun _ ↦ true,
      ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩, fun _ _ ↦ hk5, by simp,
      ⟨e₅.trans (rootedProductUniqueIso (⊥ : SimpleGraph (Fin 1))
        (fun _ ↦ pathGraph 5) (fun _ ↦ 2)).symm⟩⟩
  · obtain ⟨h3Sc, hltSc, heqSc, hsec⟩ := hstep
    obtain ⟨m, H, idx, hH, hidx_t, hidx_f, ⟨e''⟩⟩ :=
      ih (Fintype.card ((hT.sector r u)ᶜ : Set W)) (by omega) _ _
        (isTree_induce_compl_sector hT r u hur) rfl h3Sc hk heqSc
    obtain ⟨hp, hcross⟩ := sector_treeParent_notMem_and_adj hT hur
    let p := hT.treeParent r u
    rcases he''p : e'' ⟨p, hp⟩ with ⟨i₀, x₀⟩
    have step_branch {b₀ : Bool} (e' : T.induce (hT.sector r u) ≃g p45Graph b₀)
        (he'u : e' ⟨u, hT.self_mem_sector r u⟩ = p45Root b₀)
        (hb_t : b₀ = true → k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)
        (hb_f : b₀ = false → (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) ∨ k = 8)
        (hb_ev : b₀ = true → Even k) : HasP45Decomp T k := by
      have finish_attach
          (e''_ok : T.induce ((hT.sector r u)ᶜ : Set W) ≃g
            rootedProduct H (fun i ↦ p45Graph (idx i)) (fun i ↦ p45Root (idx i)))
          (he''_root : e''_ok ⟨p, hp⟩ = ⟨i₀, p45Root (idx i₀)⟩) : HasP45Decomp T k :=
        ⟨m + 1, attachZeroGraph H i₀, Fin.cases b₀ idx, connected_attachZeroGraph hH i₀,
          Fin.cases hb_t hidx_t, Fin.cases hb_f hidx_f,
          attach_p45_sector (hT.self_mem_sector r u) hp hcross e''_ok he''_root e' he'u⟩
      by_cases hx₀ : x₀ = p45Root (idx i₀)
      · exact finish_attach e'' (hx₀ ▸ he''p)
      · by_cases h_m1 : m = 1 ∧ isP4Two x₀
        · obtain ⟨hm1, hx02⟩ := h_m1; subst hm1
          obtain rfl : i₀ = 0 := Subsingleton.elim i₀ 0
          obtain ⟨e''₁, he''₁⟩ := reverse_single_p4_root e'' he''p hx02
          exact finish_attach e''₁ he''₁
        · have hm_ge : isP4Two x₀ → 2 ≤ m := fun hx2 ↦ by
            have := hH.nonempty.some.pos; by_contra hm_lt; exact h_m1 ⟨by omega, hx2⟩
          have hlt := attach_nonroot_impossible (hT.self_mem_sector r u) hp hcross hk
            e' he'u hb_ev hH e'' hidx_t hidx_f he''p hx₀ hm_ge
          omega
    rcases hsec with ⟨hk4, e₄, he₄⟩ | ⟨hk5, e₅, he₅⟩
    · exact step_branch (b₀ := false) e₄ he₄ (by simp) (fun _ ↦ hk4) (by simp)
    · have hb5_even : Even k := by rcases hk5 with rfl | rfl | rfl | rfl <;> decide
      exact step_branch (b₀ := true) e₅ he₅ (fun _ ↦ hk5) (by simp) (fun _ ↦ hb5_even)

variable {V : Type*} [Fintype V]

/-- Theorem `\label{3.7}` (tree characterization for `k ∈ {2, 4, 6}`): a tree `T` of order
`n ≥ 3` satisfies `5 * γ_k^s(T) = 2 * k * n` iff `T` is a `{P_5}`-branch tree. -/
theorem strongRomanDominationNumber_eq_iff_isP5BranchTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    5 * T.strongRomanDominationNumber k = 2 * k * Fintype.card V ↔ T.IsP5BranchTree := by
  refine ⟨fun heq ↦ ⟨hT, (isP5BranchGraph_iff T).mpr ?_⟩,
    fun hP5 ↦ strongRomanDominationNumber_eq_of_isP5BranchGraph_two_four_six hP5.2 hk⟩
  obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk
  have hk2 : 2 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
  obtain ⟨m, H, idx, hH, _, hidx_f, ⟨e⟩⟩ :=
    extremal_tree_p45_decomp (Fintype.card V) V T hT rfl hcard hk2 (by rw [hnum, hden]; exact heq)
  have hall_true : idx = fun _ ↦ true := funext fun i ↦ by
    cases hi : idx i with
    | true => rfl
    | false =>
      rcases hidx_f i hi with ⟨_, h10⟩ | ⟨ho, _⟩ | h8 <;> rcases hk with rfl | rfl | rfl <;>
        first | omega | exact absurd ho (by decide)
  subst hall_true; exact ⟨m, H, hH, ⟨e⟩⟩

/-- Theorem `\label{3.7}` (tree characterization for `k = 8`): a tree `T` of order `n ≥ 3`
satisfies `γ_8^s(T) = 3 * n` iff `T` is a `{P_4, P_5}`-branch tree. -/
theorem strongRomanDominationNumber_eight_eq_iff_isP45BranchTree {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    T.strongRomanDominationNumber 8 = 3 * Fintype.card V ↔ T.IsP45BranchTree := by
  refine ⟨fun heq ↦ ⟨hT, (isP45BranchGraph_iff T).mpr ?_⟩,
    fun hP45 ↦ strongRomanDominationNumber_eight_eq_of_isP45BranchGraph hP45.2⟩
  obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
  obtain ⟨m, H, idx, hH, _, _, ⟨e⟩⟩ :=
    extremal_tree_p45_decomp (Fintype.card V) V T hT rfl hcard (k := 8) (by decide)
      (by rw [hnum, hden, romanUpperNum_of_even (by decide), heq]; ring)
  exact ⟨m, H, idx, hH, ⟨e⟩⟩

/-- Theorem `\label{3.7}` (tree characterization for even `k ≥ 10` or odd `k ≥ 3`): a tree `T`
of order `n ≥ 3` satisfies `8 * γ_k^s(T) = romanUpperNum k * n` iff `T` is a `{P_4}`-branch
tree. -/
theorem strongRomanDominationNumber_eq_iff_isP4BranchTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) :
    8 * T.strongRomanDominationNumber k = romanUpperNum k * Fintype.card V ↔
      T.IsP4BranchTree := by
  have hk_ev_odd : (Even k ∧ 8 ≤ k) ∨ Odd k := by
    rcases hk with ⟨he, h10⟩ | ⟨ho, _⟩ <;> [exact Or.inl ⟨he, by omega⟩; exact Or.inr ho]
  have hne246 : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
    rcases hk with ⟨_, h10⟩ | ⟨ho, _⟩
    · omega
    · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
  obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hne246
  refine ⟨fun heq ↦ ⟨hT, (isP4BranchGraph_iff T).mpr ?_⟩, fun hP4 ↦ ?_⟩
  · have hk2 : 2 ≤ k := by rcases hk with ⟨_, h10⟩ | ⟨_, h3⟩ <;> omega
    obtain ⟨m, H, idx, hH, hidx_t, _, ⟨e⟩⟩ :=
      extremal_tree_p45_decomp (Fintype.card V) V T hT rfl hcard hk2
        (by rw [hnum, hden]; exact heq)
    have hall_false : idx = fun _ ↦ false := funext fun i ↦ by
      cases hi : idx i with
      | false => rfl
      | true =>
        rcases hidx_t i hi with rfl | rfl | rfl | rfl
        · exact absurd rfl hne246.1
        · exact absurd rfl hne246.2.1
        · exact absurd rfl hne246.2.2
        · rcases hk with ⟨_, h10⟩ | ⟨ho, _⟩ <;> [omega; exact absurd ho (by decide)]
    subst hall_false; exact ⟨m, H, hH, ⟨e⟩⟩
  · have h := strongRomanDominationNumber_eq_of_isP4BranchGraph hP4.2 hk_ev_odd
    rwa [hnum, hden] at h

/-- Unified extremal tree characterization for all `k ≥ 2`. -/
theorem strongRomanDominationNumber_eq_iff_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    strongRomanDen k * T.strongRomanDominationNumber k = strongRomanNumer k * Fintype.card V ↔
      ((k = 2 ∨ k = 4 ∨ k = 6) ∧ T.IsP5BranchTree) ∨
        (k = 8 ∧ T.IsP45BranchTree) ∨
        (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) ∧ T.IsP4BranchTree) := by
  by_cases hk246 : k = 2 ∨ k = 4 ∨ k = 6
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk246
    rw [hnum, hden, strongRomanDominationNumber_eq_iff_isP5BranchTree hT hcard hk246]
    refine ⟨fun hP5 ↦ Or.inl ⟨hk246, hP5⟩, ?_⟩
    rintro (⟨_, hP5⟩ | ⟨h8, _⟩ | ⟨⟨⟨_, h10⟩ | ⟨ho, _⟩, _⟩⟩)
    · exact hP5
    · rcases hk246 with rfl | rfl | rfl <;> omega
    · rcases hk246 with rfl | rfl | rfl <;> omega
    · rcases hk246 with rfl | rfl | rfl <;> exact absurd ho (by decide)
  · push Not at hk246
    obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hk246; rw [hnum, hden]
    by_cases hk8 : k = 8
    · subst hk8; rw [romanUpperNum_of_even (by decide)]
      have hmul8 : 8 * T.strongRomanDominationNumber 8 = 3 * 8 * Fintype.card V ↔
          T.strongRomanDominationNumber 8 = 3 * Fintype.card V :=
        ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      rw [hmul8, strongRomanDominationNumber_eight_eq_iff_isP45BranchTree hT hcard]
      refine ⟨fun hP45 ↦ Or.inr (Or.inl ⟨rfl, hP45⟩), ?_⟩
      rintro (⟨h246, _⟩ | ⟨_, hP45⟩ | ⟨⟨⟨_, h10⟩ | ⟨ho, _⟩, _⟩⟩) <;>
        first | exact hP45 | omega | exact absurd ho (by decide)
    · have hk_rem : (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k) := by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · exact Or.inl ⟨even_two_mul m, by omega⟩
        · exact Or.inr ⟨odd_two_mul_add_one m, by omega⟩
      rw [strongRomanDominationNumber_eq_iff_isP4BranchTree hT hcard hk_rem]
      refine ⟨fun hP4 ↦ Or.inr (Or.inr ⟨hk_rem, hP4⟩), ?_⟩
      rintro (⟨h246, _⟩ | ⟨h8, _⟩ | ⟨_, hP4⟩) <;> [omega; omega; exact hP4]

/-- Rational form of the unified extremal tree characterization for all
`k ≥ 2`. -/
theorem strongRomanDominationNumber_rat_eq_iff_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    (T.strongRomanDominationNumber k : ℚ) = strongRomanUpperCoeff k * Fintype.card V ↔
      ((k = 2 ∨ k = 4 ∨ k = 6) ∧ T.IsP5BranchTree) ∨
        (k = 8 ∧ T.IsP45BranchTree) ∨
        (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) ∧ T.IsP4BranchTree) :=
  eq_strongRomanUpperCoeff_mul_iff.trans
    (strongRomanDominationNumber_eq_iff_of_isTree hT hcard hk)

end TreeExtremal

/-! ### 4. Connected Extremal Graph Characterization for `k ∈ {2, 4, 6}` -/

section ConnectedTwoFourSix

private def p5ChordBase (x y z : Fin 5) : ℕ :=
  if x = 0 ∧ y = 2 then (if z = 2 then 2 else if z = 4 then 1 else 0)
  else if x = 0 ∧ y = 3 then (if z = 1 then 1 else if z = 3 then 2 else 0)
  else if x = 1 ∧ y = 3 then (if z = 0 then 1 else if z = 3 then 2 else 0)
  else if x = 1 ∧ y = 4 then (if z = 1 then 2 else if z = 3 then 1 else 0)
  else (if z = 0 then 1 else if z = 2 then 2 else 0)

private theorem p5ChordBase_spec :
    ∀ x y : Fin 5, x < y → ¬ (pathGraph 5).Adj x y → ¬ (x = 0 ∧ y = 4) →
      (∑ z : Fin 5, p5ChordBase x y z = 3) ∧ (∀ z : Fin 5, p5ChordBase x y z ≤ 2) ∧
      (∀ z : Fin 5, p5ChordBase x y z = 0 →
        ∃ w : Fin 5, ((pathGraph 5).Adj z w ∨ (z = x ∧ w = y) ∨ (z = y ∧ w = x)) ∧
          p5ChordBase x y w = 2) := by decide

private def p5PinBase (x z : Fin 5) : ℕ :=
  if x = 0 then (if z = 0 ∨ z = 3 then 2 else 0)
  else if x = 1 then (if z = 1 then 2 else if z = 3 ∨ z = 4 then 1 else 0)
  else if x = 2 then (if z = 2 then 2 else if z = 0 ∨ z = 4 then 1 else 0)
  else if x = 3 then (if z = 3 then 2 else if z = 0 ∨ z = 1 then 1 else 0)
  else (if z = 1 ∨ z = 4 then 2 else 0)

private theorem p5PinBase_spec :
    ∀ x : Fin 5, (∑ z : Fin 5, p5PinBase x z = 4) ∧ p5PinBase x x = 2 ∧
      (∀ z : Fin 5, p5PinBase x z ≤ 2) ∧
      (∀ z : Fin 5, p5PinBase x z = 0 → ∃ w : Fin 5, (pathGraph 5).Adj z w ∧ p5PinBase x w = 2) :=
  by decide

private theorem sum_override_p5Even_lt {m q : ℕ} (S : Finset (Fin m))
    (f : (_ : Fin m) × Fin 5 → ℕ)
    (hf_rest : ∀ i, i ∉ S → ∀ x, f ⟨i, x⟩ = p5EvenBranchFun (2 * q) x)
    (hS : ∑ i ∈ S, ∑ z : Fin 5, f ⟨i, z⟩ < 4 * q * S.card) :
    (∑ w : (_ : Fin m) × Fin 5, f w) < 4 * q * m := by
  have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
    (f := fun i ↦ ∑ z : Fin 5, f ⟨i, z⟩) (Finset.subset_univ S)
  have hrest : ∑ i ∈ Finset.univ \ S, ∑ z : Fin 5, f ⟨i, z⟩ =
      4 * q * (Finset.univ \ S).card := by
    have hterm : ∀ i ∈ Finset.univ \ S, ∑ z : Fin 5, f ⟨i, z⟩ = 4 * q := fun i hi ↦ by
      simp only [hf_rest i (Finset.mem_sdiff.mp hi).2, sum_p5EvenBranchFun (even_two_mul q)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcards : (Finset.univ \ S).card + S.card = m := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hmul_m : 4 * q * m = 4 * q * (Finset.univ \ S).card + 4 * q * S.card := by
    calc
      4 * q * m = 4 * q * ((Finset.univ \ S).card + S.card) := congrArg (4 * q * ·) hcards.symm
      _ = 4 * q * (Finset.univ \ S).card + 4 * q * S.card := Nat.mul_add _ _ _
  rw [Fintype.sum_sigma, ← hsplit, hrest, hmul_m]
  omega

variable {V : Type*} [Fintype V]

/-- Theorem `\label{3.7}` (connected graph characterization for `k ∈ {2, 4, 6}`): a connected
graph `G` of order `n ≥ 3` satisfies `5 * γ_k^s(G) = 2 * k * n` iff `G ≃g C_5` or `G` is a
`{P_5}`-branch graph. -/
theorem strongRomanDominationNumber_eq_iff_cycleFive_or_isP5BranchGraph
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    5 * G.strongRomanDominationNumber k = 2 * k * Fintype.card V ↔
      Nonempty (G ≃g cycleGraph 5) ∨ G.IsP5BranchGraph := by
  constructor
  · intro heq
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hk2 : 2 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
    have hT_le : 5 * T.strongRomanDominationNumber k ≤ 2 * k * Fintype.card V := by
      have h := strongRomanDominationNumber_le_of_isTree hT hcard hk2
      obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk; rwa [hnum, hden] at h
    have hT_eq : 5 * T.strongRomanDominationNumber k = 2 * k * Fintype.card V := by
      have := strongRomanDominationNumber_anti hTG k; omega
    obtain ⟨_, hP5⟩ := (strongRomanDominationNumber_eq_iff_isP5BranchTree hT hcard hk).mp hT_eq
    obtain ⟨m, H, hH, ⟨e⟩⟩ := (isP5BranchGraph_iff T).mp hP5
    obtain ⟨G', hPG', ⟨heG'⟩⟩ : ∃ G' : SimpleGraph ((_ : Fin m) × Fin 5),
        rootedProduct H (fun _ : Fin m ↦ pathGraph 5) (fun _ : Fin m ↦ (2 : Fin 5)) ≤ G' ∧
          Nonempty (G ≃g G') := by
      let G' : SimpleGraph ((_ : Fin m) × Fin 5) :=
        { Adj := fun a b ↦ G.Adj (e.symm a) (e.symm b), symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun a h ↦ G.loopless.irrefl _ h⟩ }
      exact ⟨G', fun a b hab ↦ hTG (e.symm.map_adj_iff.mpr hab),
        ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {a b} ↦ by simp [G'] }⟩⟩
    have hG'_eq : 5 * G'.strongRomanDominationNumber k = 2 * k * (5 * m) := by
      have hcardV : Fintype.card V = 5 * m := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma]; simp [mul_comm]
      rw [← heG'.strongRomanDominationNumber_eq k, ← hcardV]; exact heq
    obtain ⟨q, rfl, hq1, _⟩ : ∃ q : ℕ, k = 2 * q ∧ 1 ≤ q ∧ q ≤ 3 := by
      rcases hk with rfl | rfl | rfl <;>
        [exact ⟨1, rfl, by omega, by omega⟩; exact ⟨2, rfl, by omega, by omega⟩;
         exact ⟨3, rfl, by omega, by omega⟩]
    have hev : Even (2 * q) := even_two_mul q
    have bound_contr : ∀ (S : Finset (Fin m)) (f : (_ : Fin m) × Fin 5 → ℕ),
        (∀ i, i ∉ S → ∀ x, f ⟨i, x⟩ = p5EvenBranchFun (2 * q) x) →
        (∀ i ∈ S, ∀ x, f ⟨i, x⟩ ≤ 2 * q) →
        (∀ i ∈ S, ∀ x, 2 * f ⟨i, x⟩ < 2 * q → ∃ T₀ : Finset ((_ : Fin m) × Fin 5),
          (∀ w ∈ T₀, G'.Adj ⟨i, x⟩ w ∧ 2 * q < 2 * f w) ∧ 2 * q ≤ f ⟨i, x⟩ + ∑ w ∈ T₀, f w) →
        ∑ i ∈ S, ∑ z : Fin 5, f ⟨i, z⟩ < 4 * q * S.card → False := by
      intro S f hf_rest hf_le hf_dom hS_lt
      have hf : G'.IsStrongRomanDomFunc (2 * q) f :=
        isStrongRomanDomFunc_of_le_rootedProduct_override hPG' S
          (fun i hi ↦ by simpa [hf_rest i hi] using isStrongRomanDomFunc_p5EvenBranchFun hev)
          hf_le hf_dom
      have hsum_lt := sum_override_p5Even_lt S f hf_rest hS_lt
      have := Nat.mul_le_mul_left 5 (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf)
      have : 2 * (2 * q) * (5 * m) = 5 * (4 * q * m) := by ring
      omega
    have hno_chord : ∀ (i₀ : Fin m) {x y : Fin 5}, x < y →
        ¬ (pathGraph 5).Adj x y → ¬ (x = 0 ∧ y = 4) → ¬ G'.Adj ⟨i₀, x⟩ ⟨i₀, y⟩ := by
      intro i₀ x y hxy hnot_p5 hne04 hadj
      obtain ⟨hsum_c, hle_c, hdom_c⟩ := p5ChordBase_spec x y hxy hnot_p5 hne04
      let loc : Fin 5 → ℕ := fun z ↦ q * p5ChordBase x y z
      let f : (_ : Fin m) × Fin 5 → ℕ := fun w ↦
        if w.1 = i₀ then loc w.2 else p5EvenBranchFun (2 * q) w.2
      refine bound_contr {i₀} f (fun i hi z ↦ by simp [f, Finset.mem_singleton.not.mp hi])
        (fun i hi z ↦ by
          rcases (Finset.mem_singleton.mp hi).symm with rfl
          have := hle_c z; simp only [f, loc, ↓reduceIte]; nlinarith)
        (fun i hi z hlt ↦ by
          rcases (Finset.mem_singleton.mp hi).symm with rfl
          simp only [f, loc, ↓reduceIte] at hlt
          have hz0 : p5ChordBase x y z = 0 := by
            by_contra hne; have := Nat.pos_of_ne_zero hne; nlinarith
          obtain ⟨w, hw_adj, hw2⟩ := hdom_c z hz0
          refine ⟨{⟨i₀, w⟩}, ?_, by simp [f, loc, hz0, hw2]; omega⟩
          simp only [Finset.mem_singleton, forall_eq, f, loc, ↓reduceIte, hw2]
          refine ⟨?_, by omega⟩
          rcases hw_adj with hp5 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hPG' (by rw [rootedProduct_adj_mk_same]; exact hp5)
          · exact hadj
          · exact hadj.symm)
        (by simp only [Finset.sum_singleton, Finset.card_singleton, f, loc, ↓reduceIte,
              ← Finset.mul_sum, hsum_c]; omega)
    have hno_cross : ∀ {i₀ i₁ : Fin m} {x y : Fin 5}, i₀ ≠ i₁ → y ≠ 2 →
        ¬ G'.Adj ⟨i₀, x⟩ ⟨i₁, y⟩ := by
      intro i₀ i₁ x y hi01 hy2 hadj
      obtain ⟨hsum_p, hfx, hle_p, hdom_p⟩ := p5PinBase_spec x
      obtain ⟨hsum_n, hle_n, hdom_n⟩ := p5NonRootBase_spec y hy2
      let f : (_ : Fin m) × Fin 5 → ℕ := fun w ↦
        if w.1 = i₀ then q * p5PinBase x w.2
        else if w.1 = i₁ then q * p5NonRootBase y w.2 else p5EvenBranchFun (2 * q) w.2
      refine bound_contr {i₀, i₁} f
        (fun i hi z ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [f, hi.1, hi.2])
        (fun i hi z ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi₁
          · have := hle_p z; simp only [f, ↓reduceIte]; nlinarith
          · rcases (Finset.mem_singleton.mp hi₁).symm with rfl
            have := hle_n z; simp only [f, hi01.symm, ↓reduceIte]; nlinarith)
        (fun i hi z hlt ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi₁
          · simp only [f, ↓reduceIte] at hlt
            have hz0 : p5PinBase x z = 0 := by
              by_contra hne; have := Nat.pos_of_ne_zero hne; nlinarith
            obtain ⟨w, hw_adj, hw2⟩ := hdom_p z hz0
            refine ⟨{⟨i, w⟩}, ?_, by simp [f, hz0, hw2]; omega⟩
            simp only [Finset.mem_singleton, forall_eq, f, ↓reduceIte, hw2]
            exact ⟨hPG' (by rw [rootedProduct_adj_mk_same]; exact hw_adj), by omega⟩
          · rcases (Finset.mem_singleton.mp hi₁).symm with rfl
            simp only [f, hi01.symm, ↓reduceIte] at hlt
            by_cases hzy : z = y
            · subst hzy
              refine ⟨{⟨i₀, x⟩}, ?_, by simp [f, hi01.symm, hfx]; omega⟩
              simp only [Finset.mem_singleton, forall_eq, f, ↓reduceIte, hfx]
              exact ⟨hadj.symm, by omega⟩
            · have hz0 : p5NonRootBase y z = 0 := by
                by_contra hne; have := Nat.pos_of_ne_zero hne; nlinarith
              obtain ⟨w, hw_adj, hw2⟩ := hdom_n z hzy hz0
              refine ⟨{⟨i₁, w⟩}, ?_, by simp [f, hi01.symm, hz0, hw2]; omega⟩
              simp only [Finset.mem_singleton, forall_eq, f, hi01.symm, ↓reduceIte, hw2]
              exact ⟨hPG' (by rw [rootedProduct_adj_mk_same]; exact hw_adj), by omega⟩)
        (by rw [Finset.sum_pair hi01, Finset.card_pair hi01]
            simp only [f, hi01.symm, ↓reduceIte, ← Finset.mul_sum, hsum_p, hsum_n]; omega)
    by_cases h04 : ∃ i₀ : Fin m, G'.Adj ⟨i₀, 0⟩ ⟨i₀, 4⟩
    · obtain ⟨i₀, hadj04⟩ := h04
      have hm_lt2 : m < 2 := by
        by_contra hm2
        obtain ⟨j₁, hj₁, hj₁_ne⟩ := exists_adj_of_connected hH (by omega) i₀
        let loc : Fin 5 → ℕ := fun z ↦ if z = 0 then 2 * q else if z = 3 then q else 0
        let f : (_ : Fin m) × Fin 5 → ℕ := fun w ↦
          if w.1 = i₀ then loc w.2 else p5EvenBranchFun (2 * q) w.2
        have hadj10 : G'.Adj ⟨i₀, 1⟩ ⟨i₀, 0⟩ := hPG' (by rw [rootedProduct_adj_mk_same]; decide)
        have hadj2j : G'.Adj ⟨i₀, 2⟩ ⟨j₁, 2⟩ := hPG' (by rw [rootedProduct_adj_roots]; exact hj₁)
        refine bound_contr {i₀} f
          (fun i hi z ↦ by simp [f, Finset.mem_singleton.not.mp hi])
          (fun i hi z ↦ by
            rcases (Finset.mem_singleton.mp hi).symm with rfl
            fin_cases z <;> simp [f, loc]; omega)
          (fun i hi z hlt ↦ by
            rcases (Finset.mem_singleton.mp hi).symm with rfl
            simp only [f, ↓reduceIte] at hlt
            have hp5_2 : p5EvenBranchFun (2 * q) 2 = 2 * q := by simp
            fin_cases z
            · simp [loc] at hlt; omega
            · refine ⟨{⟨i₀, 0⟩}, ?_, by simp [f, loc]⟩
              simp only [Finset.mem_singleton, forall_eq, f, loc, ↓reduceIte]
              exact ⟨hadj10, by omega⟩
            · refine ⟨{⟨j₁, 2⟩}, ?_, by simp [f, loc, hj₁_ne]⟩
              simp only [Finset.mem_singleton, forall_eq, f, hj₁_ne, ↓reduceIte, hp5_2]
              exact ⟨hadj2j, by omega⟩
            · simp [loc] at hlt
            · refine ⟨{⟨i₀, 0⟩}, ?_, by simp [f, loc]⟩
              simp only [Finset.mem_singleton, forall_eq, f, loc, ↓reduceIte]
              exact ⟨hadj04.symm, by omega⟩)
          (by simp only [Finset.sum_singleton, Finset.card_singleton, f, ↓reduceIte]
              rw [Fin.sum_univ_five]; simp [loc]; omega)
      have hm1 : m = 1 := by have := hH.nonempty.some.pos; omega
      subst hm1
      obtain rfl : i₀ = 0 := Subsingleton.elim i₀ 0
      have hadj_p5 : ∀ x y : Fin 5, (pathGraph 5).Adj x y → G'.Adj ⟨0, x⟩ ⟨0, y⟩ :=
        fun x y h ↦ hPG' (by rw [rootedProduct_adj_mk_same]; exact h)
      let eC5 : cycleGraph 5 ≃g G' :=
        { toFun := fun x ↦ ⟨0, x⟩, invFun := fun w ↦ w.2, left_inv := fun _ ↦ rfl
          right_inv := fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
          map_rel_iff' := fun {x y} ↦ by
            simp only [Equiv.coe_fn_mk]
            fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
              first
              | exact ⟨fun h ↦ absurd h (G'.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
              | exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_p5 _ _ (by decide)⟩
              | exact ⟨fun _ ↦ by decide, fun _ ↦ hadj04⟩
              | exact ⟨fun _ ↦ by decide, fun _ ↦ hadj04.symm⟩
              | exact ⟨fun h ↦ absurd h (hno_chord 0 (by decide) (by decide) (by decide)),
                  fun h ↦ absurd h (by decide)⟩
              | exact ⟨fun h ↦ absurd h.symm (hno_chord 0 (by decide) (by decide) (by decide)),
                  fun h ↦ absurd h (by decide)⟩ }
      exact Or.inl ⟨heG'.trans eC5.symm⟩
    · right
      let HG : SimpleGraph (Fin m) :=
        { Adj := fun i j ↦ G'.Adj ⟨i, 2⟩ ⟨j, 2⟩, symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun i h ↦ G'.loopless.irrefl _ h⟩ }
      have hHG : HG.Connected := hH.mono fun i j hij ↦
        hPG' (by rw [rootedProduct_adj_roots]; exact hij)
      have hG'_eq_rp :
          G' = rootedProduct HG (fun _ : Fin m ↦ pathGraph 5) (fun _ : Fin m ↦ 2) := by
        ext ⟨i, x⟩ ⟨j, y⟩
        by_cases hij : i = j
        · subst hij; rw [rootedProduct_adj_mk_same]
          rcases lt_trichotomy x y with hxy | rfl | hyx
          · refine ⟨fun hadj ↦ ?_, fun hp5 ↦ hPG' (by rw [rootedProduct_adj_mk_same]; exact hp5)⟩
            by_contra hnot_p5
            exact if h04' : x = 0 ∧ y = 4 then h04 ⟨i, h04'.1 ▸ h04'.2 ▸ hadj⟩
              else hno_chord i hxy hnot_p5 h04' hadj
          · simp
          · refine ⟨fun hadj ↦ ?_, fun hp5 ↦ hPG' (by rw [rootedProduct_adj_mk_same]; exact hp5)⟩
            by_contra hnot_p5
            exact if h04' : y = 0 ∧ x = 4 then h04 ⟨i, h04'.1 ▸ h04'.2 ▸ hadj.symm⟩
              else hno_chord i hyx (fun h ↦ hnot_p5 h.symm) h04' hadj.symm
        · rw [rootedProduct_adj_of_fst_ne _ _ _ hij]
          refine ⟨fun hadj ↦ ?_, fun ⟨hij', hx, hy⟩ ↦ by subst hx; subst hy; exact hij'⟩
          have hy2 : y = 2 := by by_contra hy2; exact hno_cross hij hy2 hadj
          have hx2 : x = 2 := by by_contra hx2; exact hno_cross (Ne.symm hij) hx2 hadj.symm
          subst hx2; subst hy2; exact ⟨hadj, rfl, rfl⟩
      exact (isP5BranchGraph_iff G).mpr ⟨m, HG, hHG, ⟨hG'_eq_rp ▸ heG'⟩⟩
  · rintro (hC5 | hP5)
    · rcases hC5 with ⟨eC5⟩
      obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk
      have hcard5 : Fintype.card V = 5 := by
        rw [Fintype.card_congr eC5.toEquiv, Fintype.card_fin]
      have h := (strongRomanDominationNumber_cycleGraph_five_eq_bound
        (by tauto : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8)).1
      rw [hnum, hden] at h; rw [eC5.strongRomanDominationNumber_eq k, hcard5]; exact h
    · exact strongRomanDominationNumber_eq_of_isP5BranchGraph_two_four_six hP5 hk

/-- Rational form of the connected extremal graph characterization for
`k ∈ {2, 4, 6}`. -/
theorem strongRomanDominationNumber_rat_eq_iff_cycleFive_or_isP5BranchGraph
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    (G.strongRomanDominationNumber k : ℚ) = strongRomanUpperCoeff k * Fintype.card V ↔
      Nonempty (G ≃g cycleGraph 5) ∨ G.IsP5BranchGraph := by
  obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six hk
  rw [eq_strongRomanUpperCoeff_mul_iff, hnum, hden]
  exact strongRomanDominationNumber_eq_iff_cycleFive_or_isP5BranchGraph hG hcard hk

/-- Unified `←` direction of `\label{3.7}` across all `k ≥ 2`: every graph in the listed
branch-graph / `C_5` families attains `strongRomanDen k * γ_k^s(G) = strongRomanNumer k * n`. -/
theorem strongRomanDominationNumber_eq_of_branch_or_cycleFive {G : SimpleGraph V} {k : ℕ}
    (h : ((k = 2 ∨ k = 4 ∨ k = 6) ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP5BranchGraph)) ∨
      (k = 8 ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP45BranchGraph)) ∨
      (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) ∧ G.IsP4BranchGraph)) :
    strongRomanDen k * G.strongRomanDominationNumber k = strongRomanNumer k * Fintype.card V := by
  rcases h with ⟨hk, hC5 | hP5⟩ | ⟨rfl, hC5 | hP45⟩ | ⟨hk, hP4⟩
  · rcases hC5 with ⟨eC5⟩
    have hcard5 : Fintype.card V = 5 := by
      rw [Fintype.card_congr eC5.toEquiv, Fintype.card_fin]
    rw [eC5.strongRomanDominationNumber_eq k, hcard5]
    exact (strongRomanDominationNumber_cycleGraph_five_eq_bound (by tauto)).1
  · exact strongRomanDominationNumber_eq_of_isP5BranchGraph hP5 (by tauto)
  · rcases hC5 with ⟨eC5⟩
    have hcard5 : Fintype.card V = 5 := by
      rw [Fintype.card_congr eC5.toEquiv, Fintype.card_fin]
    rw [eC5.strongRomanDominationNumber_eq 8, hcard5]
    exact (strongRomanDominationNumber_cycleGraph_five_eq_bound (by tauto)).1
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six (k := 8) (by decide)
    rw [hnum, hden, romanUpperNum_of_even (by decide),
      strongRomanDominationNumber_eight_eq_of_isP45BranchGraph hP45]
    ring
  · refine strongRomanDominationNumber_eq_of_isP4BranchGraph hP4 ?_
    rcases hk with ⟨he, h10⟩ | ⟨ho, _⟩
    · exact Or.inl ⟨he, by omega⟩
    · exact Or.inr ho

/-- Rational form of the unified `←` direction of `\label{3.7}` across all `k ≥ 2`. -/
theorem strongRomanDominationNumber_rat_eq_of_branch_or_cycleFive {G : SimpleGraph V} {k : ℕ}
    (h : ((k = 2 ∨ k = 4 ∨ k = 6) ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP5BranchGraph)) ∨
      (k = 8 ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP45BranchGraph)) ∨
      (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) ∧ G.IsP4BranchGraph)) :
    (G.strongRomanDominationNumber k : ℚ) = strongRomanUpperCoeff k * Fintype.card V :=
  eq_strongRomanUpperCoeff_mul_iff.mpr (strongRomanDominationNumber_eq_of_branch_or_cycleFive h)

end ConnectedTwoFourSix

/-! ### 5. Explicit `C_4 ∘ K_1` Counterexamples for Odd `k ≥ 3` and Even `k ≥ 8` -/

section Counterexamples

/-- Explicit non-branch connected counterexample `C_4 ∘ K_1` (`8` vertices) achieving the sharp
Corollary `\label{3.5}` upper bound for `γ_k^s` whenever `k ≥ 3` is odd or `k ≥ 8` is even,
while failing to be `C_5`, a `{P_4, P_5}`-branch graph, or a `{P_4}`-branch graph. -/
theorem strongRomanDominationNumber_cycleGraph_four_corona_bot_counterexample
    {k : ℕ} (hk : (Odd k ∧ 3 ≤ k) ∨ (Even k ∧ 8 ≤ k)) :
    let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
    G.Connected ∧
      Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) = 8 ∧
      strongRomanDen k * G.strongRomanDominationNumber k =
        strongRomanNumer k * Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) ∧
      (G.strongRomanDominationNumber k : ℚ) =
        strongRomanUpperCoeff k * Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) ∧
      ¬ Nonempty (G ≃g cycleGraph 5) ∧
      ¬ G.IsP45BranchGraph ∧
      ¬ G.IsP4BranchGraph := by
  intro G
  have hk2 : 2 ≤ k := by rcases hk with ⟨_, h3⟩ | ⟨_, h8⟩ <;> omega
  have hne246 : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 := by
    rcases hk with ⟨ho, _⟩ | ⟨_, h8⟩
    · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd ho (by decide)
    · omega
  obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six hne246
  have hcard8 : Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) = 8 := by decide
  have heq_nat : strongRomanDen k * G.strongRomanDominationNumber k =
      strongRomanNumer k * Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) := by
    rw [hnum, hden, hcard8, strongRomanDominationNumber_cycleGraph_four_corona_bot hk2]; ring
  refine ⟨connected_cycleGraph_four_corona_bot, hcard8, heq_nat,
    eq_strongRomanUpperCoeff_mul_iff.mpr heq_nat, ?_,
    not_isP45BranchGraph_cycleGraph_four_corona_bot,
    not_isP4BranchGraph_cycleGraph_four_corona_bot⟩
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp [hcard8] at h

private theorem connected_cycleGraph_five : (cycleGraph 5).Connected := by
  have h0 : ∀ i : Fin 5, (cycleGraph 5).Reachable 0 i := fun i ↦ by
    fin_cases i
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : (cycleGraph 5).Adj 0 1)).trans
        (Adj.reachable (by decide : (cycleGraph 5).Adj 1 2))
    · exact (Adj.reachable (by decide : (cycleGraph 5).Adj 0 4)).trans
        (Adj.reachable (by decide : (cycleGraph 5).Adj 4 3))
    · exact Adj.reachable (by decide)
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

/-- Non-vacuity witness for the standing and local hypotheses of Theorem `\label{3.7}` (`2 ≤ k`,
connected graph `G` of order `n ≥ 3`): witnessed positively by `P_5` (`k ∈ {2, 4, 6}`), `C_5`
(`k = 8`), and `P_4` (all remaining `k ≥ 2`), and negatively by `C_4 ∘ K_1` (`n = 8 ≥ 3`). -/
theorem nonvacuity_standing_hypotheses {k : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      2 ≤ k ∧ G.Connected ∧ 3 ≤ Fintype.card V ∧
      (((k = 2 ∨ k = 4 ∨ k = 6) ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP5BranchGraph)) ∨
        (k = 8 ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP45BranchGraph)) ∨
        (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) ∧ G.IsP4BranchGraph))) ∧
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).Connected ∧
      3 ≤ Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) := by
  refine ⟨?_, connected_cycleGraph_four_corona_bot, by decide⟩
  by_cases h246 : k = 2 ∨ k = 4 ∨ k = 6
  · exact ⟨Fin 5, inferInstance, pathGraph 5, hk, isP5BranchTree_pathGraph_five.1.connected,
      by decide, Or.inl ⟨h246, Or.inr isP5BranchTree_pathGraph_five.2⟩⟩
  · by_cases h8 : k = 8
    · exact ⟨Fin 5, inferInstance, cycleGraph 5, hk, connected_cycleGraph_five, by decide,
        Or.inr (Or.inl ⟨h8, Or.inl ⟨Iso.refl⟩⟩)⟩
    · refine ⟨Fin 4, inferInstance, pathGraph 4, hk, isP4BranchTree_pathGraph_four.1.connected,
        by decide, Or.inr (Or.inr ⟨?_, isP4BranchTree_pathGraph_four.2⟩)⟩
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · left; exact ⟨even_two_mul q, by omega⟩
      · right; exact ⟨odd_two_mul_add_one q, by omega⟩

/-- Literal refutation of the non-tree `→` direction of Theorem `\label{3.7}`
(`manuscript.tex:490–498`, `arXiv:2604.06818`): for every odd `k ≥ 3` and every even `k ≥ 8`,
there exists a finite connected simple graph of order `n ≥ 3` (`C_4 ∘ K_1`, order `8`) satisfying
`(G.strongRomanDominationNumber k : ℚ) = strongRomanUpperCoeff k * Fintype.card V` that is neither
isomorphic to `C_5` nor a `{P_4, P_5}`- or `{P_4}`-branch graph. -/
theorem not_strongRomanDominationNumber_eq_iff_branch_or_cycleFive
    {k : ℕ} (hk : (Odd k ∧ 3 ≤ k) ∨ (Even k ∧ 8 ≤ k)) :
    ¬ (∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected → 3 ≤ Fintype.card V →
      ((G.strongRomanDominationNumber k : ℚ) = strongRomanUpperCoeff k * Fintype.card V ↔
        ((k = 2 ∨ k = 4 ∨ k = 6) ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP5BranchGraph)) ∨
        (k = 8 ∧ (Nonempty (G ≃g cycleGraph 5) ∨ G.IsP45BranchGraph)) ∨
        (((Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) ∧ G.IsP4BranchGraph))) := by
  intro h
  have hce := strongRomanDominationNumber_cycleGraph_four_corona_bot_counterexample hk
  have hiff := (h ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)) hce.1
    (by rw [hce.2.1]; decide)).mp hce.2.2.2.1
  rcases hiff with ⟨hk246, _⟩ | ⟨rfl, hC5 | hP45⟩ | ⟨_, hP4⟩
  · rcases hk with ⟨ho, _⟩ | ⟨_, h8⟩
    · rcases hk246 with rfl | rfl | rfl <;> exact absurd ho (by decide)
    · omega
  · exact hce.2.2.2.2.1 hC5
  · exact hce.2.2.2.2.2.1 hP45
  · exact hce.2.2.2.2.2.2 hP4

end Counterexamples

end Papers.arxiv_2604_06818
