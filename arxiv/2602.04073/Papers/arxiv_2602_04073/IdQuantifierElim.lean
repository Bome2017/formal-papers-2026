module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_04073.IdClauseNF

/-!
# Quantifier Elimination into Identity Normal Form for $\mathcal{K}$

Formalizes quantifier elimination at intermediate worlds $k < -1$ (`branchNeg`, `exVarMid`) and
the recursive normal-form compiler `IdNF.ofWouldFree` preserving truth sets across $\mathcal{K}$
for all `>`-free $\mathcal{L}_=$-formulas.

## Main declarations

* `Papers.arxiv_2602_04073.IdNF.AllPos`, `Papers.arxiv_2602_04073.IdNF.ofWouldFree`: normal
  form compiler ensuring all counting cardinalities are $\ge 1$.
* `Papers.arxiv_2602_04073.IdNF.allPos_ofWouldFree`,
  `Papers.arxiv_2602_04073.IdNF.eval_ofWouldFree`: positivity invariant and semantic
  adequacy over $\mathcal{K}$.

## Source correspondence

* Quantifier elimination backbone for Claim 10 (`\label{new-into-dnf}`, `arXiv:2602.04073v1`,
  `main.tex` lines 1352–1370).
-/

public section

namespace Papers.arxiv_2602_04073

private def branchNeg (c : IdClause) (reps : List ℕ) : List ℕ → List IdClause
  | [] =>
      let m := reps.length
      [⟨c.eqs, c.neqs, c.posF, c.negF, c.posCards,
        if m = 0 then c.negCards else m :: c.negCards⟩]
  | u :: us =>
      let cPos : IdClause := ⟨c.eqs, c.neqs, u :: c.posF, c.negF, c.posCards, c.negCards⟩
      let brEq := reps.flatMap fun r ↦
        branchNeg ⟨(u, r) :: c.eqs, c.neqs, c.posF, u :: c.negF, c.posCards, c.negCards⟩ reps us
      let brNew :=
        branchNeg ⟨c.eqs, (reps.map (u, ·)) ++ c.neqs, c.posF, u :: c.negF,
          c.posCards, c.negCards⟩ (u :: reps) us
      branchNeg cPos reps us ++ brEq ++ brNew

private theorem allPos_branchNeg {c : IdClause} (hc : c.AllPos) (reps us : List ℕ) :
    ∀ d ∈ branchNeg c reps us, d.AllPos := by
  induction us generalizing c hc reps with
  | nil =>
      intro d hd; dsimp [branchNeg] at hd
      rcases List.mem_singleton.mp hd with rfl; rw [IdClause.allPos_def] at hc ⊢
      refine ⟨hc.1, fun m hm ↦ ?_⟩
      split_ifs at hm with h0
      · exact hc.2 m hm
      · rcases List.mem_cons.mp hm with rfl | hm'; exacts [by omega, hc.2 m hm']
  | cons u us ih =>
      intro d hd; dsimp only [branchNeg] at hd
      rcases List.mem_append.mp hd with h1 | h3
      · rcases List.mem_append.mp h1 with h1a | h2
        · exact ih (c := ⟨c.eqs, c.neqs, u :: c.posF, c.negF, c.posCards, c.negCards⟩)
            (IdClause.allPos_of_cards_eq (c₁ := c) rfl rfl hc) reps _ h1a
        · rcases List.mem_flatMap.mp h2 with ⟨r, _, hr⟩
          exact ih (c := ⟨(u, r) :: c.eqs, c.neqs, c.posF, u :: c.negF, c.posCards, c.negCards⟩)
            (IdClause.allPos_of_cards_eq (c₁ := c) rfl rfl hc) reps _ hr
      · exact ih (c := ⟨c.eqs, (reps.map (u, ·)) ++ c.neqs, c.posF, u :: c.negF,
          c.posCards, c.negCards⟩) (IdClause.allPos_of_cards_eq (c₁ := c) rfl rfl hc)
          (u :: reps) _ h3

private theorem evalMid_of_branchNeg {c : IdClause} {reps us : List ℕ} {d : IdClause}
    {k : NegInt} {g : VarAssignment NegInt} (hd : d ∈ branchNeg c reps us)
    (hev : d.evalMid k g) : c.evalMid k g := by
  induction us generalizing c reps with
  | nil =>
      dsimp [branchNeg] at hd; rcases List.mem_singleton.mp hd with rfl
      simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hev ⊢
      refine ⟨hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1, fun m hm ↦ hev.2.2.2.2 m ?_⟩
      split_ifs; exacts [hm, List.mem_cons_of_mem _ hm]
  | cons u us ih =>
      dsimp only [branchNeg] at hd
      rcases List.mem_append.mp hd with h1 | h3
      · rcases List.mem_append.mp h1 with h1a | h2
        · have h := ih h1a; simp only [IdClause.evalMid_def, IdClause.evalIds_def] at h ⊢
          exact ⟨h.1, fun x hx ↦ h.2.1 x (List.mem_cons_of_mem _ hx), h.2.2⟩
        · rcases List.mem_flatMap.mp h2 with ⟨r, _, hr⟩; have h := ih hr
          simp only [IdClause.evalMid_def, IdClause.evalIds_def] at h ⊢
          exact ⟨⟨fun p hp ↦ h.1.1 p (List.mem_cons_of_mem _ hp), h.1.2⟩,
            h.2.1, fun y hy ↦ h.2.2.1 y (List.mem_cons_of_mem _ hy), h.2.2.2⟩
      · have h := ih h3; simp only [IdClause.evalMid_def, IdClause.evalIds_def] at h ⊢
        exact ⟨⟨h.1.1, fun p hp ↦ h.1.2 p (List.mem_append_right _ hp)⟩,
          h.2.1, fun y hy ↦ h.2.2.1 y (List.mem_cons_of_mem _ hy), h.2.2.2⟩

private theorem eval_branchNeg (c : IdClause) (reps us : List ℕ) (k : NegInt) (hk : k < negOne)
    (g : VarAssignment NegInt) (hreps_neg : ∀ r ∈ reps, ¬ g r ≤ k)
    (hreps_nodup : (reps.map g).Nodup) :
    (∃ d ∈ branchNeg c reps us, d.evalMid k g) ↔
      c.evalMid k g ∧ ∃ a : NegInt, ¬ a ≤ k ∧ (∀ r ∈ reps, a ≠ g r) ∧ ∀ u ∈ us, a ≠ g u := by
  classical
  induction us generalizing c reps with
  | nil =>
      dsimp [branchNeg]; simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      let R : Finset NegInt := (reps.map g).toFinset
      have hR_card : R.card = reps.length := by
        rw [List.toFinset_card_of_nodup hreps_nodup, List.length_map]
      have hR_neg : ∀ a ∈ R, ¬ a ≤ k := fun a ha ↦ by
        rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨r, hr, rfl⟩; exact hreps_neg r hr
      have ha_iff : (∃ a : NegInt, ¬ a ≤ k ∧ ∀ r ∈ reps, a ≠ g r) ↔ R.card ≠ (-1 - k.1).toNat := by
        rw [← exists_gt_and_not_mem_iff k hk R hR_neg]
        refine exists_congr fun a ↦ and_congr Iff.rfl ⟨fun h ha ↦ ?_, fun h r hr heq ↦ ?_⟩
        · rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨r, hr, rfl⟩; exact h r hr rfl
        · exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, heq.symm⟩))
      simp only [IdClause.evalMid_def, IdClause.evalIds_def]; split_ifs with h0
      · have hR0 : R.card = 0 := hR_card.trans h0
        have hex : ∃ a : NegInt, ¬ a ≤ k ∧ ∀ r ∈ reps, a ≠ g r :=
          ha_iff.mpr (by have hk' : k.1 < -1 := negOne_val ▸ (hk : k.1 < negOne.1); omega)
        exact ⟨fun hc ↦ ⟨hc, hex⟩, fun ⟨hc, _⟩ ↦ hc⟩
      · constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          have hcard_ne : R.card ≠ (-1 - k.1).toNat := fun heq ↦
            h5 reps.length List.mem_cons_self
              ((card_eq_toNat_iff_ofNatNeg k (by omega)).mp (hR_card.symm.trans heq))
          exact ⟨⟨h1, h2, h3, h4, fun m hm ↦ h5 m (List.mem_cons_of_mem _ hm)⟩, ha_iff.mpr hcard_ne⟩
        · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hex⟩; refine ⟨h1, h2, h3, h4, fun m hm ↦ ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · intro hkeq
            exact ha_iff.mp hex (hR_card.trans ((card_eq_toNat_iff_ofNatNeg k (by omega)).mpr hkeq))
          · exact h5 m hm'
  | cons u us ih =>
      dsimp only [branchNeg]; simp only [List.mem_append, List.mem_flatMap, or_and_right, exists_or]
      by_cases hgu : g u ≤ k
      · have hL : (∃ d ∈ branchNeg ⟨c.eqs, c.neqs, u :: c.posF, c.negF, c.posCards, c.negCards⟩
            reps us, d.evalMid k g) ↔
            c.evalMid k g ∧ ∃ a : NegInt, ¬ a ≤ k ∧ (∀ r ∈ reps, a ≠ g r) ∧ ∀ v ∈ us, a ≠ g v := by
          rw [ih _ reps hreps_neg hreps_nodup]
          simp only [IdClause.evalMid_def, IdClause.evalIds_def]
          exact and_congr ⟨fun hc ↦ ⟨hc.1, fun x hx ↦ hc.2.1 x (List.mem_cons_of_mem _ hx), hc.2.2⟩,
            fun hc ↦ ⟨hc.1, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hgu) (hc.2.1 x), hc.2.2⟩⟩
            Iff.rfl
        have hM : ¬ ∃ d, (∃ r ∈ reps, d ∈ branchNeg ⟨(u, r) :: c.eqs, c.neqs, c.posF, u :: c.negF,
            c.posCards, c.negCards⟩ reps us) ∧ d.evalMid k g := by
          rintro ⟨d, ⟨r, _, hd⟩, hev⟩
          exact ((IdClause.evalMid_def _ _ _).mp (evalMid_of_branchNeg hd hev)).2.2.1 u
            List.mem_cons_self hgu
        have hR : ¬ ∃ d ∈ branchNeg ⟨c.eqs, (reps.map (u, ·)) ++ c.neqs, c.posF, u :: c.negF,
            c.posCards, c.negCards⟩ (u :: reps) us, d.evalMid k g := by
          rintro ⟨d, hd, hev⟩
          exact ((IdClause.evalMid_def _ _ _).mp (evalMid_of_branchNeg hd hev)).2.2.1 u
            List.mem_cons_self hgu
        rw [or_iff_left hM, or_iff_left hR, hL]
        simp only [List.mem_cons, forall_eq_or_imp]
        refine and_congr Iff.rfl (exists_congr fun a ↦ ?_)
        exact ⟨fun ⟨ha_not, hr, hus⟩ ↦ ⟨ha_not, hr, fun h ↦ ha_not (h ▸ hgu), hus⟩,
          fun ⟨ha_not, hr, _, hus⟩ ↦ ⟨ha_not, hr, hus⟩⟩
      · have hL : ¬ ∃ d ∈ branchNeg ⟨c.eqs, c.neqs, u :: c.posF, c.negF, c.posCards, c.negCards⟩
            reps us, d.evalMid k g := by
          rintro ⟨d, hd, hev⟩
          exact hgu (((IdClause.evalMid_def _ _ _).mp (evalMid_of_branchNeg hd hev)).2.1 u
            List.mem_cons_self)
        by_cases hrep : ∃ r ∈ reps, g u = g r
        · rcases hrep with ⟨r₀, hr₀, hgur₀⟩
          have hR : ¬ ∃ d ∈ branchNeg ⟨c.eqs, (reps.map (u, ·)) ++ c.neqs, c.posF, u :: c.negF,
              c.posCards, c.negCards⟩ (u :: reps) us, d.evalMid k g := by
            rintro ⟨d, hd, hev⟩
            have hmid := evalMid_of_branchNeg hd hev
            simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hmid
            exact hmid.1.2 (u, r₀) (List.mem_append_left _ (List.mem_map.mpr ⟨r₀, hr₀, rfl⟩)) hgur₀
          rw [or_iff_right hL, or_iff_left hR]
          simp only [List.mem_cons, forall_eq_or_imp]; constructor
          · rintro ⟨d, ⟨r, _, hd⟩, hev⟩
            rcases (ih _ reps hreps_neg hreps_nodup).mp ⟨d, hd, hev⟩ with ⟨hc, a, ha, hr, hus⟩
            simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hc ⊢
            have hc' : (∀ p ∈ c.eqs, g p.1 = g p.2) ∧ (∀ p ∈ c.neqs, g p.1 ≠ g p.2) ∧
                (∀ x ∈ c.posF, g x ≤ k) ∧ (∀ y ∈ c.negF, ¬ g y ≤ k) ∧
                (∀ m ∈ c.posCards, k = ofNatNeg m) ∧ (∀ m ∈ c.negCards, k ≠ ofNatNeg m) :=
              ⟨fun p hp ↦ hc.1.1 p (List.mem_cons_of_mem _ hp), hc.1.2,
                hc.2.1, fun y hy ↦ hc.2.2.1 y (List.mem_cons_of_mem _ hy), hc.2.2.2⟩
            exact ⟨⟨⟨hc'.1, hc'.2.1⟩, hc'.2.2⟩, a, ha, hr, fun h ↦ hr r₀ hr₀ (h.trans hgur₀), hus⟩
          · rintro ⟨hc, a, ha, hr, _, hus⟩
            simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hc
            have hc' : IdClause.evalMid
                ⟨(u, r₀) :: c.eqs, c.neqs, c.posF, u :: c.negF, c.posCards, c.negCards⟩ k g := by
              simp only [IdClause.evalMid_def, IdClause.evalIds_def]
              exact ⟨⟨fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ hgur₀) (hc.1.1 p), hc.1.2⟩,
                hc.2.1, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hgu) (hc.2.2.1 y), hc.2.2.2⟩
            rcases (ih _ reps hreps_neg hreps_nodup).mpr ⟨hc', a, ha, hr, hus⟩ with ⟨d, hd, hev⟩
            exact ⟨d, ⟨r₀, hr₀, hd⟩, hev⟩
        · have hreps_neg' : ∀ r ∈ u :: reps, ¬ g r ≤ k := fun r hr ↦
            (List.mem_cons.mp hr).elim (· ▸ hgu) (hreps_neg r)
          have hreps_nodup' : ((u :: reps).map g).Nodup := by
            rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm ↦ ?_, hreps_nodup⟩
            rcases List.mem_map.mp hm with ⟨r, hr, hrg⟩; exact hrep ⟨r, hr, hrg.symm⟩
          have hM : ¬ ∃ d, (∃ r ∈ reps, d ∈ branchNeg ⟨(u, r) :: c.eqs, c.neqs, c.posF, u :: c.negF,
              c.posCards, c.negCards⟩ reps us) ∧ d.evalMid k g := by
            rintro ⟨d, ⟨r, hr, hd⟩, hev⟩
            have hmid := evalMid_of_branchNeg hd hev
            simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hmid
            exact hrep ⟨r, hr, hmid.1.1 (u, r) List.mem_cons_self⟩
          rw [or_iff_right hL, or_iff_right hM]
          simp only [List.mem_cons, forall_eq_or_imp]; constructor
          · rintro ⟨d, hd, hev⟩
            rcases (ih _ (u :: reps) hreps_neg' hreps_nodup').mp ⟨d, hd, hev⟩ with
              ⟨hc, a, ha, hur, hus⟩
            simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hc ⊢
            refine ⟨⟨⟨hc.1.1, fun p hp ↦ hc.1.2 p (List.mem_append_right _ hp)⟩,
              hc.2.1, fun y hy ↦ hc.2.2.1 y (List.mem_cons_of_mem _ hy), hc.2.2.2⟩,
              a, ha, fun r hr ↦ hur r (List.mem_cons_of_mem _ hr), hur u List.mem_cons_self, hus⟩
          · rintro ⟨hc, a, ha, hr, hau, hus⟩
            simp only [IdClause.evalMid_def, IdClause.evalIds_def] at hc
            have hc' : IdClause.evalMid ⟨c.eqs, (reps.map (u, ·)) ++ c.neqs, c.posF, u :: c.negF,
                c.posCards, c.negCards⟩ k g := by
              simp only [IdClause.evalMid_def, IdClause.evalIds_def]
              exact ⟨⟨hc.1.1, fun p hp ↦ (List.mem_append.mp hp).elim
                (fun hm ↦ by
                  rcases List.mem_map.mp hm with ⟨r, hr', rfl⟩; exact fun heq ↦ hrep ⟨r, hr', heq⟩)
                (hc.1.2 p)⟩,
                hc.2.1, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hgu) (hc.2.2.1 y), hc.2.2.2⟩
            exact (ih _ (u :: reps) hreps_neg' hreps_nodup').mpr
              ⟨hc', a, ha, fun r hmem ↦ (List.mem_cons.mp hmem).elim (· ▸ hau) (hr r), hus⟩

private theorem IdClause.evalMid_substVar_update {x y : ℕ} (hyx : y ≠ x) (c : IdClause)
    (k : NegInt) (g : VarAssignment NegInt) (a : NegInt) :
    (c.substVar x y).evalMid k (Function.update g x a) ↔ (c.substVar x y).evalMid k g := by
  simp only [IdClause.evalMid_def, IdClause.evalIds_def, IdClause.substVar_def, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hfn : ∀ p : ℕ × ℕ,
      (Function.update g x a (substPair x y p).1 = Function.update g x a (substPair x y p).2 ↔
        g (substPair x y p).1 = g (substPair x y p).2) := fun p ↦ by
    have hne := substPair_ne hyx p
    simp [Function.update_of_ne hne.1, Function.update_of_ne hne.2]
  have h1 : (∀ p ∈ c.eqs, Function.update g x a (substPair x y p).1 =
      Function.update g x a (substPair x y p).2) ↔
      ∀ p ∈ c.eqs, g (substPair x y p).1 = g (substPair x y p).2 :=
    forall₂_congr fun p _ ↦ hfn p
  have h2 : (∀ p ∈ c.neqs, Function.update g x a (substPair x y p).1 ≠
      Function.update g x a (substPair x y p).2) ↔
      ∀ p ∈ c.neqs, g (substPair x y p).1 ≠ g (substPair x y p).2 :=
    forall₂_congr fun p _ ↦ not_congr (hfn p)
  have h3 : (∀ u ∈ c.posF, Function.update g x a (if u = x then y else u) ≤ k) ↔
      ∀ u ∈ c.posF, g (if u = x then y else u) ≤ k :=
    forall₂_congr fun u _ ↦ by
      have hne : (if u = x then y else u) ≠ x := by split_ifs <;> simp [*]
      simp [Function.update_of_ne hne]
  have h4 : (∀ v ∈ c.negF, ¬ Function.update g x a (if v = x then y else v) ≤ k) ↔
      ∀ v ∈ c.negF, ¬ g (if v = x then y else v) ≤ k :=
    forall₂_congr fun v _ ↦ by
      have hne : (if v = x then y else v) ≠ x := by split_ifs <;> simp [*]
      simp [Function.update_of_ne hne]
  rw [h1, h2, h3, h4]

private theorem evalMid_dropVar {x : ℕ} {c : IdClause} {k : NegInt} {g : VarAssignment NegInt}
    {a : NegInt} (hnone : findEqPartner x c.eqs = none) (hself : ∀ p ∈ c.neqs, p.1 ≠ p.2) :
    c.evalMid k (Function.update g x a) ↔
      IdClause.evalMid ⟨dropVarPairs x c.eqs, dropVarPairs x c.neqs,
          c.posF.filter (· != x), c.negF.filter (· != x), c.posCards, c.negCards⟩ k g ∧
        (∀ u ∈ neqPartners x c.neqs, a ≠ g u) ∧ (x ∈ c.posF → a ≤ k) ∧ (x ∈ c.negF → ¬ a ≤ k) := by
  have heid := evalIds_dropVar (g := g) (a := a) hnone hself
  have hpos : (∀ u ∈ c.posF, Function.update g x a u ≤ k) ↔
      (∀ u ∈ c.posF.filter (· != x), g u ≤ k) ∧ (x ∈ c.posF → a ≤ k) := by
    simp only [List.mem_filter, bne_iff_ne, ne_eq, and_imp]; constructor
    · intro h; exact ⟨fun u hu hux ↦ by simpa [Function.update_of_ne hux] using h u hu,
        fun hx ↦ by simpa using h x hx⟩
    · rintro ⟨hf, hx⟩ u hu; by_cases hux : u = x
      · subst hux; simpa using hx hu
      · simpa [Function.update_of_ne hux] using hf u hu hux
  have hneg : (∀ v ∈ c.negF, ¬ Function.update g x a v ≤ k) ↔
      (∀ v ∈ c.negF.filter (· != x), ¬ g v ≤ k) ∧ (x ∈ c.negF → ¬ a ≤ k) := by
    simp only [List.mem_filter, bne_iff_ne, ne_eq, and_imp]; constructor
    · intro h; exact ⟨fun v hv hvx ↦ by simpa [Function.update_of_ne hvx] using h v hv,
        fun hx ↦ by simpa using h x hx⟩
    · rintro ⟨hf, hx⟩ v hv; by_cases hvx : v = x
      · subst hvx; simpa using hx hv
      · simpa [Function.update_of_ne hvx] using hf v hv hvx
  simp only [IdClause.evalMid_def, heid, hpos, hneg]; simp only [IdClause.evalIds_def]; tauto

private def exVarMid (x : ℕ) (c : IdClause) : List IdClause :=
  if c.neqs.any fun p ↦ decide (p.1 = p.2) then []
  else match findEqPartner x c.eqs with
    | some y => [c.substVar x y]
    | none =>
        let c' : IdClause := ⟨dropVarPairs x c.eqs, dropVarPairs x c.neqs,
          c.posF.filter (· != x), c.negF.filter (· != x), c.posCards, c.negCards⟩
        if x ∈ c.posF then if x ∈ c.negF then [] else [c']
        else if x ∈ c.negF then branchNeg c' [] (neqPartners x c.neqs)
        else [c']

private theorem allPos_exVarMid {x : ℕ} {c : IdClause} (hc : c.AllPos) :
    ∀ d ∈ exVarMid x c, d.AllPos := by
  intro d hd; dsimp only [exVarMid] at hd
  by_cases hself : (c.neqs.any fun p ↦ decide (p.1 = p.2)) = true
  · simp only [eq_true hself, ↓reduceIte] at hd; nomatch hd
  · simp only [eq_false hself, ↓reduceIte] at hd
    cases h : findEqPartner x c.eqs with
    | some y =>
        rw [h] at hd; rcases List.mem_singleton.mp hd with rfl
        rw [IdClause.substVar_def]; exact IdClause.allPos_of_cards_eq (c₁ := c) rfl rfl hc
    | none =>
        rw [h] at hd; dsimp only at hd
        have hc' : IdClause.AllPos ⟨dropVarPairs x c.eqs, dropVarPairs x c.neqs,
            c.posF.filter (· != x), c.negF.filter (· != x), c.posCards, c.negCards⟩ :=
          IdClause.allPos_of_cards_eq (c₁ := c) rfl rfl hc
        split_ifs at hd
        · nomatch hd
        · rcases List.mem_singleton.mp hd with rfl; exact hc'
        · exact allPos_branchNeg hc' [] _ d hd
        · rcases List.mem_singleton.mp hd with rfl; exact hc'

private theorem eval_exVarMid {x : ℕ} {c : IdClause} {k : NegInt} (hk : k < negOne)
    {g : VarAssignment NegInt} :
    (∃ d ∈ exVarMid x c, d.evalMid k g) ↔ ∃ a : NegInt, c.evalMid k (Function.update g x a) := by
  classical
  dsimp only [exVarMid]
  by_cases hself : (c.neqs.any fun p ↦ decide (p.1 = p.2)) = true
  · simp only [eq_true hself, ↓reduceIte]
    simp only [List.any_eq_true, decide_eq_true_eq] at hself
    rcases hself with ⟨⟨u, v⟩, huv, heq⟩
    simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists]
    intro a h; simp only [IdClause.evalMid_def, IdClause.evalIds_def] at h
    exact h.1.2 (u, v) huv (congrArg (Function.update g x a) heq)
  · simp only [eq_false hself, ↓reduceIte]
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hself
    cases h : findEqPartner x c.eqs with
    | some y =>
        rcases findEqPartner_some h with ⟨hyx, hmem⟩
        simp only [List.mem_singleton, exists_eq_left]; constructor
        · intro hsub; refine ⟨g y, ?_⟩
          have hxy : Function.update g x (g y) x = Function.update g x (g y) y := by
            simp [Function.update_of_ne hyx]
          exact (IdClause.evalMid_substVar hxy).mp
            ((IdClause.evalMid_substVar_update hyx c k g (g y)).mpr hsub)
        · rintro ⟨a, ha⟩
          have hxy : Function.update g x a x = Function.update g x a y := by
            have ha' := ha; simp only [IdClause.evalMid_def, IdClause.evalIds_def] at ha'
            rcases hmem with hmem | hmem
            · exact ha'.1.1 (x, y) hmem
            · exact (ha'.1.1 (y, x) hmem).symm
          exact (IdClause.evalMid_substVar_update hyx c k g a).mp
            ((IdClause.evalMid_substVar hxy).mpr ha)
    | none =>
        have hself' : ∀ p ∈ c.neqs, p.1 ≠ p.2 := fun p hp heq ↦ hself p hp heq
        dsimp only
        by_cases hpos : x ∈ c.posF <;> by_cases hneg : x ∈ c.negF
        · simp only [hpos, hneg, ↓reduceIte, List.not_mem_nil, false_and, exists_false, false_iff,
            not_exists]
          intro a ha; simp only [IdClause.evalMid_def] at ha
          exact ha.2.2.1 x hneg (ha.2.1 x hpos)
        · simp only [hpos, hneg, ↓reduceIte, List.mem_singleton, exists_eq_left]
          constructor
          · intro hc'
            rcases exists_le_and_ne_finset_negInt k ((neqPartners x c.neqs).toFinset.image g) with
              ⟨a, hak, ha⟩
            refine ⟨a, (evalMid_dropVar h hself').mpr ⟨hc', fun u hu heq ↦ ?_,
              fun _ ↦ hak, fun hn ↦ absurd hn hneg⟩⟩
            exact ha (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, heq.symm⟩)
          · rintro ⟨a, ha⟩; exact ((evalMid_dropVar h hself').mp ha).1
        · simp only [hpos, hneg, ↓reduceIte]
          rw [eval_branchNeg _ [] _ k hk g (fun _ h ↦ nomatch h) List.nodup_nil]
          simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]; constructor
          · rintro ⟨hc', a, ha, hus⟩
            exact ⟨a, (evalMid_dropVar h hself').mpr
              ⟨hc', hus, fun hp ↦ absurd hp hpos, fun _ ↦ ha⟩⟩
          · rintro ⟨a, ha⟩; rcases (evalMid_dropVar h hself').mp ha with ⟨hc', hus, _, hna⟩
            exact ⟨hc', a, hna hneg, hus⟩
        · simp only [hpos, hneg, ↓reduceIte, List.mem_singleton, exists_eq_left]
          constructor
          · intro hc'
            rcases exists_ne_finset_negInt ((neqPartners x c.neqs).toFinset.image g) with ⟨a, ha⟩
            refine ⟨a, (evalMid_dropVar h hself').mpr ⟨hc', fun u hu heq ↦ ?_,
              fun hp ↦ absurd hp hpos, fun hn ↦ absurd hn hneg⟩⟩
            exact ha (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, heq.symm⟩)
          · rintro ⟨a, ha⟩; exact ((evalMid_dropVar h hself').mp ha).1

private def IdNF.exVar (x : ℕ) (nf : IdNF) : IdNF :=
  ⟨nf.botCs.flatMap (exVarIds x), nf.topCs.flatMap (exVarIds x), nf.midCs.flatMap (exVarMid x)⟩

/-- Positivity invariant requiring every cardinality bound in every clause of `nf` to be $\ge 1$.
-/
def IdNF.AllPos (nf : IdNF) : Prop :=
  (∀ c ∈ nf.botCs, c.AllPos) ∧ (∀ c ∈ nf.topCs, c.AllPos) ∧ (∀ c ∈ nf.midCs, c.AllPos)

private theorem IdNF.allPos_neg {nf : IdNF} (hnf : nf.AllPos) : nf.neg.AllPos := by
  dsimp [IdNF.AllPos]; rw [IdNF.neg_def]
  exact ⟨allPos_negClausesIds _, allPos_negClausesIds _, allPos_negClausesMid hnf.2.2⟩

private theorem IdNF.allPos_or {nf₁ nf₂ : IdNF} (h₁ : nf₁.AllPos) (h₂ : nf₂.AllPos) :
    (nf₁.or nf₂).AllPos := by
  dsimp [IdNF.AllPos]; rw [IdNF.or_def]
  exact ⟨fun c hc ↦ (List.mem_append.mp hc).elim (h₁.1 c) (h₂.1 c),
    fun c hc ↦ (List.mem_append.mp hc).elim (h₁.2.1 c) (h₂.2.1 c),
    fun c hc ↦ (List.mem_append.mp hc).elim (h₁.2.2 c) (h₂.2.2 c)⟩

private theorem IdNF.allPos_exVar (x : ℕ) {nf : IdNF} (hnf : nf.AllPos) : (nf.exVar x).AllPos :=
  ⟨fun _ h ↦ by
      rcases List.mem_flatMap.mp h with ⟨c, hc, hd⟩; exact allPos_exVarIds (hnf.1 c hc) _ hd,
    fun _ h ↦ by
      rcases List.mem_flatMap.mp h with ⟨c, hc, hd⟩; exact allPos_exVarIds (hnf.2.1 c hc) _ hd,
    fun _ h ↦ by
      rcases List.mem_flatMap.mp h with ⟨c, hc, hd⟩; exact allPos_exVarMid (hnf.2.2 c hc) _ hd⟩

private theorem IdNF.eval_exVar (x : ℕ) (nf : IdNF) (w : ModelKWorld) (g : VarAssignment NegInt) :
    (nf.exVar x).eval w g ↔ ∃ a : NegInt, nf.eval w (Function.update g x a) := by
  cases w using WithBot.recBotCoe with
  | bot =>
      simp only [IdNF.eval_bot, IdNF.exVar, List.mem_flatMap]
      exact ⟨fun ⟨d, ⟨c, hc, hd⟩, hev⟩ ↦
          let ⟨a, ha⟩ := eval_exVarIds.mp ⟨d, hd, hev⟩; ⟨a, c, hc, ha⟩,
        fun ⟨a, c, hc, ha⟩ ↦
          let ⟨d, hd, hev⟩ := eval_exVarIds.mpr ⟨a, ha⟩; ⟨d, ⟨c, hc, hd⟩, hev⟩⟩
  | coe k =>
      simp only [IdNF.eval_coe]; dsimp only [IdNF.exVar]; split_ifs with hk
      · simp only [List.mem_flatMap]
        exact ⟨fun ⟨d, ⟨c, hc, hd⟩, hev⟩ ↦
            let ⟨a, ha⟩ := eval_exVarIds.mp ⟨d, hd, hev⟩; ⟨a, c, hc, ha⟩,
          fun ⟨a, c, hc, ha⟩ ↦
            let ⟨d, hd, hev⟩ := eval_exVarIds.mpr ⟨a, ha⟩; ⟨d, ⟨c, hc, hd⟩, hev⟩⟩
      · have hlt : k < negOne := lt_of_le_of_ne (le_negOne k) hk
        simp only [List.mem_flatMap]
        exact ⟨fun ⟨d, ⟨c, hc, hd⟩, hev⟩ ↦
            let ⟨a, ha⟩ := (eval_exVarMid hlt).mp ⟨d, hd, hev⟩; ⟨a, c, hc, ha⟩,
          fun ⟨a, c, hc, ha⟩ ↦
            let ⟨d, hd, hev⟩ := (eval_exVarMid hlt).mpr ⟨a, ha⟩; ⟨d, ⟨c, hc, hd⟩, hev⟩⟩

/-- Recursive compiler transforming a `>`-free $\mathcal{L}_=$-formula into an equivalent
`IdNF`. -/
def IdNF.ofWouldFree : Formula .withEq → IdNF
  | .pred n i xs =>
      if h : n = 1 ∧ i = 0 then
        ⟨[], [emptyIdClause], [⟨[], [], [xs (h.1 ▸ 0)], [], [], []⟩]⟩
      else ⟨[], [], []⟩
  | .extra (.eqAtom u v) =>
      let c : IdClause := ⟨[(u, v)], [], [], [], [], []⟩
      ⟨[c], [c], [c]⟩
  | .neg φ => (ofWouldFree φ).neg
  | .imp φ ψ => (ofWouldFree φ).neg.or (ofWouldFree ψ)
  | .would _ _ => ⟨[], [], []⟩
  | .all x φ => ((ofWouldFree φ).neg.exVar x).neg

theorem IdNF.allPos_ofWouldFree (φ : Formula .withEq) : (IdNF.ofWouldFree φ).AllPos := by
  induction φ with
  | pred n i xs =>
      dsimp only [IdNF.ofWouldFree]; split_ifs
      · refine ⟨fun _ h ↦ (nomatch h), fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;>
          (rcases List.mem_singleton.mp hc with rfl; simp [IdClause.allPos_def, emptyIdClause_def])
      · exact ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
  | extra a =>
      cases a with
      | eqAtom u v =>
          refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;>
            (rcases List.mem_singleton.mp h with rfl; simp [IdClause.allPos_def])
  | neg _ ih => exact IdNF.allPos_neg ih
  | imp _ _ ih₁ ih₂ => exact IdNF.allPos_or (IdNF.allPos_neg ih₁) ih₂
  | would _ _ => exact ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
  | all x _ ih => exact IdNF.allPos_neg (IdNF.allPos_exVar x (IdNF.allPos_neg ih))

theorem IdNF.eval_ofWouldFree {φ : Formula .withEq} (hφ : φ.IsWouldFree)
    (w : ModelKWorld) (g : VarAssignment NegInt) :
    modelK.Satisfies w g φ ↔ (IdNF.ofWouldFree φ).eval w g := by
  induction φ generalizing g with
  | pred n i xs =>
      rw [modelK_satisfies_pred_iff]; dsimp only [IdNF.ofWouldFree]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; cases w using WithBot.recBotCoe with
        | bot => simp [IdNF.eval_bot]
        | coe k =>
            rw [IdNF.eval_coe]; split_ifs with hk
            · subst hk; simp [emptyIdClause_def, IdClause.evalIds_def, le_negOne]
            · simp [IdClause.evalMid_def, IdClause.evalIds_def]
      · cases w using WithBot.recBotCoe with
        | bot =>
            simp only [IdNF.eval_bot, List.not_mem_nil, false_and, exists_false,
              iff_false]; rintro ⟨hn, hi, _⟩; exact h ⟨hn, hi⟩
        | coe k =>
            simp only [IdNF.eval_coe, List.not_mem_nil, false_and, exists_false,
              ite_self, iff_false]; rintro ⟨hn, hi, _⟩; exact h ⟨hn, hi⟩
  | extra a =>
      cases a with
      | eqAtom u v =>
          have hsat : modelK.Satisfies w g (.extra (.eqAtom u v)) ↔ g u = g v := by
            rw [← Formula.eqPred_def, OrderModel.satisfies_eqPred]
          rw [hsat]
          cases w using WithBot.recBotCoe with
          | bot => simp [IdNF.eval_bot, IdNF.ofWouldFree, IdClause.evalIds_def]
          | coe k =>
              rw [IdNF.eval_coe]; dsimp only [IdNF.ofWouldFree]; split_ifs <;>
                simp [IdClause.evalMid_def, IdClause.evalIds_def]
  | neg _ ih =>
      rw [Formula.isWouldFree_neg] at hφ
      rw [OrderModel.satisfies_neg, IdNF.ofWouldFree, IdNF.eval_neg, ih hφ]
  | imp _ _ ih₁ ih₂ =>
      rw [Formula.isWouldFree_imp] at hφ
      rw [OrderModel.satisfies_imp, IdNF.ofWouldFree, IdNF.eval_or, IdNF.eval_neg,
        ih₁ hφ.1, ih₂ hφ.2]; tauto
  | would _ _ => simp at hφ
  | all x _ ih =>
      rw [Formula.isWouldFree_all] at hφ
      rw [modelK_satisfies_all_iff, IdNF.ofWouldFree, IdNF.eval_neg, IdNF.eval_exVar]
      simp only [IdNF.eval_neg]; push Not; exact forall_congr' fun _ ↦ ih hφ _

theorem IdNF.allPos_def (nf : IdNF) :
    nf.AllPos = ((∀ c ∈ nf.botCs, c.AllPos) ∧ (∀ c ∈ nf.topCs, c.AllPos) ∧
      ∀ c ∈ nf.midCs, c.AllPos) := by rfl

end Papers.arxiv_2602_04073
