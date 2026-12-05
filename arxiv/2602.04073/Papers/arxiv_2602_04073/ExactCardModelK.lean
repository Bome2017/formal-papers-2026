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
public import Papers.arxiv_2602_04073.OrderModelK
public import Mathlib.Data.Finset.Card

/-!
# Exact-Cardinality Formulas in Ordering Model $\mathcal{K}$

Formalizes exact-cardinality semantics $\exists_{=n} x\,\psi(x)$ (`Formula.existsEqCard`),
its characterization $\{-(n + 1)\}$ in $\mathcal{K}$, and Claim 9 from
Section 5.1 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`).

## Main declarations

* `Papers.arxiv_2602_04073.OrderModel.satisfies_existsEqCard_iff`: exact-cardinality semantics
  on any ordering model.
* `Papers.arxiv_2602_04073.modelK_satisfies_existsEqCard_neg_predF_iff`,
  `modelK_truthSet_existsEqCard_neg_predF`, `modelK_truthSet_existsEqCard_eq_boundary`: exact
  cardinality characterization in $\mathcal{K}$.
* `Papers.arxiv_2602_04073.modelK_exists_wouldFree_eq_truthSet_withEq`: Claim 9.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 1331–1389.
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-! ### Exact-Counting Formula Semantics $\exists_{=n} x\,\psi(x)$ -/

private theorem orderModel_satisfies_conjList (M : OrderModel.{u, v}) {s : LangSig}
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (ψs : List (Formula s)) :
    M.Satisfies w g (Formula.conjList ψs) ↔ ∀ ψ ∈ ψs, M.Satisfies w g ψ := by
  induction ψs with | nil => simp | cons _ _ ih => simp [ih]

private theorem orderModel_satisfies_disjList (M : OrderModel.{u, v}) {s : LangSig}
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (ψs : List (Formula s)) :
    M.Satisfies w g (Formula.disjList ψs) ↔ ∃ ψ ∈ ψs, M.Satisfies w g ψ := by
  induction ψs with | nil => simp | cons _ _ ih => simp [ih]

private def assignVars {D : Type v} (g : VarAssignment D) : List ℕ → List D → VarAssignment D
  | v :: vs, a :: as => assignVars (Function.update g v a) vs as
  | _, _ => g

private theorem assignVars_of_notMem {D : Type v} (g : VarAssignment D) {vars : List ℕ}
    {vals : List D} {u : ℕ} (hu : u ∉ vars) : assignVars g vars vals u = g u := by
  induction vars generalizing g vals with
  | nil => rfl
  | cons v vs ih => cases vals with
    | nil => rfl
    | cons a as =>
        have hne : u ≠ v := fun h ↦ hu (h ▸ List.mem_cons_self)
        rw [assignVars, ih _ (fun h ↦ hu (List.mem_cons_of_mem _ h)), Function.update_of_ne hne]

private theorem assignVars_nth {D : Type v} (g : VarAssignment D) {n : ℕ} {vars : List ℕ}
    (hnodup : vars.Nodup) (hlen : vars.length = n) (f : Fin n → D) (i : Fin n) :
    assignVars g vars ((List.finRange n).map f) (vars[i.1]'(hlen ▸ i.2)) = f i := by
  induction vars generalizing g n with
  | nil => subst hlen; exact Fin.elim0 i
  | cons v vs ih =>
      rcases n with _ | m; · simp at hlen
      have hlen' : vs.length = m := by simpa using hlen
      rcases List.nodup_cons.mp hnodup with ⟨hv_not, hnodup'⟩
      rw [List.finRange_succ, List.map_cons, assignVars]
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, List.getElem_cons_zero]
          rw [assignVars_of_notMem _ hv_not, Function.update_self]
      | succ j =>
          simpa [Function.comp_def] using ih (Function.update g v (f 0)) hnodup' hlen'
            (fun k ↦ f k.succ) j

private theorem satisfies_foldr_ex_iff (M : OrderModel.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (vars : List ℕ) (body : Formula .withEq) :
    M.Satisfies w g (vars.foldr Formula.ex body) ↔
      ∃ vals : List M.frame.Domain, vals.length = vars.length ∧
        (∀ a ∈ vals, a ∈ M.frame.localDomain w) ∧ M.Satisfies w (assignVars g vars vals) body := by
  induction vars generalizing g with
  | nil =>
      simp only [List.foldr_nil, List.length_nil, List.length_eq_zero_iff, exists_eq_left,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]; rfl
  | cons v vs ih =>
      simp only [List.foldr_cons, OrderModel.satisfies_ex, ih]; constructor
      · rintro ⟨a, ha, vals, hlen, hdom, hsat⟩
        exact ⟨a :: vals, by simpa using hlen, fun b hb ↦
          (List.mem_cons.mp hb).elim (fun h ↦ h ▸ ha) (hdom b), hsat⟩
      · rintro ⟨_ | ⟨a, vals⟩, hlen, hdom, hsat⟩
        · simp at hlen
        · exact ⟨a, hdom a List.mem_cons_self, vals, by simpa using hlen,
            fun b hb ↦ hdom b (List.mem_cons_of_mem _ hb), hsat⟩

/-- Exact-cardinality semantics of $\exists_{=n} x\,\psi(x)$ (`main.tex` line 1344) on any
ordering model `M` for `n ≥ 1`. -/
theorem OrderModel.satisfies_existsEqCard_iff (M : OrderModel.{u, v}) {n : ℕ} (hn : 1 ≤ n)
    (x : ℕ) (ψ : Formula .withEq) (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    M.Satisfies w g (Formula.existsEqCard n x ψ) ↔
      ∃ S : Finset M.frame.Domain,
        (∀ a : M.frame.Domain,
          a ∈ S ↔ a ∈ M.frame.localDomain w ∧ M.Satisfies w (Function.update g x a) ψ) ∧
        S.card = n := by
  classical
  rw [Formula.existsEqCard_def]
  set base := (insert x ψ.freeVars).max' ⟨x, Finset.mem_insert_self x _⟩ + 1
  set vars : List ℕ := (List.range n).map (fun i ↦ base + i)
  set yAll : ℕ := base + n
  have hvars_len : vars.length = n := by simp [vars]
  have hvars_nodup : vars.Nodup := List.nodup_range.map (fun _ _ h ↦ by omega)
  have hbase_gt : ∀ u ∈ insert x ψ.freeVars, u < base := fun u hu ↦
    Nat.lt_succ_of_le (Finset.le_max' _ u hu)
  have hvars_gt : ∀ v ∈ vars, ∀ u ∈ insert x ψ.freeVars, u < v := fun v hv u hu ↦ by
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact lt_of_lt_of_le (hbase_gt u hu) (Nat.le_add_right base i)
  have hyAll_gt : ∀ u ∈ insert x ψ.freeVars, u < yAll := fun u hu ↦
    lt_of_lt_of_le (hbase_gt u hu) (Nat.le_add_right base n)
  have hsubst_var : ∀ (g' : VarAssignment M.frame.Domain) (v : ℕ),
      (∀ u ∈ ψ.freeVars, u ≠ x → g' u = g u) →
      (M.Satisfies w g' (ψ.substSingle x v) ↔
        M.Satisfies w (Function.update g x (g' v)) ψ) := by
    intro g' v hag; rw [OrderModel.satisfies_substSingle]
    refine M.satisfies_congr fun u hu ↦ ?_
    by_cases hux : u = x
    · subst hux; simp
    · simp [Function.update_of_ne hux, hag u hu hux]
  rw [satisfies_foldr_ex_iff]; constructor
  · rintro ⟨vals, hlen, hdom, hbody⟩
    rw [OrderModel.satisfies_and, OrderModel.satisfies_and] at hbody
    rcases hbody with ⟨hbody1, hbody21, hbody22⟩
    have hlen' : vals.length = n := hlen.trans hvars_len
    let f : Fin n → M.frame.Domain := fun i ↦ vals[i.1]'(hlen' ▸ i.2)
    have hvals_eq : vals = (List.finRange n).map f :=
      List.ext_getElem (by simp [hlen']) fun i _ _ ↦ by simp [f]
    rw [hvals_eq] at hbody1 hbody21 hbody22
    set g' := assignVars g vars ((List.finRange n).map f)
    have hag : ∀ u ∈ ψ.freeVars, u ≠ x → g' u = g u := fun u hu _ ↦
      assignVars_of_notMem g fun hv ↦ (ne_of_lt (hvars_gt u hv u (Finset.mem_insert_of_mem hu))) rfl
    have hgi_fn : ∀ i : Fin n, g' (base + i.1) = f i := fun i ↦ by
      simpa [vars] using assignVars_nth g hvars_nodup hvars_len f i
    have hf_sat : ∀ i : Fin n, M.Satisfies w (Function.update g x (f i)) ψ := fun i ↦ by
      have hpos := (orderModel_satisfies_conjList M w g' _).mp hbody1 (ψ.substSingle x (base + i.1))
        (List.mem_map.mpr ⟨base + i.1, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, rfl⟩)
      rwa [hsubst_var g' (base + i.1) hag, hgi_fn i] at hpos
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne; have hne_nat : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      have hneq := (orderModel_satisfies_conjList M w g' _).mp hbody22
        (.neg (.eqPred (base + i.1) (base + j.1)))
        (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
          List.mem_filterMap.mpr ⟨j.1, List.mem_range.mpr j.2, by simp [hne_nat]⟩⟩)
      rw [OrderModel.satisfies_neg, OrderModel.satisfies_eqPred, hgi_fn i, hgi_fn j] at hneq
      exact hneq hij
    refine ⟨(List.finRange n).map f |>.toFinset, fun a ↦ ⟨fun ha ↦ ?_, fun ⟨ha_dom, ha_sat⟩ ↦ ?_⟩,
      ?_⟩
    · rw [List.mem_toFinset, List.mem_map] at ha
      rcases ha with ⟨i, _, rfl⟩
      exact ⟨hdom (f i) (List.getElem_mem _), hf_sat i⟩
    · have hall := (M.satisfies_all w g' yAll _).mp hbody21 a ha_dom
      rw [OrderModel.satisfies_imp, hsubst_var (Function.update g' yAll a) yAll fun u hu hux ↦ by
        rw [Function.update_of_ne (ne_of_lt (hyAll_gt u (Finset.mem_insert_of_mem hu)))]
        exact hag u hu hux, Function.update_self] at hall
      rcases (orderModel_satisfies_disjList M w (Function.update g' yAll a) _).mp
          (hall ha_sat) with ⟨_, hmem, heq⟩
      rcases List.mem_map.mp hmem with ⟨_, hv, rfl⟩
      rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      rw [OrderModel.satisfies_eqPred, Function.update_self,
        Function.update_of_ne (by dsimp [yAll]; omega), hgi_fn ⟨i, hi⟩] at heq
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨⟨i, hi⟩, List.mem_finRange _, heq.symm⟩
    · rw [List.toFinset_card_of_nodup (List.nodup_finRange n |>.map hf_inj), List.length_map,
        List.length_finRange]
  · rintro ⟨S, hS, hcard⟩
    have hnodup : S.toList.Nodup := S.nodup_toList
    have hlenS : S.toList.length = n := S.length_toList.trans hcard
    let f : Fin n → M.frame.Domain := fun i ↦ S.toList[i.1]'(hlenS ▸ i.2)
    have hf_inj : Function.Injective f := fun i j h ↦ by
      have h1 : i.1 < S.toList.length := hlenS ▸ i.2
      have h2 : j.1 < S.toList.length := hlenS ▸ j.2
      have heq : (⟨i.1, h1⟩ : Fin S.toList.length) = ⟨j.1, h2⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup h
      exact Fin.ext (congrArg (Fin.val : Fin S.toList.length → ℕ) heq)
    have hf_mem : ∀ i : Fin n, f i ∈ S := fun i ↦
      Finset.mem_toList.mp (List.getElem_mem _)
    have hmem_ex : ∀ a ∈ S, ∃ i : Fin n, f i = a := fun a ha ↦ by
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha) with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hlenS ▸ hk⟩, rfl⟩
    refine ⟨(List.finRange n).map f, by simp,
      fun a ha ↦ by rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact ((hS (f i)).mp (hf_mem i)).1,
      ?_⟩
    set g' := assignVars g vars ((List.finRange n).map f)
    have hag : ∀ u ∈ ψ.freeVars, u ≠ x → g' u = g u := fun u hu _ ↦
      assignVars_of_notMem g fun hv ↦ (ne_of_lt (hvars_gt u hv u (Finset.mem_insert_of_mem hu))) rfl
    have hgi_fn : ∀ i : Fin n, g' (base + i.1) = f i := fun i ↦ by
      simpa [vars] using assignVars_nth g hvars_nodup hvars_len f i
    rw [OrderModel.satisfies_and, OrderModel.satisfies_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [orderModel_satisfies_conjList]; intro ξ hξ
      rcases List.mem_map.mp hξ with ⟨_, hv, rfl⟩
      rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      rw [hsubst_var g' (base + i) hag, hgi_fn ⟨i, hi⟩]
      exact ((hS (f ⟨i, hi⟩)).mp (hf_mem ⟨i, hi⟩)).2
    · rw [M.satisfies_all]; intro a ha
      rw [OrderModel.satisfies_imp, hsubst_var (Function.update g' yAll a) yAll fun u hu hux ↦ by
        rw [Function.update_of_ne (ne_of_lt (hyAll_gt u (Finset.mem_insert_of_mem hu)))]
        exact hag u hu hux, Function.update_self]
      intro ha_sat; rcases hmem_ex a ((hS a).mpr ⟨ha, ha_sat⟩) with ⟨i, rfl⟩
      rw [orderModel_satisfies_disjList]
      refine ⟨.eqPred yAll (base + i.1), List.mem_map.mpr
        ⟨base + i.1, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, rfl⟩, ?_⟩
      rw [OrderModel.satisfies_eqPred, Function.update_self,
        Function.update_of_ne (by dsimp [yAll]; omega), hgi_fn i]
    · rw [orderModel_satisfies_conjList]; intro ξ hξ
      rcases List.mem_flatMap.mp hξ with ⟨i, hi, hξ'⟩
      rcases List.mem_filterMap.mp hξ' with ⟨j, hj, hsome⟩
      rw [List.mem_range] at hi hj
      by_cases hij : i = j
      · simp [hij] at hsome
      · simp only [hij, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
        rw [OrderModel.satisfies_neg, OrderModel.satisfies_eqPred, hgi_fn ⟨i, hi⟩, hgi_fn ⟨j, hj⟩]
        exact fun heq ↦ hij (by simpa using congrArg Fin.val (hf_inj heq))

/-- Finite set of negative integers strictly greater than `k`. -/
noncomputable def negIntTailFinset (k : NegInt) : Finset NegInt :=
  ((List.range (-1 - k.1).toNat).map ofNatNeg).toFinset

theorem mem_negIntTailFinset_iff (k a : NegInt) :
    a ∈ negIntTailFinset k ↔ ¬ a ≤ k := by
  rw [negIntTailFinset, List.mem_toFinset, List.mem_map]; constructor
  · rintro ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
    change ¬ (ofNatNeg m).1 ≤ k.1; simp only [ofNatNeg_val]; omega
  · intro hlt; refine ⟨(-1 - a.1).toNat, List.mem_range.mpr ?_, ?_⟩
    · have := a.2; change ¬ a.1 ≤ k.1 at hlt; omega
    · ext; simp only [ofNatNeg_val]; have := a.2; omega

theorem card_negIntTailFinset (k : NegInt) :
    (negIntTailFinset k).card = (-1 - k.1).toNat := by
  rw [negIntTailFinset, List.toFinset_card_of_nodup, List.length_map, List.length_range]
  refine List.nodup_range.map fun m₁ m₂ h ↦ ?_
  have hv := congrArg Subtype.val h; simp only [ofNatNeg_val] at hv; omega

/-- In $\mathcal{K}$, $\exists_{=n} x_0\,\neg F(x_0)$ holds at $w$ iff $w = -(n + 1)
= \mathrm{ofNatNeg}\ n$ (`main.tex` line 1387). -/
theorem modelK_satisfies_existsEqCard_neg_predF_iff {n : ℕ} (hn : 1 ≤ n) (w : ModelKWorld)
    (g : VarAssignment NegInt) :
    modelK.Satisfies w g (Formula.existsEqCard n 0 (.neg (.predF 0))) ↔
      w = (ofNatNeg n : WithBot NegInt) := by
  rw [OrderModel.satisfies_existsEqCard_iff modelK hn]
  cases w using WithBot.recBotCoe with
  | bot =>
      simp only [WithBot.bot_ne_coe, iff_false, not_exists, not_and]; intro S hS _
      let pick : NegInt := if hne : S.Nonempty then predNeg (S.min' hne) else negOne
      have hmem : pick ∈ S := (hS pick).mpr ⟨trivial, by simp⟩
      by_cases hne : S.Nonempty
      · simp only [pick, hne, ↓reduceDIte] at hmem
        exact not_lt_of_ge (Finset.min'_le S _ hmem) (predNeg_lt _)
      · exact hne ⟨pick, hmem⟩
  | coe k =>
      simp only [Set.mem_univ, true_and, OrderModel.satisfies_neg, Function.update_self,
        modelK_satisfies_predF_coe, WithBot.coe_inj]
      constructor
      · rintro ⟨S, hS, rfl⟩
        have hS_eq : S = negIntTailFinset k := by
          ext a; rw [hS, mem_negIntTailFinset_iff]
        have hcard : S.card = (-1 - k.1).toNat := hS_eq ▸ card_negIntTailFinset k
        ext; simp only [ofNatNeg_val]; omega
      · rintro rfl; refine ⟨negIntTailFinset (ofNatNeg n), fun a ↦ mem_negIntTailFinset_iff _ a, ?_⟩
        rw [card_negIntTailFinset]; simp only [ofNatNeg_val]; omega

/-- Truth-set characterization of $\exists_{=n} x_0\,\neg F(x_0)$ in $\mathcal{K}$. -/
theorem modelK_truthSet_existsEqCard_neg_predF {n : ℕ} (hn : 1 ≤ n) (g : VarAssignment NegInt) :
    modelK.truthSet (Formula.existsEqCard n 0 (.neg (.predF 0))) g =
      {((ofNatNeg n) : WithBot NegInt)} := by
  ext w; rw [OrderModel.mem_truthSet_iff, Set.mem_singleton_iff]
  exact modelK_satisfies_existsEqCard_neg_predF_iff hn w g

/-- When `g x = ofNatNeg n` and `g y = ofNatNeg (n - 1)`, $\exists_{=n} x_0\,\neg F(x_0)$ has
the same truth set in $\mathcal{K}$ as $F(x) \wedge \neg F(y)$ (`main.tex` line 1387). -/
theorem modelK_truthSet_existsEqCard_eq_boundary {n : ℕ} (hn : 1 ≤ n)
    {g : VarAssignment NegInt} {x y : ℕ} (hx : g x = ofNatNeg n) (hy : g y = ofNatNeg (n - 1)) :
    modelK.truthSet (Formula.existsEqCard n 0 (.neg (.predF 0))) g =
      modelK.truthSet (((Formula.predF x).and (.neg (.predF y))) : Formula .withEq) g := by
  ext w; rw [OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff,
    modelK_satisfies_existsEqCard_neg_predF_iff hn]
  cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [OrderModel.satisfies_and, OrderModel.satisfies_neg, modelK_satisfies_predF_coe,
        hx, hy, WithBot.coe_inj]
      constructor
      · rintro rfl; refine ⟨le_rfl, ?_⟩
        change ¬ (ofNatNeg (n - 1)).1 ≤ (ofNatNeg n).1; simp only [ofNatNeg_val]; omega
      · rintro ⟨h1, h2⟩
        change (ofNatNeg n).1 ≤ k.1 at h1; change ¬ (ofNatNeg (n - 1)).1 ≤ k.1 at h2
        simp only [ofNatNeg_val] at h1 h2; ext; simp only [ofNatNeg_val]; omega

/-! ### Claims 9–12 & Proposition 5 in $\mathcal{L}_=$ -/

/-- **Claim 9** (`\label{new-would-free}`, `main.tex` line 1331): if
$\mathcal{K}, -\infty, g \nVdash \phi$ for $\phi : \mathrm{Formula}\ .withEq$, there is a `>`-free
$\phi^\star$ with $[\phi]^g = [\phi^\star]^g$. -/
theorem modelK_exists_wouldFree_eq_truthSet_withEq {φ : Formula .withEq}
    {g : VarAssignment NegInt} (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ φStar : Formula .withEq,
      φStar.IsWouldFree ∧ modelK.truthSet φ g = modelK.truthSet φStar g :=
  modelK_exists_wouldFree_eq_truthSet hφ

end Papers.arxiv_2602_04073
