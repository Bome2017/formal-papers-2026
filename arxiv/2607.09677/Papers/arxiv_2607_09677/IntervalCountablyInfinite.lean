module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09677.Defs
public import PaperLib.Algebra.Semiring.Matrix

/-!
# Countably Infinite Subvariety Interval $[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_n(S_7))]$

Section 4 (*"The interval $[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_2(S_7))]$"*) of Jun Jiao and
Miaomiao Ren, *"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"*
(`arXiv:2607.09677`), formalized under standard Lean axioms:

- **Lemma 4.1** (`\label{iso}`, `lemma4_1`, `lemma4_1_type`): minimal words vs. `FlatWordSemiring`;
- **Proposition 4.2** (`\label{pro26053150}`, `isMinimalWord_matrix2_S7_of_isLinearWord`): every
  linear word is minimal for `Matrix (Fin 2) (Fin 2) S7`;
- **Proposition 4.3** (`\label{pro26060420}`, `interval_S7_matrix2_S7_strict_chain`): strict chain
  $\mathcal{V}_k = \mathsf{V}(S_7) \vee \mathsf{V}(S(x_0 \cdots x_k))$ in
  $[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_2(S_7))]$;
- **Corollary 4.4** (`interval_S7_matrix_S7_infinite`): $[\mathsf{V}(S_7),
  \mathsf{V}(\mathbf{M}_n(S_7))]$ is infinite for all $n \ge 2$.
-/

public section

universe u v

open CategoryTheory FirstOrder FirstOrder.Language PaperLib
open scoped AddIdempMatrix

namespace Papers.arxiv_2607_09677

/-! ### Lemma 4.1: Minimal Words and Flat Word Semirings -/

/-- **Lemma 4.1** (`\label{iso}`, universe-polymorphic): `w : FreeSemigroup α` (`α : Type v`)
is minimal for `S : Type u` iff `ULift.{u} (FlatWordSemiring {w})` belongs to
`variety (ULift.{v} S)`. -/
theorem lemma4_1 {α : Type v} {S : Type u} [AddIdempSemiring S] (w : FreeSemigroup α) :
    AddIdempSemiring.IsMinimalWord S w ↔
      AddIdempSemiring.bundled (ULift.{u} (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) ∈
        AddIdempSemiring.variety (ULift.{v} S) :=
  AddIdempSemiring.isMinimalWord_iff_ulift_mem_variety w

/-- **Lemma 4.1** (`\label{iso}`, `α : Type` with `S : Type u`): `w : FreeSemigroup α` is minimal
for `S : Type u` iff `ULift.{u} (FlatWordSemiring {w})` belongs to `AddIdempSemiring.variety S`. -/
theorem lemma4_1_ulift {α : Type} {S : Type u} [AddIdempSemiring S] (w : FreeSemigroup α) :
    AddIdempSemiring.IsMinimalWord S w ↔
      AddIdempSemiring.bundled (ULift.{u} (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) ∈
        AddIdempSemiring.variety S := by
  have heq : AddIdempSemiring.variety (ULift.{0} S) = AddIdempSemiring.variety S :=
    AddIdempSemiring.variety_eq_of_equiv
      (AddIdempSemiring.mkEquiv (Equiv.ulift (α := S)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  rw [AddIdempSemiring.isMinimalWord_iff_ulift_mem_variety.{u, 0} w, heq]

/-- **Lemma 4.1** (`\label{iso}`, `Type 0` specialization): for `α S : Type`, `w : FreeSemigroup α`
is minimal for `S` iff `FlatWordSemiring {w}` belongs to `AddIdempSemiring.variety S`. -/
theorem lemma4_1_type {α S : Type} [AddIdempSemiring S] (w : FreeSemigroup α) :
    AddIdempSemiring.IsMinimalWord S w ↔
      AddIdempSemiring.bundled (FlatWordSemiring ({w} : Set (FreeSemigroup α))) ∈
        AddIdempSemiring.variety S :=
  AddIdempSemiring.isMinimalWord_iff_mem_variety w

/-! ### Proposition 4.2: Linear Words Are Minimal for $\mathbf{M}_2(S_7)$ -/

section LinearMinimal

private lemma toList_linearWordFin (k : ℕ) : (linearWordFin k).toList = List.finRange (k + 1) :=
  FreeSemigroup.toList_ofList _ _
private lemma length_linearWordFin (k : ℕ) : (linearWordFin k).length = k + 1 := by
  rw [← FreeSemigroup.length_toList, toList_linearWordFin, List.length_finRange]
private lemma finsetSum_fin2 {S : Type*} [AddIdempSemiring S] (f : Fin 2 → S) :
    AddIdempSemiring.finsetSum (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty f =
      f 0 + f 1 := by
  rw [AddIdempSemiring.finsetSum_congr Finset.univ_nonempty (Finset.insert_nonempty 0 {1})
      (by decide) (fun _ _ ↦ rfl),
    AddIdempSemiring.finsetSum_insert (Finset.singleton_nonempty 1),
    AddIdempSemiring.finsetSum_singleton]

private def matP : Matrix (Fin 2) (Fin 2) S7 := Matrix.of ![![S7.one, S7.one], ![S7.a, S7.a] ]
private def matQ : Matrix (Fin 2) (Fin 2) S7 := Matrix.of ![![S7.one, S7.a], ![S7.one, S7.a] ]
private def matR : Matrix (Fin 2) (Fin 2) S7 := Matrix.of ![![S7.a, S7.a], ![S7.one, S7.one] ]

private lemma constMatS7_2_mul (x y : S7) :
    constMatS7 2 x * constMatS7 2 y = constMatS7 2 (x * y) := by
  rw [constMatS7_def, constMatS7_def, constMatS7_def, ← Matrix.constMat_mul]
private lemma mul_2x2_entry {A B C : Matrix (Fin 2) (Fin 2) S7}
    (h : ∀ i j : Fin 2, A i 0 * B 0 j + A i 1 * B 1 j = C i j) : A * B = C := by
  ext i j; rw [AddIdempSemiring.matrix_mul_apply, finsetSum_fin2]; exact h i j
private lemma inftyMat2_mul (A : Matrix (Fin 2) (Fin 2) S7) : inftyMat 2 * A = inftyMat 2 :=
  mul_2x2_entry fun _ _ ↦ by simp
private lemma mul_inftyMat2 (A : Matrix (Fin 2) (Fin 2) S7) : A * inftyMat 2 = inftyMat 2 :=
  mul_2x2_entry fun _ _ ↦ by simp
private lemma inftyMat2_add (A : Matrix (Fin 2) (Fin 2) S7) : inftyMat 2 + A = inftyMat 2 := by
  ext i j; simp
private lemma matP_mul_oneMat2 : matP * oneMat 2 = matP :=
  mul_2x2_entry fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matP]
private lemma oneMat2_mul_matP : oneMat 2 * matP = inftyMat 2 :=
  mul_2x2_entry fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matP]
private lemma matQ_mul_oneMat2 : matQ * oneMat 2 = inftyMat 2 :=
  mul_2x2_entry fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matQ]
private lemma matQ_mul_matR : matQ * matR = aMat 2 :=
  mul_2x2_entry fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matQ, matR]
private lemma toList_map {α β : Type*} (f : α → β) (w : FreeSemigroup α) :
    (w.map f).toList = w.toList.map f := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy =>
    rw [map_mul, FreeSemigroup.map_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, FreeSemigroup.toList_of, List.map_append, List.map_singleton, ihy]
private def evalList {β M : Type*} [Mul M] (φ : β → M) (l : List β) (hl : l ≠ []) : M :=
  AddIdempSemiring.listProd (l.map φ) (by simpa using hl)
private lemma lift_eq_evalList {β M : Type*} [Semigroup M] (φ : β → M) (z : FreeSemigroup β) :
    FreeSemigroup.lift φ z = evalList φ z.toList z.toList_ne_nil := by
  induction z using FreeSemigroup.recOnMul with
  | ih1 _ => rfl | ih2 _ _ _ ihy => rw [map_mul, FreeSemigroup.lift_of, ihy]; rfl
private lemma evalList_eq {β M : Type*} [Mul M] (φ : β → M) {l₁ l₂ : List β} (heq : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : evalList φ l₁ h₁ = evalList φ l₂ h₂ := by subst heq; rfl
private lemma evalList_append {β M : Type*} [Semigroup M] (φ : β → M) (l₁ l₂ : List β)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) (h₁₂ : l₁ ++ l₂ ≠ []) :
    evalList φ (l₁ ++ l₂) h₁₂ = evalList φ l₁ h₁ * evalList φ l₂ h₂ :=
  (AddIdempSemiring.listProd_eq_of_eq List.map_append _ _).trans
    (AddIdempSemiring.listProd_append (l₁.map φ) (l₂.map φ) (by simpa using h₁) (by simpa using h₂))
private lemma evalList_eq_oneMat2 {β : Type*} (φ : β → Matrix (Fin 2) (Fin 2) S7)
    (l : List β) (hl : l ≠ []) (hall : ∀ x ∈ l, φ x = oneMat 2) : evalList φ l hl = oneMat 2 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x t ih => cases t with
    | nil => exact hall x List.mem_cons_self
    | cons y t' =>
      change φ x * evalList φ (y :: t') (List.cons_ne_nil y t') = oneMat 2
      rw [hall x List.mem_cons_self,
        ih (List.cons_ne_nil y t') (fun z hz ↦ hall z (List.mem_cons_of_mem x hz)),
        constMatS7_2_mul, S7.one_mul]
private lemma lift_substSingle_cases {β : Type*} [DecidableEq β] (j : β) (z : FreeSemigroup β) :
    let φ : β → Matrix (Fin 2) (Fin 2) S7 := fun x ↦ if x = j then aMat 2 else oneMat 2
    (z.toList.count j = 0 → FreeSemigroup.lift φ z = oneMat 2) ∧
      (z.toList.count j = 1 → FreeSemigroup.lift φ z = aMat 2) ∧
      (2 ≤ z.toList.count j → FreeSemigroup.lift φ z = inftyMat 2) := by
  dsimp only; induction z using FreeSemigroup.recOnMul with
  | ih1 b =>
    rw [FreeSemigroup.lift_of, FreeSemigroup.toList_of]; by_cases hbj : b = j <;> simp [hbj]
  | ih2 b y _ ihy =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
      List.singleton_append, List.count_cons]
    by_cases hbj : b = j
    · subst hbj; simp only [↓reduceIte, beq_self_eq_true]
      refine ⟨fun _ ↦ by omega, fun _ ↦ by rw [ihy.1 (by omega), constMatS7_2_mul, S7.mul_one],
        fun _ ↦ ?_⟩
      by_cases hy1 : y.toList.count b = 1
      · rw [ihy.2.1 hy1, constMatS7_2_mul, S7.a_mul_a]
      · rw [ihy.2.2 (by omega), mul_inftyMat2]
    · simp only [hbj, ↓reduceIte, beq_eq_false_iff_ne.mpr hbj]
      exact ⟨fun h0 ↦ by rw [ihy.1 h0, constMatS7_2_mul, S7.one_mul],
        fun h1 ↦ by rw [ihy.2.1 h1, constMatS7_2_mul, S7.one_mul],
        fun h2 ↦ by rw [ihy.2.2 h2, mul_inftyMat2]⟩

private lemma isMinimalWord_matrix2_S7_linearWordFin (k : ℕ) :
    AddIdempSemiring.IsMinimalWord (Matrix (Fin 2) (Fin 2) S7) (linearWordFin k) := by
  rw [AddIdempSemiring.isMinimalWord_iff]; intro u hu; set w := linearWordFin k
  have hw_list : w.toList = List.finRange (k + 1) := toList_linearWordFin k
  have hw_nodup : w.toList.Nodup := hw_list ▸ List.nodup_finRange (k + 1)
  have hcount_w : ∀ j : Fin (k + 1), w.toList.count j = 1 := fun j ↦ by
    have := List.nodup_iff_count_le_one.mp hw_nodup j
    have := List.count_pos_iff.mpr (hw_list ▸ List.mem_finRange j); omega
  have _hu_vars : u.vars ⊆ w.vars :=
    AddIdempSemiring.vars_subset_of_absorb_of_id_non_le
      (by rw [constMatS7_2_mul, S7.one_mul]) (mul_inftyMat2 (oneMat 2))
      (inftyMat2_mul (oneMat 2)) (inftyMat2_mul (inftyMat 2))
      (fun hle ↦ by have h00 := congrFun (congrFun hle 0) 0; simp [constMatS7_apply] at h00) hu
  have hcount_u : ∀ j : Fin (k + 1), u.toList.count j = 1 := fun j ↦ by
    let φ : Fin (k + 1) → Matrix (Fin 2) (Fin 2) S7 := fun x ↦ if x = j then aMat 2 else oneMat 2
    have hsat := satisfiesEquation_iff.mp hu φ
    rw [AddIdempSemiring.realize_addTerm, FreeSemigroup.realize_toTerm,
      FreeSemigroup.realize_toTerm, (lift_substSingle_cases j w).2.1 (hcount_w j)] at hsat
    have hne0 : u.toList.count j ≠ 0 := fun h0 ↦ by
      rw [(lift_substSingle_cases j u).1 h0] at hsat
      have h00 := congrFun (congrFun hsat 0) 0; simp [constMatS7_apply] at h00
    have hlt2 : ¬ 2 ≤ u.toList.count j := fun h2 ↦ by
      rw [(lift_substSingle_cases j u).2.2 h2] at hsat
      have h00 := congrFun (congrFun hsat 0) 0; simp [constMatS7_apply] at h00
    omega
  have hu_nodup : u.toList.Nodup := List.nodup_iff_count_le_one.mpr fun j ↦ by rw [hcount_u j]
  have hu_mem : ∀ j : Fin (k + 1), j ∈ u.toList := fun j ↦
    List.count_pos_iff.mp (by rw [hcount_u j]; exact Nat.one_pos)
  have hu_len : u.toList.length = k + 1 := by
    have hset : u.toList.toFinset = Finset.univ := by ext j; simp [hu_mem j]
    rw [← List.toFinset_card_of_nodup hu_nodup, hset, Finset.card_univ, Fintype.card_fin]
  have hu_get : ∀ (j : ℕ) (hj : j < k + 1), u.toList[j]'(by omega) = ⟨j, hj⟩ := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj; cases j with
      | zero =>
        let φ : Fin (k + 1) → Matrix (Fin 2) (Fin 2) S7 := fun x ↦ if x = 0 then matP else oneMat 2
        have hfw : FreeSemigroup.lift φ w = matP := by
          rw [lift_eq_evalList]; let tail := (List.finRange k).map Fin.succ
          have hw_succ : w.toList = [0] ++ tail := by rw [hw_list, List.finRange_succ]; rfl
          refine (evalList_eq φ hw_succ _ (List.cons_ne_nil _ _)).trans ?_
          by_cases htail : tail = []
          · simp [htail, evalList, φ]
          · rw [evalList_append φ [0] tail (List.cons_ne_nil _ _) htail _,
              evalList_eq_oneMat2 φ tail htail (fun x hx ↦ by
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp [φ, Fin.succ_ne_zero])]
            change φ 0 * oneMat 2 = matP; simp [φ, matP_mul_oneMat2]
        by_contra hne0; obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem (hu_mem 0)
        have hl₁_ne : l₁ ≠ [] := fun hnil ↦ by
          rw [hnil, List.nil_append] at hl_eq; apply hne0; simp [hl_eq]
        have hnd : (l₁ ++ 0 :: l₂).Nodup := hl_eq ▸ hu_nodup
        have hfu : FreeSemigroup.lift φ u = inftyMat 2 := by
          have hl_eq' : u.toList = l₁ ++ ([0] ++ l₂) := by simpa using hl_eq
          rw [lift_eq_evalList, evalList_eq φ hl_eq' _ (List.append_ne_nil_of_left_ne_nil hl₁_ne _),
            evalList_append φ l₁ ([0] ++ l₂) hl₁_ne (List.cons_ne_nil _ _) _,
            evalList_eq_oneMat2 φ l₁ hl₁_ne (fun x hx ↦ ite_eq_right_iff.mpr fun h0 ↦
              False.elim ((List.nodup_append.mp hnd).2.2 0 (h0 ▸ hx) 0 List.mem_cons_self rfl))]
          by_cases hl₂ : l₂ = []
          · simp [hl₂, evalList, φ, oneMat2_mul_matP]
          · rw [evalList_append φ [0] l₂ (List.cons_ne_nil _ _) hl₂ _,
              evalList_eq_oneMat2 φ l₂ hl₂ (fun x hx ↦ ite_eq_right_iff.mpr fun h0 ↦
                False.elim ((List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (h0 ▸ hx)))]
            change oneMat 2 * (φ 0 * oneMat 2) = inftyMat 2
            simp [φ, ← mul_assoc, oneMat2_mul_matP, inftyMat2_mul]
        have hsat := satisfiesEquation_iff.mp hu φ
        rw [AddIdempSemiring.realize_addTerm, FreeSemigroup.realize_toTerm,
          FreeSemigroup.realize_toTerm, hfw, hfu, add_comm, inftyMat2_add] at hsat
        have h00 := congrFun (congrFun hsat 0) 0; simp [matP, constMatS7_apply] at h00
      | succ t =>
        have ht_lt : t < k + 1 := Nat.lt_of_succ_lt hj
        have hlen_w : w.toList.length = k + 1 := by rw [hw_list, List.length_finRange]
        let xt : Fin (k + 1) := ⟨t, ht_lt⟩; let xt1 : Fin (k + 1) := ⟨t + 1, hj⟩
        have hxt_ne : xt ≠ xt1 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [xt, xt1] at this; omega
        let φ : Fin (k + 1) → Matrix (Fin 2) (Fin 2) S7 :=
          fun x ↦ if x = xt then matQ else if x = xt1 then matR else oneMat 2
        have hφ_of_ne (r : ℕ) (hr : r < k + 1) (h1 : r ≠ t) (h2 : r ≠ t + 1) :
            φ ⟨r, hr⟩ = oneMat 2 := by
          simp [φ, show (⟨r, hr⟩ : Fin (k + 1)) ≠ xt from fun h ↦ h1 (congrArg Fin.val h),
            show (⟨r, hr⟩ : Fin (k + 1)) ≠ xt1 from fun h ↦ h2 (congrArg Fin.val h)]
        have hfw : FreeSemigroup.lift φ w = aMat 2 := by
          rw [lift_eq_evalList]
          let pref := w.toList.take t; let suff := w.toList.drop (t + 2)
          have hw_split : w.toList = pref ++ ([xt, xt1] ++ suff) := by
            rw [← List.take_append_drop t w.toList, List.drop_eq_getElem_cons (by omega),
              List.drop_eq_getElem_cons (by omega)]; simp [pref, suff, hw_list, xt, xt1]
          have hpair : evalList φ [xt, xt1] (List.cons_ne_nil _ _) = aMat 2 := by
            change φ xt * φ xt1 = aMat 2; simp [φ, Ne.symm hxt_ne, matQ_mul_matR]
          have hright : evalList φ ([xt, xt1] ++ suff) (List.cons_ne_nil _ _) = aMat 2 := by
            by_cases hsuff : suff = []
            · exact (evalList_eq φ (by simp [hsuff]) _ _).trans hpair
            · rw [evalList_append φ [xt, xt1] suff (List.cons_ne_nil _ _) hsuff _, hpair,
                evalList_eq_oneMat2 φ suff hsuff (fun x hx ↦ ?_), constMatS7_2_mul, S7.mul_one]
              obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hx
              have hr_lt : t + 2 + r < k + 1 := by
                have : suff.length = w.toList.length - (t + 2) := List.length_drop; omega
              have hget' : (⟨t + 2 + r, hr_lt⟩ : Fin (k + 1)) = x := by
                simpa [suff, hw_list] using hget
              rw [← hget']; exact hφ_of_ne _ hr_lt (by omega) (by omega)
          by_cases hpref : pref = []
          · exact (evalList_eq φ (by simpa [hpref] using hw_split) _ _).trans hright
          · rw [evalList_eq φ hw_split _ (List.append_ne_nil_of_left_ne_nil hpref _),
              evalList_append φ pref ([xt, xt1] ++ suff) hpref (List.cons_ne_nil _ _) _,
              evalList_eq_oneMat2 φ pref hpref (fun x hx ↦ ?_), hright,
              constMatS7_2_mul, S7.one_mul]
            obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hx
            have hr_lt : r < t := by have : pref.length ≤ t := List.length_take_le t _; omega
            have hget' : (⟨r, by omega⟩ : Fin (k + 1)) = x := by simpa [pref, hw_list] using hget
            rw [← hget']; exact hφ_of_ne r (by omega) (by omega) (by omega)
        by_contra hne_xt1
        have hxt_at_t : u.toList[t]'(by omega) = xt := ih t (Nat.lt_succ_self t) ht_lt
        let c := u.toList[t + 1]'(by omega)
        let upref := u.toList.take t; let udrop := u.toList.drop (t + 2)
        have hu_prefix : u.toList = (upref ++ [xt, c]) ++ udrop := by
          rw [← List.take_append_drop t u.toList, List.drop_eq_getElem_cons (by omega), hxt_at_t,
            List.drop_eq_getElem_cons (by omega)]; simp [upref, udrop, c, List.append_assoc]
        have hxt1_drop : xt1 ∈ udrop := by
          have hmem := hu_mem xt1; rw [hu_prefix, List.mem_append] at hmem
          refine hmem.resolve_left ?_
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun hx ↦ ?_, Ne.symm hxt_ne, Ne.symm hne_xt1⟩
          obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hx
          have hr_lt : r < t := by have : upref.length ≤ t := List.length_take_le t _; omega
          have hget' : u.toList[r]'(by omega) = xt1 := by simpa [upref] using hget
          rw [ih r (by omega) (by omega)] at hget'
          have := congrArg Fin.val hget'; dsimp [xt1] at this; omega
        obtain ⟨d₁, d₂, hd_eq⟩ := List.append_of_mem hxt1_drop
        let tailList := [xt] ++ ((c :: d₁) ++ ([xt1] ++ d₂))
        have hu_full : u.toList = upref ++ tailList := by
          rw [hu_prefix, hd_eq]; simp [tailList, List.append_assoc]
        have hnd : ((upref ++ [xt]) ++ (c :: d₁) ++ [xt1] ++ d₂).Nodup := by
          have hrew : (upref ++ [xt]) ++ (c :: d₁) ++ [xt1] ++ d₂ = u.toList := by
            rw [hu_full]; simp [tailList, List.append_assoc]
          rwa [hrew]
        have hmid_ne : c :: d₁ ≠ [] := List.cons_ne_nil c d₁
        have hmid_one : ∀ x ∈ c :: d₁, φ x = oneMat 2 := fun x hx ↦ by
          have hx1 : x ≠ xt := fun h ↦
            (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).2.2
              xt (by simp) xt (h ▸ hx) rfl
          have hx2 : x ≠ xt1 := fun h ↦
            (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
              xt1 (List.mem_append_right _ (h ▸ hx)) xt1 List.mem_cons_self rfl
          simp [φ, hx1, hx2]
        have htail_val : evalList φ tailList (List.cons_ne_nil _ _) = inftyMat 2 := by
          dsimp only [tailList]
          rw [evalList_append φ [xt] ((c :: d₁) ++ ([xt1] ++ d₂))
              (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) _,
            evalList_append φ (c :: d₁) ([xt1] ++ d₂) hmid_ne (List.cons_ne_nil _ _) _,
            evalList_eq_oneMat2 φ (c :: d₁) hmid_ne hmid_one]
          change φ xt * (oneMat 2 * evalList φ ([xt1] ++ d₂) _) = inftyMat 2
          rw [show φ xt = matQ by simp [φ], ← mul_assoc, matQ_mul_oneMat2, inftyMat2_mul]
        have hfu : FreeSemigroup.lift φ u = inftyMat 2 := by
          rw [lift_eq_evalList]
          by_cases hupref : upref = []
          · exact (evalList_eq φ (by simpa [hupref] using hu_full) _ _).trans htail_val
          · rw [evalList_eq φ hu_full _ (List.append_ne_nil_of_left_ne_nil hupref _),
              evalList_append φ upref tailList hupref (List.cons_ne_nil _ _) _,
              htail_val, mul_inftyMat2]
        have hsat := satisfiesEquation_iff.mp hu φ
        rw [AddIdempSemiring.realize_addTerm, FreeSemigroup.realize_toTerm,
          FreeSemigroup.realize_toTerm, hfw, hfu, add_comm, inftyMat2_add] at hsat
        have h00 := congrFun (congrFun hsat 0) 0; simp [constMatS7_apply] at h00
  apply FreeSemigroup.toList_injective
  refine List.ext_getElem (by rw [hu_len, hw_list, List.length_finRange]) ?_
  intro j hj1 hj2; have hj : j < k + 1 := by omega
  exact (hu_get j hj).trans (by simp [hw_list])

/-- **Proposition 4.2**: every linear word `w : FreeSemigroup α`
(`IsLinearWord w`) is minimal for `Matrix (Fin 2) (Fin 2) S7`. -/
theorem isMinimalWord_matrix2_S7_of_isLinearWord {α : Type*} {w : FreeSemigroup α}
    (hw : IsLinearWord w) :
    AddIdempSemiring.IsMinimalWord (Matrix (Fin 2) (Fin 2) S7) w := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (List.length_pos_of_ne_nil w.toList_ne_nil))
  let g : Fin (k + 1) → α := fun i ↦ w.toList[i.1]'(by omega)
  have hg : Function.Injective g := fun _ _ hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff (isLinearWord_iff.mp hw)).mp hij)
  have hmap : (linearWordFin k).map g = w := by
    apply FreeSemigroup.toList_injective; rw [toList_map, toList_linearWordFin]
    exact List.ext_getElem (by simp [hk]) fun i _ _ ↦ by simp [g]
  rw [← hmap, AddIdempSemiring.isMinimalWord_map_iff_of_injective hg]
  exact isMinimalWord_matrix2_S7_linearWordFin k

end LinearMinimal

/-! ### Proposition 4.3 and Corollary 4.4: Infinite Subvariety Interval -/

section IntervalChain

/-- The `k`-th variety $\mathcal{V}_k = \mathsf{V}(S_7 \times S(x_0 x_1 \cdots x_k))$ in the
ascending chain inside $[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_2(S_7))]$. -/
noncomputable def intervalVarietyChain (k : ℕ) : Set (Bundled.{0} addIdempSemiring.Structure) :=
  AddIdempSemiring.variety
    (S7 × FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1)))))

/-- Definitional equality for `intervalVarietyChain`. -/
theorem intervalVarietyChain_def :
    intervalVarietyChain = fun k ↦ AddIdempSemiring.variety
      (S7 × FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))) := by
  ext k; rfl

/-- Evaluation of `intervalVarietyChain` at `k`. -/
@[simp] theorem intervalVarietyChain_apply (k : ℕ) :
    intervalVarietyChain k = AddIdempSemiring.variety
      (S7 × FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))) := by rfl

private lemma realize_prod_toStructure {S T α : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (t : addIdempSemiring.Term α) (v : α → S × T) :
    @Term.realize _ _ AddIdempSemiring.toStructure _ v t =
      (t.realize (Prod.fst ∘ v), t.realize (Prod.snd ∘ v)) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ =>
    rw [@AddIdempSemiring.realize_addTerm _ (S × T) _ _ AddIdempSemiring.toStructure,
      AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm, ih₁, ih₂]; rfl
  | mul _ _ ih₁ ih₂ =>
    rw [@AddIdempSemiring.realize_mulTerm _ (S × T) _ _ AddIdempSemiring.toStructure,
      AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm, ih₁, ih₂]; rfl
private lemma satisfiesEquation_prod_toStructure_iff (S T : Type*) [AddIdempSemiring S]
    [AddIdempSemiring T] [Nonempty S] [Nonempty T] {α : Type*} (t₁ t₂ : addIdempSemiring.Term α) :
    @SatisfiesEquation _ (S × T) AddIdempSemiring.toStructure _ t₁ t₂ ↔
      SatisfiesEquation S t₁ t₂ ∧ SatisfiesEquation T t₁ t₂ := by
  rw [@satisfiesEquation_iff _ (S × T) AddIdempSemiring.toStructure,
    satisfiesEquation_iff, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun ⟨hS, hT⟩ v ↦ ?_⟩
  · have hp := h fun a ↦ (v a, Classical.arbitrary T)
    rw [realize_prod_toStructure, realize_prod_toStructure] at hp; exact congrArg Prod.fst hp
  · have hp := h fun a ↦ (Classical.arbitrary S, v a)
    rw [realize_prod_toStructure, realize_prod_toStructure] at hp; exact congrArg Prod.snd hp
  · rw [realize_prod_toStructure, realize_prod_toStructure]; exact Prod.ext (hS _) (hT _)
private instance instNonemptyFlatWordLinear (k : ℕ) :
    Nonempty (FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))) := ⟨0⟩

/-- `intervalVarietyChain k` contains `AddIdempSemiring.variety S7`. -/
theorem variety_S7_subset_intervalVarietyChain (k : ℕ) :
    AddIdempSemiring.variety S7 ⊆ intervalVarietyChain k := by
  rw [intervalVarietyChain_apply]; intro A hA; rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
  exact fun eq heq ↦ hA eq ((satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mp heq).1

/-- `intervalVarietyChain k` contains `variety (FlatWordSemiring {linearWordFin k})`. -/
theorem variety_flatWord_linearWordFin_subset_intervalVarietyChain (k : ℕ) :
    AddIdempSemiring.variety
        (FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))) ⊆
      intervalVarietyChain k := by
  rw [intervalVarietyChain_apply]; intro A hA; rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
  exact fun eq heq ↦ hA eq ((satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mp heq).2

/-- `intervalVarietyChain k` is the join of `variety S7` and
`variety (FlatWordSemiring {linearWordFin k})` among equational varieties. -/
theorem intervalVarietyChain_subset_of_variety_subset {k : ℕ}
    {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure)} (h𝒱 : IsEquationalVariety 𝒱)
    (hS7 : AddIdempSemiring.variety S7 ⊆ 𝒱)
    (hW : AddIdempSemiring.variety
      (FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))) ⊆ 𝒱) :
    intervalVarietyChain k ⊆ 𝒱 := by
  rcases h𝒱 with ⟨E, rfl⟩; rw [intervalVarietyChain_apply, AddIdempSemiring.variety_def]
  have hcl := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_modelsFinEquations (L := addIdempSemiring) (E := E))
  rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff,
    mem_modelsFinEquations_iff]
  exact fun eq heq ↦ (satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mpr
    ⟨mem_modelsFinEquations_iff.mp (hS7 (subset_classHSP _ (Set.mem_singleton _))) eq heq,
      mem_modelsFinEquations_iff.mp (hW (subset_classHSP _ (Set.mem_singleton _))) eq heq⟩

/-- Every `intervalVarietyChain k` lies inside `variety (Matrix (Fin 2) (Fin 2) S7)`. -/
theorem intervalVarietyChain_subset_matrix2_S7 (k : ℕ) :
    intervalVarietyChain k ⊆ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (AddIdempSemiring.isEquationalVariety_variety (Matrix (Fin 2) (Fin 2) S7))
  refine intervalVarietyChain_subset_of_variety_subset
    (AddIdempSemiring.isEquationalVariety_variety _)
    (AddIdempSemiring.variety_subset_matrix_fin 2 S7) ?_
  rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
    Set.singleton_subset_iff]
  exact (lemma4_1_type (linearWordFin k)).mp
    (isMinimalWord_matrix2_S7_of_isLinearWord (isLinearWord_linearWordFin k))

private lemma map_castSucc_isSubword_succ_iff {k : ℕ} (u : FreeSemigroup (Fin (k + 1))) :
    (u.map Fin.castSucc).IsSubword (linearWordFin (k + 1)) ↔ u.IsSubword (linearWordFin k) := by
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.isSubword_iff, toList_map, toList_linearWordFin,
    toList_linearWordFin, List.finRange_succ_last]
  refine ⟨fun ⟨l₁, l₂, heq⟩ ↦ ?_, fun hinf ↦
    (List.infix_map_iff.mpr ⟨u.toList, hinf, rfl⟩).trans (List.prefix_append _ _).isInfix⟩
  have hl₂_ne : l₂ ≠ [] := fun hnil ↦ by
    rw [hnil, List.append_nil] at heq
    have hmap_ne : u.toList.map Fin.castSucc ≠ [] := by simp
    have hlast := congrArg (fun l ↦ l.getLast?) heq
    rw [List.getLast?_append_of_ne_nil _ hmap_ne, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton, List.getLast?_eq_some_getLast hmap_ne, List.getLast_map] at hlast
    exact Fin.castSucc_ne_last _ (Option.some.inj hlast)
  rw [← List.dropLast_append_getLast hl₂_ne, ← List.append_assoc] at heq
  have hfront : l₁ ++ u.toList.map Fin.castSucc ++ l₂.dropLast =
      (List.finRange (k + 1)).map Fin.castSucc :=
    List.append_inj_left' (by simpa [List.append_assoc] using heq) (by simp)
  obtain ⟨u', hinf', heq'⟩ := List.infix_map_iff.mp ⟨l₁, l₂.dropLast, hfront⟩
  exact (List.map_injective_iff.mpr (Fin.castSucc_injective (k + 1)) heq') ▸ hinf'
private noncomputable def flatWordEmbedSucc (k : ℕ) :
    FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1)))) ↪[addIdempSemiring]
      FlatWordSemiring ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2)))) := by
  classical
  have hmem {u : FreeSemigroup (Fin (k + 1))}
      (hu : u ∈ wordSubwords ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))) :
      u.map Fin.castSucc ∈
        wordSubwords ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2)))) := by
    rw [mem_wordSubwords_iff] at hu ⊢; obtain ⟨_, rfl, hsub⟩ := hu
    exact ⟨linearWordFin (k + 1), rfl, (map_castSucc_isSubword_succ_iff u).mpr hsub⟩
  let f : FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1)))) →
      FlatWordSemiring ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2))))
    | .zero => .zero | .word u hu => .word (u.map Fin.castSucc) (hmem hu)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    cases a <;> cases b
    · rfl
    · exact False.elim (FlatWordSemiring.word_ne_zero _ _ hab.symm)
    · exact False.elim (FlatWordSemiring.word_ne_zero _ _ hab)
    · exact FlatWordSemiring.word_inj.mpr (FreeSemigroup.toList_injective
        (List.map_injective_iff.mpr (Fin.castSucc_injective (k + 1))
          (by rw [← toList_map, ← toList_map, FlatWordSemiring.word_inj.mp hab])))
  let hom := AddIdempSemiring.mkHom f (fun a b ↦ by
      by_cases hab : a = b
      · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
      · rw [FlatWordSemiring.add_eq_of_ne hab, FlatWordSemiring.add_eq_of_ne (hf_inj.ne hab)]; rfl)
    (fun a b ↦ by
      cases a <;> cases b <;> try rfl
      rename_i u hu v hv
      change f (FlatWordSemiring.word u hu * FlatWordSemiring.word v hv) =
        FlatWordSemiring.word _ (hmem hu) * FlatWordSemiring.word _ (hmem hv)
      by_cases huv : u * v ∈ wordSubwords ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))
      · have huv' := hmem huv; rw [map_mul] at huv'
        rw [FlatWordSemiring.mul_word_word_of_mem hu hv huv,
          FlatWordSemiring.mul_word_word_of_mem _ _ huv']
        exact FlatWordSemiring.word_inj.mpr (map_mul _ u v)
      · have huv' : (u.map Fin.castSucc) * (v.map Fin.castSucc) ∉
            wordSubwords ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2)))) := by
          intro hm; rw [← map_mul, mem_wordSubwords_iff] at hm; obtain ⟨_, rfl, hs⟩ := hm
          exact huv ⟨linearWordFin k, rfl, (map_castSucc_isSubword_succ_iff (u * v)).mp hs⟩
        rw [FlatWordSemiring.mul_word_word_of_notMem hu hv huv,
          FlatWordSemiring.mul_word_word_of_notMem _ _ huv']; rfl)
  exact { toEmbedding := ⟨f, hf_inj⟩, map_fun' := hom.map_fun', map_rel' := fun r _ ↦ r.elim }

/-- Monotonicity of the variety chain: `intervalVarietyChain k ⊆ intervalVarietyChain (k + 1)`. -/
theorem intervalVarietyChain_subset_succ (k : ℕ) :
    intervalVarietyChain k ⊆ intervalVarietyChain (k + 1) := by
  rw [intervalVarietyChain_apply, intervalVarietyChain_apply]
  intro A hA; rw [AddIdempSemiring.mem_variety_iff] at hA ⊢; intro eq heq; apply hA eq
  have heq' := (satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mp heq
  exact (satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mpr
    ⟨heq'.1, (flatWordEmbedSucc k).satisfiesEquation heq'.2⟩

private def swapFirstTwoWord (k : ℕ) : FreeSemigroup (Fin (k + 2)) :=
  (linearWordFin (k + 1)).map (Equiv.swap (0 : Fin (k + 2)) (1 : Fin (k + 2)))
private lemma lift_swapFirstTwoWord_eq_of_comm {S : Type*} [CommSemigroup S] (k : ℕ)
    (v : Fin (k + 2) → S) :
    FreeSemigroup.lift v (swapFirstTwoWord k) = FreeSemigroup.lift v (linearWordFin (k + 1)) := by
  let rest := (List.finRange k).map (Fin.succ ∘ Fin.succ)
  have h1 : (linearWordFin (k + 1)).toList = [(0 : Fin (k + 2)), (1 : Fin (k + 2))] ++ rest := by
    rw [toList_linearWordFin, List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
    have h01 : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 2)) := by ext; simp
    rw [h01]; rfl
  have h2 : (swapFirstTwoWord k).toList = [(1 : Fin (k + 2)), (0 : Fin (k + 2))] ++ rest := by
    rw [swapFirstTwoWord, toList_map, h1, List.map_append, List.map_cons, List.map_cons,
      List.map_nil, Equiv.swap_apply_left, Equiv.swap_apply_right]
    refine congrArg ([(1 : Fin (k + 2)), (0 : Fin (k + 2))] ++ ·) ?_
    dsimp [rest]; rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ?_
    intro h; have := congrArg Fin.val h; simp at this
  rw [lift_eq_evalList, lift_eq_evalList]
  by_cases hrest : rest = []
  · have h2' : (swapFirstTwoWord k).toList = [1, 0] := by rw [h2, hrest, List.append_nil]
    have h1' : (linearWordFin (k + 1)).toList = [0, 1] := by rw [h1, hrest, List.append_nil]
    rw [evalList_eq v h2' _ (List.cons_ne_nil 1 [0]), evalList_eq v h1' _ (List.cons_ne_nil 0 [1])]
    exact mul_comm (v 1) (v 0)
  · rw [evalList_eq v h2 _ (List.cons_ne_nil _ _), evalList_eq v h1 _ (List.cons_ne_nil _ _),
      evalList_append v [1, 0] rest (List.cons_ne_nil _ _) hrest _,
      evalList_append v [0, 1] rest (List.cons_ne_nil _ _) hrest _]
    change (v 1 * v 0) * _ = (v 0 * v 1) * _; rw [mul_comm (v 1) (v 0)]
private lemma flatWord_linearWordFin_lift_eq_zero_of_length_gt {k : ℕ} {β : Type*}
    (v : β → FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1)))))
    (z : FreeSemigroup β) (hz : k + 1 < z.length) : FreeSemigroup.lift v z = 0 := by
  have hlen (y : FreeSemigroup β) (u : FreeSemigroup (Fin (k + 1)))
      (hu : u ∈ wordSubwords ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1)))))
      (hlift : FreeSemigroup.lift v y = FlatWordSemiring.word u hu) : y.length ≤ u.length := by
    induction y using FreeSemigroup.recOnMul generalizing u with
    | ih1 _ => exact List.length_pos_of_ne_nil u.toList_ne_nil
    | ih2 b y₂ ih₁ ih₂ =>
      rw [map_mul] at hlift
      rcases h1 : FreeSemigroup.lift v (FreeSemigroup.of b) with _ | ⟨u₁, hu₁⟩
      · rw [h1, FlatWordSemiring.zero_eq, zero_mul] at hlift
        exact False.elim (FlatWordSemiring.word_ne_zero u hu hlift.symm)
      rcases h2 : FreeSemigroup.lift v y₂ with _ | ⟨u₂, hu₂⟩
      · rw [h2, FlatWordSemiring.zero_eq, mul_zero] at hlift
        exact False.elim (FlatWordSemiring.word_ne_zero u hu hlift.symm)
      rw [h1, h2] at hlift
      by_cases hmem : u₁ * u₂ ∈ wordSubwords ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1))))
      · rw [FlatWordSemiring.mul_word_word_of_mem hu₁ hu₂ hmem] at hlift
        rw [← FlatWordSemiring.word_inj.mp hlift, FreeSemigroup.length_mul,
          FreeSemigroup.length_mul]
        exact Nat.add_le_add (ih₁ u₁ hu₁ h1) (ih₂ u₂ hu₂ h2)
      · rw [FlatWordSemiring.mul_word_word_of_notMem hu₁ hu₂ hmem] at hlift
        exact False.elim (FlatWordSemiring.word_ne_zero u hu hlift.symm)
  rcases h : FreeSemigroup.lift v z with _ | ⟨u, hu⟩
  · rfl
  · exfalso; obtain ⟨_, rfl, hsub⟩ := mem_wordSubwords_iff.mp hu
    have := hlen z u hu h
    have hle2 : u.length ≤ (linearWordFin k).length := by
      rw [← FreeSemigroup.length_toList, ← FreeSemigroup.length_toList]
      exact (FreeSemigroup.isSubword_iff u (linearWordFin k) |>.mp hsub).length_le
    have := length_linearWordFin k; omega
private lemma of_mem_wordSubwords_linearWordFin {m : ℕ} (i : Fin (m + 1)) :
    FreeSemigroup.of i ∈ wordSubwords ({linearWordFin m} : Set (FreeSemigroup (Fin (m + 1)))) := by
  refine mem_wordSubwords_iff.mpr ⟨linearWordFin m, rfl, ?_⟩
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_of, toList_linearWordFin]
  obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem (List.mem_finRange i)
  exact ⟨l₁, l₂, by simpa using heq.symm⟩

/-- **Proposition 4.3** (`\label{pro26060420}`, strict chain step): for every `k : ℕ`,
`intervalVarietyChain k ⊂ intervalVarietyChain (k + 1)`. -/
theorem intervalVarietyChain_ssubset_succ (k : ℕ) :
    intervalVarietyChain k ⊂ intervalVarietyChain (k + 1) := by
  refine ⟨intervalVarietyChain_subset_succ k, fun hsub ↦ ?_⟩
  let eq : addIdempSemiring.FinEquation :=
    ⟨k + 2, (linearWordFin (k + 1)).toTerm, (swapFirstTwoWord k).toTerm⟩
  have hsat_k : @SatisfiesEquation _
      (S7 × FlatWordSemiring ({linearWordFin k} : Set (FreeSemigroup (Fin (k + 1)))))
      AddIdempSemiring.toStructure _ eq.2.1 eq.2.2 := by
    refine (satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mpr
      ⟨satisfiesEquation_iff.mpr fun v ↦ ?_, satisfiesEquation_iff.mpr fun v ↦ ?_⟩
    · dsimp [eq]; rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
      exact (lift_swapFirstTwoWord_eq_of_comm k v).symm
    · dsimp [eq]; rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
      have hlen1 : k + 1 < (linearWordFin (k + 1)).length := by rw [length_linearWordFin]; omega
      have hlen2 : k + 1 < (swapFirstTwoWord k).length := by
        rw [swapFirstTwoWord, ← FreeSemigroup.length_toList, toList_map, List.length_map,
          FreeSemigroup.length_toList]; exact hlen1
      rw [flatWord_linearWordFin_lift_eq_zero_of_length_gt v _ hlen1,
        flatWord_linearWordFin_lift_eq_zero_of_length_gt v _ hlen2]
  have hmem_succ : AddIdempSemiring.bundled
      (S7 × FlatWordSemiring ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2))))) ∈
      intervalVarietyChain (k + 1) := subset_classHSP _ (Set.mem_singleton _)
  have hsat_flat := ((satisfiesEquation_prod_toStructure_iff S7 _ eq.2.1 eq.2.2).mp
    (AddIdempSemiring.mem_variety_iff.mp (hsub hmem_succ) eq hsat_k)).2
  let v₀ : Fin (k + 2) →
      FlatWordSemiring ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2)))) :=
    fun i ↦ FlatWordSemiring.word (FreeSemigroup.of i) (of_mem_wordSubwords_linearWordFin i)
  have hlift_iff (y z : FreeSemigroup (Fin (k + 2)))
      (hz : z ∈ wordSubwords ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2))))) :
      FreeSemigroup.lift v₀ y = FlatWordSemiring.word z hz ↔ y = z := by
    induction y using FreeSemigroup.recOnMul generalizing z with
    | ih1 _ => exact ⟨fun h ↦ FlatWordSemiring.word_inj.mp h, fun h ↦ by subst h; rfl⟩
    | ih2 i y₂ _ ih₂ =>
      refine ⟨fun h1 ↦ ?_, ?_⟩
      · rw [map_mul, FreeSemigroup.lift_of] at h1
        rcases h2 : FreeSemigroup.lift v₀ y₂ with _ | ⟨z₂, hz₂⟩
        · rw [h2, FlatWordSemiring.zero_eq, mul_zero] at h1
          exact False.elim (FlatWordSemiring.word_ne_zero z hz h1.symm)
        rw [h2] at h1; have hi_mem := of_mem_wordSubwords_linearWordFin i
        by_cases hmem : FreeSemigroup.of i * z₂ ∈
            wordSubwords ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2))))
        · rw [FlatWordSemiring.mul_word_word_of_mem hi_mem hz₂ hmem] at h1
          rw [← FlatWordSemiring.word_inj.mp h1, (ih₂ z₂ hz₂).mp h2]
        · rw [FlatWordSemiring.mul_word_word_of_notMem hi_mem hz₂ hmem] at h1
          exact False.elim (FlatWordSemiring.word_ne_zero z hz h1.symm)
      · rintro rfl; obtain ⟨_, rfl, hsub_z⟩ := mem_wordSubwords_iff.mp hz
        have hi_mem := of_mem_wordSubwords_linearWordFin i
        have hy₂_mem : y₂ ∈
            wordSubwords ({linearWordFin (k + 1)} : Set (FreeSemigroup (Fin (k + 2)))) :=
          ⟨linearWordFin (k + 1), rfl,
            (FreeSemigroup.IsSubword.right_of_mul (FreeSemigroup.of i) y₂).trans hsub_z⟩
        rw [map_mul, FreeSemigroup.lift_of, (ih₂ y₂ hy₂_mem).mpr rfl,
          FlatWordSemiring.mul_word_word_of_mem hi_mem hy₂_mem hz]
  have hev := satisfiesEquation_iff.mp hsat_flat v₀; dsimp [eq] at hev
  rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm,
    (hlift_iff _ _ (subset_wordSubwords _ (Set.mem_singleton _))).mpr rfl] at hev
  rcases hR : FreeSemigroup.lift v₀ (swapFirstTwoWord k) with _ | ⟨u, hu⟩
  · rw [hR] at hev; exact FlatWordSemiring.word_ne_zero _ _ hev
  · obtain ⟨_, rfl, hsub_swap⟩ := mem_wordSubwords_iff.mp (((hlift_iff _ u hu).mp hR) ▸ hu)
    have heq_words : (swapFirstTwoWord k).toList = (linearWordFin (k + 1)).toList :=
      List.IsInfix.eq_of_length hsub_swap (by rw [swapFirstTwoWord, toList_map, List.length_map])
    have h0 := congrArg (fun l ↦ l[0]?) heq_words
    simp [swapFirstTwoWord, toList_map, toList_linearWordFin, List.finRange_succ] at h0

/-- `intervalVarietyChain` is strictly monotone (`ℕ → Set (Bundled addIdempSemiring.Structure)`). -/
theorem intervalVarietyChain_strictMono : StrictMono intervalVarietyChain :=
  strictMono_nat_of_lt_succ intervalVarietyChain_ssubset_succ

/-- **Proposition 4.3** (`\label{pro26060420}`, equational-variety formulation): the interval of
equational varieties between $\mathsf{V}(S_7)$ and $\mathsf{V}(\mathbf{M}_2(S_7))$ is infinite. -/
theorem interval_S7_matrix2_S7_equational_infinite :
    Set.Infinite {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety 𝒱 ∧ AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7)} := by
  refine (Set.infinite_range_of_injective intervalVarietyChain_strictMono.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨AddIdempSemiring.isEquationalVariety_variety _,
    variety_S7_subset_intervalVarietyChain k, intervalVarietyChain_subset_matrix2_S7 k⟩

/-- **Proposition 4.3**: the interval
$[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_2(S_7))]$ of classes of ai-semirings is infinite. -/
theorem interval_S7_matrix2_S7_strict_chain :
    Set.Infinite {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7)} :=
  Set.Infinite.mono (s := {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety 𝒱 ∧ AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7)})
    (fun _ h ↦ ⟨h.2.1, h.2.2⟩) interval_S7_matrix2_S7_equational_infinite

/-- **Corollary 4.4** (equational-variety formulation): for every $n \ge 2$, the interval of
equational varieties between $\mathsf{V}(S_7)$ and $\mathsf{V}(\mathbf{M}_n(S_7))$ is infinite. -/
theorem interval_S7_matrix_S7_equational_infinite (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Set.Infinite {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety 𝒱 ∧ AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7)} :=
  Set.Infinite.mono (s := {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety 𝒱 ∧ AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7)})
    (fun _ h ↦
      ⟨h.1, h.2.1, h.2.2.trans (AddIdempSemiring.variety_matrix_le_subset (m := 2) (n := n) hn S7)⟩)
    interval_S7_matrix2_S7_equational_infinite

/-- **Corollary 4.4**: for every $n \ge 2$, the interval
$[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_n(S_7))]$ of classes of ai-semirings is infinite. -/
theorem interval_S7_matrix_S7_infinite (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Set.Infinite {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7)} :=
  Set.Infinite.mono (s := {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety 𝒱 ∧ AddIdempSemiring.variety S7 ⊆ 𝒱 ∧
        𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7)})
    (fun _ h ↦ ⟨h.2.1, h.2.2⟩) (interval_S7_matrix_S7_equational_infinite n hn)

end IntervalChain

end Papers.arxiv_2607_09677
