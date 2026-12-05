module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25337.UnaryCombinators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Binary Functions and `n`-ary Conjunction/Disjunction (Section 3.1, `main.tex:279-335`)

This module formalizes:
* `constFComb` (`const_f_i`, `main.tex:284-288`), `rowComb` (`row_i`, `main.tex:295-303`), and
  `binaryComb` (`M`, `main.tex:315-321`) representing arbitrary binary functions
  `Fin r → Fin r → Fin r` via `StepBeta1` only;
* binary and `n`-ary conjunction `&_n` (`min`) and disjunction `\sqcup_n` (`max`)
  (`main.tex:323-335`).
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Higher-order constant `const_f_i`, `row_i`, and binary `M` (`main.tex:279-321`) -/

/-- Higher-order constant combinator `const_f_i` (`main.tex:284-288`):
`fun const_f_i F h f_{r-1} ... f_0 x = f_i (... (f_{i+r-1} (h I...I (F v_0 I...I x))) ...)`. -/
@[expose] public def constFComb (r : ℕ) [NeZero r] (i : Fin r) : Term :=
  Term.absN (r + 3)
    (permBody r (cyclicPerm r i)
      (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
        (.app (Term.appList (.app (.bvar (r + 2))
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))))

/-- `constFComb r i` is pure lambda (pair-free). -/
public theorem isPureLambda_constFComb (r : ℕ) [NeZero r] (i : Fin r) :
    (constFComb r i).IsPureLambda := by
  refine Term.isPureLambda_absN (isPureLambda_composeChain ?_ ?_)
  · intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
  · refine ⟨Term.isPureLambda_appList trivial ?_,
      Term.isPureLambda_appList ⟨trivial, isPureLambda_valComb r _⟩ ?_, trivial⟩
    · intro s hs; rw [(List.mem_replicate.mp hs).2]; trivial
    · intro s hs; rw [(List.mem_replicate.mp hs).2]; trivial

/-- `constFComb r i` is locally closed. -/
public theorem lc_constFComb (r : ℕ) [NeZero r] (i : Fin r) : (constFComb r i).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  have happ : ∀ (t : Term) (ss : List Term), t.LCAt (r + 3) → (∀ s ∈ ss, s.LCAt (r + 3)) →
      (Term.appList t ss).LCAt (r + 3) := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  refine lcAt_composeChain ?_ ⟨?_, ?_, Term.lcAt_bvar_of_lt (by omega)⟩
  · intro s hs
    simp only [List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    have := (cyclicPerm r i k).isLt
    exact Term.lcAt_bvar_of_lt (by omega)
  · refine happ _ _ (Term.lcAt_bvar_of_lt (by omega)) fun s hs ↦ ?_
    rw [(List.mem_replicate.mp hs).2]
    exact Term.lcAt_mono lc_idComb (Nat.zero_le _)
  · refine happ _ _ ⟨Term.lcAt_bvar_of_lt (by omega),
    Term.lcAt_mono (lc_valComb r _) (Nat.zero_le _)⟩
      fun s hs ↦ ?_
    rw [(List.mem_replicate.mp hs).2]
    exact Term.lcAt_mono lc_idComb (Nat.zero_le _)

private theorem openTmRec_permBody_ge {r k : ℕ} (hk : r + 1 ≤ k) (π : Equiv.Perm (Fin r))
    (x u : Term) :
    (permBody r π x).openTmRec k u = permBody r π (x.openTmRec k u) := by
  simp only [permBody_eq_composeChain, openTmRec_composeChain, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, Term.openTmRec_bvar]
  have hlt := (π ⟨j, by simpa using hj₁⟩).isLt
  exact ite_eq_right_iff.mpr fun heq ↦ False.elim (by omega)

private theorem openListDesc_replicate_id (ss : List Term) (r : ℕ) :
    (List.replicate r idComb).map (openListDesc ss) = List.replicate r idComb := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map, List.getElem_replicate]
  exact openListDesc_of_lc ss lc_idComb

/-- `constFComb r i` is monomorphically typed with `(T_r -> T_r) -> (T_r -> T_r)`. -/
public theorem hasMonoType_constFComb (r : ℕ) [NeZero r] (i : Fin r) :
    HasMonoType [] (constFComb r i)
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  refine HasTypeGen.abs ∅ ⟨hlcT, hlcT⟩ fun F _ ↦ ?_
  have hopenF : (Term.absN (r + 2) (permBody r (cyclicPerm r i)
      (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
        (.app (Term.appList (.app (.bvar (r + 2))
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))))).openTm (.fvar F) =
      Term.absN (r + 2) (permBody r (cyclicPerm r i)
        (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
          (.app (Term.appList (.app (.fvar F)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0)))) := by
    rw [openTm_absN]
    simp [openTmRec_permBody_ge (Nat.le_succ (r + 1)), Term.openTmRec_appList,
      Term.openTmRec_of_lc lc_idComb, Term.openTmRec_of_lc (lc_valComb r _)]
  rw [show (Term.absN (r + 2) _).openTm (.fvar F) = _ from hopenF]
  refine HasTypeGen.abs {F} hlcT fun h hh ↦ ?_
  have hFh : F ≠ h := fun heq ↦ hh (heq ▸ Finset.mem_singleton_self F)
  have hopenH : (Term.absN (r + 1) (permBody r (cyclicPerm r i)
      (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
        (.app (Term.appList (.app (.fvar F)
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))))).openTm (.fvar h) =
      Term.absN (r + 1) (permBody r (cyclicPerm r i)
        (.app (Term.appList (.fvar h) (List.replicate r idComb))
          (.app (Term.appList (.app (.fvar F)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0)))) := by
    rw [openTm_absN]
    simp [openTmRec_permBody_ge (Nat.le_refl (r + 1)), Term.openTmRec_appList,
      Term.openTmRec_of_lc lc_idComb, Term.openTmRec_of_lc (lc_valComb r _)]
  rw [show (Term.absN (r + 1) _).openTm (.fvar h) = _ from hopenH]
  refine .allIntro ∅ fun a _ _ ↦ ?_
  rw [Ty.openTy_baseType_body]
  have hty_eq : ∀ n : ℕ, Ty.iterArr n (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a)) =
      arrowList (List.replicate n (.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]) (.fvar a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, List.cons_append, ih]
  rw [hty_eq r]
  have hlen_ty : (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a]).length = r + 1 := by
    simp
  rw [← hlen_ty]
  refine hasTypeGen_absN {F, h} _ ?_ ?_
  · intro A hA
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hA
    rcases hA with ⟨_, rfl⟩ | rfl
    · exact ⟨trivial, trivial⟩
    · trivial
  · intro xs hlen hnd hnot_Fh
    rw [hlen_ty] at hlen
    have hsplit : ∃ (fs : List ℕ) (x : ℕ), fs.length = r ∧ xs = fs ++ [x] := by
      have hne : xs ≠ [] := by intro he; simp [he] at hlen
      refine ⟨xs.dropLast, xs.getLast hne, ?_, (List.dropLast_append_getLast hne).symm⟩
      simp [hlen]
    rcases hsplit with ⟨fs, x, hfs_len, rfl⟩
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨hfs_nd, _, hfx_disj⟩
    have hx_not_fs : x ∉ fs := fun hm ↦ hfx_disj x hm x (List.mem_singleton_self x) rfl
    have hF_not_fs : F ∉ fs := fun hm ↦
      hnot_Fh F (List.mem_append_left _ hm) (Finset.mem_insert_self F {h})
    have hh_not_fs : h ∉ fs := fun hm ↦
      hnot_Fh h (List.mem_append_left _ hm)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self h))
    have hF_ne_x : F ≠ x := fun heq ↦
      hnot_Fh x (List.mem_append_right _ (List.mem_singleton_self x))
        (heq ▸ Finset.mem_insert_self F {h})
    have hh_ne_x : h ≠ x := fun heq ↦
      hnot_Fh x (List.mem_append_right _ (List.mem_singleton_self x))
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self h))
    let gs : Fin r → Term := fun k ↦ .fvar (fs[r - 1 - k.val]'(by omega))
    have hdesc : descArgs gs = fs.map Term.fvar := by
      apply List.ext_getElem (by simp [descArgs_eq_reverse_map, hfs_len])
      intro k hk₁ hk₂
      simp only [descArgs_eq_reverse_map, List.getElem_map, List.getElem_reverse,
        List.length_finRange, List.getElem_finRange, Fin.val_cast, gs]
      simp only [length_descArgs] at hk₁
      congr 2; omega
    let permFs : List ℕ :=
      (List.finRange r).map fun k ↦ fs[r - 1 - (cyclicPerm r i k).val]'(by omega)
    have hopen : openListDesc ((fs ++ [x]).map Term.fvar)
        (permBody r (cyclicPerm r i)
          (.app (Term.appList (.fvar h) (List.replicate r idComb))
            (.app (Term.appList (.app (.fvar F)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) =
        composeChain (permFs.map Term.fvar)
          (.app (Term.appList (.fvar h) (List.replicate r idComb))
            (.app (Term.appList (.app (.fvar F)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.fvar x))) := by
      rw [List.map_append, List.map_singleton, ← hdesc]
      simp only [permBody_eq_composeChain, openListDesc_composeChain, openListDesc_app,
        openListDesc_appList, openListDesc_fvar, openListDesc_replicate_id,
          openListDesc_of_lc _ (lc_valComb r _),
            openListDesc_descArgs_zero gs (fun _ ↦ trivial) (.fvar x) trivial]
      congr 1
      apply List.ext_getElem (by simp [permFs])
      intro k hk₁ hk₂
      simp only [List.getElem_map, permFs, List.getElem_finRange]
      exact openListDesc_descArgs_succ gs (fun _ ↦ trivial) (.fvar x) trivial (cyclicPerm r i _)
    rw [hopen]
    -- Type the inner argument `h I...I (F v_0 I...I x) : 'a`.
    have hFv0 : HasMonoType [(F, .arr (Ty.baseType r) (Ty.baseType r))]
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (Ty.baseType r) :=
      HasTypeGen.app_closed_r (HasTypeGen.id ⟨hlcT, hlcT⟩) (hasMonoType_valComb r _)
    have hFv0_inst : HasMonoType [(F, .arr (Ty.baseType r) (Ty.baseType r))]
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
        (Ty.iterArr (List.replicate r idComb).length (.arr (.fvar a) (.fvar a))
          (.arr (.fvar a) (.fvar a))) := by
      simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
        HasTypeGen.allInst hFv0 (B := .fvar a) trivial (fun _ ↦ ⟨a, rfl⟩)
    have hFv0_ids : HasMonoType [(F, .arr (Ty.baseType r) (Ty.baseType r))]
        (Term.appList (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.arr (.fvar a) (.fvar a)) := by
      refine hasTypeGen_appList_closed (A := .arr (.fvar a) (.fvar a)) hFv0_inst ?_
      intro s hs
      rw [(List.mem_replicate.mp hs).2]
      exact hasMonoType_idComb_fvar a
    have hFx : HasMonoType [(F, .arr (Ty.baseType r) (Ty.baseType r)), (x, .fvar a)]
        (.app (Term.appList (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.fvar x)) (.fvar a) := by
      refine HasTypeGen.app hFv0_ids (HasTypeGen.id trivial) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hF_ne_x.symm
    have hh_inst : HasMonoType [(h, Ty.baseType r)] (.fvar h)
        (Ty.iterArr (List.replicate r idComb).length (.arr (.fvar a) (.fvar a))
          (.arr (.fvar a) (.fvar a))) := by
      have h1 := HasTypeGen.id (mono := true) (x := h) (A := Ty.baseType r) hlcT
      simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
        HasTypeGen.allInst h1 (B := .fvar a) trivial (fun _ ↦ ⟨a, rfl⟩)
    have hh_ids : HasMonoType [(h, Ty.baseType r)]
        (Term.appList (.fvar h) (List.replicate r idComb)) (.arr (.fvar a) (.fvar a)) := by
      refine hasTypeGen_appList_closed (A := .arr (.fvar a) (.fvar a)) hh_inst ?_
      intro s hs
      rw [(List.mem_replicate.mp hs).2]
      exact hasMonoType_idComb_fvar a
    have hinner : HasMonoType
        [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r)), (x, .fvar a)]
        (.app (Term.appList (.fvar h) (List.replicate r idComb))
          (.app (Term.appList (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.fvar x))) (.fvar a) := by
      refine HasTypeGen.app hh_ids hFx ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact ⟨hFh, hh_ne_x.symm⟩
    -- Permute `permFs` to `fs`.
    let rev : Equiv.Perm (Fin r) :=
      { toFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
        left_inv := fun k ↦ by ext; dsimp only; omega
        right_inv := fun k ↦ by ext; dsimp only; omega }
    have hperm_fin :
        ((List.finRange r).map ((cyclicPerm r i).trans rev)).Perm (List.finRange r) := by
      rw [List.perm_ext_iff_of_nodup
        ((List.nodup_finRange r).map ((cyclicPerm r i).trans rev).injective)
        (List.nodup_finRange r)]
      intro k
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨((cyclicPerm r i).trans rev).symm k, ((cyclicPerm r i).trans rev).apply_symm_apply k⟩
    have hmap_fin : (List.finRange r).map (fun k : Fin r ↦ fs[k.val]'(by omega)) = fs := by
      apply List.ext_getElem (by simp [hfs_len])
      intro k _ _; simp
    have hperm_fs : permFs.Perm fs := by
      have h1 := hperm_fin.map (fun k : Fin r ↦ fs[k.val]'(by omega))
      rw [hmap_fin, List.map_map] at h1
      exact h1
    have hnd_perm : permFs.Nodup := hperm_fs.nodup_iff.mpr hfs_nd
    have hdisj_perm : ∀ f ∈ permFs,
        f ∉ ctxDom [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r)),
          (x, .fvar a)] := by
      intro f hf hm
      have hfm : f ∈ fs := hperm_fs.subset hf
      simp only [ctxDom_cons, ctxDom_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact hh_not_fs hfm
      · exact hF_not_fs hfm
      · exact hx_not_fs hfm
    have hchain := hasTypeGen_composeChain_fvars (A := .fvar a) trivial hnd_perm hinner hdisj_perm
    have hzip : ((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])) =
        fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)] := by
      have hlen_rep : fs.length = (List.replicate r (Ty.arr (.fvar a) (.fvar a))).length := by
        simp [hfs_len]
      rw [List.zip_append hlen_rep, ← hfs_len, zip_replicate_eq]
      rfl
    have hctx_perm :
        (permFs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.fvar a)]).Perm
        (((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])).reverse ++
          [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r))]) := by
      rw [hzip]
      have h1 : (permFs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.fvar a)]).Perm
          ((permFs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
            [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r))]) := by
        have hswap : ([(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r)),
            (x, Ty.fvar a)]).Perm
            ([(x, Ty.fvar a), (h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r))]) := by
          exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)) |>.symm
        simpa [List.append_assoc] using hswap.append_left _
      have h2 : ((permFs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
          [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r))]).Perm
          ((fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]).reverse ++
            [(h, Ty.baseType r), (F, .arr (Ty.baseType r) (Ty.baseType r))]) :=
        (((hperm_fs.map _).append_right _).trans (List.reverse_perm _).symm).append_right _
      exact h1.trans h2
    exact hchain.perm hctx_perm

/-- `constFComb r i F v_j ⟶* v_i` via `StepBeta1` whenever `F v_0 ⟶* v_k` for some `k`. -/
public theorem constFComb_beta1 (r : ℕ) [NeZero r] (i j : Fin r) {F : Term} (hFlc : F.LC)
    {k : Fin r}
    (hF : Relation.ReflTransGen StepBeta1
      (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (valComb r k)) :
    Relation.ReflTransGen StepBeta1 (.app (.app (constFComb r i) F) (valComb r j))
      (valComb r i) := by
  have hstep1 : StepBeta1 (.app (constFComb r i) F)
      (Term.absN (r + 2) (permBody r (cyclicPerm r i)
        (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0))))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_constFComb r i) hFlc)
    have hopen : (Term.absN (r + 2) (permBody r (cyclicPerm r i)
        (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
          (.app (Term.appList (.app (.bvar (r + 2))
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0))))).openTm F =
        Term.absN (r + 2) (permBody r (cyclicPerm r i)
          (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
            (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) := by
      rw [openTm_absN]
      simp [openTmRec_permBody_ge (Nat.le_succ (r + 1)), Term.openTmRec_appList,
        Term.openTmRec_of_lc lc_idComb, Term.openTmRec_of_lc (lc_valComb r _)]
    rw [hopen] at hhead
    exact hhead
  have hlc_after1 : (Term.absN (r + 2) (permBody r (cyclicPerm r i)
      (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
        (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))))).LC :=
    (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) hstep1).2
  have hstep2 : StepBeta1
      (.app (Term.absN (r + 2) (permBody r (cyclicPerm r i)
        (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0))))) (valComb r j))
      (Term.absN (r + 1) (permBody r (cyclicPerm r i)
        (.app (Term.appList (valComb r j) (List.replicate r idComb))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0))))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 hlc_after1 (lc_valComb r j))
    have hopen : (Term.absN (r + 1) (permBody r (cyclicPerm r i)
        (.app (Term.appList (.bvar (r + 1)) (List.replicate r idComb))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0))))).openTm (valComb r j) =
        Term.absN (r + 1) (permBody r (cyclicPerm r i)
          (.app (Term.appList (valComb r j) (List.replicate r idComb))
            (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) := by
      rw [openTm_absN]
      simp [openTmRec_permBody_ge (Nat.le_refl (r + 1)), Term.openTmRec_appList,
        Term.openTmRec_of_lc lc_idComb, Term.openTmRec_of_lc hFlc,
        Term.openTmRec_of_lc (lc_valComb r _)]
    rw [hopen] at hhead
    exact hhead
  -- Choose fresh binders avoiding `F.fv`.
  have hfresh : ∀ (n : ℕ) (S : Finset ℕ), ∃ xs : List ℕ,
      xs.length = n ∧ xs.Nodup ∧ ∀ y ∈ xs, y ∉ S := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[], rfl, List.nodup_nil, by simp⟩
    | succ n ih =>
      intro S
      let x := freshNat S
      have hx : x ∉ S := freshNat_not_mem S
      rcases ih (insert x S) with ⟨xs, hlen, hnd, hnot⟩
      refine ⟨x :: xs, by simp [hlen], List.nodup_cons.mpr ⟨fun hm ↦ hnot x hm
        (Finset.mem_insert_self x S), hnd⟩, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact fun hm ↦ hnot y hy' (Finset.mem_insert_of_mem hm)
  rcases hfresh (r + 1) F.fv with ⟨xs, hxs_len, hnd, hnot_F⟩
  have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
  have hstep_inner : Relation.ReflTransGen StepBeta1
      (openListDesc (xs.map Term.fvar) (permBody r (cyclicPerm r i)
        (.app (Term.appList (valComb r j) (List.replicate r idComb))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (.bvar 0)))))
      (openListDesc (xs.map Term.fvar) (permBody r (cyclicPerm r i) (.bvar 0))) := by
    simp only [permBody_eq_composeChain, openListDesc_composeChain, openListDesc_app,
      openListDesc_appList, openListDesc_of_lc _ (lc_valComb r _), openListDesc_of_lc _ hFlc,
        openListDesc_replicate_id]
    have hlc_fs : ∀ s ∈ ((List.finRange r).map fun m ↦ Term.bvar ((cyclicPerm r i m).val + 1)).map
        (openListDesc (xs.map Term.fvar)), s.LC := by
      intro s hs
      simp only [List.mem_map] at hs
      rcases hs with ⟨_, ⟨m, _, rfl⟩, rfl⟩
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]
      simp
    have hx_lc : (openListDesc (xs.map Term.fvar) (.bvar 0)).LC := by
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]; simp
    have happ_lc : ∀ (t : Term) (ss : List Term), t.LC → (∀ s ∈ ss, s.LC) →
        (Term.appList t ss).LC := by
      intro t ss ht hss
      induction ss generalizing t with
      | nil => exact ht
      | cons s ss ih =>
        exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
          (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
    have hrep_lc : ∀ s ∈ List.replicate r idComb, s.LC := by
      intro s hs; rw [(List.mem_replicate.mp hs).2]; exact lc_idComb
    have hF_appList : Relation.ReflTransGen StepBeta1
        (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb))
        (Term.appList (valComb r k) (List.replicate r idComb)) := by
      have hlift : ∀ (ss : List Term) {a b : Term}, (∀ s ∈ ss, s.LC) →
          Relation.ReflTransGen StepBeta1 a b →
          Relation.ReflTransGen StepBeta1 (Term.appList a ss) (Term.appList b ss) := by
        intro ss
        induction ss with
        | nil => intro _ _ _ h; exact h
        | cons s ss ih =>
          intro a b hss hab
          exact ih (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
            (ReflTransGen.cong_appL hab (hss s List.mem_cons_self))
      exact hlift _ hrep_lc hF
    have hinner1 : Relation.ReflTransGen StepBeta1
        (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (openListDesc (xs.map Term.fvar) (.bvar 0)))
        (openListDesc (xs.map Term.fvar) (.bvar 0)) :=
      (ReflTransGen.cong_appL hF_appList hx_lc).trans
        (valComb_id_steps r k hx_lc).reflTransGen
    have hinner2 : Relation.ReflTransGen StepBeta1
        (.app (Term.appList (valComb r j) (List.replicate r idComb))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (openListDesc (xs.map Term.fvar) (.bvar 0))))
        (openListDesc (xs.map Term.fvar) (.bvar 0)) :=
      (ReflTransGen.cong_appR (happ_lc _ _ (lc_valComb r j) hrep_lc) hinner1).trans
        (valComb_id_steps r j hx_lc).reflTransGen
    have hlift_chain : ∀ (fs : List Term) {a b : Term}, (∀ f ∈ fs, f.LC) →
        Relation.ReflTransGen StepBeta1 a b →
        Relation.ReflTransGen StepBeta1 (composeChain fs a) (composeChain fs b) := by
      intro fs
      induction fs with
      | nil => intro _ _ _ h; exact h
      | cons f fs ih =>
        intro a b hfs hab
        exact ReflTransGen.cong_appR (hfs f List.mem_cons_self)
          (ih (fun u hu ↦ hfs u (List.mem_cons_of_mem _ hu)) hab)
    exact hlift_chain _ hlc_fs hinner2
  have hclose := ReflTransGen.beta1_closeListDesc xs hstep_inner
  have hfv_rep : ∀ (t : Term) (ss : List Term), t.fv ⊆ F.fv → (∀ s ∈ ss, s.fv = ∅) →
      (Term.appList t ss).fv ⊆ F.fv := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) (by simp [hss s List.mem_cons_self, ht])
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  have hfv1 : ∀ y ∈ xs, y ∉ (permBody r (cyclicPerm r i)
      (.app (Term.appList (valComb r j) (List.replicate r idComb))
        (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0)))).fv := by
    intro y hy hm
    simp only [fv_permBody, Term.fv_app, Term.fv_bvar, Finset.union_empty] at hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · have hsub : (Term.appList (valComb r j) (List.replicate r idComb)).fv ⊆ F.fv :=
        hfv_rep _ _ (by simp [fv_valComb]) fun s hs ↦ by rw [(List.mem_replicate.mp hs).2]; rfl
      exact hnot_F y hy (hsub hm1)
    · have hsub : (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)).fv ⊆ F.fv :=
        hfv_rep _ _ (by simp [fv_valComb])
          fun s hs ↦ by rw [(List.mem_replicate.mp hs).2]; rfl
      exact hnot_F y hy (hsub hm2)
  have hfv2 : ∀ y ∈ xs, y ∉ (permBody r (cyclicPerm r i) (.bvar 0)).fv := by
    intro y _; simp
  rw [closeListDesc_openListDesc hnd hfv1, closeListDesc_openListDesc hnd hfv2, hxs_len] at hclose
  exact (Relation.ReflTransGen.single (CongClosure.appL hstep1 (lc_valComb r j))).trans
    ((Relation.ReflTransGen.single hstep2).trans hclose)

/-- Evaluating a chain of `constFComb`s on `idComb` and any `v_j` yields the outermost constant. -/
public theorem composeChain_constFComb_beta1 (r : ℕ) [NeZero r] :
    ∀ (cs : List (Fin r)) (c₀ j : Fin r) {F : Term}, F.LC → ∀ {k : Fin r},
      Relation.ReflTransGen StepBeta1
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (valComb r k) →
      Relation.ReflTransGen StepBeta1
        (.app (composeChain ((c₀ :: cs).map (constFComb r)) F) (valComb r j))
        (valComb r c₀) := by
  intro cs
  induction cs with
  | nil =>
    intro c₀ j F hFlc k hF
    exact constFComb_beta1 r c₀ j hFlc hF
  | cons c₁ cs ih =>
    intro c₀ j F hFlc k hF
    have hlc_inner : (composeChain ((c₁ :: cs).map (constFComb r)) F).LC := by
      have haux : ∀ (l : List (Fin r)), (composeChain (l.map (constFComb r)) F).LC := by
        intro l
        induction l with
        | nil => exact hFlc
        | cons c l ihl => exact ⟨lc_constFComb r c, ihl⟩
      exact haux (c₁ :: cs)
    exact constFComb_beta1 r c₀ j hlc_inner (ih c₁ ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ hFlc hF)

/-- Row combinator `row_i` (`main.tex:295-303`):
`fun row_i F h = h const_f_{row(r-1)} ... const_f_{row(0)} I (F v_0)`. -/
@[expose] public def rowComb (r : ℕ) [NeZero r] (row : Fin r → Fin r) : Term :=
  .abs (.abs (.app (.app (Term.appList (.bvar 0) (descArgs fun k ↦ constFComb r (row k))) idComb)
    (.app (.bvar 1) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))))

/-- `rowComb r row` is pure lambda (pair-free). -/
public theorem isPureLambda_rowComb (r : ℕ) [NeZero r] (row : Fin r → Fin r) :
    (rowComb r row).IsPureLambda := by
  refine ⟨⟨Term.isPureLambda_appList trivial ?_, trivial⟩, ⟨trivial, isPureLambda_valComb r _⟩⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact isPureLambda_constFComb r (row k)

/-- `rowComb r row` is locally closed. -/
public theorem lc_rowComb (r : ℕ) [NeZero r] (row : Fin r → Fin r) : (rowComb r row).LC := by
  have happ : ∀ (t : Term) (ss : List Term), t.LCAt 2 → (∀ s ∈ ss, s.LCAt 2) →
      (Term.appList t ss).LCAt 2 := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  refine ⟨⟨happ (.bvar 0) _ (Term.lcAt_bvar_of_lt (by omega)) ?_,
    Term.lcAt_mono lc_idComb (Nat.zero_le 2)⟩,
    ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_mono (lc_valComb r _) (Nat.zero_le 2)⟩⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact Term.lcAt_mono (lc_constFComb r (row k)) (Nat.zero_le 2)

/-- `rowComb r row` has type `(T_r -> T_r) -> (T_r -> T_r)` (`main.tex:304`). -/
public theorem hasType_rowComb (r : ℕ) [NeZero r] (row : Fin r → Fin r) :
    HasType [] (rowComb r row)
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  refine HasTypeGen.abs ∅ hlcTT fun F _ ↦ ?_
  have hopenF : (Term.abs (.app (.app (Term.appList (.bvar 0)
      (descArgs fun k ↦ constFComb r (row k))) idComb)
      (.app (.bvar 1) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))).openTm (.fvar F) =
      .abs (.app (.app (Term.appList (.bvar 0) (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) := by
    simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
      Term.openTmRec_of_lc (lc_valComb r _),
      map_openTmRec_descArgs_of_lc (fun k ↦ lc_constFComb r (row k))]
  rw [hopenF]
  refine HasTypeGen.abs {F} hlcT fun h hh ↦ ?_
  have hFh : F ≠ h := fun heq ↦ hh (heq ▸ Finset.mem_singleton_self F)
  have hopenH : (Term.app (.app (Term.appList (.bvar 0)
      (descArgs fun k ↦ constFComb r (row k))) idComb)
      (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))).openTm (.fvar h) =
      .app (.app (Term.appList (.fvar h) (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
    simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb, Term.openTm_of_lc (lc_valComb r _),
      map_openTm_descArgs_of_lc (fun k ↦ lc_constFComb r (row k))]
  rw [hopenH]
  have hh_inst : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (.arr (Ty.baseType r) (Ty.baseType r))
        (.arr (Ty.baseType r) (Ty.baseType r)))
        (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) hlcT
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := .arr (Ty.baseType r) (Ty.baseType r)) hlcTT (by simp)
  have happ : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun k ↦ constFComb r (row k)))
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
    refine hasTypeGen_appList_closed
      (A := .arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r)))
      (args := descArgs fun k ↦ constFComb r (row k)) (by simpa using hh_inst) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    exact (hasMonoType_constFComb r (row k)).mono_to_poly
  have happI : HasType [(h, Ty.baseType r)]
      (.app (Term.appList (.fvar h) (descArgs fun k ↦ constFComb r (row k))) idComb)
      (.arr (Ty.baseType r) (Ty.baseType r)) :=
    HasTypeGen.app_closed_r happ (hasType_idComb_inst hlcT)
  have hFv0 : HasType [(F, .arr (Ty.baseType r) (Ty.baseType r))]
      (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (Ty.baseType r) :=
    HasTypeGen.app_closed_r (HasTypeGen.id hlcTT) (hasType_valComb r _)
  refine HasTypeGen.app happI hFv0 ?_
  simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
    Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
  exact hFh

/-- `rowComb r row F v_j ⟶* v_{row j}` via `StepBeta1` whenever `F v_0 ⟶* v_k` for some `k`. -/
public theorem rowComb_beta1 (r : ℕ) [NeZero r] (row : Fin r → Fin r) (j : Fin r)
    {F : Term} (hFlc : F.LC) {k : Fin r}
    (hF : Relation.ReflTransGen StepBeta1
      (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (valComb r k)) :
    Relation.ReflTransGen StepBeta1 (.app (.app (rowComb r row) F) (valComb r j))
      (valComb r (row j)) := by
  have hstep1 : StepBeta1 (.app (rowComb r row) F)
      (.abs (.app (.app (Term.appList (.bvar 0) (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_rowComb r row) hFlc)
    have hopen : (Term.abs (.app (.app (Term.appList (.bvar 0)
        (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app (.bvar 1) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))).openTm F =
        .abs (.app (.app (Term.appList (.bvar 0) (descArgs fun k ↦ constFComb r (row k))) idComb)
          (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) := by
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
        Term.openTmRec_of_lc (lc_valComb r _),
        map_openTmRec_descArgs_of_lc (fun k ↦ lc_constFComb r (row k))]
    rw [hopen] at hhead
    exact hhead
  have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) hstep1).2
  have hstep2 : StepBeta1
      (.app (.abs (.app (.app (Term.appList (.bvar 0)
        (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))) (valComb r j))
      (.app (.app (Term.appList (valComb r j) (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 hlc1 (lc_valComb r j))
    have hopen : (Term.app (.app (Term.appList (.bvar 0)
        (descArgs fun k ↦ constFComb r (row k))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))).openTm (valComb r j) =
        .app (.app (Term.appList (valComb r j) (descArgs fun k ↦ constFComb r (row k))) idComb)
          (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
      simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb, Term.openTm_of_lc hFlc,
        Term.openTm_of_lc (lc_valComb r _),
        map_openTm_descArgs_of_lc (fun k ↦ lc_constFComb r (row k))]
    rw [hopen] at hhead
    exact hhead
  have hval_step := (valComb_apply_steps r j (fun m ↦ constFComb r (row m))
    (fun m ↦ lc_constFComb r (row m)) idComb lc_idComb).reflTransGen
  have hlc_chain :
      (composeChain ((List.finRange r).map fun m ↦ constFComb r (row (finAddMod j m)))
        idComb).LC := by
    have haux : ∀ (l : List (Fin r)),
        (composeChain (l.map fun m ↦ constFComb r (row m)) idComb).LC := by
      intro l
      induction l with
      | nil => exact lc_idComb
      | cons m l ihl => exact ⟨lc_constFComb r (row m), ihl⟩
    simpa [List.map_map, Function.comp_def] using haux ((List.finRange r).map (finAddMod j))
  have h3 := (ReflTransGen.cong_appL hval_step
    (show (Term.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).LC from
      ⟨hFlc, lc_valComb r _⟩)).trans (ReflTransGen.cong_appR hlc_chain hF)
  have hfin_ne : ∀ (m : ℕ) (row' : Fin (m + 1) → Fin (m + 1)) (j' : Fin (m + 1)),
      (List.finRange (m + 1)).map (fun k ↦ row' (finAddMod j' k)) =
      row' j' :: ((List.finRange (m + 1)).tail.map (fun k ↦ row' (finAddMod j' k))) := by
    intro m row' j'
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt j'.isLt]
  have hfin_ne' : (List.finRange r).map (fun m ↦ row (finAddMod j m)) =
      row j :: ((List.finRange r).tail.map (fun m ↦ row (finAddMod j m))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    exact hfin_ne m row j
  have h4 : Relation.ReflTransGen StepBeta1
      (.app (composeChain ((List.finRange r).map fun m ↦ constFComb r (row (finAddMod j m))) idComb)
        (valComb r k))
      (valComb r (row j)) := by
    have hmap : (List.finRange r).map (fun m ↦ constFComb r (row (finAddMod j m))) =
        ((List.finRange r).map fun m ↦ row (finAddMod j m)).map (constFComb r) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfin_ne']
    exact composeChain_constFComb_beta1 r _ (row j) k lc_idComb
      (Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb r _)))
  exact (Relation.ReflTransGen.single (CongClosure.appL hstep1 (lc_valComb r j))).trans
    ((Relation.ReflTransGen.single hstep2).trans (h3.trans h4))

/-- Binary function combinator `M` (`main.tex:315-321`):
`fun M h = h row_{r-1} row_{r-2} ... row_0 I`. -/
@[expose] public def binaryComb (r : ℕ) [NeZero r] (M : Fin r → Fin r → Fin r) : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun k ↦ rowComb r (M k))) idComb)

/-- `binaryComb r M` is pure lambda (pair-free). -/
public theorem isPureLambda_binaryComb (r : ℕ) [NeZero r] (M : Fin r → Fin r → Fin r) :
    (binaryComb r M).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, trivial⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact isPureLambda_rowComb r (M k)

/-- `binaryComb r M` is locally closed. -/
public theorem lc_binaryComb (r : ℕ) [NeZero r] (M : Fin r → Fin r → Fin r) :
    (binaryComb r M).LC := by
  have happ : ∀ (t : Term) (ss : List Term), t.LCAt 1 → (∀ s ∈ ss, s.LCAt 1) →
      (Term.appList t ss).LCAt 1 := by
    intro t ss ht hss
    induction ss generalizing t with
    | nil => exact ht
    | cons s ss ih =>
      exact ih (.app t s) ⟨ht, hss s List.mem_cons_self⟩
        (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
  refine ⟨happ (.bvar 0) _ Nat.zero_lt_one ?_, Term.lcAt_mono lc_idComb (Nat.zero_le 1)⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact Term.lcAt_mono (lc_rowComb r (M k)) (Nat.zero_le 1)

/-- `binaryComb r M` has type `T_r -> T_r -> T_r` (`main.tex:321`). -/
public theorem hasType_binaryComb (r : ℕ) [NeZero r] (M : Fin r → Fin r → Fin r) :
    HasType [] (binaryComb r M) (Ty.arrowType 2 r) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  refine HasTypeGen.abs ∅ hlcT fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ rowComb r (M k))) idComb).openTm
      (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun k ↦ rowComb r (M k))) idComb := by
    simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
      map_openTm_descArgs_of_lc (fun k ↦ lc_rowComb r (M k))]
  rw [hopen]
  have hh_inst : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (.arr (Ty.baseType r) (Ty.baseType r))
        (.arr (Ty.baseType r) (Ty.baseType r)))
        (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) hlcT
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := .arr (Ty.baseType r) (Ty.baseType r)) hlcTT (by simp)
  have happ : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun k ↦ rowComb r (M k)))
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
    refine hasTypeGen_appList_closed
      (A := .arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r)))
      (args := descArgs fun k ↦ rowComb r (M k)) (by simpa using hh_inst) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    exact hasType_rowComb r (M k)
  exact HasTypeGen.app_closed_r happ (hasType_idComb_inst hlcT)

/-- `binaryComb r M` faithfully represents `M : Fin r → Fin r → Fin r` via `StepBeta1` only
(`main.tex:315-321`). -/
public theorem binaryComb_beta1 (r : ℕ) [NeZero r] (M : Fin r → Fin r → Fin r) (i j : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (.app (binaryComb r M) (valComb r i)) (valComb r j))
      (valComb r (M i j)) := by
  have hstep1 : StepBeta1 (.app (binaryComb r M) (valComb r i))
      (.app (Term.appList (valComb r i) (descArgs fun k ↦ rowComb r (M k))) idComb) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_binaryComb r M) (lc_valComb r i))
    have hopen : (Term.app (Term.appList (.bvar 0)
        (descArgs fun k ↦ rowComb r (M k))) idComb).openTm (valComb r i) =
        .app (Term.appList (valComb r i) (descArgs fun k ↦ rowComb r (M k))) idComb := by
      simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
        map_openTm_descArgs_of_lc (fun k ↦ lc_rowComb r (M k))]
    rw [hopen] at hhead
    exact hhead
  have h2 := (valComb_apply_steps r i (fun k ↦ rowComb r (M k)) (fun k ↦ lc_rowComb r (M k))
    idComb lc_idComb).reflTransGen
  have hchain_row : ∀ (rows : List (Fin r → Fin r)) (row₀ : Fin r → Fin r) (x : Fin r),
      Relation.ReflTransGen StepBeta1
        (.app (composeChain ((row₀ :: rows).map (rowComb r)) idComb) (valComb r x))
        (valComb r (row₀ x)) := by
    intro rows
    induction rows with
    | nil =>
      intro row₀ x
      exact rowComb_beta1 r row₀ x lc_idComb
        (Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb r _)))
    | cons row₁ rows ih =>
      intro row₀ x
      have hlc_inner : (composeChain ((row₁ :: rows).map (rowComb r)) idComb).LC := by
        have haux : ∀ (l : List (Fin r → Fin r)), (composeChain (l.map (rowComb r)) idComb).LC := by
          intro l
          induction l with
          | nil => exact lc_idComb
          | cons g l ihl => exact ⟨lc_rowComb r g, ihl⟩
        exact haux (row₁ :: rows)
      exact rowComb_beta1 r row₀ x hlc_inner
        (ih row₁ ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
  have hfin_ne : ∀ (m : ℕ) (M' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) (i' : Fin (m + 1)),
      (List.finRange (m + 1)).map (fun k ↦ M' (finAddMod i' k)) =
      M' i' :: ((List.finRange (m + 1)).tail.map (fun k ↦ M' (finAddMod i' k))) := by
    intro m M' i'
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt i'.isLt]
  have hfin_ne' : (List.finRange r).map (fun k ↦ M (finAddMod i k)) =
      M i :: ((List.finRange r).tail.map (fun k ↦ M (finAddMod i k))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    exact hfin_ne m M i
  have h3 : Relation.ReflTransGen StepBeta1
      (.app (composeChain ((List.finRange r).map fun k ↦ rowComb r (M (finAddMod i k))) idComb)
        (valComb r j))
      (valComb r (M i j)) := by
    have hmap : (List.finRange r).map (fun k ↦ rowComb r (M (finAddMod i k))) =
        ((List.finRange r).map fun k ↦ M (finAddMod i k)).map (rowComb r) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfin_ne']
    exact hchain_row _ (M i) j
  exact (ReflTransGen.cong_appL ((Relation.ReflTransGen.single hstep1).trans h2)
    (lc_valComb r j)).trans h3

/-! ### Conjunction `&_n` and disjunction `\sqcup_n` (`main.tex:323-335`) -/

/-- Binary `r`-valued conjunction `x & y = min x y` (`main.tex:325`). -/
@[expose] public def conj2Comb (r : ℕ) [NeZero r] : Term :=
  binaryComb r fun x y ↦ min x y

/-- Binary `r`-valued disjunction `x ⊔ y = max x y` (`main.tex:326`). -/
@[expose] public def disj2Comb (r : ℕ) [NeZero r] : Term :=
  binaryComb r fun x y ↦ max x y

/-- Left-fold of a binary combinator `op : T_r -> T_r -> T_r` to `(k + 1)` arguments. -/
@[expose] public def foldBinaryComb (op : Term) : ℕ → Term
  | 0 => idComb
  | k + 1 => .abs (.abs (.app (foldBinaryComb op k) (.app (.app op (.bvar 1)) (.bvar 0))))

/-- `foldBinaryComb op k` is pure lambda whenever `op` is. -/
public theorem isPureLambda_foldBinaryComb {op : Term} (hop : op.IsPureLambda) :
    ∀ k : ℕ, (foldBinaryComb op k).IsPureLambda
  | 0 => trivial
  | k + 1 => ⟨isPureLambda_foldBinaryComb hop k, ⟨⟨hop, trivial⟩, trivial⟩⟩

/-- `foldBinaryComb op k` is locally closed whenever `op` is. -/
public theorem lc_foldBinaryComb {op : Term} (hop : op.LC) :
    ∀ k : ℕ, (foldBinaryComb op k).LC
  | 0 => lc_idComb
  | k + 1 =>
    ⟨Term.lcAt_mono (lc_foldBinaryComb hop k) (Nat.zero_le 2),
      ⟨⟨Term.lcAt_mono hop (Nat.zero_le 2), Term.lcAt_bvar_of_lt (by omega)⟩,
        Term.lcAt_bvar_of_lt (by omega)⟩⟩

/-- `foldBinaryComb op k` has type `Ty.arrowType (k + 1) r` when `op : T_r -> T_r -> T_r`. -/
public theorem hasType_foldBinaryComb {r : ℕ} {op : Term} (hop : HasType [] op (Ty.arrowType 2 r)) :
    ∀ k : ℕ, HasType [] (foldBinaryComb op k) (Ty.arrowType (k + 1) r)
  | 0 => hasType_idComb_inst (Ty.lc_baseType r)
  | k + 1 => by
    have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
    have hih := hasType_foldBinaryComb hop k
    have hlcOp : op.LC := hop.lc_term
    have hlcRec : (foldBinaryComb op k).LC := hih.lc_term
    refine HasTypeGen.abs ∅ hlcT fun x _ ↦ ?_
    have hopenX : (Term.abs (.app (foldBinaryComb op k)
        (.app (.app op (.bvar 1)) (.bvar 0)))).openTm (.fvar x) =
        .abs (.app (foldBinaryComb op k) (.app (.app op (.fvar x)) (.bvar 0))) := by
      simp [Term.openTmRec_of_lc hlcRec, Term.openTmRec_of_lc hlcOp]
    rw [hopenX]
    refine HasTypeGen.abs {x} hlcT fun y hy ↦ ?_
    have hxy : x ≠ y := fun heq ↦ hy (heq ▸ Finset.mem_singleton_self x)
    have hopenY : (Term.app (foldBinaryComb op k) (.app (.app op (.fvar x)) (.bvar 0))).openTm
        (.fvar y) = .app (foldBinaryComb op k) (.app (.app op (.fvar x)) (.fvar y)) := by
      simp [Term.openTm_of_lc hlcRec, Term.openTm_of_lc hlcOp]
    rw [hopenY]
    have hopX : HasType [(x, Ty.baseType r)] (.app op (.fvar x))
        (.arr (Ty.baseType r) (Ty.baseType r)) :=
      HasTypeGen.app_closed_l hop (HasTypeGen.id hlcT)
    have hopXY : HasType [(x, Ty.baseType r), (y, Ty.baseType r)]
        (.app (.app op (.fvar x)) (.fvar y)) (Ty.baseType r) := by
      refine HasTypeGen.app hopX (HasTypeGen.id hlcT) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hxy.symm
    have hres : HasType [(x, Ty.baseType r), (y, Ty.baseType r)]
        (.app (foldBinaryComb op k) (.app (.app op (.fvar x)) (.fvar y))) (Ty.arrowType k r) :=
      HasTypeGen.app_closed_l hih hopXY
    exact hres.perm (List.Perm.swap _ _ _)

/-- `foldBinaryComb op k` applied to `v_{a₀}, v_{a₁}, ..., v_{a_k}` reduces via `StepBeta1`
to `v_{as.foldl f a₀}` whenever `op` represents `f`. -/
public theorem foldBinaryComb_beta1 {r : ℕ} {op : Term} {f : Fin r → Fin r → Fin r}
    (hop_lc : op.LC)
    (hop : ∀ a b : Fin r,
      Relation.ReflTransGen StepBeta1 (.app (.app op (valComb r a)) (valComb r b))
        (valComb r (f a b))) :
    ∀ (as : List (Fin r)) (a₀ : Fin r),
      Relation.ReflTransGen StepBeta1
        (Term.appList (.app (foldBinaryComb op as.length) (valComb r a₀)) (as.map (valComb r)))
        (valComb r (as.foldl f a₀))
  | [], a₀ => Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb r a₀))
  | a₁ :: as, a₀ => by
    have hlcRec : (foldBinaryComb op as.length).LC := lc_foldBinaryComb hop_lc as.length
    have hstep1 : StepBeta1 (.app (foldBinaryComb op (as.length + 1)) (valComb r a₀))
        (.abs (.app (foldBinaryComb op as.length) (.app (.app op (valComb r a₀)) (.bvar 0)))) := by
      have hhead := CongClosure.head
        (Beta1Head.beta1 (lc_foldBinaryComb hop_lc (as.length + 1)) (lc_valComb r a₀))
      have hopen : (Term.abs (.app (foldBinaryComb op as.length)
          (.app (.app op (.bvar 1)) (.bvar 0)))).openTm (valComb r a₀) =
          .abs (.app (foldBinaryComb op as.length) (.app (.app op (valComb r a₀)) (.bvar 0))) := by
        simp [Term.openTmRec_of_lc hlcRec, Term.openTmRec_of_lc hop_lc]
      rw [hopen] at hhead; exact hhead
    have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) hstep1).2
    have hstep2 : StepBeta1
        (.app (.abs (.app (foldBinaryComb op as.length) (.app (.app op (valComb r a₀)) (.bvar 0))))
          (valComb r a₁))
        (.app (foldBinaryComb op as.length) (.app (.app op (valComb r a₀)) (valComb r a₁))) := by
      have hhead := CongClosure.head (Beta1Head.beta1 hlc1 (lc_valComb r a₁))
      have hopen : (Term.app (foldBinaryComb op as.length)
          (.app (.app op (valComb r a₀)) (.bvar 0))).openTm (valComb r a₁) =
          .app (foldBinaryComb op as.length) (.app (.app op (valComb r a₀)) (valComb r a₁)) := by
        simp [Term.openTm_of_lc hlcRec, Term.openTm_of_lc hop_lc,
          Term.openTm_of_lc (lc_valComb r a₀)]
      rw [hopen] at hhead; exact hhead
    have hred_two : Relation.ReflTransGen StepBeta1
        (.app (.app (foldBinaryComb op (as.length + 1)) (valComb r a₀)) (valComb r a₁))
        (.app (foldBinaryComb op as.length) (valComb r (f a₀ a₁))) :=
      (Relation.ReflTransGen.single (CongClosure.appL hstep1 (lc_valComb r a₁))).trans
        ((Relation.ReflTransGen.single hstep2).trans (ReflTransGen.cong_appR hlcRec (hop a₀ a₁)))
    have hlift : ∀ (ss : List Term) {a b : Term}, (∀ s ∈ ss, s.LC) →
        Relation.ReflTransGen StepBeta1 a b →
        Relation.ReflTransGen StepBeta1 (Term.appList a ss) (Term.appList b ss) := by
      intro ss
      induction ss with
      | nil => intro _ _ _ h; exact h
      | cons s ss ih =>
        intro a b hss hab
        exact ih (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))
          (ReflTransGen.cong_appL hab (hss s List.mem_cons_self))
    have hss_lc : ∀ s ∈ as.map (valComb r), s.LC := by
      intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; exact lc_valComb r _
    simpa [List.length_cons, List.map_cons, List.foldl_cons] using
      (hlift (as.map (valComb r)) hss_lc hred_two).trans
        (foldBinaryComb_beta1 hop_lc hop as (f a₀ a₁))

/-- `(k + 1)`-ary conjunction `&_n` (`n = k + 1`, `main.tex:334`). -/
@[expose] public def conjNComb (r : ℕ) [NeZero r] (k : ℕ) : Term :=
  foldBinaryComb (conj2Comb r) k

/-- `(k + 1)`-ary disjunction `\sqcup_n` (`n = k + 1`, `main.tex:334`). -/
@[expose] public def disjNComb (r : ℕ) [NeZero r] (k : ℕ) : Term :=
  foldBinaryComb (disj2Comb r) k

/-- `conjNComb r k` has type `Ty.arrowType (k + 1) r`. -/
public theorem hasType_conjNComb (r : ℕ) [NeZero r] (k : ℕ) :
    HasType [] (conjNComb r k) (Ty.arrowType (k + 1) r) :=
  hasType_foldBinaryComb (hasType_binaryComb r _) k

/-- `disjNComb r k` has type `Ty.arrowType (k + 1) r`. -/
public theorem hasType_disjNComb (r : ℕ) [NeZero r] (k : ℕ) :
    HasType [] (disjNComb r k) (Ty.arrowType (k + 1) r) :=
  hasType_foldBinaryComb (hasType_binaryComb r _) k

/-- `conjNComb r as.length` computes the minimum over `a₀ :: as` via `StepBeta1`. -/
public theorem conjNComb_beta1 (r : ℕ) [NeZero r] (as : List (Fin r)) (a₀ : Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (.app (conjNComb r as.length) (valComb r a₀)) (as.map (valComb r)))
      (valComb r (as.foldl min a₀)) :=
  foldBinaryComb_beta1 (lc_binaryComb r _) (binaryComb_beta1 r _) as a₀

/-- `disjNComb r as.length` computes the maximum over `a₀ :: as` via `StepBeta1`. -/
public theorem disjNComb_beta1 (r : ℕ) [NeZero r] (as : List (Fin r)) (a₀ : Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (.app (disjNComb r as.length) (valComb r a₀)) (as.map (valComb r)))
      (valComb r (as.foldl max a₀)) :=
  foldBinaryComb_beta1 (lc_binaryComb r _) (binaryComb_beta1 r _) as a₀

end Papers.arxiv_2603_25337
