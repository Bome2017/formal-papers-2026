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

public import Papers.arxiv_2603_25337.CircuitRepresentability
public import Papers.arxiv_2603_25337.NormalForms
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Optimization of Modular Addition (Section 4.2.2, `main.tex:556-590`)

This module formalizes Section 4.2.2 of Matsuoka (`arXiv:2603.25337`):
* **Repaired `cyc_f_i` (`cycFComb`)** and **`add_mod` (`addModComb`)**, using descending argument
  order `[f_{i+r-1 mod r}, ..., f_{i+1 mod r}, f_i]` so that `addModComb r` has type
  `T_r -> T_r -> T_r`, is pure lambda, and reduces `addModComb r v_a v_b ⟶*_{β₁} v_{(a+b) mod r}`
  for every `r ≥ 1` and `a, b : Fin r`.
* **Discrepancy #3 (`main.tex:579-590`)**: disproof (`addModCombLiteral_counterexample`) showing
  that the paper's literal ascending `cyc_f_i` / `add_mod` evaluates `add_mod v_1 v_0` at `r = 3`
  to a non-cyclic permutation `permComb 3 π ≠ valComb 3 1`.
-/

public section

namespace Papers.arxiv_2603_25337

private theorem finRange_cyclic_perm' (r : ℕ) (x : Fin r) :
    ((List.finRange r).map fun k ↦ finAddMod x k).Perm (List.finRange r) := by
  have hinj : Function.Injective (fun k : Fin r ↦ finAddMod x k) :=
    (cyclicPerm r x).injective
  have hnd : ((List.finRange r).map fun k ↦ finAddMod x k).Nodup :=
    (List.nodup_finRange r).map hinj
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange r)]
  intro y
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨(cyclicPerm r x).symm y, (cyclicPerm r x).apply_symm_apply y⟩

private theorem openListDesc_replicate_id'' (ss : List Term) (r : ℕ) :
    (List.replicate r idComb).map (openListDesc ss) = List.replicate r idComb := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, openListDesc_of_lc ss lc_idComb, ih]

private theorem permComb_id_steps (r : ℕ) (π : Equiv.Perm (Fin r)) {u : Term} (hu : u.LC) :
    Relation.RelatesInSteps StepBeta1
      (.app (Term.appList (permComb r π) (List.replicate r idComb)) u) u (2 * r + 1) := by
  have hdesc : descArgs (fun _ : Fin r ↦ idComb) = List.replicate r idComb := by
    apply List.ext_getElem (by simp); intro _ _ _; simp [descArgs_eq_reverse_map]
  have h1 := permComb_apply_steps r π (fun _ ↦ idComb) (fun _ ↦ lc_idComb) u hu
  rw [hdesc] at h1
  have hmap : (List.finRange r).map (fun _ : Fin r ↦ idComb) = List.replicate r idComb := by
    apply List.ext_getElem (by simp); intro _ _ _; simp
  rw [hmap] at h1
  have htot := h1.trans (composeChain_replicate_id_steps r hu)
  have harith : (r + 1) + r = 2 * r + 1 := by omega
  simpa [harith] using htot

/-- Repaired lifted cyclic combinator `cyc_f_i` (`main.tex:579-582`) using descending argument
order `[f_{i+r-1 mod r}, ..., f_{i+1 mod r}, f_i]` so that `cyc_f_i F v_b ⟶*_{β₁} v_{i+b mod r}`. -/
@[expose] public def cycFComb (r : ℕ) [NeZero r] (i : Fin r) : Term :=
  Term.absN (r + 3)
    (.app
      (Term.appList (.bvar (r + 1)) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
      (.app
        (Term.appList
          (.app (.bvar (r + 2)) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb))
        (.bvar 0)))

/-- `cycFComb r i` is pure lambda (pair-free). -/
public theorem isPureLambda_cycFComb (r : ℕ) [NeZero r] (i : Fin r) :
    (cycFComb r i).IsPureLambda := by
  refine Term.isPureLambda_absN ⟨Term.isPureLambda_appList trivial ?_,
    ⟨Term.isPureLambda_appList ⟨trivial, isPureLambda_valComb r _⟩ ?_, trivial⟩⟩
  · intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨_, _,
    rfl⟩; trivial
  · intro s hs; rw [(List.mem_replicate.mp hs).2]; trivial

/-- `cycFComb r i` is locally closed. -/
public theorem lc_cycFComb (r : ℕ) [NeZero r] (i : Fin r) : (cycFComb r i).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  refine ⟨lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) ?_,
    ⟨lcAt_appList ⟨Term.lcAt_bvar_of_lt (by omega),
      Term.lcAt_mono (lc_valComb r _) (Nat.zero_le _)⟩ ?_,
      Term.lcAt_bvar_of_lt (by omega)⟩⟩
  · intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩
    exact Term.lcAt_bvar_of_lt (by omega)
  · intro s hs; rw [(List.mem_replicate.mp hs).2]; exact Term.lcAt_mono lc_idComb (Nat.zero_le _)

/-- `cycFComb r i` is monomorphically typed with `(T_r -> T_r) -> (T_r -> T_r)`. -/
public theorem hasMonoType_cycFComb (r : ℕ) [NeZero r] (i : Fin r) :
    HasMonoType [] (cycFComb r i)
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  have h1 : cycFComb r i = .abs (.abs (Term.absN (r + 1)
      (.app (Term.appList (.bvar (r + 1)) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
        (.app (Term.appList (.app (.bvar (r + 2))
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
          (.bvar 0))))) := rfl
  rw [h1]
  refine HasTypeGen.abs ∅ hlcTT fun F _ ↦ ?_
  have hopen1 : (Term.abs (Term.absN (r + 1)
      (.app (Term.appList (.bvar (r + 1)) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
        (.app (Term.appList (.app (.bvar (r + 2))
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
          (.bvar 0))))).openTm (.fvar F) =
      .abs (Term.absN (r + 1)
        (.app (Term.appList (.bvar (r + 1)) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
          (.app (Term.appList (.app (.fvar F)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
            (.bvar 0)))) := by
    have hne : ∀ m : Fin r, (finAddMod i m).val ≠ r + 1 := fun m ↦ by omega
    rw [Term.openTm_abs, openTmRec_absN, show 1 + (r + 1) = r + 2 by omega]
    simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
      Term.openTmRec_of_lc (lc_valComb r _), hne]
  rw [hopen1]
  refine HasTypeGen.abs {F} hlcT fun h hhF ↦ ?_
  have hFh : F ≠ h := fun heq ↦ hhF (heq ▸ Finset.mem_singleton_self F)
  have hopen2 : (Term.absN (r + 1)
      (.app (Term.appList (.bvar (r + 1)) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
        (.app (Term.appList (.app (.fvar F)
            (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
          (.bvar 0)))).openTm (.fvar h) =
      Term.absN (r + 1)
        (.app (Term.appList (.fvar h) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
          (.app (Term.appList (.app (.fvar F)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
            (.bvar 0))) := by
    have hne : ∀ m : Fin r, (finAddMod i m).val ≠ r := fun m ↦ by omega
    rw [openTm_absN]
    simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
      Term.openTmRec_of_lc (lc_valComb r _), hne]
  rw [hopen2]
  refine HasTypeGen.allIntro ∅ fun a _ _ ↦ ?_
  rw [Ty.openTy_baseType_body]
  have hty_eq : ∀ n : ℕ, Ty.iterArr n (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a)) =
      arrowList (List.replicate n (.arr (.fvar a) (.fvar a)) ++ [.fvar a]) (.fvar a) := by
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
      ((List.finRange r).reverse).map fun k ↦ fs[r - 1 - (finAddMod i k).val]'(by omega)
    have hopen : openListDesc ((fs ++ [x]).map Term.fvar)
        (.app (Term.appList (.fvar h) (descArgs fun k ↦ .bvar ((finAddMod i k).val + 1)))
          (.app (Term.appList (.app (.fvar F)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
            (.bvar 0))) =
        .app (Term.appList (.fvar h) (permFs.map Term.fvar))
          (.app (Term.appList (.app (.fvar F)
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
            (.fvar x)) := by
      rw [List.map_append, List.map_singleton, ← hdesc]
      simp only [openListDesc_app, openListDesc_appList, openListDesc_fvar,
        openListDesc_replicate_id'', openListDesc_of_lc _ (lc_valComb r _),
        openListDesc_descArgs_zero gs (fun _ ↦ trivial) (.fvar x) trivial]
      congr 2
      apply List.ext_getElem (by simp [permFs, descArgs_eq_reverse_map])
      intro k hk₁ hk₂
      simp only [List.getElem_map, descArgs_eq_reverse_map, permFs, List.getElem_reverse,
        List.length_finRange, List.getElem_finRange]
      exact openListDesc_descArgs_succ gs (fun _ ↦ trivial) (.fvar x) trivial _
    rw [hopen]
    have hperm_fs : permFs.Perm fs := by
      have hrev_perm : (List.finRange r).reverse.Perm (List.finRange r) := List.reverse_perm _
      have hcyc : ((List.finRange r).reverse.map fun k ↦ finAddMod i k).Perm (List.finRange r) :=
        (hrev_perm.map _).trans (finRange_cyclic_perm' r i)
      have hmap_eq : permFs =
          ((List.finRange r).reverse.map fun k ↦ finAddMod i k).map
            (fun m : Fin r ↦ fs[r - 1 - m.val]'(by omega)) := by
        simp [permFs, List.map_map, Function.comp_def]
      rw [hmap_eq]
      have hrev : ((List.finRange r).map fun m : Fin r ↦ fs[r - 1 - m.val]'(by omega)) =
          fs.reverse := by
        apply List.ext_getElem (by simp [hfs_len])
        intro k hk₁ hk₂
        simp only [List.length_map, List.length_finRange] at hk₁
        simp [List.getElem_reverse, hfs_len]
      exact (hcyc.map _).trans (hrev ▸ List.reverse_perm fs)
    have hnd_perm : permFs.Nodup := hperm_fs.nodup_iff.mpr hfs_nd
    have hhh_not_perm : h ∉ permFs := fun hm ↦ hh_not_fs (hperm_fs.subset hm)
    have hh_inst : HasMonoType [(h, Ty.baseType r)] (.fvar h)
        (Ty.iterArr permFs.length (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a))) := by
      have hlen_p : permFs.length = r := by simp [permFs]
      rw [hlen_p]
      have h1 := HasTypeGen.id (mono := true) (x := h) (A := Ty.baseType r) hlcT
      simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
        HasTypeGen.allInst h1 (B := .fvar a) trivial (fun _ ↦ ⟨a, rfl⟩)
    have happ_fvars : ∀ (vs : List ℕ) (Γ₀ : Ctx) (t₀ : Term),
        HasMonoType Γ₀ t₀ (Ty.iterArr vs.length (.arr (.fvar a) (.fvar a))
          (.arr (.fvar a) (.fvar a))) →
        vs.Nodup → (∀ v ∈ vs, v ∉ ctxDom Γ₀) →
        HasMonoType (Γ₀ ++ vs.map fun v ↦ (v, Ty.arr (.fvar a) (.fvar a)))
          (Term.appList t₀ (vs.map Term.fvar)) (.arr (.fvar a) (.fvar a)) := by
      intro vs
      induction vs with
      | nil => intro Γ₀ t₀ ht₀ _ _; simpa using ht₀
      | cons v vs ih =>
        intro Γ₀ t₀ ht₀ hnd_v hdisj_v
        rw [List.nodup_cons] at hnd_v
        have hdisj1 : Disjoint (ctxDom Γ₀) (ctxDom [(v, .arr (.fvar a) (.fvar a))]) := by
          simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
            Finset.disjoint_empty_right, and_true]
          exact hdisj_v v List.mem_cons_self
        have ht₁ := HasTypeGen.app ht₀ (HasTypeGen.id (mono := true) (x := v)
          (A := .arr (.fvar a) (.fvar a)) ⟨trivial, trivial⟩) hdisj1
        have hdisj' : ∀ w ∈ vs, w ∉ ctxDom (Γ₀ ++ [(v, .arr (.fvar a) (.fvar a))]) := by
          intro w hw hm
          simp only [ctxDom_append, ctxDom_cons, ctxDom_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hm
          rcases hm with hG | heq
          · exact hdisj_v w (List.mem_cons_of_mem _ hw) hG
          · exact hnd_v.1 (heq ▸ hw)
        have hcat : Γ₀ ++ (v, Ty.arr (.fvar a) (.fvar a)) ::
            vs.map (fun w ↦ (w, Ty.arr (.fvar a) (.fvar a))) =
            (Γ₀ ++ [(v, Ty.arr (.fvar a) (.fvar a))]) ++
              vs.map (fun w ↦ (w, Ty.arr (.fvar a) (.fvar a))) := by
          simp [List.append_assoc]
        rw [List.map_cons, List.map_cons, Term.appList_cons, hcat]
        exact ih (Γ₀ ++ [(v, .arr (.fvar a) (.fvar a))]) (.app t₀ (.fvar v)) ht₁ hnd_v.2 hdisj'
    have hh_perm : HasMonoType
        ((h, Ty.baseType r) :: permFs.map fun f ↦ (f, .arr (.fvar a) (.fvar a)))
        (Term.appList (.fvar h) (permFs.map Term.fvar)) (.arr (.fvar a) (.fvar a)) := by
      have hdisj : ∀ v ∈ permFs, v ∉ ctxDom [(h, Ty.baseType r)] := by
        intro v hv hm
        simp only [ctxDom_cons, ctxDom_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
        exact hhh_not_perm (hm ▸ hv)
      exact happ_fvars permFs [(h, Ty.baseType r)] (.fvar h) hh_inst hnd_perm hdisj
    have hFv0 : HasMonoType [(F, .arr (Ty.baseType r) (Ty.baseType r))]
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (Ty.baseType r) :=
      HasTypeGen.app_closed_r (HasTypeGen.id hlcTT) (hasMonoType_valComb r _)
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
      intro s hs; rw [(List.mem_replicate.mp hs).2]; exact hasMonoType_idComb_fvar a
    have hFx : HasMonoType [(F, .arr (Ty.baseType r) (Ty.baseType r)), (x, .fvar a)]
        (.app (Term.appList (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.fvar x)) (.fvar a) := by
      refine HasTypeGen.app hFv0_ids (HasTypeGen.id trivial) ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
      exact hF_ne_x.symm
    have hdisj_all : Disjoint
        (ctxDom ((h, Ty.baseType r) :: permFs.map fun f ↦ (f, .arr (.fvar a) (.fvar a))))
        (ctxDom [(F, .arr (Ty.baseType r) (Ty.baseType r)), (x, .fvar a)]) := by
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
        Finset.disjoint_empty_right, and_true, Finset.mem_insert, not_or, ctxDom_map_pair,
        List.mem_toFinset]
      exact ⟨⟨hFh, fun hm ↦ hF_not_fs (hperm_fs.subset hm)⟩,
        ⟨hh_ne_x.symm, fun hm ↦ hx_not_fs (hperm_fs.subset hm)⟩⟩
    have hder := HasTypeGen.app hh_perm hFx hdisj_all
    have hzip : ((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])) =
        fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)] := by
      have hlen_rep : fs.length = (List.replicate r (Ty.arr (.fvar a) (.fvar a))).length := by
        simp [hfs_len]
      have hzip_rep : ∀ (l : List ℕ) (b : Ty),
          l.zip (List.replicate l.length b) = l.map fun p ↦ (p, b) := by
        intro l b; induction l with
        | nil => rfl
        | cons _ _ ihl => simp [List.replicate_succ, ihl]
      rw [List.zip_append hlen_rep, ← hfs_len, hzip_rep fs (Ty.arr (.fvar a) (.fvar a))]; rfl
    have hctx_perm :
        (((h, Ty.baseType r) :: permFs.map fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(F, Ty.arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.fvar a)]).Perm
        (((fs ++ [x]).zip (List.replicate r (Ty.arr (.fvar a) (.fvar a)) ++ [Ty.fvar a])).reverse ++
          [(h, Ty.baseType r), (F, Ty.arr (Ty.baseType r) (Ty.baseType r))]) := by
      rw [hzip]
      have h1 : (((h, Ty.baseType r) :: permFs.map fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
          [(F, Ty.arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.fvar a)]).Perm
          ((permFs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
            [(h, Ty.baseType r), (F, Ty.arr (Ty.baseType r) (Ty.baseType r))]) := by
        have hstep1 : (((h, Ty.baseType r) :: permFs.map fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
            [(F, Ty.arr (Ty.baseType r) (Ty.baseType r)), (x, Ty.fvar a)]).Perm
            ((permFs.map fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++
              [(h, Ty.baseType r), (F, Ty.arr (Ty.baseType r) (Ty.baseType r)),
               (x, Ty.fvar a)]) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := [(h, Ty.baseType r)])
              (l₂ := permFs.map fun f ↦ (f, Ty.arr (.fvar a) (.fvar a)))).append_right _
        have hswap : ([(h, Ty.baseType r), (F, Ty.arr (Ty.baseType r) (Ty.baseType r)),
            (x, Ty.fvar a)]).Perm
            ([(x, Ty.fvar a), (h, Ty.baseType r),
              (F, Ty.arr (Ty.baseType r) (Ty.baseType r))]) :=
          ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).symm
        exact hstep1.trans (by simpa [List.append_assoc] using hswap.append_left _)
      have h2 : ((permFs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]) ++
          [(h, Ty.baseType r), (F, Ty.arr (Ty.baseType r) (Ty.baseType r))]).Perm
          ((fs.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ [(x, Ty.fvar a)]).reverse ++
            [(h, Ty.baseType r), (F, Ty.arr (Ty.baseType r) (Ty.baseType r))]) :=
        (((hperm_fs.map _).append_right _).trans (List.reverse_perm _).symm).append_right _
      exact h1.trans h2
    exact hder.perm hctx_perm

/-- `StepBeta1` evaluation of `cycFComb r i`: whenever `F v_0 ⟶* v_k`,
`cycFComb r i F v_b ⟶*_{β₁} valComb r (finAddMod i b)`. -/
public theorem cycFComb_beta1 (r : ℕ) [NeZero r] (i b : Fin r) {F : Term} (hFlc : F.LC)
    {k : Fin r}
    (hF : Relation.ReflTransGen StepBeta1
      (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (valComb r k)) :
    Relation.ReflTransGen StepBeta1 (.app (.app (cycFComb r i) F) (valComb r b))
      (valComb r (finAddMod i b)) := by
  have hstep1 : StepBeta1 (.app (cycFComb r i) F)
      (Term.absN (r + 2)
        (.app (Term.appList (.bvar (r + 1)) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_cycFComb r i) hFlc)
    have hopen : (Term.absN (r + 2)
        (.app (Term.appList (.bvar (r + 1)) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app (.bvar (r + 2))
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
            (.bvar 0)))).openTm F =
        Term.absN (r + 2)
          (.app (Term.appList (.bvar (r + 1)) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
            (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
                (List.replicate r idComb)) (.bvar 0))) := by
      have hne : ∀ m : Fin r, (finAddMod i m).val ≠ r + 1 := fun m ↦ by omega
      rw [openTm_absN]
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
        Term.openTmRec_of_lc (lc_valComb r _), hne]
    rw [hopen] at hhead; exact hhead
  have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) hstep1).2
  have hstep2 : StepBeta1
      (.app (Term.absN (r + 2)
        (.app (Term.appList (.bvar (r + 1)) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) (valComb r b))
      (Term.absN (r + 1)
        (.app (Term.appList (valComb r b) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 hlc1 (lc_valComb r b))
    have hopen : (Term.absN (r + 1)
        (.app (Term.appList (.bvar (r + 1)) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))).openTm (valComb r b) =
        Term.absN (r + 1)
          (.app (Term.appList (valComb r b) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
            (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
                (List.replicate r idComb)) (.bvar 0))) := by
      have hne : ∀ m : Fin r, (finAddMod i m).val ≠ r := fun m ↦ by omega
      rw [openTm_absN]
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb, Term.openTmRec_of_lc hFlc,
        Term.openTmRec_of_lc (lc_valComb r _), hne]
    rw [hopen] at hhead; exact hhead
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
  have hinner : Relation.ReflTransGen StepBeta1
      (openListDesc (xs.map Term.fvar)
        (.app (Term.appList (valComb r b) (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0))))
      (openListDesc (xs.map Term.fvar) (permBody r (cyclicPerm r (finAddMod i b)) (.bvar 0))) := by
    simp only [openListDesc_app, openListDesc_appList, openListDesc_of_lc _ (lc_valComb r _),
      openListDesc_of_lc _ hFlc, openListDesc_replicate_id'']
    have hx_lc : (openListDesc (xs.map Term.fvar) (.bvar 0)).LC := by
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]; simp
    have hmap_desc : ((descArgs fun m ↦ Term.bvar ((finAddMod i m).val + 1)).map
        (openListDesc (xs.map Term.fvar))) =
        descArgs fun m ↦ openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i m).val + 1)) := by
      simp [descArgs_eq_reverse_map, List.map_map, Function.comp_def]
    rw [hmap_desc]
    have hgs_lc : ∀ m : Fin r,
        (openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i m).val + 1))).LC := by
      intro m
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]
      simp
    have hrep_lc : ∀ s ∈ List.replicate r idComb, s.LC := by
      intro s hs; rw [(List.mem_replicate.mp hs).2]; exact lc_idComb
    have hF_appList := beta1_appList_left (List.replicate r idComb) hrep_lc hF
    have hFx_red : Relation.ReflTransGen StepBeta1
        (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (openListDesc (xs.map Term.fvar) (.bvar 0)))
        (openListDesc (xs.map Term.fvar) (.bvar 0)) :=
      (ReflTransGen.cong_appL hF_appList hx_lc).trans (valComb_id_steps r k hx_lc).reflTransGen
    have hleft_lc : (Term.appList (valComb r b)
        (descArgs fun m ↦
          openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i m).val + 1)))).LC := by
      refine lc_appList (lc_valComb r b) fun s hs ↦ ?_
      simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨m, _,
        rfl⟩; exact hgs_lc m
    have hred1 := ReflTransGen.cong_appR hleft_lc hFx_red
    have hred2 := (valComb_apply_steps r b
      (fun m ↦ openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i m).val + 1)))
      hgs_lc (openListDesc (xs.map Term.fvar) (.bvar 0)) hx_lc).reflTransGen
    have hbody_eq :
        composeChain ((List.finRange r).map fun m ↦
            openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i (finAddMod b m)).val + 1)))
          (openListDesc (xs.map Term.fvar) (.bvar 0)) =
        openListDesc (xs.map Term.fvar) (permBody r (cyclicPerm r (finAddMod i b)) (.bvar 0)) := by
      simp only [permBody_eq_composeChain, openListDesc_composeChain, List.map_map]
      congr 1
      apply List.ext_getElem (by simp)
      intro idx h1 h2
      simp only [List.length_map, List.length_finRange] at h1
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
      congr 2
      have hadd : ∀ m : Fin r, finAddMod i (finAddMod b m) = cyclicPerm r (finAddMod i b) m := by
        intro m
        ext
        simp only [finAddMod_val, cyclicPerm_apply]
        rw [Nat.add_mod i.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod _ m.val,
          Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hadd]
    rw [hbody_eq] at hred2
    exact hred1.trans hred2
  have hclose := ReflTransGen.beta1_closeListDesc xs hinner
  have hfv_lhs : (Term.app (Term.appList (valComb r b)
      (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
      (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))).fv ⊆ F.fv := by
    intro v hv
    have hfv_desc : ∀ s ∈ (descArgs fun m ↦ Term.bvar ((finAddMod i m).val + 1)), s.fv = ∅ := by
      intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨_, _,
        rfl⟩; rfl
    have hfv_rep : ∀ s ∈ List.replicate r idComb, s.fv = ∅ := by
      intro s hs; rw [(List.mem_replicate.mp hs).2]; exact fv_idComb
    have hfv_appList : ∀ (t : Term) (ss : List Term), (∀ s ∈ ss, s.fv = ∅) →
        (Term.appList t ss).fv = t.fv := by
      intro t ss hss; induction ss generalizing t with
      | nil => rfl
      | cons s ss ih =>
        rw [Term.appList_cons, ih (.app t s) (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))]
        simp [hss s List.mem_cons_self]
    simp only [Term.fv_app, Term.fv_bvar, hfv_appList _ _ hfv_desc, hfv_appList _ _ hfv_rep,
      fv_valComb, Finset.empty_union, Finset.union_empty] at hv
    exact hv
  have hfv1 : ∀ y ∈ xs, y ∉ (Term.app (Term.appList (valComb r b)
      (descArgs fun m ↦ .bvar ((finAddMod i m).val + 1)))
      (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))).fv :=
    fun y hy hm ↦ hnot_F y hy (hfv_lhs hm)
  have hfv2 : ∀ y ∈ xs, y ∉ (permBody r (cyclicPerm r (finAddMod i b)) (.bvar 0)).fv := by
    intro y _; simp [fv_permBody]
  rw [closeListDesc_openListDesc hnd hfv1, closeListDesc_openListDesc hnd hfv2, hxs_len] at hclose
  exact (Relation.ReflTransGen.single (CongClosure.appL hstep1 (lc_valComb r b))).trans
    ((Relation.ReflTransGen.single hstep2).trans hclose)

/-- Modular addition combinator `add_mod` (`main.tex:585-590`) representing `(a + b) mod r` on
`T_r -> T_r -> T_r`. -/
@[expose] public def addModComb (r : ℕ) [NeZero r] : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun i ↦ cycFComb r i)) idComb)

/-- `addModComb r` is pure lambda (pair-free). -/
public theorem isPureLambda_addModComb (r : ℕ) [NeZero r] : (addModComb r).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, trivial⟩
  intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨i, _, rfl⟩
  exact isPureLambda_cycFComb r i

/-- `addModComb r` is locally closed. -/
public theorem lc_addModComb (r : ℕ) [NeZero r] : (addModComb r).LC := by
  refine ⟨lcAt_appList Nat.zero_lt_one ?_, Term.lcAt_mono lc_idComb (Nat.zero_le 1)⟩
  intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨i, _, rfl⟩
  exact Term.lcAt_mono (lc_cycFComb r i) (Nat.zero_le 1)

/-- Typing for `addModComb r` (`main.tex:585`): `⊢ addModComb r : T_r -> T_r -> T_r`. -/
public theorem hasType_addModComb (r : ℕ) [NeZero r] :
    HasType [] (addModComb r) (.arr (Ty.baseType r) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  refine HasTypeGen.abs ∅ hlcT fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun i ↦ cycFComb r i)) idComb).openTm
      (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun i ↦ cycFComb r i)) idComb := by
    simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
      map_openTm_descArgs_of_lc (fun i ↦ lc_cycFComb r i)]
  rw [hopen]
  have hh_inst : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))
        (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) hlcT
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := .arr (Ty.baseType r) (Ty.baseType r)) hlcTT (by simp)
  have hh_args : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun i ↦ cycFComb r i))
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
    refine hasTypeGen_appList_closed (args := descArgs fun i ↦ cycFComb r i)
      (by simpa using hh_inst) ?_
    intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨i, _, rfl⟩
    exact (hasMonoType_cycFComb r i).mono_to_poly
  exact HasTypeGen.app_closed_r hh_args (hasType_idComb_inst hlcT)

private theorem composeChain_cycFComb_beta1 (r : ℕ) [NeZero r] (is : List (Fin r)) (b : Fin r) :
    ∃ c : Fin r, Relation.ReflTransGen StepBeta1
      (.app (composeChain (is.map (cycFComb r)) idComb) (valComb r b)) (valComb r c) := by
  induction is generalizing b with
  | nil => exact ⟨b, Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb r b))⟩
  | cons i is ih =>
    rcases ih ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ with ⟨c0, hc0⟩
    have htail_lc : (composeChain (is.map (cycFComb r)) idComb).LC := by
      clear ih hc0 c0
      induction is with
      | nil => exact lc_idComb
      | cons _ _ ihs => exact ⟨lc_cycFComb r _, ihs⟩
    exact ⟨finAddMod i b, cycFComb_beta1 r i b htail_lc hc0⟩

/-- Soundness for `addModComb r` (`main.tex:583-590`): for every `r ≥ 1` and `a, b : Fin r`,
`addModComb r v_a v_b ⟶*_{β₁} v_{(a + b) mod r}`. -/
public theorem addModComb_beta1 (r : ℕ) [NeZero r] (a b : Fin r) :
    Relation.ReflTransGen StepBeta1
      (.app (.app (addModComb r) (valComb r a)) (valComb r b))
      (valComb r (finAddMod a b)) := by
  have h1 : StepBeta1 (.app (addModComb r) (valComb r a))
      (.app (Term.appList (valComb r a) (descArgs fun m ↦ cycFComb r m)) idComb) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_addModComb r) (lc_valComb r a))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun m ↦ cycFComb r m))
        idComb).openTm (valComb r a) =
        .app (Term.appList (valComb r a) (descArgs fun m ↦ cycFComb r m)) idComb := by
      simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
        map_openTm_descArgs_of_lc (fun m ↦ lc_cycFComb r m)]
    rw [hopen] at hhead; exact hhead
  have h2 := (valComb_apply_steps r a (fun m ↦ cycFComb r m) (fun m ↦ lc_cycFComb r m)
    idComb lc_idComb).reflTransGen
  have hfin : ((List.finRange r).map fun k ↦ finAddMod a k) =
      a :: ((List.finRange r).tail.map fun k ↦ finAddMod a k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt a.isLt]
  have hmap : ((List.finRange r).map fun k ↦ cycFComb r (finAddMod a k)) =
      cycFComb r a :: (((List.finRange r).tail.map fun k ↦ finAddMod a k).map (cycFComb r)) := by
    have hc : ((List.finRange r).map fun k ↦ cycFComb r (finAddMod a k)) =
        ((List.finRange r).map fun k ↦ finAddMod a k).map (cycFComb r) := by
      simp [List.map_map, Function.comp_def]
    rw [hc, hfin, List.map_cons]
  rw [hmap] at h2
  let tailIs := (List.finRange r).tail.map fun k ↦ finAddMod a k
  rcases composeChain_cycFComb_beta1 r tailIs ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ with ⟨c0, hc0⟩
  have htail_lc : (composeChain (tailIs.map (cycFComb r)) idComb).LC := by
    clear hc0 c0
    induction tailIs with
    | nil => exact lc_idComb
    | cons _ _ ihs => exact ⟨lc_cycFComb r _, ihs⟩
  have hstep := ReflTransGen.cong_appL ((Relation.ReflTransGen.single h1).trans h2) (lc_valComb r b)
  exact hstep.trans (cycFComb_beta1 r a b htail_lc hc0)

/-- Literal transcription of `cyc_f_i` (`main.tex:581`) passing `f_i, f_{i+1 mod r}, ...,
f_{i+r-1 mod r}` in ascending order (rather than descending). -/
@[expose] public def cycFCombLiteral (r : ℕ) [NeZero r] (i : Fin r) : Term :=
  Term.absN (r + 3)
    (.app
      (Term.appList (.bvar (r + 1)) ((List.finRange r).map fun k ↦ .bvar ((finAddMod i k).val + 1)))
      (.app
        (Term.appList
          (.app (.bvar (r + 2)) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb))
        (.bvar 0)))

/-- Literal transcription of `add_mod` (`main.tex:588`) using `cycFCombLiteral`. -/
@[expose] public def addModCombLiteral (r : ℕ) [NeZero r] : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun i ↦ cycFCombLiteral r i)) idComb)

private theorem lc_cycFCombLiteral (r : ℕ) [NeZero r] (i : Fin r) : (cycFCombLiteral r i).LC := by
  apply lcAt_absN; rw [Nat.zero_add]
  refine ⟨lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) ?_,
    ⟨lcAt_appList ⟨Term.lcAt_bvar_of_lt (by omega),
      Term.lcAt_mono (lc_valComb r _) (Nat.zero_le _)⟩ ?_,
      Term.lcAt_bvar_of_lt (by omega)⟩⟩
  · intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩
    exact Term.lcAt_bvar_of_lt (by omega)
  · intro s hs; rw [(List.mem_replicate.mp hs).2]; exact Term.lcAt_mono lc_idComb (Nat.zero_le _)

private theorem cycFCombLiteral_eval_perm (r : ℕ) [NeZero r] (i b : Fin r) {F : Term} (hFlc : F.LC)
    {π₀ : Equiv.Perm (Fin r)}
    (hF : Relation.ReflTransGen StepBeta1
      (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (permComb r π₀)) :
    ∃ π : Equiv.Perm (Fin r),
      (∀ m : Fin r, π m = finAddMod i ⟨r - 1 - (finAddMod b m).val, by omega⟩) ∧
      Relation.ReflTransGen StepBeta1 (.app (.app (cycFCombLiteral r i) F) (valComb r b))
        (permComb r π) := by
  let revEquiv : Equiv.Perm (Fin r) :=
    { toFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
      invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
      left_inv := fun k ↦ by ext; simp; omega
      right_inv := fun k ↦ by ext; simp; omega }
  let π : Equiv.Perm (Fin r) := (cyclicPerm r b).trans (revEquiv.trans (cyclicPerm r i))
  refine ⟨π, fun m ↦ rfl, ?_⟩
  have hdesc_eq : ((List.finRange r).map fun k ↦ Term.bvar ((finAddMod i k).val + 1)) =
      descArgs fun k ↦ Term.bvar ((finAddMod i (revEquiv k)).val + 1) := by
    apply List.ext_getElem (by simp [descArgs_eq_reverse_map])
    intro idx h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    simp only [List.getElem_map, descArgs_eq_reverse_map, List.getElem_reverse,
      List.length_finRange, List.getElem_finRange]
    have hsub : r - 1 - (r - 1 - idx) = idx := by omega
    congr 2; simp [finAddMod_val, revEquiv, hsub]
  have hstep1 : StepBeta1 (.app (cycFCombLiteral r i) F)
      (Term.absN (r + 2)
        (.app (Term.appList (.bvar (r + 1))
            ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_cycFCombLiteral r i) hFlc)
    have hopen : (Term.absN (r + 2)
        (.app (Term.appList (.bvar (r + 1))
            ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app (.bvar (r + 2))
              (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (List.replicate r idComb))
            (.bvar 0)))).openTm F =
        Term.absN (r + 2)
          (.app (Term.appList (.bvar (r + 1))
              ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
            (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
                (List.replicate r idComb)) (.bvar 0))) := by
      have hne : ∀ m : Fin r, (finAddMod i m).val ≠ r + 1 := fun m ↦ by omega
      rw [openTm_absN]
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
        Term.openTmRec_of_lc (lc_valComb r _), Function.comp_def, hne]
    rw [hopen] at hhead; exact hhead
  have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) hstep1).2
  have hstep2 : StepBeta1
      (.app (Term.absN (r + 2)
        (.app (Term.appList (.bvar (r + 1))
            ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) (valComb r b))
      (Term.absN (r + 1)
        (.app (Term.appList (valComb r b)
            ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 hlc1 (lc_valComb r b))
    have hopen : (Term.absN (r + 1)
        (.app (Term.appList (.bvar (r + 1))
            ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0)))).openTm (valComb r b) =
        Term.absN (r + 1)
          (.app (Term.appList (valComb r b)
              ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
            (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
                (List.replicate r idComb)) (.bvar 0))) := by
      have hne : ∀ m : Fin r, (finAddMod i m).val ≠ r := fun m ↦ by omega
      rw [openTm_absN]
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb, Term.openTmRec_of_lc hFlc,
        Term.openTmRec_of_lc (lc_valComb r _), Function.comp_def, hne]
    rw [hopen] at hhead; exact hhead
  have hfresh : ∀ (n : ℕ) (S : Finset ℕ), ∃ xs : List ℕ,
      xs.length = n ∧ xs.Nodup ∧ ∀ y ∈ xs, y ∉ S := by
    intro n; induction n with
    | zero => intro _; exact ⟨[], rfl, List.nodup_nil, by simp⟩
    | succ n ih =>
      intro S; let x := freshNat S; have hx := freshNat_not_mem S
      rcases ih (insert x S) with ⟨xs, hlen, hnd, hnot⟩
      refine ⟨x :: xs, by simp [hlen], List.nodup_cons.mpr ⟨fun hm ↦ hnot x hm
        (Finset.mem_insert_self x S), hnd⟩, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact fun hm ↦ hnot y hy' (Finset.mem_insert_of_mem hm)
  rcases hfresh (r + 1) F.fv with ⟨xs, hxs_len, hnd, hnot_F⟩
  have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
  have hinner : Relation.ReflTransGen StepBeta1
      (openListDesc (xs.map Term.fvar)
        (.app (Term.appList (valComb r b)
            ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
          (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
              (List.replicate r idComb)) (.bvar 0))))
      (openListDesc (xs.map Term.fvar) (permBody r π (.bvar 0))) := by
    rw [hdesc_eq]
    simp only [openListDesc_app, openListDesc_appList, openListDesc_of_lc _ (lc_valComb r _),
      openListDesc_of_lc _ hFlc, openListDesc_replicate_id'']
    have hx_lc : (openListDesc (xs.map Term.fvar) (.bvar 0)).LC := by
      rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]; simp
    have hmap_desc : ((descArgs fun m ↦ Term.bvar ((finAddMod i (revEquiv m)).val + 1)).map
        (openListDesc (xs.map Term.fvar))) =
        descArgs fun m ↦ openListDesc (xs.map Term.fvar)
          (.bvar ((finAddMod i (revEquiv m)).val + 1)) := by
      simp [descArgs_eq_reverse_map, List.map_map, Function.comp_def]
    rw [hmap_desc]
    have hgs_lc : ∀ m : Fin r,
        (openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i (revEquiv m)).val + 1))).LC := by
      intro m; rw [openListDesc_bvar_lt hss_lc (by simp [hxs_len])]; simp
    have hrep_lc : ∀ s ∈ List.replicate r idComb, s.LC := by
      intro s hs; rw [(List.mem_replicate.mp hs).2]; exact lc_idComb
    have hF_appList := beta1_appList_left (List.replicate r idComb) hrep_lc hF
    have hFx_red : Relation.ReflTransGen StepBeta1
        (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
            (List.replicate r idComb)) (openListDesc (xs.map Term.fvar) (.bvar 0)))
        (openListDesc (xs.map Term.fvar) (.bvar 0)) :=
      (ReflTransGen.cong_appL hF_appList hx_lc).trans (permComb_id_steps r π₀ hx_lc).reflTransGen
    have hleft_lc : (Term.appList (valComb r b) (descArgs fun m ↦
        openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i (revEquiv m)).val + 1)))).LC := by
      refine lc_appList (lc_valComb r b) fun s hs ↦ ?_
      simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨m, _,
        rfl⟩; exact hgs_lc m
    have hred1 := ReflTransGen.cong_appR hleft_lc hFx_red
    have hred2 := (valComb_apply_steps r b
      (fun m ↦ openListDesc (xs.map Term.fvar) (.bvar ((finAddMod i (revEquiv m)).val + 1)))
      hgs_lc (openListDesc (xs.map Term.fvar) (.bvar 0)) hx_lc).reflTransGen
    have hbody_eq :
        composeChain ((List.finRange r).map fun m ↦
            openListDesc (xs.map Term.fvar)
              (.bvar ((finAddMod i (revEquiv (finAddMod b m))).val + 1)))
          (openListDesc (xs.map Term.fvar) (.bvar 0)) =
        openListDesc (xs.map Term.fvar) (permBody r π (.bvar 0)) := by
      simp only [permBody_eq_composeChain, openListDesc_composeChain, List.map_map]
      rfl
    rw [hbody_eq] at hred2
    exact hred1.trans hred2
  have hclose := ReflTransGen.beta1_closeListDesc xs hinner
  have hfv_lhs : (Term.app (Term.appList (valComb r b)
      ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
      (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))).fv ⊆ F.fv := by
    intro v hv
    have hfv_args : ∀ s ∈ ((List.finRange r).map fun m ↦ Term.bvar ((finAddMod i m).val + 1)),
        s.fv = ∅ := by
      intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; rfl
    have hfv_rep : ∀ s ∈ List.replicate r idComb, s.fv = ∅ := by
      intro s hs; rw [(List.mem_replicate.mp hs).2]; exact fv_idComb
    have hfv_appList : ∀ (t : Term) (ss : List Term), (∀ s ∈ ss, s.fv = ∅) →
        (Term.appList t ss).fv = t.fv := by
      intro t ss hss; induction ss generalizing t with
      | nil => rfl
      | cons s ss ih =>
        rw [Term.appList_cons, ih (.app t s) (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))]
        simp [hss s List.mem_cons_self]
    simp only [Term.fv_app, Term.fv_bvar, hfv_appList _ _ hfv_args, hfv_appList _ _ hfv_rep,
      fv_valComb, Finset.empty_union, Finset.union_empty] at hv
    exact hv
  have hfv1 : ∀ y ∈ xs, y ∉ (Term.app (Term.appList (valComb r b)
      ((List.finRange r).map fun m ↦ .bvar ((finAddMod i m).val + 1)))
      (.app (Term.appList (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate r idComb)) (.bvar 0))).fv :=
    fun y hy hm ↦ hnot_F y hy (hfv_lhs hm)
  have hfv2 : ∀ y ∈ xs, y ∉ (permBody r π (.bvar 0)).fv := by
    intro y _; simp [fv_permBody]
  rw [closeListDesc_openListDesc hnd hfv1, closeListDesc_openListDesc hnd hfv2, hxs_len] at hclose
  exact (Relation.ReflTransGen.single (CongClosure.appL hstep1 (lc_valComb r b))).trans
    ((Relation.ReflTransGen.single hstep2).trans hclose)

/-- **Discrepancy #3 (`main.tex:579-590`)**: at `r = 3, a = 1, b = 0`, the paper's literal
ascending `add_mod` reduces `add_mod v_1 v_0` to a non-cyclic permutation `permComb 3 π ≠
valComb 3 1` (specifically `π = swap 1 2`, mapping `0 ↦ 0, 1 ↦ 2, 2 ↦ 1`). -/
public theorem addModCombLiteral_counterexample :
    ∃ π : Equiv.Perm (Fin 3),
      Relation.ReflTransGen StepBeta1
        (.app (.app (addModCombLiteral 3) (valComb 3 ⟨1, by decide⟩)) (valComb 3 ⟨0, by decide⟩))
        (permComb 3 π) ∧
      permComb 3 π ≠ valComb 3 (finAddMod ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  have hlc_lit : (addModCombLiteral 3).LC := by
    refine ⟨lcAt_appList Nat.zero_lt_one ?_, Term.lcAt_mono lc_idComb (Nat.zero_le 1)⟩
    intro s hs; simp only [descArgs_eq_reverse_map, List.mem_map] at hs; rcases hs with ⟨i, _, rfl⟩
    exact Term.lcAt_mono (lc_cycFCombLiteral 3 i) (Nat.zero_le 1)
  have h1 : StepBeta1 (.app (addModCombLiteral 3) (valComb 3 ⟨1, by decide⟩))
      (.app (Term.appList (valComb 3 ⟨1, by decide⟩) (descArgs fun m ↦ cycFCombLiteral 3 m))
        idComb) := by
    have hhead := CongClosure.head (Beta1Head.beta1 hlc_lit (lc_valComb 3 ⟨1, by decide⟩))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun m ↦ cycFCombLiteral 3 m))
        idComb).openTm (valComb 3 ⟨1, by decide⟩) =
        .app (Term.appList (valComb 3 ⟨1, by decide⟩) (descArgs fun m ↦ cycFCombLiteral 3 m))
          idComb := by
      simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
        map_openTm_descArgs_of_lc (fun m ↦ lc_cycFCombLiteral 3 m)]
    rw [hopen] at hhead; exact hhead
  have h2 := (valComb_apply_steps 3 ⟨1, by decide⟩ (fun m ↦ cycFCombLiteral 3 m)
    (fun m ↦ lc_cycFCombLiteral 3 m) idComb lc_idComb).reflTransGen
  have hlist : ((List.finRange 3).map fun k ↦ cycFCombLiteral 3 (finAddMod ⟨1, by decide⟩ k)) =
      [cycFCombLiteral 3 ⟨1, by decide⟩, cycFCombLiteral 3 ⟨2, by decide⟩,
       cycFCombLiteral 3 ⟨0, by decide⟩] := by
    rfl
  rw [hlist] at h2
  have htail0 : Relation.ReflTransGen StepBeta1
      (.app idComb (valComb 3 ⟨0, by decide⟩)) (permComb 3 (cyclicPerm 3 ⟨0, by decide⟩)) :=
    Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb 3 _))
  rcases cycFCombLiteral_eval_perm 3 ⟨0, by decide⟩ ⟨0, by decide⟩ lc_idComb htail0 with
    ⟨π₀, _, hπ₀⟩
  rcases cycFCombLiteral_eval_perm 3 ⟨2, by decide⟩ ⟨0, by decide⟩
    (show (Term.app (cycFCombLiteral 3 ⟨0, by decide⟩) idComb).LC from
      ⟨lc_cycFCombLiteral 3 _, lc_idComb⟩) hπ₀ with ⟨π₂, _, hπ₂⟩
  rcases cycFCombLiteral_eval_perm 3 ⟨1, by decide⟩ ⟨0, by decide⟩
    (show (Term.app (cycFCombLiteral 3 ⟨2, by decide⟩)
        (.app (cycFCombLiteral 3 ⟨0, by decide⟩) idComb)).LC from
      ⟨lc_cycFCombLiteral 3 _, ⟨lc_cycFCombLiteral 3 _, lc_idComb⟩⟩) hπ₂ with ⟨π₁, hπ₁_val, hπ₁⟩
  refine ⟨π₁, (ReflTransGen.cong_appL ((Relation.ReflTransGen.single h1).trans h2)
    (lc_valComb 3 _)).trans hπ₁, ?_⟩
  intro heq
  have hpeq : π₁ = cyclicPerm 3 (finAddMod ⟨1, by decide⟩ ⟨0, by decide⟩) :=
    permComb_injective 3 heq
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p ⟨0, by decide⟩) hpeq
  rw [hπ₁_val ⟨0, by decide⟩] at h0
  exact absurd h0 (by decide)

end Papers.arxiv_2603_25337
