module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15285.FlipGraph
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flip Graph Connectivity for Cubic Phase Polynomials

Formalization of Appendix A (`main.tex:891–906`) of
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`):
unconditional connectivity of the undirected flip graph (both in the general space of CP
decompositions and strictly within linearly independent `AllIndep` decompositions) by connecting
every decomposition of an alternating 3-tensor `S` to the canonical standard-basis decomposition
`standardDecomp S`.

## Main definitions

* `Papers.arxiv_2602_15285.standardDecomp`: the canonical standard-basis CP decomposition
  `{(e_i, e_j, e_k) : i < j < k, S_{ijk} = 1}` (`main.tex:897, 903`).

## Main results

* `Papers.arxiv_2602_15285.standardDecomp_allIndep`,
  `Papers.arxiv_2602_15285.standardDecomp_sum`: `standardDecomp S` is linearly independent
  and evaluates to `S` for every alternating 3-tensor `S`.
* `Papers.arxiv_2602_15285.indepFlipGraph_connected_to_standard`,
  `Papers.arxiv_2602_15285.indepFlipGraph_connected`: any two `AllIndep` CP decompositions
  of `S` are connected in the undirected flip graph while preserving `AllIndep` at every
  intermediate step (`main.tex` App. A).
* `Papers.arxiv_2602_15285.flipGraph_connected`: any two arbitrary CP decompositions of `S`
  are connected in the undirected flip graph (`main.tex` App. A).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Matrix

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt := ZMod.val_lt x
  have hval : x.val = 0 ∨ x.val = 1 := by omega
  rcases hval with h | h
  · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · right; rw [← ZMod.natCast_zmod_val x, h]; rfl

private lemma single_injective {n : ℕ} :
    Function.Injective (fun i : Fin n ↦ (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) := by
  intro a b h
  by_contra hne
  have := congrFun h a
  simp [Pi.single_eq_of_ne hne] at this

private lemma sort3_lt {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ ({i, j, k} : Finset (Fin n)) = {a, b, c} := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact ⟨i, j, k, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · exact ⟨i, k, j, h3, h2, by ext x; simp [or_comm]⟩
      · exact ⟨k, i, j, h3, h1, by ext x; simp [or_left_comm, or_comm]⟩
  · rcases lt_or_gt_of_ne hik with h2 | h2
    · exact ⟨j, i, k, h1, h2, by ext x; simp [or_left_comm]⟩
    · rcases lt_or_gt_of_ne hjk with h3 | h3
      · exact ⟨j, k, i, h3, h2, by ext x; simp [or_left_comm, or_comm]⟩
      · exact ⟨k, j, i, h3, h1, by ext x; simp [or_left_comm, or_comm]⟩

private lemma tripleWedge_basis_eval_ordered {n : ℕ} {a b c i j k : Fin n}
    (hab : a < b) (hbc : b < c) (hij : i < j) (hjk : j < k) :
    tripleWedge (Pi.single a (1 : ZMod 2)) (Pi.single b 1) (Pi.single c 1) i j k =
      if a = i ∧ b = j ∧ c = k then 1 else 0 := by
  have hac : a < c := lt_trans hab hbc
  have hik : i < k := lt_trans hij hjk
  rw [tripleWedge_apply]
  simp only [Pi.single_apply]
  by_cases h : a = i ∧ b = j ∧ c = k
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp [ne_of_lt hab, ne_of_lt hbc, ne_of_lt hac, ne_of_gt hab, ne_of_gt hbc, ne_of_gt hac]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    have hkill : ∀ x y z : Fin n,
        (x = a → y = b → z = c → False) →
        (if x = a then (1 : ZMod 2) else 0) * (if y = b then 1 else 0) *
          (if z = c then 1 else 0) = 0 := by
      intro x y z hfalse
      split_ifs with h1 h2 h3
      · exact absurd h3 (hfalse h1 h2)
      all_goals simp
    rw [hkill i j k (fun h1 h2 h3 ↦ h ⟨h1.symm, h2.symm, h3.symm⟩),
      hkill i k j (fun _ h2 h3 ↦ by omega),
      hkill j k i (fun _ h2 h3 ↦ by omega),
      hkill j i k (fun h1 h2 _ ↦ by omega),
      hkill k i j (fun h1 h2 _ ↦ by omega),
      hkill k j i (fun h1 _ h3 ↦ by omega)]
    simp

private lemma ordered_basis_list_eval {n : ℕ} [DecidableEq (CPTerm n)]
    (M : List (CPTerm n)) (hnod : M.Nodup)
    (hform : ∀ s ∈ M, ∃ x y z : Fin n, x < y ∧ y < z ∧
      s = ⟨Pi.single x 1, Pi.single y 1, Pi.single z 1⟩)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    listTripleWedgeSum M a b c =
      if (⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩ : CPTerm n) ∈ M then 1 else 0 := by
  induction M with
  | nil => simp [listTripleWedgeSum_nil]
  | cons s ss ih =>
    rcases List.nodup_cons.mp hnod with ⟨hs_not, hss_nod⟩
    rcases hform s (by simp) with ⟨x, y, z, hxy, hyz, rfl⟩
    rw [listTripleWedgeSum_cons, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      CPTerm.toTripleWedge_eq, ih hss_nod (fun q hq ↦ hform q (by simp [hq])),
      tripleWedge_basis_eval_ordered hxy hyz hab hbc]
    by_cases hxyz : x = a ∧ y = b ∧ z = c
    · rcases hxyz with ⟨rfl, rfl, rfl⟩
      simp [hs_not]
    · have hneq : (⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩ : CPTerm n) ≠
          ⟨Pi.single x 1, Pi.single y 1, Pi.single z 1⟩ := fun heq ↦
        hxyz ⟨(single_injective (congrArg CPTerm.u heq)).symm,
          (single_injective (congrArg CPTerm.v heq)).symm,
          (single_injective (congrArg CPTerm.w heq)).symm⟩
      simp [hxyz, hneq]

/-! ### Canonical Standard-Basis Decomposition (`main.tex:897, 903`) -/

/-- The canonical standard-basis CP decomposition `{(e_i, e_j, e_k) : i < j < k, S_{ijk} = 1}`
of an alternating 3-tensor `S` (`main.tex:897, 903`). -/
def standardDecomp {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : List (CPTerm n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      (List.finRange n).filterMap fun k ↦
        if i < j ∧ j < k ∧ S i j k = 1 then
          some (⟨Pi.single i 1, Pi.single j 1, Pi.single k 1⟩ : CPTerm n)
        else none

private lemma basis_triple_linearIndependent {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent (ZMod 2)
      ![(Pi.single i 1 : Fin n → ZMod 2), Pi.single j 1, Pi.single k 1] := by
  rw [Fintype.linearIndependent_iff]
  intro r hr idx
  rw [Fin.sum_univ_three] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hr
  fin_cases idx
  · have := congrFun hr i; simpa [Pi.single_eq_of_ne, hij, hik] using this
  · have := congrFun hr j; simpa [Pi.single_eq_of_ne, hij.symm, hjk] using this
  · have := congrFun hr k; simpa [Pi.single_eq_of_ne, hik.symm, hjk.symm] using this

private lemma mem_standardDecomp_iff {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n))
    (t : CPTerm n) :
    t ∈ standardDecomp S ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ S i j k = 1 ∧
        t = ⟨Pi.single i 1, Pi.single j 1, Pi.single k 1⟩ := by
  simp only [standardDecomp, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, k, hk⟩
    by_cases h : i < j ∧ j < k ∧ S i j k = 1
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hk
      exact ⟨i, j, k, h.1, h.2.1, h.2.2, (Option.some.inj hk).symm⟩
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hk
      simp at hk
  · rintro ⟨i, j, k, hij, hjk, hS, rfl⟩
    exact ⟨i, j, k, by simp [hij, hjk, hS]⟩

private lemma standardDecomp_nodup {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    (standardDecomp S).Nodup := by
  have hnodup_k : ∀ i j : Fin n,
      ((List.finRange n).filterMap fun k ↦
        if i < j ∧ j < k ∧ S i j k = 1 then
          some (⟨Pi.single i 1, Pi.single j 1, Pi.single k 1⟩ : CPTerm n)
        else none).Nodup := by
    intro i j
    refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
    intro k₁ k₂ t h1 h2
    split_ifs at h1 h2
    · have heq := (Option.some.inj h1).trans (Option.some.inj h2).symm
      exact single_injective (congrArg CPTerm.w heq)
    all_goals simp at h1 h2
  have hnodup_j : ∀ i : Fin n,
      ((List.finRange n).flatMap fun j ↦
        (List.finRange n).filterMap fun k ↦
          if i < j ∧ j < k ∧ S i j k = 1 then
            some (⟨Pi.single i 1, Pi.single j 1, Pi.single k 1⟩ : CPTerm n)
          else none).Nodup := by
    intro i
    refine List.nodup_flatMap.mpr ⟨fun j _ ↦ hnodup_k i j, ?_⟩
    refine (List.nodup_finRange n).imp_of_mem ?_
    intro j₁ _ j₂ _ hne t ht1 ht2
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at ht1 ht2
    rcases ht1 with ⟨k₁, h1⟩
    rcases ht2 with ⟨k₂, h2⟩
    split_ifs at h1 h2
    have heq := (Option.some.inj h1).trans (Option.some.inj h2).symm
    exact hne (single_injective (congrArg CPTerm.v heq))
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ hnodup_j i, ?_⟩
  refine (List.nodup_finRange n).imp_of_mem ?_
  intro i₁ _ i₂ _ hne t ht1 ht2
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at ht1 ht2
  rcases ht1 with ⟨j₁, k₁, h1⟩
  rcases ht2 with ⟨j₂, k₂, h2⟩
  split_ifs at h1 h2
  have heq := (Option.some.inj h1).trans (Option.some.inj h2).symm
  exact hne (single_injective (congrArg CPTerm.u heq))

theorem standardDecomp_allIndep {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    AllIndep (standardDecomp S) := by
  intro t ht
  rcases (mem_standardDecomp_iff S t).mp ht with ⟨i, j, k, hij, hjk, _, rfl⟩
  exact basis_triple_linearIndependent (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hjk)

theorem standardDecomp_sum {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (hS : IsAltTensor S) :
    listTripleWedgeSum (standardDecomp S) = S := by
  classical
  have hAltL := listTripleWedgeSum_isAltTensor (standardDecomp S)
  have hform : ∀ s ∈ standardDecomp S, ∃ x y z : Fin n, x < y ∧ y < z ∧
      s = ⟨Pi.single x 1, Pi.single y 1, Pi.single z 1⟩ := by
    intro s hs
    rcases (mem_standardDecomp_iff S s).mp hs with ⟨x, y, z, hxy, hyz, _, rfl⟩
    exact ⟨x, y, z, hxy, hyz, rfl⟩
  funext i j k
  by_cases hij : i = j
  · subst hij; rw [hAltL.diag12, hS.diag12]
  · by_cases hik : i = k
    · subst hik
      rw [hAltL.swap23, hAltL.diag12, hS.swap23, hS.diag12]
    · by_cases hjk : j = k
      · subst hjk
        rw [hAltL.swap12, hAltL.swap23, hAltL.diag12, hS.swap12, hS.swap23, hS.diag12]
      · obtain ⟨a, b, c, hab, hbc, hset⟩ := sort3_lt hij hik hjk
        have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
            Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
        rw [altTensor_eq_of_triple_set_eq hAltL hcard hset,
          altTensor_eq_of_triple_set_eq hS hcard hset,
          ordered_basis_list_eval (standardDecomp S) (standardDecomp_nodup S) hform hab hbc]
        have hmem_iff : (⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩ : CPTerm n) ∈
            standardDecomp S ↔ S a b c = 1 := by
          rw [mem_standardDecomp_iff]
          constructor
          · rintro ⟨x, y, z, _, _, hval, heq⟩
            have hx := single_injective (congrArg CPTerm.u heq)
            have hy := single_injective (congrArg CPTerm.v heq)
            have hz := single_injective (congrArg CPTerm.w heq)
            rwa [← hx, ← hy, ← hz] at hval
          · intro hval
            exact ⟨a, b, c, hab, hbc, hval, rfl⟩
        rcases zmod2_eq_zero_or_one (S a b c) with h0 | h1
        · rw [h0, ite_eq_right_iff.mpr fun hmem ↦
            absurd (h0 ▸ hmem_iff.mp hmem) zero_ne_one]
        · rw [h1, ite_eq_left_iff.mpr fun hnot ↦ absurd (hmem_iff.mpr h1) hnot]

/-! ### Congruence and Context Lemmas for `IndepFlipGraphConnected` -/

private lemma indepFlipGraph_trans {n : ℕ} {A B C : List (CPTerm n)}
    (h1 : IndepFlipGraphConnected A B) (h2 : IndepFlipGraphConnected B C) :
    IndepFlipGraphConnected A C :=
  Relation.EqvGen.trans _ _ _ h1 h2

private lemma flipGraphStep_append_right {n : ℕ} {L₁ L₂ : List (CPTerm n)} (rest : List (CPTerm n))
    (h : FlipGraphStep L₁ L₂) : FlipGraphStep (L₁ ++ rest) (L₂ ++ rest) := by
  rcases h with hf | hr | hp | hg
  · cases hf with
    | flip u₁ v₁ u₂ v₂ z r =>
      exact Or.inl (FlipStep.flip u₁ v₁ u₂ v₂ z (r ++ rest))
  · cases hr with
    | combine u v w₁ w₂ r =>
      exact Or.inr (Or.inl (ReductionStep.combine u v w₁ w₂ (r ++ rest)))
    | cancelDup t =>
      exact Or.inr (Or.inl (ReductionStep.cancelDup t (L₂ ++ rest)))
    | dropDep t ht =>
      exact Or.inr (Or.inl (ReductionStep.dropDep t ht (L₂ ++ rest)))
    | sge z sh rd r h1 h2 h3 h4 h5 =>
      simp only [List.append_assoc]
      exact Or.inr (Or.inl (ReductionStep.sge z sh rd (r ++ rest) h1 h2 h3 h4 h5))
  · cases hp with
    | plus t₁ t₂ r =>
      exact Or.inr (Or.inr (Or.inl (PlusStep.plus t₁ t₂ (r ++ rest))))
  · cases hg with
    | perm hperm =>
      exact Or.inr (Or.inr (Or.inr (GL3PermStep.perm (hperm.append_right rest))))
    | gl3 M hM t r =>
      exact Or.inr (Or.inr (Or.inr (GL3PermStep.gl3 M hM t (r ++ rest))))

private lemma indepFlipGraph_append_right {n : ℕ} {L₁ L₂ rest : List (CPTerm n)}
    (h : IndepFlipGraphConnected L₁ L₂) (hrest : AllIndep rest) :
    IndepFlipGraphConnected (L₁ ++ rest) (L₂ ++ rest) := by
  induction h with
  | rel _ _ hxy =>
    exact Relation.EqvGen.rel _ _
      ⟨flipGraphStep_append_right rest hxy.1,
        allIndep_append.mpr ⟨hxy.2.1, hrest⟩, allIndep_append.mpr ⟨hxy.2.2, hrest⟩⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma indepFlipGraph_perm {n : ℕ} {L₁ L₂ : List (CPTerm n)}
    (h : L₁.Perm L₂) (h1 : AllIndep L₁) :
    IndepFlipGraphConnected L₁ L₂ :=
  Relation.EqvGen.rel _ _ ⟨Or.inr (Or.inr (Or.inr (GL3PermStep.perm h))),
    h1, (allIndep_perm h).mp h1⟩

private lemma indepFlipGraph_append_left {n : ℕ} {pre L₁ L₂ : List (CPTerm n)}
    (hpre : AllIndep pre) (h1 : AllIndep L₁) (h2 : AllIndep L₂)
    (h : IndepFlipGraphConnected L₁ L₂) :
    IndepFlipGraphConnected (pre ++ L₁) (pre ++ L₂) :=
  indepFlipGraph_trans
    (indepFlipGraph_perm List.perm_append_comm (allIndep_append.mpr ⟨hpre, h1⟩))
    (indepFlipGraph_trans
      (indepFlipGraph_append_right h hpre)
      (indepFlipGraph_perm List.perm_append_comm (allIndep_append.mpr ⟨h2, hpre⟩)))

private lemma indepFlipGraph_append {n : ℕ} {A₁ A₂ B₁ B₂ : List (CPTerm n)}
    (hA : IndepFlipGraphConnected A₁ A₂) (hB : IndepFlipGraphConnected B₁ B₂)
    (hA2 : AllIndep A₂) (hB1 : AllIndep B₁) (hB2 : AllIndep B₂) :
    IndepFlipGraphConnected (A₁ ++ B₁) (A₂ ++ B₂) :=
  indepFlipGraph_trans
    (indepFlipGraph_append_right hA hB1)
    (indepFlipGraph_append_left hA2 hB1 hB2 hB)

private lemma indepFlipGraph_of_span_eq_single {n : ℕ} {u v w u' v' w' : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w])
    (h' : LinearIndependent (ZMod 2) ![u', v', w'])
    (hspan : Submodule.span (ZMod 2) {u, v, w} = Submodule.span (ZMod 2) {u', v', w'}) :
    IndepFlipGraphConnected [⟨u, v, w⟩] [⟨u', v', w'⟩] := by
  have hrange : Set.range ![u, v, w] = {u, v, w} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_succ]
    tauto
  have hrange' : Set.range ![u', v', w'] = {u', v', w'} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_succ]
    tauto
  let W := Submodule.span (ZMod 2) {u, v, w}
  let b : Module.Basis (Fin 3) (ZMod 2) W :=
    Module.Basis.span h |>.map (LinearEquiv.ofEq _ _ (by rw [hrange]))
  let b' : Module.Basis (Fin 3) (ZMod 2) W :=
    Module.Basis.span h' |>.map (LinearEquiv.ofEq _ _ (by rw [hrange', ← hspan]))
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun a c ↦ b.repr (b' a) c
  have hM_act : gl3Action M u v w = ⟨u', v', w'⟩ := by
    have hcoord : ∀ a : Fin 3,
        (b' a : Fin n → ZMod 2) = ∑ c : Fin 3, M a c • ![u, v, w] c := by
      intro a
      have hb'a := (b.sum_repr (b' a)).symm
      have hcoe := congrArg (fun z : W ↦ (z : Fin n → ZMod 2)) hb'a
      simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
      rw [hcoe]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [M, b, Module.Basis.span_apply]
    have h0 : (b' 0 : Fin n → ZMod 2) = u' := by simp [b', Module.Basis.span_apply]
    have h1 : (b' 1 : Fin n → ZMod 2) = v' := by simp [b', Module.Basis.span_apply]
    have h2 : (b' 2 : Fin n → ZMod 2) = w' := by simp [b', Module.Basis.span_apply]
    apply CPTerm.ext
    · funext i
      have := congrFun (h0.symm.trans (hcoord 0)) i
      simpa [gl3Action_u, Fin.sum_univ_three, add_assoc] using this.symm
    · funext i
      have := congrFun (h1.symm.trans (hcoord 1)) i
      simpa [gl3Action_v, Fin.sum_univ_three, add_assoc] using this.symm
    · funext i
      have := congrFun (h2.symm.trans (hcoord 2)) i
      simpa [gl3Action_w, Fin.sum_univ_three, add_assoc] using this.symm
  have hM_det : M.det = 1 := by
    have hM_eq : M = (b.toMatrix b')ᵀ := by
      ext a c; simp [M, Module.Basis.toMatrix_apply]
    have hinv : IsUnit M.det := by
      rw [hM_eq, Matrix.det_transpose]
      have hmul : (b.toMatrix b' * b'.toMatrix b).det = 1 := by
        rw [Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
      rw [Matrix.det_mul] at hmul
      exact isUnit_iff_exists_inv.mpr ⟨(b'.toMatrix b).det, hmul⟩
    rcases zmod2_eq_zero_or_one M.det with h0 | h1
    · exact absurd (h0 ▸ hinv) not_isUnit_zero
    · exact h1
  have hgl3 : GL3PermStep [⟨u, v, w⟩] [⟨u', v', w'⟩] := by
    simpa [hM_act] using GL3PermStep.gl3 M hM_det ⟨u, v, w⟩ []
  exact Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inr (Or.inr hgl3)),
      allIndep_cons.mpr ⟨h, allIndep_nil n⟩,
      allIndep_cons.mpr ⟨h', allIndep_nil n⟩⟩

private lemma indepFlipGraph_split_single {n : ℕ} {u v w w' : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w])
    (h1 : LinearIndependent (ZMod 2) ![u, v, w'])
    (h2 : LinearIndependent (ZMod 2) ![u, v, w + w']) :
    IndepFlipGraphConnected [⟨u, v, w⟩] [⟨u, v, w'⟩, ⟨u, v, w + w'⟩] := by
  have hred := splitStep_implies_reductionStep_symm (SplitStep.split u v w w' [])
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inl hred),
      allIndep_cons.mpr ⟨h1, allIndep_cons.mpr ⟨h2, allIndep_nil n⟩⟩,
      allIndep_cons.mpr ⟨h, allIndep_nil n⟩⟩)

/-! ### 3-Stage Splitting to Standard Basis (Strictly Preserving `AllIndep`) -/

private lemma linearIndependent_pair_of_triple {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) :
    LinearIndependent (ZMod 2) ![u, v] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro r hr
  have h3 := h ![r 0, r 1, 0] (by
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_two] at hr
    simpa using hr)
  intro i; fin_cases i
  · exact h3 0
  · exact h3 1

private lemma linearIndependent_triple_iff_notMem_span2 {n : ℕ} {u v w : Fin n → ZMod 2}
    (huv : LinearIndependent (ZMod 2) ![u, v]) :
    LinearIndependent (ZMod 2) ![u, v, w] ↔ w ∉ Submodule.span (ZMod 2) {u, v} := by
  have hrange2 : Set.range ![u, v] = {u, v} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  rw [← hrange2, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro h ⟨c, hc⟩
    have h0 : c 0 • u + c 1 • v + (1 : ZMod 2) • w = 0 := by
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      rw [hc, one_smul]
      funext i; simp [zmod2_add_self]
    have hcoeff := Fintype.linearIndependent_iff.mp h ![c 0, c 1, 1] (by
      rw [Fin.sum_univ_three]; simpa using h0) 2
    exact one_ne_zero hcoeff
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro r hr
    rw [Fin.sum_univ_three] at hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hr
    rcases zmod2_eq_zero_or_one (r 2) with hr2 | hr2
    · simp only [hr2, zero_smul, add_zero] at hr
      have hab := Fintype.linearIndependent_iff.mp huv ![r 0, r 1] (by
        rw [Fin.sum_univ_two]; simpa using hr)
      intro i; fin_cases i
      · exact hab 0
      · exact hab 1
      · exact hr2
    · exfalso
      apply hnot
      refine ⟨![r 0, r 1], ?_⟩
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hr2, one_smul] at hr
      funext i
      have hi := congrFun hr i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination hi - (w i) * h2

private lemma span_replace_third_of_mem_span2 {n : ℕ} {u v w x : Fin n → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) {u, v}) :
    Submodule.span (ZMod 2) {u, v, w} = Submodule.span (ZMod 2) {u, v, w + x} := by
  have hle_uv : ∀ z, Submodule.span (ZMod 2) {u, v} ≤ Submodule.span (ZMod 2) {u, v, z} :=
    fun z ↦ Submodule.span_mono (by rintro a (rfl | rfl) <;> simp)
  apply le_antisymm
  · rw [Submodule.span_le]
    intro a ha
    rcases ha with h | h | h
    · rw [h]; exact Submodule.subset_span (by simp)
    · rw [h]; exact Submodule.subset_span (by simp)
    · rw [h]
      have hw : (w + x) + x = w := by
        funext i; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination (x i) * h2
      have hmem : (w + x) + x ∈ Submodule.span (ZMod 2) {u, v, w + x} :=
        Submodule.add_mem _ (Submodule.subset_span (by simp)) (hle_uv (w + x) hx)
      rwa [hw] at hmem
  · rw [Submodule.span_le]
    intro a ha
    rcases ha with h | h | h
    · rw [h]; exact Submodule.subset_span (by simp)
    · rw [h]; exact Submodule.subset_span (by simp)
    · rw [h]; exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (hle_uv w hx)

private def vecWeight {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w i = 1).card

private lemma vecWeight_add_single_lt {n : ℕ} {w : Fin n → ZMod 2} {k : Fin n}
    (hk : w k = 1) : vecWeight (w + Pi.single k 1) < vecWeight w := by
  have hsub : (Finset.univ.filter fun i : Fin n ↦
        (w + Pi.single k 1 : Fin n → ZMod 2) i = 1) =
      (Finset.univ.filter fun i : Fin n ↦ w i = 1).erase k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]
  simp only [vecWeight]
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)]
  have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ w i = 1).card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  omega

private lemma eq_single_of_vecWeight_eq_one {n : ℕ} {w : Fin n → ZMod 2}
    (h1 : vecWeight w = 1) : ∃ k : Fin n, w = Pi.single k 1 := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
  refine ⟨k, ?_⟩
  funext i
  by_cases hik : i = k
  · subst hik
    have : i ∈ Finset.univ.filter fun j : Fin n ↦ w j = 1 := by rw [hk]; simp
    simpa using (Finset.mem_filter.mp this).2
  · rw [Pi.single_eq_of_ne hik]
    rcases zmod2_eq_zero_or_one (w i) with h0 | h1'
    · exact h0
    · exfalso
      have : i ∈ ({k} : Finset (Fin n)) := by
        rw [← hk]; exact Finset.mem_filter.mpr ⟨by simp, h1'⟩
      exact hik (Finset.mem_singleton.mp this)

private lemma vecWeight_pos_of_ne_zero {n : ℕ} {w : Fin n → ZMod 2} (hw : w ≠ 0) :
    0 < vecWeight w := by
  by_contra h0
  rw [vecWeight] at h0
  have hempty : (Finset.univ.filter fun i : Fin n ↦ w i = 1) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  apply hw
  funext i
  rcases zmod2_eq_zero_or_one (w i) with h | h
  · exact h
  · exfalso
    have : i ∈ (∅ : Finset (Fin n)) := by
      rw [← hempty]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    simp at this

/-- Stage 1 (third factor): any linearly independent triple `(u, v, w)` connects inside the
non-degenerate flip graph to a list of linearly independent triples `(u, v, e_k)`
(`main.tex:898`). -/
private lemma indep_split_third {n : ℕ} (u v w : Fin n → ZMod 2)
    (h : LinearIndependent (ZMod 2) ![u, v, w]) :
    ∃ L : List (CPTerm n),
      AllIndep L ∧ IndepFlipGraphConnected [⟨u, v, w⟩] L ∧
      ∀ t ∈ L, t.u = u ∧ t.v = v ∧ ∃ k : Fin n, t.w = Pi.single k 1 := by
  suffices hstrong : ∀ m : ℕ, ∀ w : Fin n → ZMod 2, vecWeight w ≤ m →
      LinearIndependent (ZMod 2) ![u, v, w] →
      ∃ L : List (CPTerm n),
        AllIndep L ∧ IndepFlipGraphConnected [⟨u, v, w⟩] L ∧
        ∀ t ∈ L, t.u = u ∧ t.v = v ∧ ∃ k : Fin n, t.w = Pi.single k 1 from
    hstrong (vecWeight w) w le_rfl h
  intro m
  induction m with
  | zero =>
    intro w hm hli
    have hw0 : w ≠ 0 := by
      intro h0
      have := (tripleWedge_eq_zero_iff_not_linearIndependent u v w).mp
        (by rw [h0, tripleWedge_swap13, tripleWedge_zero_left])
      exact this hli
    have hpos := vecWeight_pos_of_ne_zero hw0
    omega
  | succ m ih =>
    intro w hm hli
    have huv : LinearIndependent (ZMod 2) ![u, v] := linearIndependent_pair_of_triple hli
    have hw_not : w ∉ Submodule.span (ZMod 2) {u, v} :=
      (linearIndependent_triple_iff_notMem_span2 huv).mp hli
    by_cases h1 : vecWeight w ≤ 1
    · have hw0 : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ Submodule.zero_mem _)
      have hpos := vecWeight_pos_of_ne_zero hw0
      have hw1 : vecWeight w = 1 := by omega
      obtain ⟨k, rfl⟩ := eq_single_of_vecWeight_eq_one hw1
      exact ⟨[⟨u, v, Pi.single k 1⟩], allIndep_cons.mpr ⟨hli, allIndep_nil n⟩,
        Relation.EqvGen.refl _, fun t ht ↦ by
          rcases List.mem_singleton.mp ht with rfl; exact ⟨rfl, rfl, k, rfl⟩⟩
    · have hpos : 0 < vecWeight w := by omega
      obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hpos
      have hk : w k = 1 := (Finset.mem_filter.mp hk_mem).2
      have hlt : vecWeight (w + Pi.single k 1) < vecWeight w := vecWeight_add_single_lt hk
      by_cases hek : (Pi.single k 1 : Fin n → ZMod 2) ∈ Submodule.span (ZMod 2) {u, v}
      · have hspan := span_replace_third_of_mem_span2 (w := w) hek
        have hli' : LinearIndependent (ZMod 2) ![u, v, w + Pi.single k 1] := by
          rw [linearIndependent_triple_iff_notMem_span2 huv]
          intro hmem
          apply hw_not
          have hw_eq : w = (w + Pi.single k 1) + Pi.single k 1 := by
            funext i; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl
            linear_combination -((Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) i) * h2
          rw [hw_eq]
          exact Submodule.add_mem _ hmem hek
        obtain ⟨L, hLind, hLconn, hLform⟩ := ih (w + Pi.single k 1) (by omega) hli'
        exact ⟨L, hLind,
          indepFlipGraph_trans (indepFlipGraph_of_span_eq_single hli hli' hspan) hLconn,
          hLform⟩
      · have hli_ek : LinearIndependent (ZMod 2) ![u, v, Pi.single k 1] :=
          (linearIndependent_triple_iff_notMem_span2 huv).mpr hek
        by_cases hrem : (w + Pi.single k 1) ∈ Submodule.span (ZMod 2) {u, v}
        · have hspan : Submodule.span (ZMod 2) {u, v, w} =
              Submodule.span (ZMod 2) {u, v, Pi.single k 1} := by
            have h1' := span_replace_third_of_mem_span2 (w := w) hrem
            have heq : w + (w + Pi.single k 1) = Pi.single k 1 := by
              funext i; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl
              linear_combination (w i) * h2
            rwa [heq] at h1'
          exact ⟨[⟨u, v, Pi.single k 1⟩], allIndep_cons.mpr ⟨hli_ek, allIndep_nil n⟩,
            indepFlipGraph_of_span_eq_single hli hli_ek hspan,
            fun t ht ↦ by rcases List.mem_singleton.mp ht with rfl; exact ⟨rfl, rfl, k, rfl⟩⟩
        · have hli_rem : LinearIndependent (ZMod 2) ![u, v, w + Pi.single k 1] :=
            (linearIndependent_triple_iff_notMem_span2 huv).mpr hrem
          obtain ⟨L, hLind, hLconn, hLform⟩ := ih (w + Pi.single k 1) (by omega) hli_rem
          have hsplit := indepFlipGraph_split_single hli hli_ek hli_rem
          have hstep : IndepFlipGraphConnected
              ([⟨u, v, Pi.single k 1⟩] ++ [⟨u, v, w + Pi.single k 1⟩])
              ([⟨u, v, Pi.single k 1⟩] ++ L) :=
            indepFlipGraph_append_left (allIndep_cons.mpr ⟨hli_ek, allIndep_nil n⟩)
              (allIndep_cons.mpr ⟨hli_rem, allIndep_nil n⟩) hLind hLconn
          refine ⟨⟨u, v, Pi.single k 1⟩ :: L, allIndep_cons.mpr ⟨hli_ek, hLind⟩,
            indepFlipGraph_trans hsplit hstep, ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨rfl, rfl, k, rfl⟩
          · exact hLform t ht

private lemma li_swap23 {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) :
    LinearIndependent (ZMod 2) ![u, w, v] := by
  have hsw := h.comp (Equiv.swap (1 : Fin 3) 2) (Equiv.swap _ _).injective
  have hfun : (![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2) = ![u, w, v] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at hsw

private lemma li_swap13 {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) :
    LinearIndependent (ZMod 2) ![w, v, u] := by
  have hsw := h.comp (Equiv.swap (0 : Fin 3) 2) (Equiv.swap _ _).injective
  have hfun : (![u, v, w] ∘ Equiv.swap (0 : Fin 3) 2) = ![w, v, u] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at hsw

private lemma indepFlipGraph_liftList {n : ℕ} (P : CPTerm n → Prop) (L : List (CPTerm n))
    (hL : AllIndep L)
    (hstep : ∀ a ∈ L, ∃ L' : List (CPTerm n), AllIndep L' ∧
      IndepFlipGraphConnected [a] L' ∧ ∀ b ∈ L', P b) :
    ∃ L' : List (CPTerm n), AllIndep L' ∧ IndepFlipGraphConnected L L' ∧ ∀ b ∈ L', P b := by
  induction L with
  | nil =>
    exact ⟨[], allIndep_nil n, Relation.EqvGen.refl _, fun _ h ↦ by simp at h⟩
  | cons a as ih =>
    rcases allIndep_cons.mp hL with ⟨ha, has⟩
    obtain ⟨La, hLa_ind, hLa_conn, hLa_P⟩ := hstep a (by simp)
    obtain ⟨Las, hLas_ind, hLas_conn, hLas_P⟩ := ih has (fun x hx ↦ hstep x (by simp [hx]))
    refine ⟨La ++ Las, allIndep_append.mpr ⟨hLa_ind, hLas_ind⟩,
      indepFlipGraph_append (A₁ := [a]) (B₁ := as) hLa_conn hLas_conn hLa_ind has hLas_ind, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hLa_P b hb
    · exact hLas_P b hb

private lemma indep_split_to_basis_single {n : ℕ} (t : CPTerm n)
    (ht : LinearIndependent (ZMod 2) ![t.u, t.v, t.w]) :
    ∃ L : List (CPTerm n),
      AllIndep L ∧ IndepFlipGraphConnected [t] L ∧
      ∀ s ∈ L, ∃ i j k : Fin n, i < j ∧ j < k ∧
        s = ⟨Pi.single i 1, Pi.single j 1, Pi.single k 1⟩ := by
  -- Stage 1: split 3rd factor to `e_k`.
  obtain ⟨L1, hL1_ind, hL1_conn, hL1_form⟩ := indep_split_third t.u t.v t.w ht
  -- Stage 2: split 2nd factor to `e_j` while keeping 3rd factor `e_k`.
  let P2 : CPTerm n → Prop := fun q ↦ ∃ j k : Fin n, q.v = Pi.single j 1 ∧ q.w = Pi.single k 1
  obtain ⟨L2, hL2_ind, hL2_conn, hL2_form⟩ := indepFlipGraph_liftList P2 L1 hL1_ind (fun s hs ↦ by
    rcases hL1_form s hs with ⟨_, _, k, hsw⟩
    have hs_li := hL1_ind s hs
    have hswap1 : IndepFlipGraphConnected [s] [⟨s.u, s.w, s.v⟩] :=
      indepFlipGraph_of_span_eq_single hs_li (li_swap23 hs_li)
        (by congr 1; ext x; simp [or_comm])
    obtain ⟨M, hM_ind, hM_conn, hM_form⟩ := indep_split_third s.u s.w s.v (li_swap23 hs_li)
    obtain ⟨M', hM'_ind, hM'_conn, hM'_form⟩ := indepFlipGraph_liftList P2 M hM_ind (fun r hr ↦ by
      rcases hM_form r hr with ⟨_, hrw, j, hrj⟩
      have hr_li := hM_ind r hr
      refine ⟨[⟨r.u, r.w, r.v⟩], allIndep_cons.mpr ⟨li_swap23 hr_li, allIndep_nil n⟩,
        indepFlipGraph_of_span_eq_single hr_li (li_swap23 hr_li)
          (by congr 1; ext x; simp [or_comm]), ?_⟩
      intro q hq
      rcases List.mem_singleton.mp hq with rfl
      exact ⟨j, k, hrj, hrw.trans hsw⟩)
    exact ⟨M', hM'_ind,
      indepFlipGraph_trans hswap1 (indepFlipGraph_trans hM_conn hM'_conn), hM'_form⟩)
  -- Stage 3: split 1st factor to `e_i` while keeping 2nd & 3rd factors `e_j, e_k`.
  let P3 : CPTerm n → Prop := fun q ↦
    ∃ i j k : Fin n, q.u = Pi.single i 1 ∧ q.v = Pi.single j 1 ∧ q.w = Pi.single k 1
  obtain ⟨L3, hL3_ind, hL3_conn, hL3_form⟩ := indepFlipGraph_liftList P3 L2 hL2_ind (fun s hs ↦ by
    rcases hL2_form s hs with ⟨j, k, hsv, hsw⟩
    have hs_li := hL2_ind s hs
    have hswap1 : IndepFlipGraphConnected [s] [⟨s.w, s.v, s.u⟩] :=
      indepFlipGraph_of_span_eq_single hs_li (li_swap13 hs_li)
        (by congr 1; ext x; simp [or_comm, or_left_comm])
    obtain ⟨M, hM_ind, hM_conn, hM_form⟩ := indep_split_third s.w s.v s.u (li_swap13 hs_li)
    obtain ⟨M', hM'_ind, hM'_conn, hM'_form⟩ := indepFlipGraph_liftList P3 M hM_ind (fun r hr ↦ by
      rcases hM_form r hr with ⟨hrw, hrv, i, hri⟩
      have hr_li := hM_ind r hr
      refine ⟨[⟨r.w, r.v, r.u⟩], allIndep_cons.mpr ⟨li_swap13 hr_li, allIndep_nil n⟩,
        indepFlipGraph_of_span_eq_single hr_li (li_swap13 hr_li)
          (by congr 1; ext x; simp [or_comm, or_left_comm]), ?_⟩
      intro q hq
      rcases List.mem_singleton.mp hq with rfl
      exact ⟨i, j, k, hri, hrv.trans hsv, hrw.trans hsw⟩)
    exact ⟨M', hM'_ind,
      indepFlipGraph_trans hswap1 (indepFlipGraph_trans hM_conn hM'_conn), hM'_form⟩)
  -- Stage 4: sort each basis triple `(e_i, e_j, e_k)` into `a < b < c` via `GL(3, 2)`.
  let P4 : CPTerm n → Prop := fun q ↦
    ∃ a b c : Fin n, a < b ∧ b < c ∧ q = ⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩
  obtain ⟨L4, hL4_ind, hL4_conn, hL4_form⟩ := indepFlipGraph_liftList P4 L3 hL3_ind (fun s hs ↦ by
    rcases hL3_form s hs with ⟨i, j, k, hsu, hsv, hsw⟩
    have hs_li := hL3_ind s hs
    have hne : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      have hnz : tripleWedge s.u s.v s.w ≠ 0 :=
        fun h0 ↦ (tripleWedge_eq_zero_iff_not_linearIndependent s.u s.v s.w).mp h0 hs_li
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact hnz (by rw [hsu, hsv, tripleWedge_self_left])
      · rintro rfl; exact hnz (by rw [hsu, hsw, tripleWedge_self_outer])
      · rintro rfl; exact hnz (by rw [hsv, hsw, tripleWedge_self_right])
    obtain ⟨a, b, c, hab, hbc, hset_abc⟩ := sort3_lt hne.1 hne.2.1 hne.2.2
    have hset_vec : ({s.u, s.v, s.w} : Set (Fin n → ZMod 2)) =
        {Pi.single a 1, Pi.single b 1, Pi.single c 1} := by
      rw [hsu, hsv, hsw]
      have hfin : (({i, j, k} : Finset (Fin n)).image
          (fun x : Fin n ↦ (Pi.single x 1 : Fin n → ZMod 2))) =
          (({a, b, c} : Finset (Fin n)).image
            (fun x : Fin n ↦ (Pi.single x 1 : Fin n → ZMod 2))) :=
        congrArg _ hset_abc
      have hcoe := congrArg (fun q : Finset (Fin n → ZMod 2) ↦ (q : Set (Fin n → ZMod 2))) hfin
      simpa using hcoe
    have hli_abc : LinearIndependent (ZMod 2)
        ![(Pi.single a 1 : Fin n → ZMod 2), Pi.single b 1, Pi.single c 1] :=
      basis_triple_linearIndependent (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)) (ne_of_lt hbc)
    refine ⟨[⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩],
      allIndep_cons.mpr ⟨hli_abc, allIndep_nil n⟩,
      indepFlipGraph_of_span_eq_single hs_li hli_abc (by rw [hset_vec]), ?_⟩
    intro q hq
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨a, b, c, hab, hbc, rfl⟩)
  exact ⟨L4, hL4_ind,
    indepFlipGraph_trans hL1_conn
      (indepFlipGraph_trans hL2_conn (indepFlipGraph_trans hL3_conn hL4_conn)),
    hL4_form⟩

private lemma indep_split_to_basis_list {n : ℕ} (L : List (CPTerm n)) (hL : AllIndep L) :
    ∃ L₁ : List (CPTerm n),
      AllIndep L₁ ∧ IndepFlipGraphConnected L L₁ ∧
      ∀ s ∈ L₁, ∃ a b c : Fin n, a < b ∧ b < c ∧
        s = ⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩ :=
  indepFlipGraph_liftList
    (fun s ↦ ∃ a b c : Fin n, a < b ∧ b < c ∧ s = ⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩)
    L hL (fun t ht ↦ indep_split_to_basis_single t (hL t ht))

/-- Deduplicate any `AllIndep` list by permuting identical terms to the front and canceling pairs
over `𝔽₂` (`main.tex:903`). -/
private lemma indep_cancel_dups {n : ℕ} (L : List (CPTerm n)) (hL : AllIndep L) :
    ∃ L' : List (CPTerm n),
      L'.Nodup ∧ AllIndep L' ∧ IndepFlipGraphConnected L L' ∧ (∀ x ∈ L', x ∈ L) := by
  suffices hstrong : ∀ m : ℕ, ∀ L : List (CPTerm n), L.length ≤ m → AllIndep L →
      ∃ L' : List (CPTerm n),
        L'.Nodup ∧ AllIndep L' ∧ IndepFlipGraphConnected L L' ∧ (∀ x ∈ L', x ∈ L) from
    hstrong L.length L le_rfl hL
  intro m
  induction m with
  | zero =>
    intro L hm hL
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], List.nodup_nil, allIndep_nil n, Relation.EqvGen.refl _, fun _ h ↦ h⟩
  | succ m ih =>
    intro L hm hL
    cases L with
    | nil =>
      exact ⟨[], List.nodup_nil, allIndep_nil n, Relation.EqvGen.refl _, fun _ h ↦ h⟩
    | cons t ts =>
      rcases allIndep_cons.mp hL with ⟨ht, hts⟩
      by_cases hmem : t ∈ ts
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
        have hperm : (t :: (l₁ ++ t :: l₂)).Perm (t :: t :: (l₁ ++ l₂)) := by
          have hp : (l₁ ++ t :: l₂).Perm (t :: (l₁ ++ l₂)) := List.perm_middle
          exact hp.cons t
        have hrest_ind : AllIndep (l₁ ++ l₂) := by
          have h12 := allIndep_append.mp hts
          exact allIndep_append.mpr ⟨h12.1, (allIndep_cons.mp h12.2).2⟩
        have hstep1 : IndepFlipGraphConnected (t :: (l₁ ++ t :: l₂)) (t :: t :: (l₁ ++ l₂)) :=
          indepFlipGraph_perm hperm hL
        have hstep2 : IndepFlipGraphConnected (t :: t :: (l₁ ++ l₂)) (l₁ ++ l₂) :=
          Relation.EqvGen.rel _ _
            ⟨Or.inr (Or.inl (ReductionStep.cancelDup t (l₁ ++ l₂))),
              allIndep_cons.mpr ⟨ht, allIndep_cons.mpr ⟨ht, hrest_ind⟩⟩, hrest_ind⟩
        have hlen : (l₁ ++ l₂).length ≤ m := by simp at hm ⊢; omega
        obtain ⟨L', hnod, hL'ind, hL'conn, hL'sub⟩ := ih (l₁ ++ l₂) hlen hrest_ind
        refine ⟨L', hnod, hL'ind,
          indepFlipGraph_trans hstep1 (indepFlipGraph_trans hstep2 hL'conn), ?_⟩
        intro x hx
        have := hL'sub x hx
        rcases List.mem_append.mp this with h1 | h2
        · exact List.mem_cons_of_mem t (List.mem_append_left _ h1)
        · exact List.mem_cons_of_mem t (List.mem_append_right _ (List.mem_cons_of_mem t h2))
      · obtain ⟨ts', hnod, hts'ind, hts'conn, hts'sub⟩ := ih ts (by simp at hm; omega) hts
        refine ⟨t :: ts', List.nodup_cons.mpr ⟨fun h ↦ hmem (hts'sub t h), hnod⟩,
          allIndep_cons.mpr ⟨ht, hts'ind⟩,
          indepFlipGraph_append_left (pre := [t]) (allIndep_cons.mpr ⟨ht, allIndep_nil n⟩)
            hts hts'ind hts'conn, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem t (hts'sub x hx)

/-! ### Main Connectivity Theorems (`main.tex` App. A) -/

/-- Every linearly independent (`AllIndep`) CP decomposition of an alternating 3-tensor `S`
connects to `standardDecomp S` in the undirected flip graph while staying strictly within
`AllIndep` decompositions (`main.tex` App. A). -/
theorem indepFlipGraph_connected_to_standard {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (_hS : IsAltTensor S)
    (L : List (CPTerm n)) (hsum : listTripleWedgeSum L = S) (hL : AllIndep L) :
    IndepFlipGraphConnected L (standardDecomp S) := by
  classical
  obtain ⟨L₁, hL1_ind, hL1_conn, hL1_form⟩ := indep_split_to_basis_list L hL
  obtain ⟨L₂, hL2_nodup, hL2_ind, hL2_conn, hL2_sub⟩ := indep_cancel_dups L₁ hL1_ind
  have hL2_form : ∀ s ∈ L₂, ∃ a b c : Fin n, a < b ∧ b < c ∧
      s = ⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩ :=
    fun s hs ↦ hL1_form s (hL2_sub s hs)
  have hL2_sum : listTripleWedgeSum L₂ = S := by
    have h1 := flipGraphConnected_preserves_sum
      (indepFlipGraphConnected_implies_flipGraphConnected hL1_conn)
    have h2 := flipGraphConnected_preserves_sum
      (indepFlipGraphConnected_implies_flipGraphConnected hL2_conn)
    rw [h2, h1, hsum]
  have hperm : L₂.Perm (standardDecomp S) := by
    refine (List.perm_ext_iff_of_nodup hL2_nodup (standardDecomp_nodup S)).mpr fun t ↦ ?_
    have hEval : ∀ (a b c : Fin n), a < b → b < c →
        S a b c = if (⟨Pi.single a 1, Pi.single b 1, Pi.single c 1⟩ : CPTerm n) ∈ L₂
          then 1 else 0 := by
      intro a b c hab hbc
      rw [← hL2_sum]
      exact ordered_basis_list_eval L₂ hL2_nodup hL2_form hab hbc
    rw [mem_standardDecomp_iff]
    constructor
    · intro ht
      rcases hL2_form t ht with ⟨a, b, c, hab, hbc, rfl⟩
      refine ⟨a, b, c, hab, hbc, ?_, rfl⟩
      rw [hEval a b c hab hbc, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · rintro ⟨a, b, c, hab, hbc, hval, rfl⟩
      by_contra hnot
      have h0 := hEval a b c hab hbc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h0
      rw [h0] at hval
      exact zero_ne_one hval
  exact indepFlipGraph_trans hL1_conn
    (indepFlipGraph_trans hL2_conn (indepFlipGraph_perm hperm hL2_ind))

/-- **Flip Graph Connectivity (Strictly Non-Degenerate)** (`main.tex` App. A): any two
linearly independent (`AllIndep`) CP decompositions of the same alternating 3-tensor `S` are
connected in the undirected flip graph while preserving `AllIndep` at every intermediate step. -/
theorem indepFlipGraph_connected {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (hS : IsAltTensor S)
    {L₁ L₂ : List (CPTerm n)}
    (h1 : listTripleWedgeSum L₁ = S) (h2 : listTripleWedgeSum L₂ = S)
    (hi1 : AllIndep L₁) (hi2 : AllIndep L₂) :
    IndepFlipGraphConnected L₁ L₂ :=
  indepFlipGraph_trans
    (indepFlipGraph_connected_to_standard hS L₁ h1 hi1)
    (Relation.EqvGen.symm _ _ (indepFlipGraph_connected_to_standard hS L₂ h2 hi2))

/-- Drop all linearly dependent terms from an arbitrary CP decomposition list using
`ReductionStep.dropDep` and permutations. -/
private lemma flipGraph_drop_dependent {n : ℕ} (L : List (CPTerm n)) :
    ∃ L' : List (CPTerm n), AllIndep L' ∧ FlipGraphConnected L L' := by
  induction L with
  | nil => exact ⟨[], allIndep_nil n, Relation.EqvGen.refl _⟩
  | cons t ts ih =>
    obtain ⟨ts', hts'_ind, hts'_conn⟩ := ih
    have lift_cons : ∀ {A B : List (CPTerm n)},
        FlipGraphConnected A B → FlipGraphConnected (t :: A) (t :: B) := by
      intro A B h
      induction h with
      | rel x y hxy =>
        have hp1 : FlipGraphConnected (t :: x) (x ++ [t]) :=
          Relation.EqvGen.rel _ _
            (Or.inr (Or.inr (Or.inr (GL3PermStep.perm (List.perm_append_singleton t x).symm))))
        have hmid : FlipGraphConnected (x ++ [t]) (y ++ [t]) :=
          Relation.EqvGen.rel _ _ (flipGraphStep_append_right [t] hxy)
        have hp2 : FlipGraphConnected (y ++ [t]) (t :: y) :=
          Relation.EqvGen.rel _ _
            (Or.inr (Or.inr (Or.inr (GL3PermStep.perm (List.perm_append_singleton t y)))))
        exact Relation.EqvGen.trans _ _ _ hp1 (Relation.EqvGen.trans _ _ _ hmid hp2)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    by_cases ht : LinearIndependent (ZMod 2) ![t.u, t.v, t.w]
    · exact ⟨t :: ts', allIndep_cons.mpr ⟨ht, hts'_ind⟩, lift_cons hts'_conn⟩
    · have hdrop : FlipGraphConnected (t :: ts) ts :=
        Relation.EqvGen.rel _ _ (Or.inr (Or.inl (ReductionStep.dropDep t ht ts)))
      exact ⟨ts', hts'_ind, Relation.EqvGen.trans _ _ _ hdrop hts'_conn⟩

/-- **Flip Graph Connectivity (General)** (`main.tex` App. A): any two CP decompositions of the
same alternating 3-tensor `S` are connected in the undirected flip graph. -/
theorem flipGraph_connected {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (hS : IsAltTensor S)
    {L₁ L₂ : List (CPTerm n)}
    (h1 : listTripleWedgeSum L₁ = S) (h2 : listTripleWedgeSum L₂ = S) :
    FlipGraphConnected L₁ L₂ := by
  obtain ⟨L₁', hi1, hc1⟩ := flipGraph_drop_dependent L₁
  obtain ⟨L₂', hi2, hc2⟩ := flipGraph_drop_dependent L₂
  have hs1 : listTripleWedgeSum L₁' = S := (flipGraphConnected_preserves_sum hc1).trans h1
  have hs2 : listTripleWedgeSum L₂' = S := (flipGraphConnected_preserves_sum hc2).trans h2
  have hmid := indepFlipGraphConnected_implies_flipGraphConnected
    (indepFlipGraph_connected hS hs1 hs2 hi1 hi2)
  exact Relation.EqvGen.trans _ _ _ hc1
    (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ hc2))

end Papers.arxiv_2602_15285
