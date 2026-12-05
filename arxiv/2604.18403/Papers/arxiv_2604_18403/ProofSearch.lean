module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.Calculus
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Nat.Pairing

/-!
# Fair Deterministic Proof Search and Unprovable Branch Extraction

Fair bottom-up proof-search transition `stepChildren` for `NQ°.K(C)` (`app-proofs.tex:32-109`),
backward soundness `stepChildren_sound`, infinite unprovable branch `unprovableBranch`,
monotonicity, and saturation lemmas for all 14 non-`ax` rule families.

## Main declarations

- `Papers.arxiv_2604_18403.SearchTask`, `stepChildren`, `stepChildren_sound`,
  `stepChildren_wellNamed`, `unprovableBranch`, `unprovableBranch_zero`, `unprovableBranch_spec`.
- `Papers.arxiv_2604_18403.HasTermAt`, `HasFormAt`, `branch_not_ax`, `branch_names_mono`,
  `branch_edges_mono`, `branch_hasTerm_mono`, `branch_hasForm_mono`, and `branch_*_sat`.

## Source correspondence & errata

`app-proofs.tex:32-109` (`\prove` and branch $\branch$). Source discrepancies: none.
-/

namespace Papers.arxiv_2604_18403
universe u₁ u₂ u₃ u₄

section BranchHelpers
variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private noncomputable def eraseFirst {α : Type*} (a : α) : List α → List α
  | [] => [] | x :: xs => by classical exact if x = a then xs else x :: eraseFirst a xs

private theorem perm_cons_eraseFirst {α : Type*} {a : α} :
    ∀ {l : List α}, a ∈ l → (a :: eraseFirst a l).Perm l
  | [], h => by simp at h
  | x :: _, h => by
    classical rw [eraseFirst]; by_cases hxa : x = a
    · subst hxa; simp
    · simp only [hxa, ↓reduceIte]; exact (List.Perm.swap x a _).trans
        ((perm_cons_eraseFirst ((List.mem_cons.mp h).resolve_left (Ne.symm hxa))).cons x)

private theorem mem_eraseFirst_of_ne {α : Type*} {a b : α} (hne : b ≠ a) :
    ∀ {l : List α}, b ∈ l → b ∈ eraseFirst a l
  | [], h => by simp at h
  | x :: _, h => by
    classical rw [eraseFirst]; by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]; exact (List.mem_cons.mp h).resolve_left (hxa ▸ hne)
    · simp only [hxa, ↓reduceIte, List.mem_cons]
      exact (List.mem_cons.mp h).elim Or.inl fun hx ↦ Or.inr (mem_eraseFirst_of_ne hne hx)

private theorem nodeEqv_setForms_addForm [DecidableEq Name] {w : Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
        {cs : List (NestedSequent Name Var Con Rel)},
      G.findNode? w = some (sg, fs, cs) → ∀ {ξ : Formula Var Con Rel 0}, ξ ∈ fs →
      NodeEqv G ((G.setForms w (eraseFirst ξ fs)).addForm w ξ)
  | .node u sg₀ fs₀ cs₀, hwn, sg, fs, cs, hfind, ξ, hξ => by
    by_cases huw : u = w
    · subst huw; simp only [NestedSequent.findNode?_node_self, Option.some.injEq,
        Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [NestedSequent.setForms_def, NestedSequent.mapLocal_node_self,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_self]
      exact NodeEqv.node u .rfl (perm_cons_eraseFirst hξ).symm
        (List.forall₂_same.mpr fun _ _ ↦ NodeEqv.refl _) .rfl
    · rw [NestedSequent.findNode?_node_ne huw] at hfind
      rw [NestedSequent.setForms_def, NestedSequent.mapLocal_node_ne huw,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne huw, List.map_map]
      refine NodeEqv.node u .rfl .rfl ?_ .rfl
      rw [List.forall₂_map_right_iff, List.forall₂_same]; intro H hH
      dsimp only [Function.comp_apply]; by_cases hwH : w ∈ H.names
      · obtain ⟨⟨sg', fs', _⟩, hp⟩ :=
          Option.isSome_iff_exists.mp ((H.findNode?_isSome_iff_mem_names w).mpr hwH)
        have hvH : (w, sg', fs') ∈ (NestedSequent.node u sg₀ fs₀ cs₀).vertices := by
          rw [NestedSequent.mem_vertices_node]; exact Or.inr ⟨H, hH, H.findNode?_mem_vertices hp⟩
        have hvG : (w, sg, fs) ∈ (NestedSequent.node u sg₀ fs₀ cs₀).vertices :=
          NestedSequent.findNode?_mem_vertices (cs := cs)
            (by rw [NestedSequent.findNode?_node_ne huw]; exact hfind)
        obtain ⟨_, rfl⟩ := hwn.vertices_inj hvH hvG
        rw [← NestedSequent.setForms_def, ← NestedSequent.addForm_def]
        exact nodeEqv_setForms_addForm (hwn.children H hH) hp hξ
      · rw [NestedSequent.mapLocal_eq_self_of_notMem _ hwH,
          NestedSequent.mapLocal_eq_self_of_notMem _ hwH]; exact NodeEqv.refl H

public section
/-- Component signature membership: term `t` occurs in the signature of node `w` in `G`. -/
def HasTermAt (G : NestedSequent Name Var Con Rel) (w : Name) (t : Term Var Con) : Prop :=
  ∃ sg fs, (w, sg, fs) ∈ G.vertices ∧ t ∈ sg
/-- Component formula membership: formula `φ` occurs in component `w` of `G`. -/
def HasFormAt (G : NestedSequent Name Var Con Rel) (w : Name) (φ : Formula Var Con Rel 0) : Prop :=
  ∃ sg fs, (w, sg, fs) ∈ G.vertices ∧ φ ∈ fs
theorem hasTermAt_iff (G : NestedSequent Name Var Con Rel) (w : Name) (t : Term Var Con) :
    HasTermAt G w t ↔ ∃ sg fs, (w, sg, fs) ∈ G.vertices ∧ t ∈ sg := by conv_lhs => unfold HasTermAt
theorem hasFormAt_iff (G : NestedSequent Name Var Con Rel) (w : Name) (φ : Formula Var Con Rel 0) :
    HasFormAt G w φ ↔ ∃ sg fs, (w, sg, fs) ∈ G.vertices ∧ φ ∈ fs := by conv_lhs => unfold HasFormAt
theorem HasTermAt.mem_names {G : NestedSequent Name Var Con Rel} {w : Name} {t : Term Var Con}
    (ht : HasTermAt G w t) : w ∈ G.names :=
  let ⟨_, _, hv, _⟩ := ht; G.fst_mem_names_of_mem_vertices hv
theorem HasFormAt.mem_names {G : NestedSequent Name Var Con Rel} {w : Name}
    {φ : Formula Var Con Rel 0} (hφ : HasFormAt G w φ) : w ∈ G.names :=
  let ⟨_, _, hv, _⟩ := hφ; G.fst_mem_names_of_mem_vertices hv
end

private theorem names_setForms_mem [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    {w : Name} {sg : List (Term Var Con)} {fs fs' : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)} (hf : G.findNode? w = some (sg, fs, cs)) :
    w ∈ (G.setForms w fs').names := by
  rw [NestedSequent.names_setForms, ← G.findNode?_isSome_iff_mem_names w, hf]; rfl
private theorem findNode?_of_mem_names [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    {w : Name} (hw : w ∈ G.names) : ∃ sg fs cs, G.findNode? w = some (sg, fs, cs) :=
  let ⟨⟨sg, fs, cs⟩, hf⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
  ⟨sg, fs, cs, hf⟩
private theorem hasFormAt_of_findNode? [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) {w : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)} (hf : G.findNode? w = some (sg, fs, cs))
    {φ : Formula Var Con Rel 0} (hφ : HasFormAt G w φ) : φ ∈ fs :=
  let ⟨_, _, hv, hm⟩ := hφ; (hwn.vertices_inj hv (NestedSequent.findNode?_mem_vertices hf)).2 ▸ hm
private theorem hasTermAt_of_findNode? [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) {w : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)} (hf : G.findNode? w = some (sg, fs, cs))
    {t : Term Var Con} (ht : HasTermAt G w t) : t ∈ sg :=
  let ⟨_, _, hv, hm⟩ := ht; (hwn.vertices_inj hv (NestedSequent.findNode?_mem_vertices hf)).1 ▸ hm
private theorem mem_vertices_mapLocal_self' [DecidableEq Name] {w : Name}
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    {G : NestedSequent Name Var Con Rel} {sg : List (Term Var Con)}
    {fs : List (Formula Var Con Rel 0)} {cs : List (NestedSequent Name Var Con Rel)}
    (hf : G.findNode? w = some (sg, fs, cs)) :
    (w, (f sg fs).1, (f sg fs).2) ∈ (G.mapLocal w f).vertices := by
  have h := G.findNode?_mapLocal_self w f; rw [hf, Option.map_some] at h
  exact NestedSequent.findNode?_mem_vertices h
private theorem hasFormAt_addForm_self [DecidableEq Name] {w : Name}
    {G : NestedSequent Name Var Con Rel} (hw : w ∈ G.names) (φ : Formula Var Con Rel 0) :
    HasFormAt (G.addForm w φ) w φ :=
  let ⟨sg, fs, _, hf⟩ := findNode?_of_mem_names hw
  ⟨sg, φ :: fs, G.addForm_def w φ ▸ mem_vertices_mapLocal_self' _ hf, by simp⟩
private theorem hasTermAt_addTerm_self [DecidableEq Name] {w : Name}
    {G : NestedSequent Name Var Con Rel} (hw : w ∈ G.names) (t : Term Var Con) :
    HasTermAt (G.addTerm w t) w t :=
  let ⟨sg, fs, _, hf⟩ := findNode?_of_mem_names hw
  ⟨t :: sg, fs, G.addTerm_def w t ▸ mem_vertices_mapLocal_self' _ hf, by simp⟩
private theorem hasFormAt_setForms_eraseFirst_ne [DecidableEq Name] {w : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)} (hfind : G.findNode? w = some (sg, fs, cs))
    {v : Name} {ξ φ : Formula Var Con Rel 0} (hne : φ ≠ ξ ∨ v ≠ w)
    (hφ : HasFormAt G v φ) : HasFormAt (G.setForms w (eraseFirst ξ fs)) v φ := by
  obtain ⟨sg', fs', hv, hm⟩ := hφ; by_cases hvw : v = w
  · subst hvw; rw [(hwn.vertices_inj hv (NestedSequent.findNode?_mem_vertices hfind)).2] at hm
    exact ⟨sg, _, G.setForms_def v _ ▸ mem_vertices_mapLocal_self' _ hfind,
      mem_eraseFirst_of_ne (hne.resolve_right fun h ↦ h rfl) hm⟩
  · rw [NestedSequent.setForms_def]
    exact ⟨sg', fs', (NestedSequent.mem_vertices_mapLocal_ne hvw _).mpr hv, hm⟩
end BranchHelpers

section SearchTasksAndStep
variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section
/-- Fair proof-search task descriptor covering all 14 non-`ax` rule families of `NQ°.K(C)`. -/
inductive SearchTask (Name : Type u₄) (Var : Type u₁) (Con : Type u₂)
    (Rel : ℕ → Type u₃) : Type (max u₁ u₂ u₃ u₄)
  | or (w : Name) (φ ψ : Formula Var Con Rel 0) | and (w : Name) (φ ψ : Formula Var Con Rel 0)
  | ex (w : Name) (t : Term Var Con) (ψ : Formula Var Con Rel 1)
  | all (w : Name) (ψ : Formula Var Con Rel 1) | dia (w u : Name) (φ : Formula Var Con Rel 0)
  | box (w : Name) (φ : Formula Var Con Rel 0) | nidref (w : Name) (t : Term Var Con)
  | idrep (w : Name) (t s : Term Var Con) (N : Formula Var Con Rel 1)
  | drep (w : Name) (t s : Term Var Con) | idrig (w u : Name) (s t : Term Var Con)
  | dp (w u : Name) (t : Term Var Con) | d (w : Name) | ne (w : Name)
  | cd (w : Name) (t : Term Var Con)
end

private abbrev np := Nat.pair
private noncomputable def injNat (α : Type*) [Countable α] : α → ℕ :=
  Classical.choose (Countable.exists_injective_nat α)
private theorem injNat_inj (α : Type*) [Countable α] : Function.Injective (injNat α) :=
  Classical.choose_spec (Countable.exists_injective_nat α)
private def encNatList : List ℕ → ℕ | [] => 0 | a :: l => np a (encNatList l) + 1
private theorem encNatList_inj : Function.Injective encNatList
  | [], [], _ => rfl | _ :: _, [], h | [], _ :: _, h => by simp [encNatList] at h
  | _ :: _, _ :: _, h => by
    simp only [encNatList, np, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    rw [h.1, encNatList_inj h.2]

section Enc
variable [Countable Name] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]
private noncomputable def encTerm : Term Var Con → ℕ
  | .fvar x => np 0 (injNat Var x) | .con a => np 1 (injNat Con a)
private theorem encTerm_inj : Function.Injective (encTerm (Var := Var) (Con := Con))
  | .fvar _, .fvar _, h => by
    simp only [encTerm, np, Nat.pair_eq_pair, true_and, (injNat_inj Var).eq_iff] at h; rw [h]
  | .con _, .con _, h => by
    simp only [encTerm, np, Nat.pair_eq_pair, true_and, (injNat_inj Con).eq_iff] at h; rw [h]
  | .fvar _, .con _, h | .con _, .fvar _, h => by simp [encTerm, np] at h
private noncomputable def encScoped {n : ℕ} : ScopedTerm Var Con n → ℕ
  | .inl i => np 0 i.val | .inr t => np 1 (encTerm t)
private theorem encScoped_inj {n : ℕ} :
    Function.Injective (encScoped (Var := Var) (Con := Con) (n := n))
  | .inl _, .inl _, h => by
    simp only [encScoped, np, Nat.pair_eq_pair, true_and] at h; exact congrArg Sum.inl (Fin.ext h)
  | .inr _, .inr _, h => by
    simp only [encScoped, np, Nat.pair_eq_pair, true_and, encTerm_inj.eq_iff] at h
    exact congrArg Sum.inr h
  | .inl _, .inr _, h | .inr _, .inl _, h => by simp [encScoped, np] at h
private noncomputable def encFormula : {n : ℕ} → Formula Var Con Rel n → ℕ
  | _, .pred (m := m) P ts =>
      np 0 (np m (np (injNat (Rel m) P) (encNatList (List.ofFn (encScoped ∘ ts)))))
  | _, .npred (m := m) P ts =>
      np 1 (np m (np (injNat (Rel m) P) (encNatList (List.ofFn (encScoped ∘ ts)))))
  | _, .eq t s => np 2 (np (encScoped t) (encScoped s))
  | _, .neq t s => np 3 (np (encScoped t) (encScoped s))
  | _, .or φ ψ => np 4 (np (encFormula φ) (encFormula ψ))
  | _, .and φ ψ => np 5 (np (encFormula φ) (encFormula ψ))
  | _, .ex φ => np 6 (encFormula φ) | _, .all φ => np 7 (encFormula φ)
  | _, .dia φ => np 8 (encFormula φ) | _, .box φ => np 9 (encFormula φ)
private theorem encFormula_inj : ∀ {n : ℕ} {φ ψ : Formula Var Con Rel n},
    encFormula φ = encFormula ψ → φ = ψ
  | _, φ, ψ, h => by
    cases φ <;> cases ψ <;> simp only [encFormula, np, Nat.pair_eq_pair] at h <;> first
      | exact absurd h.1 (by decide)
      | (obtain ⟨_, hm, hP, hts⟩ := h; subst hm; rw [injNat_inj _ hP]; congr 1; funext i
         have hg := congrArg (fun l : List ℕ ↦ l[i.val]?) (encNatList_inj hts)
         simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq,
           Function.comp_apply] at hg; exact encScoped_inj hg)
      | rw [encScoped_inj h.2.1, encScoped_inj h.2.2]
      | rw [encFormula_inj h.2.1, encFormula_inj h.2.2] | rw [encFormula_inj h.2]
private noncomputable def encTask : SearchTask Name Var Con Rel → ℕ
  | .or w φ ψ => np 0 (np (injNat Name w) (np (encFormula φ) (encFormula ψ)))
  | .and w φ ψ => np 1 (np (injNat Name w) (np (encFormula φ) (encFormula ψ)))
  | .ex w t ψ => np 2 (np (injNat Name w) (np (encTerm t) (encFormula ψ)))
  | .all w ψ => np 3 (np (injNat Name w) (encFormula ψ))
  | .dia w u φ => np 4 (np (injNat Name w) (np (injNat Name u) (encFormula φ)))
  | .box w φ => np 5 (np (injNat Name w) (encFormula φ))
  | .nidref w t => np 6 (np (injNat Name w) (encTerm t))
  | .idrep w t s N => np 7 (np (injNat Name w) (np (encTerm t) (np (encTerm s) (encFormula N))))
  | .drep w t s => np 8 (np (injNat Name w) (np (encTerm t) (encTerm s)))
  | .idrig w u s t => np 9 (np (injNat Name w) (np (injNat Name u) (np (encTerm s) (encTerm t))))
  | .dp w u t => np 10 (np (injNat Name w) (np (injNat Name u) (encTerm t)))
  | .d w => np 11 (injNat Name w) | .ne w => np 12 (injNat Name w)
  | .cd w t => np 13 (np (injNat Name w) (encTerm t))
private theorem encTask_inj : Function.Injective (encTask (Name := Name) (Var := Var)
    (Con := Con) (Rel := Rel)) := by
  have hf : ∀ {n} {a b : Formula Var Con Rel n}, encFormula a = encFormula b ↔ a = b :=
    ⟨encFormula_inj, congrArg _⟩
  intro t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp only [encTask, np, Nat.pair_eq_pair,
    (injNat_inj Name).eq_iff, encTerm_inj.eq_iff, hf] at h <;> first
    | exact absurd h.1 (by decide) | simp_all
private noncomputable def decodeTask (k : ℕ) : Option (SearchTask Name Var Con Rel) := by
  classical exact if h : ∃ t : SearchTask Name Var Con Rel, encTask t = k
    then some (Classical.choose h) else none
private theorem decodeTask_encTask (t : SearchTask Name Var Con Rel) :
    decodeTask (encTask t) = some t := by
  classical
  have h : ∃ t' : SearchTask Name Var Con Rel, encTask t' = encTask t := ⟨t, rfl⟩
  simp only [decodeTask, h, ↓reduceDIte, Option.some.injEq]
  exact encTask_inj (Classical.choose_spec h)
end Enc

private noncomputable def freshName [Infinite Name] (G : NestedSequent Name Var Con Rel) : Name :=
  by classical exact Classical.choose (Infinite.exists_notMem_finset G.names.toFinset)
private theorem freshName_notMem [Infinite Name] (G : NestedSequent Name Var Con Rel) :
    freshName G ∉ G.names := by
  classical
  simpa [freshName] using Classical.choose_spec (Infinite.exists_notMem_finset G.names.toFinset)
private noncomputable def freshVar [Infinite Var] (G : NestedSequent Name Var Con Rel) : Var :=
  Classical.choose (Infinite.exists_notMem_finset G.finite_freeVars.toFinset)
private theorem freshVar_notMem [Infinite Var] (G : NestedSequent Name Var Con Rel) :
    freshVar G ∉ G.freeVars := by
  have h := Classical.choose_spec (Infinite.exists_notMem_finset G.finite_freeVars.toFinset)
  rwa [Set.Finite.mem_toFinset] at h

private noncomputable def tryNode [DecidableEq Name] (G : NestedSequent Name Var Con Rel)
    (w : Name) (P : List (Term Var Con) → List (Formula Var Con Rel 0) → Prop)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel)) : List (NestedSequent Name Var Con Rel) := by
  classical exact match G.findNode? w with
  | some (sg, fs, _) => if P sg fs then f sg fs else [G] | none => [G]
private theorem tryNode_eq [DecidableEq Name] {G : NestedSequent Name Var Con Rel} {w : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)}
    {P : List (Term Var Con) → List (Formula Var Con Rel 0) → Prop}
    {f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel)}
    (hf : G.findNode? w = some (sg, fs, cs)) (hp : P sg fs) : tryNode G w P f = f sg fs := by
  classical simp [tryNode, hf, hp]

private noncomputable def applyTask [DecidableEq Name] [Infinite Name] [Infinite Var]
    (C : Set FrameCond) (mode : DpMode) (t : SearchTask Name Var Con Rel)
    (G : NestedSequent Name Var Con Rel) : List (NestedSequent Name Var Con Rel) := by
  classical exact match t with
  | .or w φ ψ => tryNode G w (fun _ fs ↦ φ.or ψ ∈ fs) fun _ fs ↦
      [((G.setForms w (eraseFirst (φ.or ψ) fs)).addForm w φ).addForm w ψ]
  | .and w φ ψ => tryNode G w (fun _ fs ↦ φ.and ψ ∈ fs) fun _ fs ↦
      let b := G.setForms w (eraseFirst (φ.and ψ) fs); [b.addForm w φ, b.addForm w ψ]
  | .ex w r ψ => tryNode G w (fun sg fs ↦ r ∈ sg ∧ ψ.ex ∈ fs) fun _ _ ↦
      [G.addForm w (ψ.open0 r)]
  | .all w ψ => tryNode G w (fun _ fs ↦ ψ.all ∈ fs) fun _ fs ↦ let y := freshVar G
      [((G.setForms w (eraseFirst ψ.all fs)).addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))]
  | .dia w u φ => tryNode G w (fun _ fs ↦ φ.dia ∈ fs ∧ u ∈ G.names ∧
      G.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u) fun _ _ ↦
      [G.addForm u φ]
  | .box w φ => tryNode G w (fun _ fs ↦ φ.box ∈ fs) fun _ fs ↦
      [(G.setForms w (eraseFirst φ.box fs)).addChild w (.node (freshName G) [] [φ] [])]
  | .nidref w r => if w ∈ G.names then [G.addForm w (.neq (.free r) (.free r))] else [G]
  | .idrep w r s N => tryNode G w
      (fun _ fs ↦ (.neq (.free r) (.free s)) ∈ fs ∧ N.IsNegLiteral ∧ N.open0 r ∈ fs)
      fun _ _ ↦ [G.addForm w (N.open0 s)]
  | .drep w r s => tryNode G w (fun sg fs ↦ r ∈ sg ∧ (.neq (.free r) (.free s)) ∈ fs)
      fun _ _ ↦ [G.addTerm w s]
  | .idrig w u s r => tryNode G w (fun _ fs ↦ (.neq (.free s) (.free r)) ∈ fs ∧ u ∈ G.names ∧
      w ≠ u) fun _ _ ↦ [G.addForm u (.neq (.free s) (.free r))]
  | .dp w u r => tryNode G w (fun sg _ ↦ (FrameCond.id ∈ C ∨ FrameCond.dd ∈ C) ∧ r ∈ sg ∧
      u ∈ G.names ∧ w ≠ u ∧ dpSideCond C mode G w u) fun _ _ ↦ [G.addTerm u r]
  | .d w => if FrameCond.serial ∈ C ∧ w ∈ G.names then
      [G.addChild w (.node (freshName G) [] [] [])] else [G]
  | .ne w => if FrameCond.ne ∈ C ∧ w ∈ G.names then [G.addTerm w (.fvar (freshVar G))] else [G]
  | .cd w r => if FrameCond.cd ∈ C ∧ w ∈ G.names then [G.addTerm w r] else [G]

public section
/-- Fair deterministic bottom-up proof-search transition returning premise sequents for `G`
at step index `n` (`[]` on `ax` sequents, `[G]` on ill-named/no-op steps). -/
noncomputable def stepChildren [DecidableEq Name] [Infinite Name] [Countable Name]
    [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]
    (C : Set FrameCond) (mode : DpMode) (n : ℕ)
    (G : NestedSequent Name Var Con Rel) : List (NestedSequent Name Var Con Rel) := by
  classical
  exact if ¬ G.WellNamed then [G]
  else if ∃ w sg fs φ, (w, sg, fs) ∈ G.vertices ∧ φ ∈ fs ∧ φ.IsLiteral ∧ φ.neg ∈ fs then []
  else match decodeTask (Name := Name) (Var := Var) (Con := Con) (Rel := Rel) (Nat.unpair n).1 with
    | none => [G] | some t => applyTask C mode t G
end
end SearchTasksAndStep

section SoundnessAndBranch
variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private abbrev StepFormStep (H : NestedSequent Name Var Con Rel) (v : Name)
    (φ : Formula Var Con Rel 0) : Prop :=
  HasFormAt H v φ ∨
    (∃ a b : Formula Var Con Rel 0, φ = a.or b ∧ HasFormAt H v a ∧ HasFormAt H v b) ∨
    (∃ a b : Formula Var Con Rel 0, φ = a.and b ∧ (HasFormAt H v a ∨ HasFormAt H v b)) ∨
    (∃ ψ : Formula Var Con Rel 1, φ = ψ.all ∧
      ∃ y, HasTermAt H v (.fvar y) ∧ HasFormAt H v (ψ.open0 (.fvar y))) ∨
    (∃ a : Formula Var Con Rel 0, φ = a.box ∧ ∃ u, (v, u) ∈ H.edges ∧ HasFormAt H u a)
private abbrev StepBase (G H : NestedSequent Name Var Con Rel) : Prop :=
  H.WellNamed ∧ (∀ v ∈ G.names, v ∈ H.names) ∧ G.edges ⊆ H.edges ∧
    (∀ v r, HasTermAt G v r → HasTermAt H v r)
private abbrev StepPres (G H : NestedSequent Name Var Con Rel) : Prop :=
  StepBase G H ∧ ∀ v φ, HasFormAt G v φ → HasFormAt H v φ
private abbrev StepOk (G H : NestedSequent Name Var Con Rel) : Prop :=
  StepBase G H ∧ ∀ v φ, HasFormAt G v φ → StepFormStep H v φ
private theorem StepPres.trans {A B C : NestedSequent Name Var Con Rel}
    (h1 : StepPres A B) (h2 : StepPres B C) : StepPres A C :=
  ⟨⟨h2.1.1, fun v h ↦ h2.1.2.1 v (h1.1.2.1 v h), h1.1.2.2.1.trans h2.1.2.2.1,
    fun v r h ↦ h2.1.2.2.2 v r (h1.1.2.2.2 v r h)⟩, fun v φ h ↦ h2.2 v φ (h1.2 v φ h)⟩
private theorem StepPres.toStepOk {G H : NestedSequent Name Var Con Rel} (h : StepPres G H) :
    StepOk G H := ⟨h.1, fun _ _ hf ↦ Or.inl (h.2 _ _ hf)⟩
private theorem stepOk_refl {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) : StepOk G G :=
  ⟨⟨hwn, fun _ h ↦ h, Set.Subset.rfl, fun _ _ h ↦ h⟩, fun _ _ h ↦ Or.inl h⟩
private theorem stepPres_mapLocal [DecidableEq Name] {w : Name}
    {f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)}
    (hf1 : ∀ sg fs, sg ⊆ (f sg fs).1) (hf2 : ∀ sg fs, fs ⊆ (f sg fs).2)
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) : StepPres G (G.mapLocal w f) :=
  ⟨⟨(NestedSequent.wellNamed_mapLocal_iff w f G).mpr hwn, fun _ h ↦ by simpa using h, by simp,
    fun v _ ⟨sg, fs, hv, hm⟩ ↦ by
      by_cases hvw : v = w
      · subst hvw; exact ⟨_, _, (NestedSequent.mem_vertices_mapLocal_iff f hwn).mpr
          (Or.inr ⟨rfl, sg, fs, hv, rfl, rfl⟩), hf1 sg fs hm⟩
      · exact ⟨sg, fs, (NestedSequent.mem_vertices_mapLocal_iff f hwn).mpr (Or.inl ⟨hvw, hv⟩), hm⟩⟩,
    fun v _ ⟨sg, fs, hv, hm⟩ ↦ by
      by_cases hvw : v = w
      · subst hvw; exact ⟨_, _, (NestedSequent.mem_vertices_mapLocal_iff f hwn).mpr
          (Or.inr ⟨rfl, sg, fs, hv, rfl, rfl⟩), hf2 sg fs hm⟩
      · exact ⟨sg, fs, (NestedSequent.mem_vertices_mapLocal_iff f hwn).mpr (Or.inl ⟨hvw, hv⟩), hm⟩⟩
private theorem stepPres_addForm [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) (w : Name) (ξ : Formula Var Con Rel 0) : StepPres G (G.addForm w ξ) :=
  G.addForm_def w ξ ▸ stepPres_mapLocal (fun _ _ _ h ↦ h)
    (fun _ _ _ h ↦ List.mem_cons_of_mem _ h) hwn
private theorem stepPres_addTerm [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) (w : Name) (r : Term Var Con) : StepPres G (G.addTerm w r) :=
  G.addTerm_def w r ▸ stepPres_mapLocal (fun _ _ _ h ↦ List.mem_cons_of_mem _ h)
    (fun _ _ _ h ↦ h) hwn
private theorem stepPres_addChild [DecidableEq Name] {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) {w u : Name} (fs₀ : List (Formula Var Con Rel 0))
    (hw : w ∈ G.names) (hu : u ∉ G.names) : StepPres G (G.addChild w (.node u [] fs₀ [])) :=
  ⟨⟨NestedSequent.WellNamed.addChild hwn (by rw [NestedSequent.wellNamed_iff]; simp) (by simp [hu]),
    fun _ h ↦ (NestedSequent.mem_names_addChild w _ G).mpr (Or.inl h),
    by rw [NestedSequent.edges_addChild hw]; intro _ hp; exact Or.inr (Or.inl hp),
    fun _ _ ⟨s, f, v, m⟩ ↦ ⟨s, f, (NestedSequent.mem_vertices_addChild _ _ _).mpr (Or.inl v), m⟩⟩,
    fun _ _ ⟨s, f, v, m⟩ ↦ ⟨s, f, (NestedSequent.mem_vertices_addChild _ _ _).mpr (Or.inl v), m⟩⟩
private theorem stepOk_erase_then [DecidableEq Name] {G H : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) {w : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)} (hf : G.findNode? w = some (sg, fs, cs))
    (ξ : Formula Var Con Rel 0) (hp : StepPres (G.setForms w (eraseFirst ξ fs)) H)
    (hrep : StepFormStep H w ξ) : StepOk G H :=
  ⟨⟨hp.1.1, fun v h ↦ hp.1.2.1 v (by simpa using h), fun p h ↦ hp.1.2.2.1 (by simpa using h),
    fun v r ⟨sg', fs', hv, hm⟩ ↦ hp.1.2.2.2 v r (by
      rw [NestedSequent.setForms_def]; by_cases hvw : v = w
      · subst hvw; exact ⟨_, _, (NestedSequent.mem_vertices_mapLocal_iff _ hwn).mpr
          (Or.inr ⟨rfl, sg', fs', hv, rfl, rfl⟩), hm⟩
      · exact ⟨sg', fs', (NestedSequent.mem_vertices_mapLocal_iff _ hwn).mpr
          (Or.inl ⟨hvw, hv⟩), hm⟩)⟩,
    fun v φ hφ ↦ by
      by_cases hc : φ = ξ ∧ v = w
      · rcases hc with ⟨rfl, rfl⟩; exact hrep
      · exact Or.inl (hp.2 v φ (hasFormAt_setForms_eraseFirst_ne hwn hf (not_and_or.mp hc) hφ))⟩

private theorem tryNode_sound [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {G : NestedSequent Name Var Con Rel} {w : Name}
    {P : List (Term Var Con) → List (Formula Var Con Rel 0) → Prop}
    {f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel)}
    (hprem : ∀ H ∈ tryNode G w P f, Provable C mode H)
    (hstep : ∀ sg fs cs, G.findNode? w = some (sg, fs, cs) → P sg fs →
      (∀ H ∈ f sg fs, Provable C mode H) → Provable C mode G) : Provable C mode G := by
  classical rw [tryNode] at hprem; by_cases hnone : G.findNode? w = none
  · simp only [hnone] at hprem; exact hprem G List.mem_cons_self
  · obtain ⟨⟨sg, fs, cs⟩, hf⟩ := Option.ne_none_iff_exists'.mp hnone
    simp only [hf] at hprem; split_ifs at hprem with hp
    · exact hstep sg fs cs hf hp hprem
    · exact hprem G List.mem_cons_self
private theorem tryNode_mem [DecidableEq Name] {G H : NestedSequent Name Var Con Rel}
    {w : Name} {P : List (Term Var Con) → List (Formula Var Con Rel 0) → Prop}
    {f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel)} (hH : H ∈ tryNode G w P f) :
    H = G ∨ ∃ sg fs cs, G.findNode? w = some (sg, fs, cs) ∧ P sg fs ∧ H ∈ f sg fs := by
  classical rw [tryNode] at hH; by_cases hnone : G.findNode? w = none
  · simp only [hnone, List.mem_singleton] at hH; exact Or.inl hH
  · obtain ⟨⟨sg, fs, cs⟩, hf⟩ := Option.ne_none_iff_exists'.mp hnone
    simp only [hf] at hH; split_ifs at hH with hp
    · exact Or.inr ⟨sg, fs, cs, hf, hp, hH⟩
    · rw [List.mem_singleton] at hH; exact Or.inl hH
private theorem ite_sound {C : Set FrameCond} {mode : DpMode} [DecidableEq Name]
    {P : Prop} [Decidable P] {G H : NestedSequent Name Var Con Rel}
    (hprem : ∀ X ∈ (if P then [H] else [G]), Provable C mode X)
    (hs : P → Provable C mode H → Provable C mode G) : Provable C mode G := by
  split_ifs at hprem with hp
  · exact hs hp (hprem H List.mem_cons_self)
  · exact hprem G List.mem_cons_self

private theorem applyTask_sound [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {t : SearchTask Name Var Con Rel}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hprem : ∀ H ∈ applyTask C mode t G, Provable C mode H) : Provable C mode G := by
  classical cases t with
  | or w φ ψ => refine tryNode_sound hprem fun _ fs _ hf hm hp ↦ ⟨_, Derivable.or w φ ψ _ G
      (names_setForms_mem hf) (nodeEqv_setForms_addForm hwn hf hm)
      (hp _ List.mem_cons_self).choose_spec⟩
  | and w φ ψ => refine tryNode_sound hprem fun _ fs _ hf hm hp ↦
      let ⟨h₁, d₁⟩ := hp _ List.mem_cons_self
      let ⟨h₂, d₂⟩ := hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
      ⟨max h₁ h₂ + 1, Derivable.and w φ ψ _ G (names_setForms_mem hf)
        (nodeEqv_setForms_addForm hwn hf hm)
        (d₁.weaken_height (Nat.le_max_left _ _)) (d₂.weaken_height (Nat.le_max_right _ _))⟩
  | ex w r ψ => exact tryNode_sound hprem fun sg fs _ hf hc hp ↦ ⟨_, Derivable.ex w sg fs r ψ G
      (G.findNode?_mem_vertices hf) hc.1 hc.2 (hp _ List.mem_cons_self).choose_spec⟩
  | all w ψ => refine tryNode_sound hprem fun _ fs _ hf hm hp ↦ ⟨_, Derivable.all w (freshVar G)
      ψ _ G (names_setForms_mem hf) (nodeEqv_setForms_addForm hwn hf hm) (freshVar_notMem G)
      (hp _ List.mem_cons_self).choose_spec⟩
  | dia w u φ => exact tryNode_sound hprem fun sg fs _ hf hc hp ↦
      ⟨_, Derivable.dia w u sg fs φ G (G.findNode?_mem_vertices hf)
        hc.1 hc.2.1 hc.2.2 (hp _ List.mem_cons_self).choose_spec⟩
  | box w φ => refine tryNode_sound hprem fun _ fs _ hf hm hp ↦ ⟨_, Derivable.box w (freshName G)
      φ _ G (names_setForms_mem hf) (nodeEqv_setForms_addForm hwn hf hm)
      (by rw [NestedSequent.names_setForms]; exact freshName_notMem G)
      (hp _ List.mem_cons_self).choose_spec⟩
  | idrep w r s N => exact tryNode_sound hprem fun sg fs _ hf hc hp ↦
      ⟨_, Derivable.idrep w sg fs r s N G (G.findNode?_mem_vertices hf)
        hc.1 hc.2.1 hc.2.2 (hp _ List.mem_cons_self).choose_spec⟩
  | drep w r s => exact tryNode_sound hprem fun sg fs _ hf hc hp ↦
      ⟨_, Derivable.drep w sg fs r s G (G.findNode?_mem_vertices hf)
        hc.1 hc.2 (hp _ List.mem_cons_self).choose_spec⟩
  | idrig w u s r => exact tryNode_sound hprem fun sg fs _ hf hc hp ↦
      ⟨_, Derivable.idrig w u sg fs s r G (G.findNode?_mem_vertices hf)
        hc.1 hc.2.1 hc.2.2 (hp _ List.mem_cons_self).choose_spec⟩
  | dp w u r => exact tryNode_sound hprem fun sg fs _ hf hc hp ↦
      ⟨_, Derivable.dp w u sg fs r G hc.1 (G.findNode?_mem_vertices hf)
        hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (hp _ List.mem_cons_self).choose_spec⟩
  | nidref w r => exact ite_sound hprem fun hw hd ↦ ⟨_, Derivable.nidref w r G hw hd.choose_spec⟩
  | d w => exact ite_sound hprem fun hc hd ↦
      ⟨_, Derivable.d w (freshName G) G hc.1 hc.2 (freshName_notMem G) hd.choose_spec⟩
  | ne w => exact ite_sound hprem fun hc hd ↦
      ⟨_, Derivable.ne w (freshVar G) G hc.1 hc.2 (freshVar_notMem G) hd.choose_spec⟩
  | cd w r => exact ite_sound hprem fun hc hd ↦ ⟨_, Derivable.cd w r G hc.1 hc.2 hd.choose_spec⟩

private theorem applyTask_stepOk [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {t : SearchTask Name Var Con Rel}
    {G H : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hH : H ∈ applyTask C mode t G) : StepOk G H := by
  classical cases t with
  | or w a b =>
    rcases tryNode_mem hH with rfl | ⟨_, fs, _, hf, _, hH⟩; · exact stepOk_refl hwn
    rw [List.mem_singleton] at hH; subst hH
    have hw := names_setForms_mem (fs' := eraseFirst (a.or b) fs) hf
    exact stepOk_erase_then hwn hf (a.or b)
      ((stepPres_addForm (by simp [hwn]) w a).trans (stepPres_addForm (by simp [hwn]) w b))
      (Or.inr (Or.inl ⟨a, b, rfl,
        (stepPres_addForm (by simp [hwn]) w b).2 _ _ (hasFormAt_addForm_self hw a),
        hasFormAt_addForm_self (by simpa using hw) b⟩))
  | and w a b =>
    rcases tryNode_mem hH with rfl | ⟨_, fs, _, hf, _, hH⟩; · exact stepOk_refl hwn
    have hw := names_setForms_mem (fs' := eraseFirst (a.and b) fs) hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> exact stepOk_erase_then hwn hf (a.and b)
      (stepPres_addForm (by simp [hwn]) w _) (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, by first
        | exact Or.inl (hasFormAt_addForm_self hw a)
        | exact Or.inr (hasFormAt_addForm_self hw b)⟩)))
  | all w ψ =>
    rcases tryNode_mem hH with rfl | ⟨_, fs, _, hf, _, hH⟩; · exact stepOk_refl hwn
    rw [List.mem_singleton] at hH; subst hH
    have hw := names_setForms_mem (fs' := eraseFirst ψ.all fs) hf
    exact stepOk_erase_then hwn hf ψ.all
      ((stepPres_addTerm (by simp [hwn]) w _).trans (stepPres_addForm (by simp [hwn]) w _))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, rfl, freshVar G,
        (stepPres_addForm (by simp [hwn]) w _).1.2.2.2 _ _ (hasTermAt_addTerm_self hw _),
        hasFormAt_addForm_self (by simpa using hw) _⟩))))
  | box w a =>
    rcases tryNode_mem hH with rfl | ⟨_, fs, _, hf, _, hH⟩; · exact stepOk_refl hwn
    rw [List.mem_singleton] at hH; subst hH
    have hw := names_setForms_mem (fs' := eraseFirst a.box fs) hf
    exact stepOk_erase_then hwn hf a.box (stepPres_addChild (by simp [hwn]) [a] hw (by
      rw [NestedSequent.names_setForms]; exact freshName_notMem G))
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl, freshName G,
        by rw [NestedSequent.edges_addChild hw, NestedSequent.name_node]; exact Set.mem_insert _ _,
        ⟨[], [a], (NestedSequent.mem_vertices_addChild _ _ _).mpr
          (Or.inr ⟨hw, by rw [NestedSequent.mem_vertices_node]; exact Or.inl rfl⟩), by simp⟩⟩))))
  | nidref w _ =>
    simp only [applyTask] at hH; split_ifs at hH <;> rw [List.mem_singleton] at hH <;> subst hH
    · exact (stepPres_addForm hwn w _).toStepOk
    · exact stepOk_refl hwn
  | d w =>
    simp only [applyTask] at hH
    split_ifs at hH with hc <;> rw [List.mem_singleton] at hH <;> subst hH
    · exact (stepPres_addChild hwn [] hc.2 (freshName_notMem G)).toStepOk
    · exact stepOk_refl hwn
  | ne w | cd w _ =>
    simp only [applyTask] at hH; split_ifs at hH <;> rw [List.mem_singleton] at hH <;> subst hH
    · exact (stepPres_addTerm hwn w _).toStepOk
    · exact stepOk_refl hwn
  | ex w _ _ | idrep w _ _ _ | dia w _ _ | idrig w _ _ _ | drep w _ _ | dp w _ _ =>
    rcases tryNode_mem hH with rfl | ⟨_, _, _, _, _, hH⟩; · exact stepOk_refl hwn
    rw [List.mem_singleton] at hH; subst hH
    first | exact (stepPres_addForm hwn _ _).toStepOk | exact (stepPres_addTerm hwn _ _).toStepOk

section BranchApi
variable [DecidableEq Name] [Infinite Name] [Countable Name]
  [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]

private theorem stepChildren_stepOk {C : Set FrameCond} {mode : DpMode} {n : ℕ}
    {G H : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hH : H ∈ stepChildren C mode n G) : StepOk G H := by
  classical rw [stepChildren] at hH; simp only [hwn, not_true_eq_false, ↓reduceIte] at hH
  split_ifs at hH with hax
  · simp at hH
  · cases hdec : decodeTask (Name := Name) (Var := Var) (Con := Con) (Rel := Rel)
        (Nat.unpair n).1 with
    | none => simp only [hdec, List.mem_singleton] at hH; subst hH; exact stepOk_refl hwn
    | some _ => simp only [hdec] at hH; exact applyTask_stepOk hwn hH

public section
/-- Backward soundness of `stepChildren`: provability of all generated children implies
provability of `G`. -/
theorem stepChildren_sound (C : Set FrameCond) (mode : DpMode) (n : ℕ)
    (G : NestedSequent Name Var Con Rel) :
    (∀ H ∈ stepChildren C mode n G, Provable C mode H) → Provable C mode G := by
  classical intro hprem; rw [stepChildren] at hprem; by_cases hwn : G.WellNamed
  · simp only [hwn, not_true_eq_false, ↓reduceIte] at hprem
    by_cases hax : ∃ w sg fs φ, (w, sg, fs) ∈ G.vertices ∧ φ ∈ fs ∧ φ.IsLiteral ∧ φ.neg ∈ fs
    · obtain ⟨w, sg, fs, φ, hv, hφ, hlit, hneg⟩ := hax
      exact ⟨0, Derivable.ax w sg fs φ hwn hv hφ hlit hneg⟩
    · simp only [hax, ↓reduceIte] at hprem
      cases hdec : decodeTask (Name := Name) (Var := Var) (Con := Con) (Rel := Rel)
          (Nat.unpair n).1 with
      | none => simp only [hdec] at hprem; exact hprem G List.mem_cons_self
      | some _ => simp only [hdec] at hprem; exact applyTask_sound hwn hprem
  · simp only [hwn, not_false_eq_true, ↓reduceIte] at hprem; exact hprem G List.mem_cons_self

/-- Preservation of well-namedness under `stepChildren`. -/
theorem stepChildren_wellNamed {C : Set FrameCond} {mode : DpMode} {n : ℕ}
    {G H : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hH : H ∈ stepChildren C mode n G) : H.WellNamed := (stepChildren_stepOk hwn hH).1.1

/-- Deterministic extraction of an infinite unprovable proof-search branch starting from `G₀`. -/
noncomputable def unprovableBranch (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) : ℕ → NestedSequent Name Var Con Rel
  | 0 => G₀
  | n + 1 => by
    classical
    let G := unprovableBranch C mode G₀ n
    exact if h : ∃ H ∈ stepChildren C mode n G, ¬ Provable C mode H
      then Classical.choose h else G

@[simp] theorem unprovableBranch_zero (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) : unprovableBranch C mode G₀ 0 = G₀ := by
  conv_lhs => unfold unprovableBranch

/-- Every node on `unprovableBranch` is well-named, unprovable, and advances via `stepChildren`. -/
theorem unprovableBranch_spec {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) :
    ∀ n : ℕ, (unprovableBranch C mode G₀ n).WellNamed ∧
      ¬ Provable C mode (unprovableBranch C mode G₀ n) ∧
      unprovableBranch C mode G₀ (n + 1) ∈
        stepChildren C mode n (unprovableBranch C mode G₀ n) := by
  classical
  have hstep : ∀ n, (unprovableBranch C mode G₀ n).WellNamed →
      ¬ Provable C mode (unprovableBranch C mode G₀ n) →
      unprovableBranch C mode G₀ (n + 1) ∈
        stepChildren C mode n (unprovableBranch C mode G₀ n) ∧
      (unprovableBranch C mode G₀ (n + 1)).WellNamed ∧
      ¬ Provable C mode (unprovableBranch C mode G₀ (n + 1)) := fun n hwnn hunpn ↦ by
    have hex : ∃ H ∈ stepChildren C mode n (unprovableBranch C mode G₀ n), ¬ Provable C mode H :=
      by by_contra hn; push Not at hn; exact hunpn (stepChildren_sound C mode n _ hn)
    have hsucc : unprovableBranch C mode G₀ (n + 1) = Classical.choose hex := by
      rw [unprovableBranch]; simp only [hex, ↓reduceDIte]
    have hs := Classical.choose_spec hex
    exact hsucc ▸ ⟨hs.1, stepChildren_wellNamed hwnn hs.1, hs.2⟩
  have hinv : ∀ n, (unprovableBranch C mode G₀ n).WellNamed ∧
      ¬ Provable C mode (unprovableBranch C mode G₀ n) := fun n ↦ by
    induction n with | zero => exact ⟨hwn, hunp⟩ | succ n ih => exact (hstep n ih.1 ih.2).2
  exact fun n ↦ ⟨(hinv n).1, (hinv n).2, (hstep n (hinv n).1 (hinv n).2).1⟩
end
end BranchApi
end SoundnessAndBranch

section PersistenceAndSaturation
variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem branch_rel_mono {B : ℕ → NestedSequent Name Var Con Rel}
    {R : NestedSequent Name Var Con Rel → Prop} (hstep : ∀ j, R (B j) → R (B (j + 1)))
    {k n : ℕ} (hkn : k ≤ n) (hk : R (B k)) : R (B n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero => exact hk | succ d ih => exact hstep (k + d) (ih (Nat.le_add_right k d))

private theorem branch_until_step {B : ℕ → NestedSequent Name Var Con Rel}
    {P Q : NestedSequent Name Var Con Rel → Prop}
    (hstep : ∀ j, P (B j) → P (B (j + 1)) ∨ Q (B (j + 1)))
    {k m : ℕ} (hkm : k ≤ m) (hk : P (B k)) : P (B m) ∨ ∃ j, Q (B j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact Or.inl hk
  | succ d ih =>
    rcases ih (Nat.le_add_right k d) with h | ⟨j, hj⟩
    · exact (hstep (k + d) h).imp id fun hq ↦ ⟨k + d + 1, hq⟩
    · exact Or.inr ⟨j, hj⟩

private theorem dpSideCond_mem_names {C : Set FrameCond} {mode : DpMode}
    {G : NestedSequent Name Var Con Rel} {w u : Name}
    (h : dpSideCond C mode G w u) : w ∈ G.names ∧ u ∈ G.names := by
  rw [dpSideCond_def] at h
  rcases h with ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | ⟨_, _, hp⟩ <;>
    first | (rw [NestedSequent.propPathLang_def] at hp; exact hp.choose_spec.2.mem_names) |
      (cases mode <;> simp only [NestedSequent.propPathLang_def] at hp <;>
        exact hp.choose_spec.2.mem_names)

section SatHelpers
variable [DecidableEq Name] [Infinite Name] [Countable Name]
  [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]
  {C : Set FrameCond} {mode : DpMode} {G₀ : NestedSequent Name Var Con Rel}

private theorem branch_stepOk (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) (j : ℕ) :
    StepOk (unprovableBranch C mode G₀ j) (unprovableBranch C mode G₀ (j + 1)) :=
  let sp := unprovableBranch_spec hwn hunp j; stepChildren_stepOk sp.1 sp.2.2

private theorem branch_task_at (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    (t : SearchTask Name Var Con Rel) (k : ℕ) :
    ∃ m, k ≤ m ∧ unprovableBranch C mode G₀ (m + 1) ∈
      applyTask C mode t (unprovableBranch C mode G₀ m) := by
  refine ⟨Nat.pair (encTask t) k, Nat.right_le_pair _ k, ?_⟩
  set m := Nat.pair (encTask t) k
  have ⟨hwnm, hunpm, hstep⟩ := unprovableBranch_spec hwn hunp m
  rw [stepChildren] at hstep; simp only [hwnm, not_true_eq_false, ↓reduceIte] at hstep
  split_ifs at hstep with hax
  · exfalso; obtain ⟨w, sg, fs, φ, hv, hφ, hl, hn⟩ := hax
    exact hunpm ⟨0, Derivable.ax w sg fs φ hwnm hv hφ hl hn⟩
  · simpa [m, Nat.unpair_pair, decodeTask_encTask] using hstep

private theorem branch_cumul_at (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    (t : SearchTask Name Var Con Rel) (k₁ k₂ : ℕ) {w : Name}
    {P : NestedSequent Name Var Con Rel →
      List (Term Var Con) → List (Formula Var Con Rel 0) → Prop}
    {R : NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel}
    (happly : ∀ G, applyTask C mode t G = tryNode G w (P G) fun _ _ ↦ [R G])
    (hw : ∀ m, k₁ ≤ m → k₂ ≤ m → (unprovableBranch C mode G₀ m).WellNamed →
      w ∈ (unprovableBranch C mode G₀ m).names ∧
      ∀ sg fs cs, (unprovableBranch C mode G₀ m).findNode? w = some (sg, fs, cs) →
        P (unprovableBranch C mode G₀ m) sg fs) :
    ∃ m, unprovableBranch C mode G₀ (m + 1) = R (unprovableBranch C mode G₀ m) ∧
      k₁ ≤ m ∧ k₂ ≤ m := by
  obtain ⟨m, hm, hs⟩ := branch_task_at hwn hunp t (max k₁ k₂)
  have h₁ := le_trans (le_max_left _ _) hm; have h₂ := le_trans (le_max_right _ _) hm
  obtain ⟨hwm, hp⟩ := hw m h₁ h₂ (unprovableBranch_spec hwn hunp m).1
  obtain ⟨sg, fs, cs, hf⟩ := findNode?_of_mem_names hwm
  rw [happly, tryNode_eq hf (hp sg fs cs hf), List.mem_singleton] at hs
  exact ⟨m, hs, h₁, h₂⟩

private theorem branch_rem_node (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {w : Name} {ξ : Formula Var Con Rel 0} (Q : NestedSequent Name Var Con Rel → Prop)
    (hstep : ∀ j, HasFormAt (unprovableBranch C mode G₀ j) w ξ →
      HasFormAt (unprovableBranch C mode G₀ (j + 1)) w ξ ∨ Q (unprovableBranch C mode G₀ (j + 1)))
    (t : SearchTask Name Var Con Rel) {k : ℕ}
    (hk : HasFormAt (unprovableBranch C mode G₀ k) w ξ)
    (htrig : ∀ m sg fs cs, (unprovableBranch C mode G₀ m).WellNamed →
      (unprovableBranch C mode G₀ m).findNode? w = some (sg, fs, cs) → ξ ∈ fs →
      unprovableBranch C mode G₀ (m + 1) ∈ applyTask C mode t (unprovableBranch C mode G₀ m) →
      Q (unprovableBranch C mode G₀ (m + 1))) :
    ∃ n, Q (unprovableBranch C mode G₀ n) := by
  obtain ⟨m, hm, hmem⟩ := branch_task_at hwn hunp t k
  refine (branch_until_step (B := unprovableBranch C mode G₀)
    (P := fun G ↦ HasFormAt G w ξ) hstep hm hk).elim (fun hBm ↦ ?_) id
  have hwnm := (unprovableBranch_spec hwn hunp m).1
  obtain ⟨sg, fs, cs, hf⟩ := findNode?_of_mem_names hBm.mem_names
  exact ⟨m + 1, htrig m sg fs cs hwnm hf (hasFormAt_of_findNode? hwnm hf hBm) hmem⟩

public section
variable (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
include hwn hunp

/-- Along `unprovableBranch`, no component contains complementary literals `φ` and `φ.neg`. -/
theorem branch_not_ax (n : ℕ) (w : Name) {φ : Formula Var Con Rel 0} (hlit : φ.IsLiteral)
    (h1 : HasFormAt (unprovableBranch C mode G₀ n) w φ)
    (h2 : HasFormAt (unprovableBranch C mode G₀ n) w φ.neg) : False := by
  have ⟨hwnn, hunpn, _⟩ := unprovableBranch_spec hwn hunp n
  obtain ⟨sg, fs, _, hf⟩ := findNode?_of_mem_names h1.mem_names
  exact hunpn ⟨0, Derivable.ax w sg fs φ hwnn (NestedSequent.findNode?_mem_vertices hf)
    (hasFormAt_of_findNode? hwnn hf h1) hlit (hasFormAt_of_findNode? hwnn hf h2)⟩

/-- Monotonicity of node names along `unprovableBranch`. -/
theorem branch_names_mono {k n : ℕ} (hkn : k ≤ n) {w : Name}
    (hw : w ∈ (unprovableBranch C mode G₀ k).names) : w ∈ (unprovableBranch C mode G₀ n).names :=
  branch_rel_mono (B := unprovableBranch C mode G₀) (R := fun G ↦ w ∈ G.names)
    (fun j hj ↦ (branch_stepOk hwn hunp j).1.2.1 w hj) hkn hw

/-- Monotonicity of tree edges along `unprovableBranch`. -/
theorem branch_edges_mono {k n : ℕ} (hkn : k ≤ n) :
    (unprovableBranch C mode G₀ k).edges ⊆ (unprovableBranch C mode G₀ n).edges :=
  fun _ h ↦ branch_rel_mono (B := unprovableBranch C mode G₀) (R := fun G ↦ _ ∈ G.edges)
    (fun j hj ↦ (branch_stepOk hwn hunp j).1.2.2.1 hj) hkn h

/-- Monotonicity of signature terms along `unprovableBranch`. -/
theorem branch_hasTerm_mono {k n : ℕ} (hkn : k ≤ n) {w : Name} {t : Term Var Con}
    (ht : HasTermAt (unprovableBranch C mode G₀ k) w t) :
    HasTermAt (unprovableBranch C mode G₀ n) w t :=
  branch_rel_mono (B := unprovableBranch C mode G₀) (R := fun G ↦ HasTermAt G w t)
    (fun j hj ↦ (branch_stepOk hwn hunp j).1.2.2.2 w t hj) hkn ht

/-- Monotonic persistence of non-removing formulas along `unprovableBranch`. -/
theorem branch_hasForm_mono {k n : ℕ} (hkn : k ≤ n) {w : Name} {φ : Formula Var Con Rel 0}
    (hkeep : match φ with | .or _ _ | .and _ _ | .all _ | .box _ => False | _ => True)
    (hφ : HasFormAt (unprovableBranch C mode G₀ k) w φ) :
    HasFormAt (unprovableBranch C mode G₀ n) w φ :=
  branch_rel_mono (B := unprovableBranch C mode G₀) (R := fun G ↦ HasFormAt G w φ) (fun j hj ↦ by
    rcases (branch_stepOk hwn hunp j).2 w φ hj with
      h | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact h
    all_goals exact False.elim hkeep) hkn hφ

/-- Saturation of `∨` along `unprovableBranch`. -/
theorem branch_or_sat {k : ℕ} {w : Name} {φ ψ : Formula Var Con Rel 0}
    (hφ : HasFormAt (unprovableBranch C mode G₀ k) w (φ.or ψ)) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) w φ ∧
      HasFormAt (unprovableBranch C mode G₀ n) w ψ :=
  branch_rem_node hwn hunp (fun G ↦ HasFormAt G w φ ∧ HasFormAt G w ψ) (fun j hj ↦ by
    rcases (branch_stepOk hwn hunp j).2 w (φ.or ψ) hj with
      h | ⟨_, _, ⟨⟩, ha, hb⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨ha, hb⟩) (.or w φ ψ) hφ fun _ _ fs _ hwnm hf hm hs ↦ by
    rw [applyTask, tryNode_eq hf hm, List.mem_singleton] at hs
    have hw := names_setForms_mem (fs' := eraseFirst (φ.or ψ) fs) hf
    exact hs ▸ ⟨(stepPres_addForm (by simp [hwnm]) w ψ).2 _ _ (hasFormAt_addForm_self hw φ),
      hasFormAt_addForm_self (by simpa using hw) ψ⟩

/-- Saturation of `∧` along `unprovableBranch`. -/
theorem branch_and_sat {k : ℕ} {w : Name} {φ ψ : Formula Var Con Rel 0}
    (hφ : HasFormAt (unprovableBranch C mode G₀ k) w (φ.and ψ)) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) w φ ∨
      HasFormAt (unprovableBranch C mode G₀ n) w ψ :=
  branch_rem_node hwn hunp (fun G ↦ HasFormAt G w φ ∨ HasFormAt G w ψ) (fun j hj ↦ by
    rcases (branch_stepOk hwn hunp j).2 w (φ.and ψ) hj with
      h | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, hab⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
    · exact Or.inl h
    · exact Or.inr hab) (.and w φ ψ) hφ fun _ _ fs _ _ hf hm hs ↦ by
    rw [applyTask, tryNode_eq hf hm] at hs
    have hw := names_setForms_mem (fs' := eraseFirst (φ.and ψ) fs) hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    exact hs.elim (fun h ↦ Or.inl (h ▸ hasFormAt_addForm_self hw φ))
      (fun h ↦ Or.inr (h ▸ hasFormAt_addForm_self hw ψ))

/-- Saturation of `∀` along `unprovableBranch`. -/
theorem branch_all_sat {k : ℕ} {w : Name} {ψ : Formula Var Con Rel 1}
    (hψ : HasFormAt (unprovableBranch C mode G₀ k) w ψ.all) :
    ∃ n y, HasTermAt (unprovableBranch C mode G₀ n) w (.fvar y) ∧
      HasFormAt (unprovableBranch C mode G₀ n) w (ψ.open0 (.fvar y)) :=
  branch_rem_node hwn hunp
    (fun G ↦ ∃ y, HasTermAt G w (.fvar y) ∧ HasFormAt G w (ψ.open0 (.fvar y))) (fun j hj ↦ by
    rcases (branch_stepOk hwn hunp j).2 w ψ.all hj with
      h | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, hy⟩ | ⟨_, ⟨⟩, _⟩
    · exact Or.inl h
    · exact Or.inr hy) (.all w ψ) hψ fun m _ fs _ hwnm hf hm hs ↦ by
    rw [applyTask, tryNode_eq hf hm, List.mem_singleton] at hs
    have hw := names_setForms_mem (fs' := eraseFirst ψ.all fs) hf
    exact ⟨freshVar (unprovableBranch C mode G₀ m),
      hs ▸ (stepPres_addForm (by simp [hwnm]) w _).1.2.2.2 _ _ (hasTermAt_addTerm_self hw _),
      hs ▸ hasFormAt_addForm_self (by simpa using hw) _⟩

/-- Saturation of `□` along `unprovableBranch`. -/
theorem branch_box_sat {k : ℕ} {w : Name} {φ : Formula Var Con Rel 0}
    (hφ : HasFormAt (unprovableBranch C mode G₀ k) w φ.box) :
    ∃ n u, (w, u) ∈ (unprovableBranch C mode G₀ n).edges ∧
      HasFormAt (unprovableBranch C mode G₀ n) u φ :=
  branch_rem_node hwn hunp (fun G ↦ ∃ u, (w, u) ∈ G.edges ∧ HasFormAt G u φ) (fun j hj ↦ by
    rcases (branch_stepOk hwn hunp j).2 w φ.box hj with
      h | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, hu⟩
    · exact Or.inl h
    · exact Or.inr hu) (.box w φ) hφ fun m _ fs _ _ hf hm hs ↦ by
    rw [applyTask, tryNode_eq hf hm, List.mem_singleton] at hs
    have hw := names_setForms_mem (fs' := eraseFirst φ.box fs) hf
    refine ⟨freshName (unprovableBranch C mode G₀ m), ?_, ?_⟩
    · rw [hs, NestedSequent.edges_addChild hw, NestedSequent.name_node]; exact Set.mem_insert _ _
    · rw [hs]; refine ⟨[], [φ], (NestedSequent.mem_vertices_addChild _ _ _).mpr
        (Or.inr ⟨hw, by rw [NestedSequent.mem_vertices_node]; exact Or.inl rfl⟩), by simp⟩

/-- Saturation of `∃` along `unprovableBranch`. -/
theorem branch_ex_sat {k₁ k₂ : ℕ} {w : Name} {r : Term Var Con} {ψ : Formula Var Con Rel 1}
    (hf : HasFormAt (unprovableBranch C mode G₀ k₁) w ψ.ex)
    (ht : HasTermAt (unprovableBranch C mode G₀ k₂) w r) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) w (ψ.open0 r) := by
  obtain ⟨m, hm, h₁, _⟩ := branch_cumul_at hwn hunp (.ex w r ψ) k₁ k₂ (P := fun _ sg fs ↦
      r ∈ sg ∧ ψ.ex ∈ fs) (R := fun G ↦ G.addForm w (ψ.open0 r)) (fun _ ↦ rfl)
    fun m h₁ h₂ hwnm ↦
    let hf' := branch_hasForm_mono hwn hunp h₁ trivial hf
    let ht' := branch_hasTerm_mono hwn hunp h₂ ht
    ⟨hf'.mem_names, fun _ _ _ hfd ↦
      ⟨hasTermAt_of_findNode? hwnm hfd ht', hasFormAt_of_findNode? hwnm hfd hf'⟩⟩
  have hmem := (branch_hasForm_mono hwn hunp h₁ trivial hf).mem_names
  exact ⟨m + 1, hm ▸ hasFormAt_addForm_self hmem _⟩

/-- Saturation of `◇` along `unprovableBranch`. -/
theorem branch_dia_sat {k₁ k₂ : ℕ} {w u : Name} {φ : Formula Var Con Rel 0}
    (hf : HasFormAt (unprovableBranch C mode G₀ k₁) w φ.dia)
    (hp : (unprovableBranch C mode G₀ k₂).PropPathLang w
      ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) u φ := by
  have hu : ∀ m, k₂ ≤ m → u ∈ (unprovableBranch C mode G₀ m).names := fun m h₂ ↦ by
    have hp' := NestedSequent.propPathLang_mono
      (fun _ h ↦ branch_names_mono hwn hunp h₂ h) (branch_edges_mono hwn hunp h₂) hp
    rw [NestedSequent.propPathLang_def] at hp'; exact hp'.choose_spec.2.mem_names.2
  obtain ⟨m, hm, _, h₂⟩ := branch_cumul_at hwn hunp (.dia w u φ) k₁ k₂ (P := fun G _ fs ↦
      φ.dia ∈ fs ∧ u ∈ G.names ∧
        G.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u)
    (R := fun G ↦ G.addForm u φ) (fun _ ↦ rfl) fun m h₁ h₂ hwnm ↦
    let hf' := branch_hasForm_mono hwn hunp h₁ trivial hf
    have hp' := NestedSequent.propPathLang_mono
      (fun _ h ↦ branch_names_mono hwn hunp h₂ h) (branch_edges_mono hwn hunp h₂) hp
    ⟨hf'.mem_names, fun _ _ _ hfd ↦ ⟨hasFormAt_of_findNode? hwnm hfd hf', hu m h₂, hp'⟩⟩
  exact ⟨m + 1, hm ▸ hasFormAt_addForm_self (hu m h₂) φ⟩

/-- Saturation of `ref_≠` along `unprovableBranch`. -/
theorem branch_nidref_sat {k : ℕ} {w : Name} (hw : w ∈ (unprovableBranch C mode G₀ k).names)
    (r : Term Var Con) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) w (.neq (.free r) (.free r)) := by
  obtain ⟨m, hm, hs⟩ := branch_task_at hwn hunp (.nidref w r) k
  have hw' := branch_names_mono hwn hunp hm hw
  classical simp only [applyTask, hw', ↓reduceIte, List.mem_singleton] at hs
  exact ⟨m + 1, hs ▸ hasFormAt_addForm_self hw' _⟩

/-- Saturation of `rep_≠` along `unprovableBranch`. -/
theorem branch_idrep_sat {k₁ k₂ : ℕ} {w : Name} {r s : Term Var Con} {N : Formula Var Con Rel 1}
    (hneq : HasFormAt (unprovableBranch C mode G₀ k₁) w (.neq (.free r) (.free s)))
    (hN : N.IsNegLiteral) (hNr : HasFormAt (unprovableBranch C mode G₀ k₂) w (N.open0 r)) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) w (N.open0 s) := by
  have hkeep : match N.open0 r with | .or _ _ | .and _ _ | .all _ | .box _ => False | _ => True :=
    by cases N <;> simp_all
  obtain ⟨m, hm, h₁, _⟩ := branch_cumul_at hwn hunp (.idrep w r s N) k₁ k₂ (P := fun _ _ fs ↦
      (.neq (.free r) (.free s)) ∈ fs ∧ N.IsNegLiteral ∧ N.open0 r ∈ fs)
    (R := fun G ↦ G.addForm w (N.open0 s)) (fun _ ↦ rfl) fun m h₁ h₂ hwnm ↦
    let hneq' := branch_hasForm_mono hwn hunp h₁ trivial hneq
    let hNr' := branch_hasForm_mono hwn hunp h₂ hkeep hNr
    ⟨hneq'.mem_names, fun _ _ _ hfd ↦
      ⟨hasFormAt_of_findNode? hwnm hfd hneq', hN, hasFormAt_of_findNode? hwnm hfd hNr'⟩⟩
  have hmem := (branch_hasForm_mono hwn hunp h₁ trivial hneq).mem_names
  exact ⟨m + 1, hm ▸ hasFormAt_addForm_self hmem _⟩

/-- Saturation of `rep_d` along `unprovableBranch`. -/
theorem branch_drep_sat {k₁ k₂ : ℕ} {w : Name} {r s : Term Var Con}
    (ht : HasTermAt (unprovableBranch C mode G₀ k₁) w r)
    (hneq : HasFormAt (unprovableBranch C mode G₀ k₂) w (.neq (.free r) (.free s))) :
    ∃ n, HasTermAt (unprovableBranch C mode G₀ n) w s := by
  obtain ⟨m, hm, h₁, _⟩ := branch_cumul_at hwn hunp (.drep w r s) k₁ k₂ (P := fun _ sg fs ↦
      r ∈ sg ∧ (.neq (.free r) (.free s)) ∈ fs) (R := fun G ↦ G.addTerm w s) (fun _ ↦ rfl)
    fun m h₁ h₂ hwnm ↦
    let ht' := branch_hasTerm_mono hwn hunp h₁ ht
    let hneq' := branch_hasForm_mono hwn hunp h₂ trivial hneq
    ⟨hneq'.mem_names, fun _ _ _ hfd ↦
      ⟨hasTermAt_of_findNode? hwnm hfd ht', hasFormAt_of_findNode? hwnm hfd hneq'⟩⟩
  exact ⟨m + 1, hm ▸ hasTermAt_addTerm_self (branch_hasTerm_mono hwn hunp h₁ ht).mem_names s⟩

/-- Saturation of `rig_≠` along `unprovableBranch`. -/
theorem branch_idrig_sat {k₁ k₂ : ℕ} {w u : Name} {s r : Term Var Con}
    (hneq : HasFormAt (unprovableBranch C mode G₀ k₁) w (.neq (.free s) (.free r)))
    (hu : u ∈ (unprovableBranch C mode G₀ k₂).names) :
    ∃ n, HasFormAt (unprovableBranch C mode G₀ n) u (.neq (.free s) (.free r)) := by
  by_cases hwu : w = u
  · subst hwu; exact ⟨k₁, hneq⟩
  · obtain ⟨m, hm, _, h₂⟩ := branch_cumul_at hwn hunp (.idrig w u s r) k₁ k₂ (P := fun G _ fs ↦
        (.neq (.free s) (.free r)) ∈ fs ∧ u ∈ G.names ∧ w ≠ u)
      (R := fun G ↦ G.addForm u (.neq (.free s) (.free r))) (fun _ ↦ rfl) fun m h₁ h₂ hwnm ↦
      let hneq' := branch_hasForm_mono hwn hunp h₁ trivial hneq
      ⟨hneq'.mem_names, fun _ _ _ hfd ↦
        ⟨hasFormAt_of_findNode? hwnm hfd hneq', branch_names_mono hwn hunp h₂ hu, hwu⟩⟩
    exact ⟨m + 1, hm ▸ hasFormAt_addForm_self (branch_names_mono hwn hunp h₂ hu) _⟩

/-- Saturation of `dp` along `unprovableBranch`. -/
theorem branch_dp_sat {k₁ k₂ : ℕ} {w u : Name} {r : Term Var Con}
    (hcond : FrameCond.id ∈ C ∨ FrameCond.dd ∈ C)
    (ht : HasTermAt (unprovableBranch C mode G₀ k₁) w r)
    (hdp : dpSideCond C mode (unprovableBranch C mode G₀ k₂) w u) :
    ∃ n, HasTermAt (unprovableBranch C mode G₀ n) u r := by
  by_cases hwu : w = u
  · subst hwu; exact ⟨k₁, ht⟩
  · have hdp_m : ∀ m, k₂ ≤ m → dpSideCond C mode (unprovableBranch C mode G₀ m) w u := fun m h₂ ↦
      dpSideCond_mono_env (fun _ h ↦ branch_names_mono hwn hunp h₂ h)
        (branch_edges_mono hwn hunp h₂) hdp
    obtain ⟨m, hm, _, h₂⟩ := branch_cumul_at hwn hunp (.dp w u r) k₁ k₂ (P := fun G sg _ ↦
        (FrameCond.id ∈ C ∨ FrameCond.dd ∈ C) ∧ r ∈ sg ∧ u ∈ G.names ∧ w ≠ u ∧
          dpSideCond C mode G w u)
      (R := fun G ↦ G.addTerm u r) (fun _ ↦ rfl) fun m h₁ h₂ hwnm ↦
      let ht' := branch_hasTerm_mono hwn hunp h₁ ht
      ⟨ht'.mem_names, fun _ _ _ hfd ↦ ⟨hcond, hasTermAt_of_findNode? hwnm hfd ht',
        (dpSideCond_mem_names (hdp_m m h₂)).2, hwu, hdp_m m h₂⟩⟩
    exact ⟨m + 1, hm ▸ hasTermAt_addTerm_self (dpSideCond_mem_names (hdp_m m h₂)).2 r⟩

/-- Saturation of `d` along `unprovableBranch`. -/
theorem branch_d_sat {k : ℕ} {w : Name} (hser : FrameCond.serial ∈ C)
    (hw : w ∈ (unprovableBranch C mode G₀ k).names) :
    ∃ n u, (w, u) ∈ (unprovableBranch C mode G₀ n).edges := by
  obtain ⟨m, hm, hs⟩ := branch_task_at hwn hunp (.d w) k
  have hw' := branch_names_mono hwn hunp hm hw
  classical simp only [applyTask, hser, hw', and_self, ↓reduceIte, List.mem_singleton] at hs
  refine ⟨m + 1, freshName (unprovableBranch C mode G₀ m), ?_⟩
  rw [hs, NestedSequent.edges_addChild hw', NestedSequent.name_node]; exact Set.mem_insert _ _

/-- Saturation of `ne` along `unprovableBranch`. -/
theorem branch_ne_sat {k : ℕ} {w : Name} (hne : FrameCond.ne ∈ C)
    (hw : w ∈ (unprovableBranch C mode G₀ k).names) :
    ∃ n y, HasTermAt (unprovableBranch C mode G₀ n) w (.fvar y) := by
  obtain ⟨m, hm, hs⟩ := branch_task_at hwn hunp (.ne w) k
  have hw' := branch_names_mono hwn hunp hm hw
  classical simp only [applyTask, hne, hw', and_self, ↓reduceIte, List.mem_singleton] at hs
  exact ⟨m + 1, freshVar (unprovableBranch C mode G₀ m), hs ▸ hasTermAt_addTerm_self hw' _⟩

/-- Saturation of `cd` along `unprovableBranch`. -/
theorem branch_cd_sat {k : ℕ} {w : Name} (hcd : FrameCond.cd ∈ C)
    (hw : w ∈ (unprovableBranch C mode G₀ k).names) (r : Term Var Con) :
    ∃ n, HasTermAt (unprovableBranch C mode G₀ n) w r := by
  obtain ⟨m, hm, hs⟩ := branch_task_at hwn hunp (.cd w r) k
  have hw' := branch_names_mono hwn hunp hm hw
  classical simp only [applyTask, hcd, hw', and_self, ↓reduceIte, List.mem_singleton] at hs
  exact ⟨m + 1, hs ▸ hasTermAt_addTerm_self hw' r⟩
end
end SatHelpers
end PersistenceAndSaturation

end Papers.arxiv_2604_18403
