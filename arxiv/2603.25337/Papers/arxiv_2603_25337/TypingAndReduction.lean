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

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_25337.Syntax
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union

/-!
# Linear Typing, Weight Realizability, and Reduction Semantics (Section 2)

This module formalizes the second-order polymorphic linear type system (`HasTypeGen`,
`HasType`, `HasMonoType`), its structural and linearity invariants, weight-realizability
soundness (implying `no_general_duplication`, `main.tex:336`), and the one-step,
multi-step, and step-counted reduction semantics (`β₁`, `β₂`, `η₁`, `η₂`, `main.tex:184-194`)
for `arXiv:2603.25337`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Second-order polymorphic linear type system (Section 2, `main.tex:122-175`) -/

/-- Typing judgment `Γ ⊢ t : A` in the second-order polymorphic linear type system
(`main.tex:122-175`). When `mono = true`, every `∀-Inst` instantiation must be a free
type variable (`Ty.fvar`), capturing monomorphic typing (`main.tex:172-174`). -/
public inductive HasTypeGen (mono : Bool) : Ctx → Term → Ty → Prop where
  /-- `(Id)`: `x : A ⊢ x : A` (`main.tex:124`). -/
  | id {x : ℕ} {A : Ty} :
      A.LC →
      HasTypeGen mono [(x, A)] (.fvar x) A
  /-- `(Ex)`: exchange of adjacent bindings in the linear context (`main.tex:126-128`). -/
  | ex {Γ₁ Γ₂ : Ctx} {x y : ℕ} {A B C : Ty} {t : Term} :
      HasTypeGen mono (Γ₁ ++ (x, A) :: (y, B) :: Γ₂) t C →
      HasTypeGen mono (Γ₁ ++ (y, B) :: (x, A) :: Γ₂) t C
  /-- `(Abs)`: linear lambda abstraction (`main.tex:131-133`). -/
  | abs (L : Finset ℕ) {Γ : Ctx} {A B : Ty} {t : Term} :
      A.LC →
      (∀ x, x ∉ L → HasTypeGen mono ((x, A) :: Γ) (t.openTm (.fvar x)) B) →
      HasTypeGen mono Γ (.abs t) (.arr A B)
  /-- `(App)`: linear function application with disjoint contexts (`main.tex:135-138`). -/
  | app {Γ Δ : Ctx} {t s : Term} {A B : Ty} :
      HasTypeGen mono Γ t (.arr A B) →
      HasTypeGen mono Δ s A →
      Disjoint (ctxDom Γ) (ctxDom Δ) →
      HasTypeGen mono (Γ ++ Δ) (.app t s) B
  /-- `(Pair)`: linear pair introduction with disjoint contexts (`main.tex:141-144`). -/
  | pair {Γ Δ : Ctx} {s t : Term} {A B : Ty} :
      HasTypeGen mono Γ s A →
      HasTypeGen mono Δ t B →
      Disjoint (ctxDom Γ) (ctxDom Δ) →
      HasTypeGen mono (Γ ++ Δ) (.pair s t) (.prod A B)
  /-- `(Let)`: linear pair elimination with disjoint contexts (`main.tex:146-150`). -/
  | letPair (L : Finset ℕ) {Γ Δ : Ctx} {s t : Term} {A B C : Ty} :
      HasTypeGen mono Γ s (.prod A B) →
      (∀ x y, x ∉ L → y ∉ L → x ≠ y →
        HasTypeGen mono ((x, A) :: (y, B) :: Δ) (t.openPair (.fvar x) (.fvar y)) C) →
      Disjoint (ctxDom Γ) (ctxDom Δ) →
      HasTypeGen mono (Γ ++ Δ) (.letPair s t) C
  /-- `(∀-Inst)`: second-order type instantiation (`main.tex:153-155`). -/
  | allInst {Γ : Ctx} {s : Term} {A B : Ty} :
      HasTypeGen mono Γ s (.all A) →
      B.LC →
      (mono = true → ∃ b, B = .fvar b) →
      HasTypeGen mono Γ s (A.openTy B)
  /-- `(∀-Intro)`: second-order type generalization when `'a ∉ FTV(Γ)` (`main.tex:157-161`). -/
  | allIntro (L : Finset ℕ) {Γ : Ctx} {s : Term} {A : Ty} :
      (∀ a, a ∉ L → a ∉ ctxFtv Γ → HasTypeGen mono Γ s (A.openTy (.fvar a))) →
      HasTypeGen mono Γ s (.all A)

/-- General (polymorphic) linear typing judgment `Γ ⊢ t : A`. -/
public abbrev HasType : Ctx → Term → Ty → Prop :=
  HasTypeGen false

/-- Monomorphic linear typing judgment (`main.tex:172-174`): every `∀-Inst` instantiates
with a type variable. -/
public abbrev HasMonoType : Ctx → Term → Ty → Prop :=
  HasTypeGen true

namespace HasTypeGen

/-- Every monomorphically typed derivation is also a general polymorphic typing derivation. -/
public theorem mono_to_poly {Γ : Ctx} {t : Term} {A : Ty} (h : HasMonoType Γ t A) :
    HasType Γ t A := by
  induction h with
  | id hA => exact .id hA
  | ex _ ih => exact .ex ih
  | abs L hA _ ih => exact .abs L hA ih
  | app _ _ hdisj ih₁ ih₂ => exact .app ih₁ ih₂ hdisj
  | pair _ _ hdisj ih₁ ih₂ => exact .pair ih₁ ih₂ hdisj
  | letPair L _ _ hdisj ihs iht => exact .letPair L ihs iht hdisj
  | allInst _ hB _ ih => exact .allInst ih hB (by simp)
  | allIntro L _ ih => exact .allIntro L ih

/-- Arbitrary context permutation is admissible from `(Ex)`. -/
public theorem perm {mono : Bool} {Γ Δ : Ctx} {t : Term} {A : Ty}
    (hperm : Γ.Perm Δ) (ht : HasTypeGen mono Γ t A) : HasTypeGen mono Δ t A := by
  have hcons : ∀ (p : ℕ × Ty) {Γ₁ Δ₁ : Ctx},
      Γ₁.Perm Δ₁ → HasTypeGen mono (p :: Γ₁) t A → HasTypeGen mono (p :: Δ₁) t A := by
    intro p Γ₁ Δ₁ hp
    have : ∀ (pre : Ctx) {Γ₁ Δ₁ : Ctx},
        Γ₁.Perm Δ₁ → HasTypeGen mono (pre ++ Γ₁) t A → HasTypeGen mono (pre ++ Δ₁) t A := by
      intro pre Γ₁ Δ₁ hp
      induction hp generalizing pre with
      | nil => exact fun h ↦ h
      | @cons q l₁ l₂ _ ih =>
        intro h
        have h' : HasTypeGen mono ((pre ++ [q]) ++ l₁) t A := by simpa [List.append_assoc] using h
        simpa [List.append_assoc] using ih (pre ++ [q]) h'
      | swap q r l =>
        intro h
        rcases q with ⟨x, B⟩
        rcases r with ⟨y, C⟩
        exact .ex h
      | trans _ _ ih₁ ih₂ =>
        intro h
        exact ih₂ pre (ih₁ pre h)
    exact this [p] hp
  induction hperm with
  | nil => exact ht
  | cons p hp _ => exact hcons p hp ht
  | swap p q l =>
    rcases p with ⟨x, B⟩
    rcases q with ⟨y, C⟩
    exact .ex (Γ₁ := []) ht
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ ht)

/-- Context permutation applied to an application with a permuted context. -/
public theorem app_perm {mono : Bool} {Γ Δ Ξ : Ctx} {t s : Term} {A B : Ty}
    (hperm : (Γ ++ Δ).Perm Ξ) (ht : HasTypeGen mono Γ t (.arr A B))
    (hs : HasTypeGen mono Δ s A) (hdisj : Disjoint (ctxDom Γ) (ctxDom Δ)) :
    HasTypeGen mono Ξ (.app t s) B :=
  (HasTypeGen.app ht hs hdisj).perm hperm

/-- Typing an application to a closed argument (`Δ = []`). -/
public theorem app_closed_r {mono : Bool} {Γ : Ctx} {t s : Term} {A B : Ty}
    (ht : HasTypeGen mono Γ t (.arr A B)) (hs : HasTypeGen mono [] s A) :
    HasTypeGen mono Γ (.app t s) B := by
  simpa using HasTypeGen.app ht hs (by simp)

/-- Typing an application of a closed function (`Γ = []`). -/
public theorem app_closed_l {mono : Bool} {Δ : Ctx} {t s : Term} {A B : Ty}
    (ht : HasTypeGen mono [] t (.arr A B)) (hs : HasTypeGen mono Δ s A) :
    HasTypeGen mono Δ (.app t s) B := by
  simpa using HasTypeGen.app ht hs (by simp)

/-- Polymorphic instantiation of a term of base type `T_r` at any locally closed type `B`. -/
public theorem inst_baseType {Γ : Ctx} {t : Term} {r : ℕ} {B : Ty}
    (ht : HasType Γ t (Ty.baseType r)) (hB : B.LC) :
    HasType Γ t (Ty.iterArr r (.arr B B) (.arr B B)) := by
  rw [Ty.baseType_eq_all] at ht
  simpa only [Ty.openTy_baseType_body] using HasTypeGen.allInst ht hB (by simp)

/-- Monomorphic or polymorphic instantiation of `T_r` at a free type variable `'a`. -/
public theorem inst_baseType_fvar {mono : Bool} {Γ : Ctx} {t : Term} {r a : ℕ}
    (ht : HasTypeGen mono Γ t (Ty.baseType r)) :
    HasTypeGen mono Γ t (Ty.iterArr r (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a))) := by
  rw [Ty.baseType_eq_all] at ht
  simpa only [Ty.openTy_baseType_body] using
    HasTypeGen.allInst ht (B := .fvar a) trivial (fun _ ↦ ⟨a, rfl⟩)

private theorem exists_fresh_pair (L : Finset ℕ) :
    ∃ x y : ℕ, x ∉ L ∧ y ∉ L ∧ x ≠ y := by
  let x := freshNat L
  have hx : x ∉ L := freshNat_not_mem L
  let y := freshNat (insert x L)
  have hy' : y ∉ insert x L := freshNat_not_mem (insert x L)
  exact ⟨x, y, hx, fun hm ↦ hy' (Finset.mem_insert_of_mem hm),
    fun heq ↦ hy' (heq ▸ Finset.mem_insert_self x L)⟩

/-- Every well-typed term is locally closed. -/
public theorem lc_term {mono : Bool} {Γ : Ctx} {t : Term} {A : Ty}
    (h : HasTypeGen mono Γ t A) : t.LC := by
  induction h with
  | id _ => trivial
  | ex _ ih => exact ih
  | abs L _ _ ih =>
    exact Term.lcAt_of_openTmRec_fvar (ih (freshNat L) (freshNat_not_mem L))
  | app _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | pair _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | letPair L _ _ _ ihs iht =>
    rcases exists_fresh_pair L with ⟨x, y, hx, hy, hxy⟩
    have hlc := iht x y hx hy hxy
    have h1 : (Term.openTmRec _ 1 (.fvar x)).LCAt 1 := Term.lcAt_of_openTmRec_fvar hlc
    exact ⟨ihs, Term.lcAt_of_openTmRec_fvar h1⟩
  | allInst _ _ _ ih => exact ih
  | @allIntro L Γ _ _ _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    exact ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm))

/-- Every type derived by `HasTypeGen` is locally closed. -/
public theorem lc_ty {mono : Bool} {Γ : Ctx} {t : Term} {A : Ty}
    (h : HasTypeGen mono Γ t A) : A.LC := by
  induction h with
  | id hA => exact hA
  | ex _ ih => exact ih
  | abs L hA _ ih => exact ⟨hA, ih (freshNat L) (freshNat_not_mem L)⟩
  | app _ _ _ ih₁ _ => exact ih₁.2
  | pair _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | letPair L _ _ _ _ iht =>
    rcases exists_fresh_pair L with ⟨x, y, hx, hy, hxy⟩
    exact iht x y hx hy hxy
  | allInst _ hB _ ih => exact Ty.lc_openTy ih hB
  | @allIntro L Γ _ _ _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    exact Ty.lcAt_of_openTyRec_fvar
      (ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
        (fun hm ↦ ha (Finset.mem_union_right _ hm)))

/-- Linearity invariant: the term variables in `Γ` have no duplicates. -/
public theorem nodup_dom {mono : Bool} {Γ : Ctx} {t : Term} {A : Ty}
    (h : HasTypeGen mono Γ t A) : (Γ.map Prod.fst).Nodup := by
  induction h with
  | id _ => simp
  | @ex Γ₁ Γ₂ x y A B _ _ _ ih =>
    have hperm : ((Γ₁ ++ (x, A) :: (y, B) :: Γ₂).map Prod.fst).Perm
        ((Γ₁ ++ (y, B) :: (x, A) :: Γ₂).map Prod.fst) := by
      simp only [List.map_append, List.map_cons]
      exact (List.Perm.swap _ _ _).append_left _
    exact hperm.nodup_iff.mp ih
  | abs L _ _ ih =>
    have hnd := ih (freshNat L) (freshNat_not_mem L)
    exact (List.nodup_cons.mp hnd).2
  | app _ _ hdisj ih₁ ih₂ =>
    rw [List.map_append, List.nodup_append]
    refine ⟨ih₁, ih₂, fun a ha b hb heq ↦ ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  | pair _ _ hdisj ih₁ ih₂ =>
    rw [List.map_append, List.nodup_append]
    refine ⟨ih₁, ih₂, fun a ha b hb heq ↦ ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  | @letPair L Γ Δ _ _ _ _ _ _ _ hdisj ihs iht =>
    rcases exists_fresh_pair L with ⟨x, y, hx, hy, hxy⟩
    have ihΔ : (Δ.map Prod.fst).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp (iht x y hx hy hxy)).2).2
    rw [List.map_append, List.nodup_append]
    refine ⟨ihs, ihΔ, fun a ha b hb heq ↦ ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  | allInst _ _ _ ih => exact ih
  | @allIntro L Γ _ _ _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    exact ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm))

/-- Exact linearity of free variables: `t.fv = ctxDom Γ` for every derivation `Γ ⊢ t : A`. -/
public theorem fv_eq_dom {mono : Bool} {Γ : Ctx} {t : Term} {A : Ty}
    (h : HasTypeGen mono Γ t A) : t.fv = ctxDom Γ := by
  induction h with
  | id _ => simp
  | ex _ ih =>
    rw [ih]
    apply ctxDom_perm
    exact (List.Perm.swap _ _ _).append_left _
  | @abs L Γ A B t _ _ ih =>
    let x := freshNat (L ∪ t.fv ∪ ctxDom Γ)
    have hx : x ∉ L ∪ t.fv ∪ ctxDom Γ := freshNat_not_mem _
    have hxL : x ∉ L := fun hm ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hxt : x ∉ t.fv := fun hm ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hxG : x ∉ ctxDom Γ := fun hm ↦ hx (Finset.mem_union_right _ hm)
    have heq := ih x hxL
    simp only [ctxDom_cons] at heq
    ext z
    constructor
    · intro hz
      have h1 : z ∈ (t.openTm (.fvar x)).fv := Term.fv_subset_openTmRec t (.fvar x) 0 hz
      rw [heq, Finset.mem_insert] at h1
      exact h1.resolve_left (fun hzx ↦ hxt (hzx ▸ hz))
    · intro hz
      have hzx : z ≠ x := fun hzx ↦ hxG (hzx ▸ hz)
      have h1 : z ∈ (t.openTm (.fvar x)).fv := by
        rw [heq]; exact Finset.mem_insert_of_mem hz
      have h2 := Term.fv_openTmRec_subset t (.fvar x) 0 h1
      simp only [Term.fv_fvar, Finset.mem_union, Finset.mem_singleton] at h2
      exact h2.resolve_right hzx
  | app _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pair _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @letPair L Γ Δ s t A B C _ _ _ ihs iht =>
    let M := L ∪ t.fv ∪ ctxDom Δ
    let x := freshNat M
    have hxM : x ∉ M := freshNat_not_mem M
    let y := freshNat (insert x M)
    have hyM : y ∉ insert x M := freshNat_not_mem (insert x M)
    have hxy : x ≠ y := fun h ↦ hyM (h ▸ Finset.mem_insert_self x M)
    have hxL : x ∉ L := fun h ↦ hxM (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hxt : x ∉ t.fv := fun h ↦ hxM (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hxD : x ∉ ctxDom Δ := fun h ↦ hxM (Finset.mem_union_right _ h)
    have hyM' : y ∉ M := fun h ↦ hyM (Finset.mem_insert_of_mem h)
    have hyL : y ∉ L := fun h ↦ hyM' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hyt : y ∉ t.fv := fun h ↦ hyM' (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hyD : y ∉ ctxDom Δ := fun h ↦ hyM' (Finset.mem_union_right _ h)
    have heq := iht x y hxL hyL hxy
    simp only [ctxDom_cons] at heq
    have htfv : t.fv = ctxDom Δ := by
      ext z
      constructor
      · intro hz
        have h1 : z ∈ (t.openPair (.fvar x) (.fvar y)).fv :=
          Term.fv_subset_openTmRec _ (.fvar y) 0 (Term.fv_subset_openTmRec t (.fvar x) 1 hz)
        rw [heq, Finset.mem_insert, Finset.mem_insert] at h1
        rcases h1 with rfl | rfl | hmem
        · exact False.elim (hxt hz)
        · exact False.elim (hyt hz)
        · exact hmem
      · intro hz
        have hzx : z ≠ x := fun h ↦ hxD (h ▸ hz)
        have hzy : z ≠ y := fun h ↦ hyD (h ▸ hz)
        have h1 : z ∈ (t.openPair (.fvar x) (.fvar y)).fv := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
        have h2 := Term.fv_openTmRec_subset _ (.fvar y) 0 h1
        simp only [Term.fv_fvar, Finset.mem_union, Finset.mem_singleton] at h2
        have h3 := Term.fv_openTmRec_subset t (.fvar x) 1 (h2.resolve_right hzy)
        simp only [Term.fv_fvar, Finset.mem_union, Finset.mem_singleton] at h3
        exact h3.resolve_right hzx
    simp [ihs, htfv]
  | allInst _ _ _ ih => exact ih
  | @allIntro L Γ _ _ _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    exact ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm))

/-- Closed combinators (`[] ⊢ t : A`) have no free term variables. -/
public theorem fv_eq_empty_of_closed {mono : Bool} {t : Term} {A : Ty}
    (h : HasTypeGen mono [] t A) : t.fv = ∅ :=
  h.fv_eq_dom

end HasTypeGen

/-! ### Weight-realizability soundness and impossibility of general duplication (`main.tex:336`) -/

/-- Weight-realizability semantics of types: given an interpretation `ρ` of free type
variables as predicates on `ℕ` (allowed resource weights) and a stack `env` for bound type
variables, `Ty.WeightRealizes ρ env A w` holds when a linear value of type `A` may carry
weight `w`. -/
@[expose] public def Ty.WeightRealizes (ρ : ℕ → ℕ → Prop) : List (ℕ → Prop) → Ty → ℕ → Prop
  | env, .bvar k, w => (env.getD k (fun _ ↦ False)) w
  | _, .fvar a, w => ρ a w
  | env, .prod A B, w =>
      ∃ w₁ w₂, Ty.WeightRealizes ρ env A w₁ ∧ Ty.WeightRealizes ρ env B w₂ ∧ w = w₁ + w₂
  | env, .arr A B, c =>
      ∀ w, Ty.WeightRealizes ρ env A w → Ty.WeightRealizes ρ env B (w + c)
  | env, .all A, w =>
      ∀ P : ℕ → Prop, Ty.WeightRealizes ρ (P :: env) A w

/-- Context realizability at total weight `W`: the weights of bindings sum to `W`. -/
@[expose] public def CtxWeightRealizes (ρ : ℕ → ℕ → Prop) (Γ : Ctx) (W : ℕ) : Prop :=
  ∃ ws : List ℕ, List.Forall₂ (fun p w ↦ Ty.WeightRealizes ρ [] p.2 w) Γ ws ∧ W = ws.sum

private theorem weightRealizes_congr_fvar {ρ₁ ρ₂ : ℕ → ℕ → Prop} {env : List (ℕ → Prop)}
    {A : Ty} {w : ℕ} (h : ∀ a ∈ A.ftv, ρ₁ a = ρ₂ a) :
    Ty.WeightRealizes ρ₁ env A w ↔ Ty.WeightRealizes ρ₂ env A w := by
  induction A generalizing env w with
  | bvar _ => rfl
  | fvar a =>
    have ha : ρ₁ a = ρ₂ a := h a (Finset.mem_singleton_self a)
    simp [Ty.WeightRealizes, ha]
  | prod A B ihA ihB =>
    have hA : ∀ a ∈ A.ftv, ρ₁ a = ρ₂ a := fun a ha ↦ h a (Finset.mem_union_left _ ha)
    have hB : ∀ a ∈ B.ftv, ρ₁ a = ρ₂ a := fun a ha ↦ h a (Finset.mem_union_right _ ha)
    exact exists_congr fun w₁ ↦ exists_congr fun w₂ ↦
      and_congr (ihA hA) (and_congr (ihB hB) Iff.rfl)
  | arr A B ihA ihB =>
    have hA : ∀ a ∈ A.ftv, ρ₁ a = ρ₂ a := fun a ha ↦ h a (Finset.mem_union_left _ ha)
    have hB : ∀ a ∈ B.ftv, ρ₁ a = ρ₂ a := fun a ha ↦ h a (Finset.mem_union_right _ ha)
    exact forall_congr' fun u ↦ imp_congr (ihA hA) (ihB hB)
  | all A ih =>
    exact forall_congr' fun P ↦ ih h

private theorem weightRealizes_of_lcAt {ρ : ℕ → ℕ → Prop} {C : Ty} {k : ℕ}
    (e₁ e₂ : List (ℕ → Prop)) (u : ℕ) (hlc : C.LCAt k) (hlen : e₁.length = k) :
    Ty.WeightRealizes ρ (e₁ ++ e₂) C u ↔ Ty.WeightRealizes ρ e₁ C u := by
  induction C generalizing k e₁ e₂ u with
  | bvar i =>
    simp only [Ty.lcAt_bvar_iff] at hlc
    have hi : i < e₁.length := hlen ▸ hlc
    simp [Ty.WeightRealizes, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  | fvar _ => rfl
  | prod C D ihC ihD =>
    exact exists_congr fun w₁ ↦ exists_congr fun w₂ ↦
      and_congr (ihC e₁ e₂ w₁ hlc.1 hlen) (and_congr (ihD e₁ e₂ w₂ hlc.2 hlen) Iff.rfl)
  | arr C D ihC ihD =>
    exact forall_congr' fun v ↦
      imp_congr (ihC e₁ e₂ v hlc.1 hlen) (ihD e₁ e₂ (v + u) hlc.2 hlen)
  | all C ih =>
    exact forall_congr' fun P ↦ ih (P :: e₁) e₂ u hlc (by simp [hlen])

private theorem weightRealizes_openTyRec {ρ : ℕ → ℕ → Prop} (env : List (ℕ → Prop))
    {A B : Ty} (hA : A.LCAt (env.length + 1)) (hB : B.LC) {w : ℕ} :
    Ty.WeightRealizes ρ env (A.openTyRec env.length B) w ↔
      Ty.WeightRealizes ρ (env ++ [Ty.WeightRealizes ρ [] B]) A w := by
  induction A generalizing env w with
  | bvar i =>
    simp only [Ty.lcAt_bvar_iff] at hA
    simp only [Ty.openTyRec_bvar]
    by_cases hi : i = env.length
    · subst hi
      simp only [ite_true]
      have hB' : Ty.WeightRealizes ρ env B w ↔ Ty.WeightRealizes ρ [] B w := by
        simpa using weightRealizes_of_lcAt (ρ := ρ) [] env w hB rfl
      rw [hB']
      simp [Ty.WeightRealizes, List.getD_eq_getElem?_getD]
    · have hlt : i < env.length := by omega
      simp [hi, Ty.WeightRealizes, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  | fvar _ => rfl
  | prod A C ihA ihC =>
    exact exists_congr fun w₁ ↦ exists_congr fun w₂ ↦
      and_congr (ihA env hA.1) (and_congr (ihC env hA.2) Iff.rfl)
  | arr A C ihA ihC =>
    exact forall_congr' fun v ↦ imp_congr (ihA env hA.1) (ihC env hA.2)
  | all A ih =>
    exact forall_congr' fun P ↦ by
      have h' := ih (P :: env) (by simpa using hA) (w := w)
      simpa using h'

private theorem ctxWeightRealizes_congr {ρ₁ ρ₂ : ℕ → ℕ → Prop} {Γ : Ctx} {W : ℕ}
    (h : ∀ a ∈ ctxFtv Γ, ρ₁ a = ρ₂ a) :
    CtxWeightRealizes ρ₁ Γ W ↔ CtxWeightRealizes ρ₂ Γ W := by
  refine exists_congr fun ws ↦ and_congr ?_ Iff.rfl
  induction Γ generalizing ws with
  | nil => simp
  | cons p Γ ih =>
    rcases p with ⟨x, A⟩
    cases ws with
    | nil => simp
    | cons w ws =>
      simp only [List.forall₂_cons]
      have hA : ∀ a ∈ A.ftv, ρ₁ a = ρ₂ a := fun a ha ↦ h a (Finset.mem_union_left _ ha)
      have hΓ : ∀ a ∈ ctxFtv Γ, ρ₁ a = ρ₂ a := fun a ha ↦ h a (Finset.mem_union_right _ ha)
      exact and_congr (weightRealizes_congr_fvar hA) (ih hΓ ws)

private theorem forall₂_append {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

private theorem forall₂_append_left {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {r : List β} (h : List.Forall₂ R (l₁ ++ l₂) r) :
    ∃ r₁ r₂, List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂ ∧ r = r₁ ++ r₂ := by
  induction l₁ generalizing r with
  | nil => exact ⟨[], r, .nil, h, rfl⟩
  | cons a l₁ ih =>
    cases h with
    | cons hab htail =>
      rcases ih htail with ⟨r₁, r₂, h₁, h₂, rfl⟩
      exact ⟨_ :: r₁, r₂, .cons hab h₁, h₂, rfl⟩

private theorem ctxWeightRealizes_append {ρ : ℕ → ℕ → Prop} {Γ Δ : Ctx} {W : ℕ}
    (h : CtxWeightRealizes ρ (Γ ++ Δ) W) :
    ∃ W₁ W₂, CtxWeightRealizes ρ Γ W₁ ∧ CtxWeightRealizes ρ Δ W₂ ∧ W = W₁ + W₂ := by
  rcases h with ⟨ws, hfa, rfl⟩
  rcases forall₂_append_left hfa with ⟨ws₁, ws₂, h₁, h₂, rfl⟩
  exact ⟨ws₁.sum, ws₂.sum, ⟨ws₁, h₁, rfl⟩, ⟨ws₂, h₂, rfl⟩, List.sum_append⟩

/-- Soundness of weight-realizability for the second-order polymorphic linear type system:
every well-typed term preserves the total resource weight of its linear typing context. -/
public theorem HasTypeGen.weightRealizes {mono : Bool} {Γ : Ctx} {t : Term} {A : Ty}
    (ht : HasTypeGen mono Γ t A) :
    ∀ (ρ : ℕ → ℕ → Prop) (W : ℕ), CtxWeightRealizes ρ Γ W → Ty.WeightRealizes ρ [] A W := by
  induction ht with
  | id _ =>
    intro ρ W ⟨ws, hfa, hW⟩
    cases ws with
    | nil => cases hfa
    | cons w ws =>
      cases ws with
      | nil =>
        cases hfa with
        | cons hw _ => simpa [hW] using hw
      | cons _ _ =>
        cases hfa with
        | cons _ htail => cases htail
  | @ex Γ₁ Γ₂ x y A B _ _ _ ih =>
    intro ρ W ⟨ws, hfa, hW⟩
    rcases forall₂_append_left hfa with ⟨ws₁, ws₂, h₁, h₂, rfl⟩
    rcases ws₂ with _ | ⟨w₂, _ | ⟨w₁, ws₃⟩⟩
    · cases h₂
    · cases h₂ with | cons _ h' => cases h'
    · cases h₂ with
      | cons hw₂ h₂' =>
        cases h₂' with
        | cons hw₁ h₃ =>
          have hfa' : List.Forall₂ (fun (p : ℕ × Ty) w ↦ Ty.WeightRealizes ρ [] p.2 w)
              (Γ₁ ++ (x, A) :: (y, B) :: Γ₂) (ws₁ ++ w₁ :: w₂ :: ws₃) :=
            forall₂_append h₁ (List.Forall₂.cons hw₁ (List.Forall₂.cons hw₂ h₃))
          have hsum : (ws₁ ++ w₁ :: w₂ :: ws₃).sum = (ws₁ ++ w₂ :: w₁ :: ws₃).sum := by
            simp only [List.sum_append, List.sum_cons]
            omega
          exact ih ρ W ⟨ws₁ ++ w₁ :: w₂ :: ws₃, hfa', hW.trans hsum.symm⟩
  | abs L _ _ ih =>
    intro ρ W ⟨ws, hfa, hW⟩ w hw
    exact ih (freshNat L) (freshNat_not_mem L) ρ (w + W)
      ⟨w :: ws, List.Forall₂.cons hw hfa, by simp [hW]⟩
  | app _ _ _ ih₁ ih₂ =>
    intro ρ W hW
    rcases ctxWeightRealizes_append hW with ⟨W₁, W₂, h₁, h₂, rfl⟩
    have hf := ih₁ ρ W₁ h₁ W₂ (ih₂ ρ W₂ h₂)
    simpa [Nat.add_comm] using hf
  | pair _ _ _ ih₁ ih₂ =>
    intro ρ W hW
    rcases ctxWeightRealizes_append hW with ⟨W₁, W₂, h₁, h₂, rfl⟩
    exact ⟨W₁, W₂, ih₁ ρ W₁ h₁, ih₂ ρ W₂ h₂, rfl⟩
  | letPair L _ _ _ ihs iht =>
    intro ρ W hW
    rcases ctxWeightRealizes_append hW with ⟨W₁, W₂, h₁, ⟨ws₂, hfa₂, hW₂⟩, rfl⟩
    rcases ihs ρ W₁ h₁ with ⟨wa, wb, hwa, hwb, rfl⟩
    rcases HasTypeGen.exists_fresh_pair L with ⟨x, y, hx, hy, hxy⟩
    exact iht x y hx hy hxy ρ (wa + wb + W₂)
      ⟨wa :: wb :: ws₂, List.Forall₂.cons hwa (List.Forall₂.cons hwb hfa₂),
        by simp [hW₂, Nat.add_assoc]⟩
  | @allInst Γ s A B hder hB _ ih =>
    intro ρ W hW
    have hA_lc : A.LCAt 1 := hder.lc_ty
    have hall := ih ρ W hW (Ty.WeightRealizes ρ [] B)
    exact (weightRealizes_openTyRec (ρ := ρ) [] hA_lc hB).mpr hall
  | @allIntro L Γ s A hder ih =>
    intro ρ W hW P
    let a := freshNat (L ∪ ctxFtv Γ ∪ A.ftv)
    have ha : a ∉ L ∪ ctxFtv Γ ∪ A.ftv := freshNat_not_mem _
    have haL : a ∉ L := fun hm ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have haG : a ∉ ctxFtv Γ := fun hm ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have haA : a ∉ A.ftv := fun hm ↦ ha (Finset.mem_union_right _ hm)
    let ρ' : ℕ → ℕ → Prop := fun b u ↦ if b = a then P u else ρ b u
    have hG' : CtxWeightRealizes ρ' Γ W := by
      refine (ctxWeightRealizes_congr (ρ₁ := ρ) (ρ₂ := ρ') ?_).mp hW
      intro b hb
      have hba : b ≠ a := fun h ↦ haG (h ▸ hb)
      funext u
      simp [ρ', hba]
    have hA_lc : A.LCAt 1 := Ty.lcAt_of_openTyRec_fvar (hder a haL haG).lc_ty
    have hres := ih a haL haG ρ' W hG'
    have hopen := (weightRealizes_openTyRec (ρ := ρ') [] hA_lc (B := .fvar a) trivial).mp hres
    have hPeq : Ty.WeightRealizes ρ' [] (.fvar a) = P := by
      funext u
      simp [Ty.WeightRealizes, ρ']
    rw [hPeq] at hopen
    refine (weightRealizes_congr_fvar (ρ₁ := ρ') (ρ₂ := ρ) ?_).mp hopen
    intro b hb
    have hba : b ≠ a := fun h ↦ haA (h ▸ hb)
    funext u
    simp [ρ', hba]

/-- Impossibility of unrestricted polymorphic duplication (`main.tex:336`):
no closed linear term can be typed with `∀ 'a. 'a -> 'a * 'a`. -/
public theorem no_general_duplication :
    ¬ ∃ t : Term, HasType [] t (.all (.arr (.bvar 0) (.prod (.bvar 0) (.bvar 0)))) := by
  rintro ⟨t, ht⟩
  have h0 : CtxWeightRealizes (fun _ _ ↦ False) [] 0 := ⟨[], List.Forall₂.nil, rfl⟩
  have hreal := ht.weightRealizes (fun _ _ ↦ False) 0 h0 (fun w ↦ w = 1) 1 rfl
  dsimp only [Ty.WeightRealizes, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some] at hreal
  rcases hreal with ⟨w₁, w₂, rfl, rfl, hsum⟩
  omega

/-! ### Reduction rules (`β₁`, `β₂`, `η₁`, `η₂`) and congruence closure (`main.tex:184-194`) -/

/-- Generic one-step congruence closure of a head reduction rule `R` over all term constructors. -/
public inductive CongClosure (R : Term → Term → Prop) : Term → Term → Prop where
  /-- Head reduction step. -/
  | head {t t' : Term} : R t t' → CongClosure R t t'
  /-- Reduction in the function position of an application. -/
  | appL {t t' s : Term} : CongClosure R t t' → s.LC → CongClosure R (.app t s) (.app t' s)
  /-- Reduction in the argument position of an application. -/
  | appR {t s s' : Term} : t.LC → CongClosure R s s' → CongClosure R (.app t s) (.app t s')
  /-- Reduction under a lambda binder (cofinite quantification). -/
  | abs (L : Finset ℕ) {t t' : Term} :
      (∀ x, x ∉ L → CongClosure R (t.openTm (.fvar x)) (t'.openTm (.fvar x))) →
      CongClosure R (.abs t) (.abs t')
  /-- Reduction in the first component of a pair. -/
  | pairL {s s' t : Term} : CongClosure R s s' → t.LC → CongClosure R (.pair s t) (.pair s' t)
  /-- Reduction in the second component of a pair. -/
  | pairR {s t t' : Term} : s.LC → CongClosure R t t' → CongClosure R (.pair s t) (.pair s t')
  /-- Reduction in the scrutinee of `let val (x, y) = s in t end`. -/
  | letPairL {s s' t : Term} :
      CongClosure R s s' → t.LCAt 2 → CongClosure R (.letPair s t) (.letPair s' t)
  /-- Reduction in the body of `let val (x, y) = s in t end` (cofinite quantification). -/
  | letPairR (L : Finset ℕ) {s t t' : Term} :
      s.LC →
      (∀ x y, x ∉ L → y ∉ L → x ≠ y →
        CongClosure R (t.openPair (.fvar x) (.fvar y)) (t'.openPair (.fvar x) (.fvar y))) →
      CongClosure R (.letPair s t) (.letPair s t')

/-- Head `β₁`-reduction: `(fn x => t) s ⇒ t[s/x]` (`main.tex:185`). -/
public inductive Beta1Head : Term → Term → Prop where
  | beta1 {t s : Term} : t.LCAt 1 → s.LC → Beta1Head (.app (.abs t) s) (t.openTm s)

/-- Head `β₂`-reduction: `let val (x, y) = (u, v) in w end ⇒ w[u/x, v/y]` (`main.tex:186`). -/
public inductive Beta2Head : Term → Term → Prop where
  | beta2 {u v w : Term} :
      u.LC → v.LC → w.LCAt 2 → Beta2Head (.letPair (.pair u v) w) (w.openPair u v)

/-- Head `η₁`-reduction: `fn x => (t x) ⇒ t` with `x ∉ FV(t)` (`main.tex:187`). -/
public inductive Eta1Head : Term → Term → Prop where
  | eta1 {t : Term} : t.LC → Eta1Head (.abs (.app t (.bvar 0))) t

/-- Head `η₂`-reduction: `let val (x, y) = t in (x, y) end ⇒ t` (`main.tex:188`). -/
public inductive Eta2Head : Term → Term → Prop where
  | eta2 {t : Term} : t.LC → Eta2Head (.letPair t (.pair (.bvar 1) (.bvar 0))) t

/-- Combined head `β`-reduction (`β₁ ∪ β₂`). -/
@[expose] public def BetaHead (t t' : Term) : Prop :=
  Beta1Head t t' ∨ Beta2Head t t'

/-- Combined head `βη`-reduction (`β₁ ∪ β₂ ∪ η₁ ∪ η₂`). -/
@[expose] public def BetaEtaHead (t t' : Term) : Prop :=
  Beta1Head t t' ∨ Beta2Head t t' ∨ Eta1Head t t' ∨ Eta2Head t t'

/-- One-step full `β₁`-reduction (`main.tex:185`). -/
public abbrev StepBeta1 : Term → Term → Prop := CongClosure Beta1Head

/-- One-step full `β₂`-reduction (`main.tex:186`). -/
public abbrev StepBeta2 : Term → Term → Prop := CongClosure Beta2Head

/-- One-step full `β₁β₂`-reduction (`main.tex:185-186, 193`). -/
public abbrev StepBeta : Term → Term → Prop := CongClosure BetaHead

/-- One-step full `η₁`-reduction (`main.tex:187`). -/
public abbrev StepEta1 : Term → Term → Prop := CongClosure Eta1Head

/-- One-step full `η₂`-reduction (`main.tex:188`). -/
public abbrev StepEta2 : Term → Term → Prop := CongClosure Eta2Head

/-- One-step full `βη`-reduction (`main.tex:185-188`). -/
public abbrev StepBetaEta : Term → Term → Prop := CongClosure BetaEtaHead

namespace CongClosure

/-- Monotonicity of congruence closure in the head relation. -/
public theorem mono {R₁ R₂ : Term → Term → Prop} (himp : ∀ a b, R₁ a b → R₂ a b)
    {t t' : Term} (h : CongClosure R₁ t t') : CongClosure R₂ t t' := by
  induction h with
  | head hr => exact .head (himp _ _ hr)
  | appL _ hs ih => exact .appL ih hs
  | appR ht _ ih => exact .appR ht ih
  | abs L _ ih => exact .abs L ih
  | pairL _ ht ih => exact .pairL ih ht
  | pairR hs _ ih => exact .pairR hs ih
  | letPairL _ ht ih => exact .letPairL ih ht
  | letPairR L hs _ ih => exact .letPairR L hs ih

/-- Both endpoints of `CongClosure R` are locally closed if `R` relates only locally closed
terms. -/
public theorem lc {R : Term → Term → Prop} (hR : ∀ a b, R a b → a.LC ∧ b.LC)
    {t t' : Term} (h : CongClosure R t t') : t.LC ∧ t'.LC := by
  induction h with
  | head hr => exact hR _ _ hr
  | appL _ hs ih => exact ⟨⟨ih.1, hs⟩, ⟨ih.2, hs⟩⟩
  | appR ht _ ih => exact ⟨⟨ht, ih.1⟩, ⟨ht, ih.2⟩⟩
  | abs L _ ih =>
    have ⟨h₁, h₂⟩ := ih (freshNat L) (freshNat_not_mem L)
    exact ⟨Term.lcAt_of_openTmRec_fvar h₁, Term.lcAt_of_openTmRec_fvar h₂⟩
  | pairL _ ht ih => exact ⟨⟨ih.1, ht⟩, ⟨ih.2, ht⟩⟩
  | pairR hs _ ih => exact ⟨⟨hs, ih.1⟩, ⟨hs, ih.2⟩⟩
  | letPairL _ ht ih => exact ⟨⟨ih.1, ht⟩, ⟨ih.2, ht⟩⟩
  | letPairR L hs _ ih =>
    let x := freshNat L
    have hx : x ∉ L := freshNat_not_mem L
    let y := freshNat (insert x L)
    have hy' : y ∉ insert x L := freshNat_not_mem (insert x L)
    have hy : y ∉ L := fun hm ↦ hy' (Finset.mem_insert_of_mem hm)
    have hxy : x ≠ y := fun heq ↦ hy' (heq ▸ Finset.mem_insert_self x L)
    have ⟨h₁, h₂⟩ := ih x y hx hy hxy
    exact ⟨⟨hs, Term.lcAt_of_openTmRec_fvar (Term.lcAt_of_openTmRec_fvar h₁)⟩,
      ⟨hs, Term.lcAt_of_openTmRec_fvar (Term.lcAt_of_openTmRec_fvar h₂)⟩⟩

/-- Equivariance under free-variable renaming `substTm x (.fvar y)`. -/
public theorem subst_fvar {R : Term → Term → Prop}
    (hR : ∀ a b x y, R a b → R (a.substTm x (.fvar y)) (b.substTm x (.fvar y)))
    {t t' : Term} (h : CongClosure R t t') (x y : ℕ) :
    CongClosure R (t.substTm x (.fvar y)) (t'.substTm x (.fvar y)) := by
  induction h with
  | head hr => exact .head (hR _ _ x y hr)
  | appL _ hs ih => exact .appL ih (Term.lcAt_substTm hs trivial)
  | appR ht _ ih => exact .appR (Term.lcAt_substTm ht trivial) ih
  | abs L _ ih =>
    refine .abs (insert x L) fun z hz ↦ ?_
    have hzx : z ≠ x := fun heq ↦ hz (heq ▸ Finset.mem_insert_self x L)
    have hzL : z ∉ L := fun hm ↦ hz (Finset.mem_insert_of_mem hm)
    have h1 := ih z hzL
    simpa [Term.substTm_openTm (u := .fvar y) trivial, hzx] using h1
  | pairL _ ht ih => exact .pairL ih (Term.lcAt_substTm ht trivial)
  | pairR hs _ ih => exact .pairR (Term.lcAt_substTm hs trivial) ih
  | letPairL _ ht ih => exact .letPairL ih (Term.lcAt_substTm ht trivial)
  | letPairR L hs _ ih =>
    refine .letPairR (insert x L) (Term.lcAt_substTm hs trivial) fun u v hu hv huv ↦ ?_
    have hux : u ≠ x := fun heq ↦ hu (heq ▸ Finset.mem_insert_self x L)
    have hvx : v ≠ x := fun heq ↦ hv (heq ▸ Finset.mem_insert_self x L)
    have huL : u ∉ L := fun hm ↦ hu (Finset.mem_insert_of_mem hm)
    have hvL : v ∉ L := fun hm ↦ hv (Finset.mem_insert_of_mem hm)
    have h1 := ih u v huL hvL huv
    simpa [Term.substTm_openPair (w := .fvar y) trivial, hux, hvx] using h1

/-- Closing a single free variable lifts a one-step reduction under `.abs`. -/
public theorem abs_close {R : Term → Term → Prop}
    (hR_lc : ∀ a b, R a b → a.LC ∧ b.LC)
    (hR_ren : ∀ a b x y, R a b → R (a.substTm x (.fvar y)) (b.substTm x (.fvar y)))
    {t t' : Term} (x : ℕ) (h : CongClosure R t t') :
    CongClosure R (.abs (t.closeTm x)) (.abs (t'.closeTm x)) := by
  have ⟨ht, ht'⟩ := h.lc hR_lc
  refine .abs ∅ fun y _ ↦ ?_
  rw [Term.openTm_closeTm ht, Term.openTm_closeTm ht']
  exact h.subst_fvar hR_ren x y

/-- Closing two distinct free variables lifts a one-step reduction into the body of `.letPair`. -/
public theorem letPair_close {R : Term → Term → Prop}
    (hR_lc : ∀ a b, R a b → a.LC ∧ b.LC)
    (hR_ren : ∀ a b x y, R a b → R (a.substTm x (.fvar y)) (b.substTm x (.fvar y)))
    {s t t' : Term} {x y : ℕ} (hs : s.LC) (hxy : x ≠ y) (h : CongClosure R t t') :
    CongClosure R (.letPair s (t.closePair x y)) (.letPair s (t'.closePair x y)) := by
  have ⟨ht, ht'⟩ := h.lc hR_lc
  refine .letPairR {x, y} hs fun x' y' hx' hy' _ ↦ ?_
  have hyx' : y ∉ (Term.fvar x').fv := by
    simp only [Term.fv_fvar, Finset.mem_singleton]
    intro heq
    exact hx' (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rw [Term.openPair_closePair (u := .fvar x') ht trivial hxy hyx',
    Term.openPair_closePair (u := .fvar x') ht' trivial hxy hyx']
  exact (h.subst_fvar hR_ren x x').subst_fvar hR_ren y y'

end CongClosure

/-! ### Head-relation properties and standard congruence lifting -/

/-- `Beta1Head` relates only locally closed terms. -/
public theorem Beta1Head.lc {a b : Term} (h : Beta1Head a b) : a.LC ∧ b.LC := by
  cases h with
  | beta1 ht hs => exact ⟨⟨ht, hs⟩, Term.lc_openTm ht hs⟩

/-- `Beta1Head` is equivariant under free-variable renaming. -/
public theorem Beta1Head.subst_fvar {a b : Term} (x y : ℕ) (h : Beta1Head a b) :
    Beta1Head (a.substTm x (.fvar y)) (b.substTm x (.fvar y)) := by
  cases h with
  | beta1 ht hs =>
    rw [Term.substTm_openTm (u := .fvar y) trivial]
    exact .beta1 (Term.lcAt_substTm ht trivial) (Term.lcAt_substTm hs trivial)

/-- `Beta2Head` relates only locally closed terms. -/
public theorem Beta2Head.lc {a b : Term} (h : Beta2Head a b) : a.LC ∧ b.LC := by
  cases h with
  | beta2 hu hv hw => exact ⟨⟨⟨hu, hv⟩, hw⟩, Term.lc_openPair hw hu hv⟩

/-- `Beta2Head` is equivariant under free-variable renaming. -/
public theorem Beta2Head.subst_fvar {a b : Term} (x y : ℕ) (h : Beta2Head a b) :
    Beta2Head (a.substTm x (.fvar y)) (b.substTm x (.fvar y)) := by
  cases h with
  | beta2 hu hv hw =>
    rw [Term.substTm_openPair (w := .fvar y) trivial]
    exact .beta2 (Term.lcAt_substTm hu trivial) (Term.lcAt_substTm hv trivial)
      (Term.lcAt_substTm hw trivial)

/-- `Eta1Head` relates only locally closed terms. -/
public theorem Eta1Head.lc {a b : Term} (h : Eta1Head a b) : a.LC ∧ b.LC := by
  cases h with
  | eta1 ht => exact ⟨⟨Term.lcAt_mono ht (Nat.zero_le 1), Nat.zero_lt_one⟩, ht⟩

/-- `Eta1Head` is equivariant under free-variable renaming. -/
public theorem Eta1Head.subst_fvar {a b : Term} (x y : ℕ) (h : Eta1Head a b) :
    Eta1Head (a.substTm x (.fvar y)) (b.substTm x (.fvar y)) := by
  cases h with
  | eta1 ht => exact .eta1 (Term.lcAt_substTm ht trivial)

/-- `Eta2Head` relates only locally closed terms. -/
public theorem Eta2Head.lc {a b : Term} (h : Eta2Head a b) : a.LC ∧ b.LC := by
  cases h with
  | eta2 ht => exact ⟨⟨ht, ⟨Nat.one_lt_two, Nat.zero_lt_two⟩⟩, ht⟩

/-- `Eta2Head` is equivariant under free-variable renaming. -/
public theorem Eta2Head.subst_fvar {a b : Term} (x y : ℕ) (h : Eta2Head a b) :
    Eta2Head (a.substTm x (.fvar y)) (b.substTm x (.fvar y)) := by
  cases h with
  | eta2 ht => exact .eta2 (Term.lcAt_substTm ht trivial)

/-- `BetaHead` relates only locally closed terms. -/
public theorem BetaHead.lc {a b : Term} (h : BetaHead a b) : a.LC ∧ b.LC :=
  h.elim Beta1Head.lc Beta2Head.lc

/-- `BetaHead` is equivariant under free-variable renaming. -/
public theorem BetaHead.subst_fvar {a b : Term} (x y : ℕ) (h : BetaHead a b) :
    BetaHead (a.substTm x (.fvar y)) (b.substTm x (.fvar y)) :=
  h.elim (fun h1 ↦ Or.inl (h1.subst_fvar x y)) (fun h2 ↦ Or.inr (h2.subst_fvar x y))

/-- Every `StepBeta1` step is a `StepBeta` step. -/
public theorem StepBeta.of_beta1 {t t' : Term} (h : StepBeta1 t t') : StepBeta t t' :=
  h.mono fun _ _ hr ↦ Or.inl hr

/-- Every `StepBeta2` step is a `StepBeta` step. -/
public theorem StepBeta.of_beta2 {t t' : Term} (h : StepBeta2 t t') : StepBeta t t' :=
  h.mono fun _ _ hr ↦ Or.inr hr

/-- Every `StepBeta` step is a `StepBetaEta` step. -/
public theorem StepBetaEta.of_beta {t t' : Term} (h : StepBeta t t') : StepBetaEta t t' :=
  h.mono fun _ _ hr ↦ hr.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))

/-- Multi-step `StepBeta1` lifts to multi-step `StepBeta`. -/
public theorem ReflTransGen.beta_of_beta1 {t t' : Term}
    (h : Relation.ReflTransGen StepBeta1 t t') : Relation.ReflTransGen StepBeta t t' :=
  Relation.ReflTransGen.mono (fun _ _ ↦ StepBeta.of_beta1) t t' h

/-- Multi-step `StepBeta2` lifts to multi-step `StepBeta`. -/
public theorem ReflTransGen.beta_of_beta2 {t t' : Term}
    (h : Relation.ReflTransGen StepBeta2 t t') : Relation.ReflTransGen StepBeta t t' :=
  Relation.ReflTransGen.mono (fun _ _ ↦ StepBeta.of_beta2) t t' h

/-- Lifting multi-step `CongClosure R` into the left side of an application. -/
public theorem ReflTransGen.cong_appL {R : Term → Term → Prop} {t t' s : Term}
    (h : Relation.ReflTransGen (CongClosure R) t t') (hs : s.LC) :
    Relation.ReflTransGen (CongClosure R) (.app t s) (.app t' s) :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.app u s)
    (fun _ _ hr ↦ CongClosure.appL hr hs) t t' h

/-- Lifting multi-step `CongClosure R` into the right side of an application. -/
public theorem ReflTransGen.cong_appR {R : Term → Term → Prop} {t s s' : Term}
    (ht : t.LC) (h : Relation.ReflTransGen (CongClosure R) s s') :
    Relation.ReflTransGen (CongClosure R) (.app t s) (.app t s') :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.app t u)
    (fun _ _ hr ↦ CongClosure.appR ht hr) s s' h

/-- Lifting multi-step `CongClosure R` into `appList` head. -/
public theorem ReflTransGen.cong_appList_head {R : Term → Term → Prop} {t t' : Term}
    {ss : List Term} (h : Relation.ReflTransGen (CongClosure R) t t')
    (hss : ∀ s ∈ ss, s.LC) :
    Relation.ReflTransGen (CongClosure R) (Term.appList t ss) (Term.appList t' ss) := by
  induction ss generalizing t t' with
  | nil => exact h
  | cons s ss ih =>
    exact ih (ReflTransGen.cong_appL h (hss s List.mem_cons_self))
      (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu))

/-- Lifting multi-step `CongClosure R` into the first component of a pair. -/
public theorem ReflTransGen.cong_pairL {R : Term → Term → Prop} {s s' t : Term}
    (h : Relation.ReflTransGen (CongClosure R) s s') (ht : t.LC) :
    Relation.ReflTransGen (CongClosure R) (.pair s t) (.pair s' t) :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.pair u t)
    (fun _ _ hr ↦ CongClosure.pairL hr ht) s s' h

/-- Lifting multi-step `CongClosure R` into the second component of a pair. -/
public theorem ReflTransGen.cong_pairR {R : Term → Term → Prop} {s t t' : Term}
    (hs : s.LC) (h : Relation.ReflTransGen (CongClosure R) t t') :
    Relation.ReflTransGen (CongClosure R) (.pair s t) (.pair s t') :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.pair s u)
    (fun _ _ hr ↦ CongClosure.pairR hs hr) t t' h

/-- Lifting multi-step `CongClosure R` into the scrutinee of `letPair`. -/
public theorem ReflTransGen.cong_letPairL {R : Term → Term → Prop} {s s' t : Term}
    (h : Relation.ReflTransGen (CongClosure R) s s') (ht : t.LCAt 2) :
    Relation.ReflTransGen (CongClosure R) (.letPair s t) (.letPair s' t) :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.letPair u t)
    (fun _ _ hr ↦ CongClosure.letPairL hr ht) s s' h

/-- Lifting multi-step `StepBeta1` under `.abs` by closing a free variable `x`. -/
public theorem ReflTransGen.beta1_abs_close {t t' : Term} (x : ℕ)
    (h : Relation.ReflTransGen StepBeta1 t t') :
    Relation.ReflTransGen StepBeta1 (.abs (t.closeTm x)) (.abs (t'.closeTm x)) :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.abs (u.closeTm x))
    (fun _ _ hr ↦ CongClosure.abs_close (fun _ _ ↦ Beta1Head.lc)
      (fun _ _ ↦ Beta1Head.subst_fvar) x hr) t t' h

/-- Lifting multi-step `StepBeta` under `.abs` by closing a free variable `x`. -/
public theorem ReflTransGen.beta_abs_close {t t' : Term} (x : ℕ)
    (h : Relation.ReflTransGen StepBeta t t') :
    Relation.ReflTransGen StepBeta (.abs (t.closeTm x)) (.abs (t'.closeTm x)) :=
  Relation.ReflTransGen.lift (fun u : Term ↦ Term.abs (u.closeTm x))
    (fun _ _ hr ↦ CongClosure.abs_close (fun _ _ ↦ BetaHead.lc)
      (fun _ _ ↦ BetaHead.subst_fvar) x hr) t t' h

/-- Lifting exact step-counted `StepBeta1` into the left side of an application. -/
public theorem RelatesInSteps.beta1_appL {t t' s : Term} {n : ℕ}
    (h : Relation.RelatesInSteps StepBeta1 t t' n) (hs : s.LC) :
    Relation.RelatesInSteps StepBeta1 (.app t s) (.app t' s) n :=
  Relation.RelatesInSteps.map (r' := StepBeta1) (fun u ↦ Term.app u s)
    (fun _ _ hr ↦ CongClosure.appL hr hs) h

/-- Lifting exact step-counted `StepBeta1` into the right side of an application. -/
public theorem RelatesInSteps.beta1_appR {t s s' : Term} {n : ℕ}
    (ht : t.LC) (h : Relation.RelatesInSteps StepBeta1 s s' n) :
    Relation.RelatesInSteps StepBeta1 (.app t s) (.app t s') n :=
  Relation.RelatesInSteps.map (r' := StepBeta1) (fun u ↦ Term.app t u)
    (fun _ _ hr ↦ CongClosure.appR ht hr) h

/-- Lifting exact step-counted `StepBeta1` under `.abs` by closing a free variable `x`. -/
public theorem RelatesInSteps.beta1_abs_close {t t' : Term} {n : ℕ} (x : ℕ)
    (h : Relation.RelatesInSteps StepBeta1 t t' n) :
    Relation.RelatesInSteps StepBeta1 (.abs (t.closeTm x)) (.abs (t'.closeTm x)) n :=
  Relation.RelatesInSteps.map (r' := StepBeta1) (fun u ↦ Term.abs (u.closeTm x))
    (fun _ _ hr ↦ CongClosure.abs_close (fun _ _ ↦ Beta1Head.lc)
      (fun _ _ ↦ Beta1Head.subst_fvar) x hr) h

end Papers.arxiv_2603_25337
