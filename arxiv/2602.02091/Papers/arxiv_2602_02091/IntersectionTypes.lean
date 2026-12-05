module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02091.IntersectionSound
import Papers.arxiv_2602_02091.SemanticGadgets
import Papers.arxiv_2602_02091.TermCoding

/-!
# Intersection Type Inhabitation Equivalence (`prop:uniform` (3), `xmp:inh_Q`, `xmp:inh_R`)

This module completes the equivalence `SSTS01 R ↔ ITyInhabited (uniformITy R)` (Proposition
`prop:uniform`, `(1) ↔ (3)`) and verifies Examples `xmp:inh_Q` and `xmp:inh_R` from Section 5
of `arXiv:2602.02091`.

## Main results

* `Papers.arxiv_2602_02091.ssts01_iff_ityInhabited`: `SSTS01 R ↔ ITyInhabited (uniformITy R)`.
* `Papers.arxiv_2602_02091.exampleInhQ_judgments`, `exampleInhR_judgments`: Examples
  `xmp:inh_Q` and `xmp:inh_R`.
* `Papers.arxiv_2602_02091.exists_ityped_betaStep_self`: witness that Bakel's `n ≥ 0`
  empty-intersection system admits a self-looping β-reduction while remaining weakly normalizing.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

private def iArity : ITy → ℕ
  | .atom _ => 0
  | .arrow _ cod => iArity cod + 1

private lemma iArity_iArrList (φss : List (List ITy)) (ψ : ITy) :
    iArity (iArrList φss ψ) = φss.length + iArity ψ := by
  induction φss with
  | nil => simp
  | cons _ _ ih => simp [iArity, ih]; omega

private lemma iGammaWithY_assump_arity_le_two {R : SSTS} {m t x : ℕ} {θ : ITy}
    (h : HasAssump (iGammaWithY R m t) x θ) : iArity θ ≤ 2 := by
  rcases iGammaWithY_assump_cases h with
      ⟨j, _, _, rfl⟩ | ⟨k, _, _, hmem⟩ | ⟨_, hmem⟩ | ⟨_, rfl⟩ | ⟨_, hmem⟩ | ⟨_, rfl⟩
  · rcases posAtom_isPos j t with h | h | h <;> rw [h] <;> decide
  · rcases mem_ityR_iff.mp hmem with rfl | rfl | ⟨s, _, rfl⟩ <;> simp [iArr2_eq, iArity, atomSym_eq]
  · simp only [ityZ0_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [iArr2_eq, iArity, atomSym_eq, atomDollar_eq]
  · simp [iArity, atomSym_eq]
  · simp only [ityZStar_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [iArr2_eq, iArity, atomSym_eq, atomDollar_eq]
  · simp [iArity, atomGoal_eq]

private lemma normal_is_abs_of_arity_ge_three {R : SSTS} {Γ : ICtx} {M : LTerm} {φs : List ITy}
    {ψ : ITy} (hsub : SubICtx Γ (iGammaWithY R 1 0)) (har : 3 ≤ iArity (ITy.arrow φs ψ))
    (hnorm : IsNormal M) (hty : ITyping Γ M (ITy.arrow φs ψ)) :
    ∃ M₀ : LTerm, M = M₀.abs := by
  rcases hnorm.cases hty.lc with ⟨M₀, rfl, _⟩ | ⟨x, args, rfl, _⟩
  · exact ⟨M₀, rfl⟩
  · obtain ⟨φss, _, hx, _⟩ := ityping_multiApp_fvar_inv hty
    have hle := iGammaWithY_assump_arity_le_two (hsub x _ hx)
    rw [iArity_iArrList] at hle; omega

private lemma peel_prefix {R : SSTS} :
    ∀ (xs : List ℕ) (doms : List (List ITy)) (Γ : ICtx) (M : LTerm),
      xs.length = doms.length →
      xs.Nodup →
      (∀ x ∈ xs, x ∉ iCtxDom Γ) →
      (∀ (x : ℕ) (θ : ITy), (∃ φs, (xs.zip doms).lookup x = some φs ∧ θ ∈ φs) ∨ HasAssump Γ x θ →
        HasAssump (iGammaWithY R 1 0) x θ) →
      IsNormal M →
      ITyping Γ M (iArrList doms (ITy.arrow (ityZStar (maxSymbol R))
        (iArr1 atomPosBullet (atomDollar (maxSymbol R))))) →
      ITyping Γ M (iArrList doms (ITy.arrow (ityZStar (maxSymbol R))
        (iArr1 atomPos1 (atomSym 0)))) →
      ITyping Γ M (iArrList doms (ITy.arrow (ityZStar (maxSymbol R))
        (iArr1 atomPos0 (atomSym 1)))) →
      ∃ B : LTerm, IsNormal B ∧
        ITyping ((xs.zip doms).reverse ++ Γ) B
          (ITy.arrow (ityZStar (maxSymbol R)) (iArr1 atomPosBullet (atomDollar (maxSymbol R)))) ∧
        ITyping ((xs.zip doms).reverse ++ Γ) B
          (ITy.arrow (ityZStar (maxSymbol R)) (iArr1 atomPos1 (atomSym 0))) ∧
        ITyping ((xs.zip doms).reverse ++ Γ) B
          (ITy.arrow (ityZStar (maxSymbol R)) (iArr1 atomPos0 (atomSym 1))) := by
  intro xs
  induction xs with
  | nil =>
    intro doms Γ M hlen _ _ _ hnorm h0 h1 h2
    cases doms with
    | cons _ _ => simp at hlen
    | nil => exact ⟨M, hnorm, h0, h1, h2⟩
  | cons x xs ih =>
    intro doms Γ M hlen hnd hfresh hsubAll hnorm h0 h1 h2
    cases doms with
    | nil => simp at hlen
    | cons φs doms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hnd' := List.nodup_cons.mp hnd
      have hsubΓ : SubICtx Γ (iGammaWithY R 1 0) := fun z θ h ↦ hsubAll z θ (Or.inr h)
      have har : 3 ≤ iArity (iArrList (φs :: doms) (ITy.arrow (ityZStar (maxSymbol R))
          (iArr1 atomPosBullet (atomDollar (maxSymbol R))))) := by
        simp only [iArrList_cons, iArity, iArity_iArrList, iArr1_eq, atomDollar_eq, atomSym_eq]
        omega
      obtain ⟨M₀, rfl⟩ := normal_is_abs_of_arity_ge_three hsubΓ har hnorm h0
      have hxΓ : x ∉ iCtxDom Γ := hfresh x List.mem_cons_self
      have h0' := ityping_abs_open_fresh h0 hxΓ
      have h1' := ityping_abs_open_fresh h1 hxΓ
      have h2' := ityping_abs_open_fresh h2 hxΓ
      have hnorm' := isNormal_open_fvar h0.lc hnorm x
      have hfresh' : ∀ y ∈ xs, y ∉ iCtxDom ((x, φs) :: Γ) := by
        intro y hy hc
        simp only [iCtxDom_cons, Finset.mem_insert] at hc
        rcases hc with rfl | h'
        · exact hnd'.1 hy
        · exact hfresh y (List.mem_cons_of_mem _ hy) h'
      have hsubAll' : ∀ (z : ℕ) (θ : ITy),
          (∃ ψs, (xs.zip doms).lookup z = some ψs ∧ θ ∈ ψs) ∨ HasAssump ((x, φs) :: Γ) z θ →
          HasAssump (iGammaWithY R 1 0) z θ := by
        intro z θ hz
        rcases hz with ⟨ψs, hlu, hθ⟩ | ⟨ψs, hlu, hθ⟩
        · have hzx : z ≠ x := fun c ↦ by
            subst c
            have hm := mem_of_lookup_eq_some hlu
            exact hnd'.1 (List.of_mem_zip hm).1
          exact hsubAll z θ (Or.inl ⟨ψs, by simp [List.lookup_cons, beq_false_of_ne hzx, hlu], hθ⟩)
        · by_cases hzx : z = x
          · subst hzx
            simp only [List.lookup_cons_self, Option.some.injEq] at hlu
            subst hlu
            exact hsubAll z θ (Or.inl ⟨φs, by simp, hθ⟩)
          · simp only [List.lookup_cons, beq_false_of_ne hzx] at hlu
            exact hsubAll z θ (Or.inr ⟨ψs, hlu, hθ⟩)
      obtain ⟨B, hB_norm, hB0, hB1, hB2⟩ :=
        ih doms ((x, φs) :: Γ) (M₀ ^ fvar x) hlen hnd'.2 hfresh' hsubAll' hnorm' h0' h1' h2'
      refine ⟨B, hB_norm, ?_, ?_, ?_⟩ <;>
        simpa only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          using ‹_›

private lemma subICtx_of_subset_nodup {Γ Δ : ICtx} (hnd : (Δ.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ Γ, p ∈ Δ) : SubICtx Γ Δ := by
  intro x φ ⟨φs, hlu, hφ⟩
  have hmem := hsub (x, φs) (mem_of_lookup_eq_some hlu)
  have hluΔ : Δ.lookup x = some φs := by
    have haux : ∀ (l : ICtx) (a : ℕ) (v : List ITy), (l.map Prod.fst).Nodup → (a, v) ∈ l →
        l.lookup a = some v := by
      intro l; induction l with
      | nil => intro _ _ _ h; cases h
      | cons p ps ihp =>
        rcases p with ⟨b, w⟩
        intro a v hnd' hm
        rcases List.mem_cons.mp hm with h | hm'
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : a ≠ b := fun c ↦
            (List.nodup_cons.mp hnd').1 (List.mem_map.mpr ⟨(a, v), hm', c⟩)
          simp [List.lookup_cons, beq_false_of_ne hne, ihp a v (List.nodup_cons.mp hnd').2 hm']
    exact haux Δ x φs hnd hmem
  exact ⟨φs, hluΔ, hφ⟩

private lemma iGammaWithY_keys_nodup (R : SSTS) (m t : ℕ) :
    ((iGammaWithY R m t).map Prod.fst).Nodup := by
  have hctx : ((iGammaCtx R m t).map Prod.fst).Nodup := by
    induction m with
    | zero =>
      simp only [iGammaCtx_zero, iGammaBase_eq, List.map_append, List.map_map, Function.comp_def,
        List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨List.Nodup.map (fun _ _ h ↦ (varR_eq_iff _ _).mp h) List.nodup_range,
        by simp, fun x hx y hy heq ↦ ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact varR_ne_varZ0 k heq
      · exact varR_ne_varZ1 k heq
      · exact varR_ne_varZStar k heq
    | succ m ih =>
      simp only [iGammaCtx_succ, List.map_cons, List.nodup_cons]
      exact ⟨fun hc ↦ iGammaCtx_dom_fresh R m t (List.mem_toFinset.mpr hc), ih⟩
  simp only [iGammaWithY_eq, List.map_append, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨hctx, List.nodup_singleton varU, fun x hx y hy heq ↦ ?_⟩
  rw [List.mem_singleton] at hy; subst hy; subst heq
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hx
  rcases iGammaCtx_keys R m t hp with
      ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    (rw [h1] at hpeq; simp at hpeq)

private lemma ityInhabited_sound {R : SSTS} (h : ITyInhabited (uniformITy R)) : SSTS01 R := by
  obtain ⟨M₀, hM₀⟩ := h
  obtain ⟨M, hM_norm, hM_ty⟩ := ityping_exists_normal hM₀
  rcases hM_norm.cases hM_ty.lc with ⟨body, rfl, _⟩ | ⟨x, _, rfl, _⟩
  · have hy_ty := ityping_abs_open_fresh hM_ty (y := varU) (by simp)
    have hy_norm := isNormal_open_fvar hM_ty.lc hM_norm varU
    rcases hy_norm.cases hy_ty.lc with ⟨_, hEq, _⟩ | ⟨z, args, hEq, hargs_norm⟩
    · rw [hEq] at hy_ty; cases hy_ty
    · rw [hEq] at hy_ty
      obtain ⟨φss, hlen, hz, hargs⟩ := ityping_multiApp_fvar_inv hy_ty
      obtain ⟨θs, hlu, hθ⟩ := hz
      by_cases hzu : z = varU
      · subst hzu
        simp only [List.lookup_cons_self, Option.some.injEq] at hlu
        subst hlu
        simp only [List.mem_singleton] at hθ
        cases φss with
        | nil => cases hθ
        | cons d0 t1 => cases t1 with
          | cons _ _ => cases hθ
          | nil =>
            simp only [iArrList_cons, iArrList_nil] at hθ
            injection hθ with hd0 _; subst hd0
            cases args with
            | nil => simp at hlen
            | cons P t2 => cases t2 with
              | cons _ _ => simp at hlen
              | nil =>
                have hP_norm : IsNormal P := hargs_norm P List.mem_cons_self
                have hP0_raw : ITyping [(varU, [ITy.arrow
                    [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                     ityBranch R atomPos1 (atomSym 0),
                     ityBranch R atomPos0 (atomSym 1)] atomGoal])] P
                    (ityBranch R atomPosBullet (atomDollar (maxSymbol R))) :=
                  hargs 0 (by simp) _ List.mem_cons_self
                have hP1_raw : ITyping [(varU, [ITy.arrow
                    [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                     ityBranch R atomPos1 (atomSym 0),
                     ityBranch R atomPos0 (atomSym 1)] atomGoal])] P
                    (ityBranch R atomPos1 (atomSym 0)) :=
                  hargs 0 (by simp) _ (List.mem_cons_of_mem _ List.mem_cons_self)
                have hP2_raw : ITyping [(varU, [ITy.arrow
                    [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                     ityBranch R atomPos1 (atomSym 0),
                     ityBranch R atomPos0 (atomSym 1)] atomGoal])] P
                    (ityBranch R atomPos0 (atomSym 1)) :=
                  hargs 0 (by simp) _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                let xs : List ℕ := (List.range R.length).map varR ++ [varZ0, varZ1]
                let doms : List (List ITy) :=
                  R.map (ityR (maxSymbol R)) ++ [ityZ0 (maxSymbol R), ityZ1]
                have hbranch_eq : ∀ pos res, ityBranch R pos res =
                    iArrList doms (ITy.arrow (ityZStar (maxSymbol R)) (iArr1 pos res)) := by
                  intro pos res
                  have hdom : ityBaseDom R = doms ++ [ityZStar (maxSymbol R)] := by
                    simp [ityBaseDom_eq, doms]
                  rw [ityBranch_eq, hdom, iArrList_append, iArrList_cons, iArrList_nil]
                have hP0 := (congrArg (ITyping _ P)
                  (hbranch_eq atomPosBullet (atomDollar (maxSymbol R)))).mp hP0_raw
                have hP1 := (congrArg (ITyping _ P)
                  (hbranch_eq atomPos1 (atomSym 0))).mp hP1_raw
                have hP2 := (congrArg (ITyping _ P)
                  (hbranch_eq atomPos0 (atomSym 1))).mp hP2_raw
                have hxs_len : xs.length = doms.length := by simp [xs, doms]
                have hxs_nd : xs.Nodup := by
                  have hsub : xs.Sublist (shapeVars R.length) := by
                    simp only [xs, shapeVars_eq_append]
                    exact List.Sublist.append (List.Sublist.refl _)
                      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
                  exact hsub.nodup (shapeVars_nodup R.length)
                have hxs_fresh : ∀ w ∈ xs, w ∉ iCtxDom [(varU, [ITy.arrow
                    [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                     ityBranch R atomPos1 (atomSym 0),
                     ityBranch R atomPos0 (atomSym 1)] atomGoal])] := by
                  intro w hw hc
                  simp only [iCtxDom_cons, iCtxDom_nil, Finset.mem_insert, Finset.notMem_empty,
                    or_false] at hc
                  subst hc
                  simp only [xs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
                    List.not_mem_nil, or_false] at hw
                  rcases hw with ⟨_, _, h⟩ | h | h <;> simp at h
                have hzip_mem : ∀ p ∈ xs.zip doms, p ∈ iGammaWithY R 1 0 := by
                  intro p hp
                  have hzip_r : ((List.range R.length).map varR).zip (R.map (ityR (maxSymbol R))) =
                      (List.range R.length).map fun k ↦
                        (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩)) := by
                    apply List.ext_getElem
                    · simp
                    · intro k h1 _
                      have hk : k < R.length := by
                        simpa only [List.length_zip, List.length_map, List.length_range,
                          min_self] using h1
                      simp [List.getD_eq_getElem?_getD, hk]
                  simp only [xs, doms] at hp
                  rw [List.zip_append (by simp), hzip_r] at hp
                  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append,
                    List.mem_cons, List.not_mem_nil, or_false] at hp
                  simp only [iGammaWithY_eq, iGammaCtx_succ, iGammaCtx_zero, iGammaBase_eq,
                    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                  rcases hp with h' | rfl | rfl
                  · exact Or.inl (Or.inr (Or.inl h'))
                  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                have hsubAll : ∀ (w : ℕ) (θ : ITy),
                    (∃ φs, (xs.zip doms).lookup w = some φs ∧ θ ∈ φs) ∨
                      HasAssump [(varU, [ITy.arrow
                        [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                         ityBranch R atomPos1 (atomSym 0),
                         ityBranch R atomPos0 (atomSym 1)] atomGoal])] w θ →
                    HasAssump (iGammaWithY R 1 0) w θ := by
                  intro w θ hw
                  rcases hw with ⟨φs, hlu, hθ⟩ | h
                  · exact subICtx_of_subset_nodup (iGammaWithY_keys_nodup R 1 0) hzip_mem
                      w θ ⟨φs, hlu, hθ⟩
                  · exact subICtx_of_subset_nodup (iGammaWithY_keys_nodup R 1 0)
                      (fun p hp ↦ by
                        rw [List.mem_singleton] at hp; subst hp
                        simp [iGammaWithY_eq]) w θ h
                obtain ⟨B, hB_norm, hB0, hB1, hB2⟩ :=
                  peel_prefix xs doms _ P hxs_len hxs_nd hxs_fresh hsubAll hP_norm hP0 hP1 hP2
                -- Peel `z_*`:
                have hsubB : ∀ t, SubICtx ((xs.zip doms).reverse ++
                    [(varU, [ITy.arrow [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                      ityBranch R atomPos1 (atomSym 0),
                      ityBranch R atomPos0 (atomSym 1)] atomGoal])]) (iGammaWithY R 1 t) := by
                  intro t
                  refine subICtx_of_subset_nodup (iGammaWithY_keys_nodup R 1 t) fun p hp ↦ ?_
                  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hp
                  rcases hp with hm | rfl
                  · have hm0 := hzip_mem p hm
                    simp only [iGammaWithY_eq, iGammaCtx_succ, iGammaCtx_zero, List.mem_append,
                      List.mem_cons] at hm0 ⊢
                    rcases hm0 with (hp_eq | hbase) | hU
                    · exfalso
                      have hp1 : p.1 ∈ xs := (List.of_mem_zip hm).1
                      rw [hp_eq] at hp1
                      simp only [xs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
                        List.not_mem_nil, or_false] at hp1
                      rcases hp1 with ⟨_, _, h⟩ | h | h <;> simp at h
                    · exact Or.inl (Or.inr hbase)
                    · exact Or.inr hU
                  · simp [iGammaWithY_eq]
                have hB_abs : ∃ B₀ : LTerm, B = B₀.abs := by
                  rcases hB_norm.cases hB0.lc with ⟨B₀, rfl, _⟩ | ⟨v, vargs, rfl, _⟩
                  · exact ⟨B₀, rfl⟩
                  · exfalso
                    obtain ⟨ψss, _, hv, _⟩ := ityping_multiApp_fvar_inv hB0
                    have hv' := hsubB 0 v _ hv
                    have hle := iGammaWithY_assump_arity_le_two hv'
                    rw [iArity_iArrList] at hle
                    have har2 : iArity (ITy.arrow (ityZStar (maxSymbol R))
                        (iArr1 atomPosBullet (atomDollar (maxSymbol R)))) = 2 := by
                      simp [iArity, iArr1_eq, atomDollar_eq, atomSym_eq]
                    have hnil : ψss = [] := by
                      cases ψss with
                      | nil => rfl
                      | cons _ _ => simp [har2] at hle
                    subst hnil
                    simp only [iArrList_nil] at hv'
                    rcases iGammaWithY_assump_cases hv' with
                        ⟨j, _, _, heq⟩ | ⟨_, _, _, hmem⟩ | ⟨_, hmem⟩ | ⟨_, heq⟩ | ⟨_, hmem⟩ |
                        ⟨_, heq⟩
                    · exact (isPosAtom_cases (posAtom_isPos j 0)).2.2 _ _ heq.symm
                    · rcases mem_ityR_iff.mp hmem with h | h | ⟨_, _, h⟩ <;>
                        (simp only [iArr2_eq] at h; injection h with hd _
                         have hlen := congrArg List.length hd; simp [ityZStar_eq] at hlen)
                    · simp only [ityZ0_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
                      rcases hmem with h | h | h | h <;>
                        (simp only [iArr2_eq] at h; injection h with hd _
                         have hlen := congrArg List.length hd; simp [ityZStar_eq] at hlen)
                    · cases heq
                    · simp only [ityZStar_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
                      rcases hmem with h | h | h | h <;>
                        (simp only [iArr2_eq] at h; injection h with hd _
                         have hlen := congrArg List.length hd; simp at hlen)
                    · injection heq with _ hc; cases hc
                obtain ⟨B₀, rfl⟩ := hB_abs
                have hzStar_fresh : varZStar ∉ iCtxDom ((xs.zip doms).reverse ++
                    [(varU, [ITy.arrow [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                      ityBranch R atomPos1 (atomSym 0),
                      ityBranch R atomPos0 (atomSym 1)] atomGoal])]) := by
                  intro hc
                  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
                  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hp
                  rcases hp with hm | rfl
                  · have hp1 : p.1 ∈ xs := (List.of_mem_zip hm).1
                    rw [hpeq] at hp1
                    simp only [xs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
                      List.not_mem_nil, or_false] at hp1
                    rcases hp1 with ⟨_, _, h⟩ | h | h <;> simp at h
                  · exact varU_ne_varZStar hpeq
                have hC0 := ityping_abs_open_fresh hB0 hzStar_fresh
                have hC1 := ityping_abs_open_fresh hB1 hzStar_fresh
                have hC2 := ityping_abs_open_fresh hB2 hzStar_fresh
                have hC_norm := isNormal_open_fvar hB0.lc hB_norm varZStar
                have hsubC : ∀ t, SubICtx ((varZStar, ityZStar (maxSymbol R)) ::
                    ((xs.zip doms).reverse ++
                    [(varU, [ITy.arrow [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
                      ityBranch R atomPos1 (atomSym 0),
                      ityBranch R atomPos0 (atomSym 1)] atomGoal])])) (iGammaWithY R 0 t) := by
                  intro t
                  refine subICtx_of_subset_nodup (iGammaWithY_keys_nodup R 0 t) fun p hp ↦ ?_
                  simp only [List.mem_cons, List.mem_append, List.mem_reverse,
                    List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | hm | rfl
                  · simp [iGammaWithY_eq, iGammaBase_eq]
                  · have hm0 := hzip_mem p hm
                    simp only [iGammaWithY_eq, iGammaCtx_succ, iGammaCtx_zero, List.mem_append,
                      List.mem_cons] at hm0 ⊢
                    rcases hm0 with (hp_eq | hbase) | hU
                    · exfalso
                      have hp1 : p.1 ∈ xs := (List.of_mem_zip hm).1
                      rw [hp_eq] at hp1
                      simp only [xs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
                        List.not_mem_nil, or_false] at hp1
                      rcases hp1 with ⟨_, _, h⟩ | h | h <;> simp at h
                    · exact Or.inl hbase
                    · exact Or.inr hU
                  · simp [iGammaWithY_eq]
                have hC0' := hC0.weaken (hsubC 0)
                have hC1' := hC1.weaken (hsubC 1)
                have hC2' := hC2.weaken (hsubC 2)
                obtain ⟨C₀, hCeq⟩ := normal_posArrow_is_abs (Or.inl rfl)
                  (fun _ _ h ↦ by rw [atomDollar_eq, atomSym_eq] at h; cases h) hC_norm hC0'
                rw [hCeq] at hC0' hC1' hC2' hC_norm
                have hD0 := ityping_abs_open_fresh hC0' (iGammaWithY_dom_fresh R 0 0)
                have hD1 := ityping_abs_open_fresh hC1' (iGammaWithY_dom_fresh R 0 1)
                have hD2 := ityping_abs_open_fresh hC2' (iGammaWithY_dom_fresh R 0 2)
                have hD_norm := isNormal_open_fvar hC0'.lc hC_norm (varP 0)
                have hp00 := posAtom_zero 0
                have hp01 := posAtom_hit_one (j := 0) (t := 1) rfl
                have hp02 := posAtom_hit_zero (j := 0) (t := 2) rfl
                have hD0' : ITyping (iGammaWithY R 1 0) (C₀ ^ fvar (varP 0))
                    (atomDollar (maxSymbol R)) := by
                  simpa [iGammaWithY_eq, hp00] using hD0
                have hD1' : ITyping (iGammaWithY R 1 1) (C₀ ^ fvar (varP 0)) (atomSym 0) := by
                  simpa [iGammaWithY_eq, hp01] using hD1
                have hD2' : ITyping (iGammaWithY R 1 2) (C₀ ^ fvar (varP 0)) (atomSym 1) := by
                  simpa [iGammaWithY_eq, hp02] using hD2
                exact ityping_r_sound (termSize (C₀ ^ fvar (varP 0))) 1 Nat.one_pos
                  (C₀ ^ fvar (varP 0)) le_rfl hD_norm hD0'
                  (fun i hi1 him ↦ by
                    have hi : i = 1 := by omega
                    subst hi; exact hD1') hD2'
      · simp [List.lookup_cons, beq_false_of_ne hzu] at hlu
  · obtain ⟨_, _, ⟨_, hlu, _⟩, _⟩ := ityping_multiApp_fvar_inv hM_ty
    cases hlu

/-! ### Completeness of `uniformITy R` (`SSTS01 R → ITyInhabited (uniformITy R)`) -/

private lemma iBuildQ {R : SSTS} {m : ℕ} {w : List ℕ} (hlen : w.length = m + 1)
    (hw : SSTSRewrites R w (List.replicate (m + 1) 1)) :
    ∃ N : LTerm,
      N.LC ∧
      ITyping (iGammaCtx R m 0) N (atomSym 1) ∧
      ∀ i : Fin (m + 1), ITyping (iGammaCtx R m (i.1 + 1)) N (atomSym (w[i.1]'(by omega))) := by
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fvar varZ1, LC.fvar varZ1, ITyping.var (iGammaCtx_lookup_z1 R m 0) List.mem_cons_self,
      fun i ↦ ?_⟩
    simp only [List.getElem_replicate]
    exact ITyping.var (iGammaCtx_lookup_z1 R m (i.1 + 1)) List.mem_cons_self
  | @head u v hstep hrew ih =>
    have hvlen : v.length = m + 1 := hstep.length_eq.symm.trans hlen
    obtain ⟨N', hN'_lc, hN'0, hN'i⟩ := ih hvlen
    obtain ⟨_, r, hr_mem, j, hj_lt, huj, huj1, hvj, hvj1, hother⟩ :=
      sstsStep_iff_index.mp hstep
    obtain ⟨k, hk, hr_eq⟩ := List.getElem_of_mem hr_mem
    have hbd := rule_le_maxSymbol hr_mem
    have hjm : j < m := by omega
    have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
    have hv_le : ∀ {x : ℕ}, x ∈ v → x ≤ maxSymbol R := by
      have hgen : ∀ {w₁ w₂ : List ℕ}, SSTSRewrites R w₁ w₂ →
          (∀ y ∈ w₂, y ≤ maxSymbol R) → ∀ y ∈ w₁, y ≤ maxSymbol R := by
        intro w₁ w₂ hrr
        induction hrr using Relation.ReflTransGen.head_induction_on with
        | refl => exact id
        | head hst _ ihrr =>
          intro hw2 y hy
          obtain ⟨s, hs, p, q, rfl, rfl⟩ := hst
          have hsbd := rule_le_maxSymbol hs
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (hp | rfl | rfl) | hq
          · exact ihrr hw2 y (by simp [hp])
          · exact hsbd.1
          · exact hsbd.2.1
          · exact ihrr hw2 y (by simp [hq])
      exact hgen hrew fun y hy ↦ by rw [List.mem_replicate] at hy; omega
    let N : LTerm := .app (.app (fvar (varR k)) (fvar (varP j))) N'
    refine ⟨N, LC.app (LC.app (LC.fvar _) (LC.fvar _)) hN'_lc, ?_, ?_⟩
    · have hmem1 : iArr2 atomPosBullet (atomSym 1) (atomSym 1) ∈ ityR (maxSymbol R) R[k] :=
        mem_ityR_iff.mpr (Or.inr (Or.inr ⟨1, hK1, rfl⟩))
      have hpos := posAtom_zero j
      exact ITyping.app
        (ITyping.app (ITyping.var (iGammaCtx_lookup_r hk m 0) hmem1) (LC.fvar _)
          fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ, ← hpos]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt hjm) List.mem_cons_self)
        hN'_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hN'0
    · intro i
      by_cases h1 : i.1 = j
      · have hu := huj; rw [← h1, List.getElem?_eq_getElem (by omega)] at hu
        have hv := hvj; rw [← h1, List.getElem?_eq_getElem (by omega)] at hv
        simp only [Option.some.injEq] at hu hv
        have hmem : iArr2 atomPos1 (atomSym r.c) (atomSym r.a) ∈ ityR (maxSymbol R) R[k] := by
          rw [hr_eq]; exact List.mem_append_left _ List.mem_cons_self
        have hpos := posAtom_hit_one (j := j) (t := i.1 + 1) (by omega)
        rw [hu]
        exact ITyping.app
          (ITyping.app (ITyping.var (iGammaCtx_lookup_r hk m (i.1 + 1)) hmem) (LC.fvar _)
            fun φ hφ ↦ by
              rw [List.mem_singleton.mp hφ, ← hpos]
              exact ITyping.var (iGammaCtx_lookup_p_of_lt hjm) List.mem_cons_self)
          hN'_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ, ← hv]; exact hN'i i
      · by_cases h2 : i.1 = j + 1
        · have hu := huj1; rw [← h2, List.getElem?_eq_getElem (by omega)] at hu
          have hv := hvj1; rw [← h2, List.getElem?_eq_getElem (by omega)] at hv
          simp only [Option.some.injEq] at hu hv
          have hmem : iArr2 atomPos0 (atomSym r.d) (atomSym r.b) ∈ ityR (maxSymbol R) R[k] := by
            rw [hr_eq]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpos := posAtom_hit_zero (j := j) (t := i.1 + 1) (by omega)
          rw [hu]
          exact ITyping.app
            (ITyping.app (ITyping.var (iGammaCtx_lookup_r hk m (i.1 + 1)) hmem) (LC.fvar _)
              fun φ hφ ↦ by
                rw [List.mem_singleton.mp hφ, ← hpos]
                exact ITyping.var (iGammaCtx_lookup_p_of_lt hjm) List.mem_cons_self)
            hN'_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ, ← hv]; exact hN'i i
        · have ho := hother i.1 h1 h2
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at ho
          simp only [Option.some.injEq] at ho
          have hvi : v[i.1]'(by omega) ≤ maxSymbol R :=
            hv_le (List.getElem_mem (l := v) (n := i.1) (by omega))
          have hmem : iArr2 atomPosBullet (atomSym (v[i.1]'(by omega)))
              (atomSym (v[i.1]'(by omega))) ∈ ityR (maxSymbol R) R[k] :=
            mem_ityR_iff.mpr (Or.inr (Or.inr ⟨v[i.1]'(by omega), hvi, rfl⟩))
          have hpos := posAtom_bullet (j := j) (t := i.1 + 1) (by omega) (by omega)
          rw [ho]
          exact ITyping.app
            (ITyping.app (ITyping.var (iGammaCtx_lookup_r hk m (i.1 + 1)) hmem) (LC.fvar _)
              fun φ hφ ↦ by
                rw [List.mem_singleton.mp hφ, ← hpos]
                exact ITyping.var (iGammaCtx_lookup_p_of_lt hjm) List.mem_cons_self)
            hN'_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hN'i i

private lemma iBuildR {R : SSTS} {m : ℕ} (hm : 0 < m) {N : LTerm} (hN_lc : N.LC)
    (hN0 : ITyping (iGammaCtx R m 0) N (atomSym 1))
    (hNi : ∀ i : Fin (m + 1), ITyping (iGammaCtx R m (i.1 + 1)) N (atomSym 0)) :
    ∀ d : ℕ, d < m →
      ∃ M : LTerm,
        M.LC ∧
        ITyping (iGammaCtx R (m - d) 0) M (atomDollar (maxSymbol R)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ m - d → ITyping (iGammaCtx R (m - d) i) M (atomSym 0)) ∧
        ITyping (iGammaCtx R (m - d) (m - d + 1)) M (atomSym 1) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    let M : LTerm := .app (.app (fvar varZ0) (fvar (varP (m - 1)))) N
    refine ⟨M, LC.app (LC.app (LC.fvar _) (LC.fvar _)) hN_lc, ?_, ?_, ?_⟩
    · have hpos := posAtom_zero (m - 1)
      exact ITyping.app
        (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 R m 0)
            (List.mem_cons_of_mem _ List.mem_cons_self)) (LC.fvar _)
          fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ, ← hpos]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
        hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hN0
    · intro i hi1 him
      have hNi' : ITyping (iGammaCtx R m i) N (atomSym 0) := by
        have h := hNi ⟨i - 1, by omega⟩
        have heq : (i - 1) + 1 = i := by omega
        simpa only [heq] using h
      by_cases hlast : i = m
      · have hpos := posAtom_hit_one (j := m - 1) (t := i) (by omega)
        exact ITyping.app
          (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 R m i)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)))) (LC.fvar _)
            fun φ hφ ↦ by
              rw [List.mem_singleton.mp hφ, ← hpos]
              exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
          hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi'
      · have hpos := posAtom_bullet (j := m - 1) (t := i) (by omega) (by omega)
        exact ITyping.app
          (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 R m i) List.mem_cons_self) (LC.fvar _)
            fun φ hφ ↦ by
              rw [List.mem_singleton.mp hφ, ← hpos]
              exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
          hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi'
    · have hpos := posAtom_hit_zero (j := m - 1) (t := m + 1) (by omega)
      exact ITyping.app
        (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 R m (m + 1))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (LC.fvar _)
          fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ, ← hpos]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
        hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi ⟨m, by omega⟩
  | succ d ih =>
    intro hdm
    obtain ⟨M', hM'_lc, h0', hmid', hlast'⟩ := ih (by omega)
    set k := m - (d + 1)
    have hk1 : 1 ≤ k := by omega
    have hsucc : m - d = k + 1 := by omega
    rw [hsucc] at h0' hmid' hlast'
    let B : LTerm := M' ^* varP k
    have hfresh : varP k ∉ B.fv := by simp [B, close_var_not_fvar]
    have hB_open : B ^ fvar (varP k) = M' := by
      rw [close_open_to_subst _ _ _ hM'_lc (LC.fvar (varP k)), subst_refl]
    have hB_lc : B.abs.LC := LC.abs {varP k} B fun w hw ↦ by
      rw [close_open_to_subst _ _ _ hM'_lc (LC.fvar w)]
      exact subst_lc hM'_lc (LC.fvar w)
    have hctx_gt : ∀ j, j ≤ k → iGammaCtx R j (k + 1 + 1) = iGammaCtx R j 0 := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        have hp : posAtom j (k + 1 + 1) = posAtom j 0 := by
          rw [posAtom_bullet (by omega) (by omega), posAtom_zero]
        simp [hp, ihj (by omega)]
    let M : LTerm := .app (.app (fvar varZStar) (fvar (varP (k - 1)))) B.abs
    refine ⟨M, LC.app (LC.app (LC.fvar _) (LC.fvar _)) hB_lc, ?_, ?_, ?_⟩
    · have hpos := posAtom_zero (k - 1)
      have hB_b : ITyping (iGammaCtx R k 0) B.abs
          (iArr1 atomPosBullet (atomDollar (maxSymbol R))) :=
        ityping_abs_of_fresh (iGammaCtx_dom_fresh R k 0) hfresh (by
          have hp := posAtom_zero k
          simpa [hp, hB_open] using h0')
      have hB_0 : ITyping (iGammaCtx R k 0) B.abs (iArr1 atomPos0 (atomSym 1)) :=
        ityping_abs_of_fresh (iGammaCtx_dom_fresh R k 0) hfresh (by
          have hp := posAtom_hit_zero (j := k) (t := k + 1 + 1) rfl
          simpa [hp, hctx_gt k le_rfl, hB_open] using hlast')
      exact ITyping.app
        (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar R k 0)
            (List.mem_cons_of_mem _ List.mem_cons_self)) (LC.fvar _)
          fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ, ← hpos]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
        hB_lc fun φ hφ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl
          · exact hB_b
          · exact hB_0
    · intro i hi1 hik
      have hB_b : ITyping (iGammaCtx R k i) B.abs (iArr1 atomPosBullet (atomSym 0)) :=
        ityping_abs_of_fresh (iGammaCtx_dom_fresh R k i) hfresh (by
          have hp := posAtom_bullet (j := k) (t := i) (by omega) (by omega)
          simpa [hp, hB_open] using hmid' i hi1 (by omega))
      by_cases hlast : i = k
      · have hpos := posAtom_hit_one (j := k - 1) (t := i) (by omega)
        exact ITyping.app
          (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar R k i)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)))) (LC.fvar _)
            fun φ hφ ↦ by
              rw [List.mem_singleton.mp hφ, ← hpos]
              exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
          hB_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hB_b
      · have hpos := posAtom_bullet (j := k - 1) (t := i) (by omega) (by omega)
        exact ITyping.app
          (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar R k i) List.mem_cons_self) (LC.fvar _)
            fun φ hφ ↦ by
              rw [List.mem_singleton.mp hφ, ← hpos]
              exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
          hB_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hB_b
    · have hpos := posAtom_hit_zero (j := k - 1) (t := k + 1) (by omega)
      have hB_1 : ITyping (iGammaCtx R k (k + 1)) B.abs (iArr1 atomPos1 (atomSym 0)) :=
        ityping_abs_of_fresh (iGammaCtx_dom_fresh R k (k + 1)) hfresh (by
          have hp := posAtom_hit_one (j := k) (t := k + 1) rfl
          simpa [hp, hB_open] using hmid' (k + 1) (by omega) le_rfl)
      exact ITyping.app
        (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar R k (k + 1))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (LC.fvar _)
          fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ, ← hpos]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt (by omega)) List.mem_cons_self)
        hB_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hB_1

private lemma ityping_closeList {xs : List ℕ} {φss : List (List ITy)} {Γ : ICtx} {M : LTerm}
    {ψ : ITy} (hlen : xs.length = φss.length) (hnd : xs.Nodup)
    (hfresh : ∀ x ∈ xs, x ∉ iCtxDom Γ) (hLC : M.LC)
    (h : ITyping ((xs.zip φss).reverse ++ Γ) M ψ) :
    ITyping Γ (closeList xs M) (iArrList φss ψ) := by
  induction xs generalizing φss Γ with
  | nil =>
    cases φss with
    | cons _ _ => simp at hlen
    | nil => simpa using h
  | cons x xs ih =>
    cases φss with
    | nil => simp at hlen
    | cons φs φss =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hnd' := List.nodup_cons.mp hnd
      have h1 : ITyping ((x, φs) :: Γ) (closeList xs M) (iArrList φss ψ) := by
        refine ih hlen hnd'.2 (fun y hy hc ↦ ?_) (by
          simpa only [List.zip_cons_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append] using h)
        simp only [iCtxDom_cons, Finset.mem_insert] at hc
        rcases hc with rfl | h'
        · exact hnd'.1 hy
        · exact hfresh y (List.mem_cons_of_mem _ hy) h'
      have hcl_lc : (closeList xs M).LC := closeList_lc xs hLC
      have hopen : (closeList xs M ^* x) ^ fvar x = closeList xs M := by
        rw [close_open_to_subst _ _ _ hcl_lc (LC.fvar x), subst_refl]
      exact ityping_abs_of_fresh (hfresh x List.mem_cons_self) (by simp [close_var_not_fvar])
        (by rwa [hopen])

private lemma ityInhabited_complete {R : SSTS} (h : SSTS01 R) : ITyInhabited (uniformITy R) := by
  obtain ⟨m, hm, hrew⟩ := (ssts01_iff_exists_pos_succ R).mp h
  obtain ⟨N, hN_lc, hN0, hNi⟩ := iBuildQ (by simp) hrew
  have hNi0 : ∀ i : Fin (m + 1), ITyping (iGammaCtx R m (i.1 + 1)) N (atomSym 0) := fun i ↦ by
    simpa using hNi i
  obtain ⟨M1, hM1_lc, hM1_0, hM1_mid, hM1_last⟩ := iBuildR hm hN_lc hN0 hNi0 (m - 1) (by omega)
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub] at hM1_0 hM1_mid hM1_last
  let P := closeList (shapeVars R.length) M1
  have hP_lc : P.LC := closeList_lc (shapeVars R.length) hM1_lc
  have hP_branch : ∀ t pos res, posAtom 0 t = pos →
      ITyping (iGammaCtx R 1 t) M1 res → ITyping [] P (ityBranch R pos res) := by
    intro t pos res hpos hM1
    have hdoms_len : (shapeVars R.length).length = (ityBaseDom R ++ [[pos]]).length := by
      simp [ityBaseDom_eq]
    have hzip_sub : SubICtx (iGammaCtx R 1 t)
        (((shapeVars R.length).zip (ityBaseDom R ++ [[pos]])).reverse ++ []) := by
      have hnd_rev : ((((shapeVars R.length).zip (ityBaseDom R ++ [[pos]])).reverse ++ []).map
          Prod.fst).Nodup := by
        rw [List.append_nil, List.map_reverse, List.nodup_reverse,
          List.map_fst_zip hdoms_len.le]
        exact shapeVars_nodup R.length
      refine subICtx_of_subset_nodup hnd_rev fun p hp ↦ ?_
      rw [List.append_nil, List.mem_reverse]
      have hzip_r : ((List.range R.length).map varR).zip (R.map (ityR (maxSymbol R))) =
          (List.range R.length).map fun k ↦
            (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩)) := by
        apply List.ext_getElem
        · simp
        · intro k h1 _
          have hk : k < R.length := by
            simpa only [List.length_zip, List.length_map, List.length_range, min_self] using h1
          simp [List.getD_eq_getElem?_getD, hk]
      have hzip_eq : (shapeVars R.length).zip (ityBaseDom R ++ [[pos]]) =
          ((List.range R.length).map fun k ↦
              (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩))) ++
            [(varZ0, ityZ0 (maxSymbol R)), (varZ1, ityZ1), (varZStar, ityZStar (maxSymbol R)),
             (varP 0, [pos])] := by
        simp only [shapeVars_eq_append, ityBaseDom_eq, List.append_assoc, List.cons_append,
          List.nil_append]
        rw [List.zip_append (by simp), hzip_r]
        simp
      rw [hzip_eq]
      simp only [iGammaCtx_succ, iGammaCtx_zero, iGammaBase_eq, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp with rfl | hbase | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hpos]))))
      · exact Or.inl hbase
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have harr : iArrList (ityBaseDom R ++ [[pos]]) res = ityBranch R pos res := by
      rw [iArrList_append, iArrList_cons, iArrList_nil, ityBranch_eq, iArr1_eq]
    rw [← harr]
    exact ityping_closeList hdoms_len (shapeVars_nodup R.length)
      (fun _ _ hc ↦ by simp at hc) hM1_lc (hM1.weaken hzip_sub)
  have hP0 := hP_branch 0 atomPosBullet (atomDollar (maxSymbol R)) (posAtom_zero 0) hM1_0
  have hP1 := hP_branch 1 atomPos1 (atomSym 0) (posAtom_hit_one rfl) (hM1_mid 1 le_rfl le_rfl)
  have hP2 := hP_branch 2 atomPos0 (atomSym 1) (posAtom_hit_zero rfl) hM1_last
  refine ⟨Term.abs (.app (.bvar 0) P), ITyping.abs ∅ fun y _ ↦ ?_⟩
  simp only [open', openRec_app, openRec_bvar, ↓reduceIte, open_lc 0 _ P hP_lc]
  refine ITyping.app
    (φs := [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
      ityBranch R atomPos1 (atomSym 0), ityBranch R atomPos0 (atomSym 1)])
    (ITyping.var (by simp) (List.mem_singleton_self _)) hP_lc fun φ hφ ↦ ?_
  have hw : SubICtx [] [(y, [ITy.arrow
      [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
       ityBranch R atomPos1 (atomSym 0),
       ityBranch R atomPos0 (atomSym 1)] atomGoal])] := fun _ _ ⟨_, hlu, _⟩ ↦ by cases hlu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact hP0.weaken hw
  · exact hP1.weaken hw
  · exact hP2.weaken hw

/-- Equivalence `(1) ↔ (3)` of Proposition `prop:uniform` (`main.tex` L968–976):
Problem `0^+ ⇒^* 1^+` holds iff `uniformITy R` is inhabited in Bakel's intersection type system. -/
theorem ssts01_iff_ityInhabited (R : SSTS) : SSTS01 R ↔ ITyInhabited (uniformITy R) :=
  ⟨ityInhabited_complete, ityInhabited_sound⟩

/-! ### Examples `xmp:inh_Q` and `xmp:inh_R` (`main.tex` L908–962) -/

/-- The term `N = r_0 p_1 (r_1 p_0 (r_2 p_2 z_1))` from Examples `xmp:H`, `xmp:G_Q`, `xmp:inh_Q`. -/
@[expose] def exampleTermN : LTerm :=
  .app (.app (fvar (varR 0)) (fvar (varP 1)))
    (.app (.app (fvar (varR 1)) (fvar (varP 0)))
      (.app (.app (fvar (varR 2)) (fvar (varP 2))) (fvar varZ1)))

/-- The term `M_3 = z_0 p_2 N` from Examples `xmp:G_R` and `xmp:inh_R`. -/
@[expose] def exampleTermM3 : LTerm := .app (.app (fvar varZ0) (fvar (varP 2))) exampleTermN

/-- The term `M_2 = z_* p_1 (λ p_2. M_3)` from Examples `xmp:G_R` and `xmp:inh_R`. -/
@[expose] def exampleTermM2 : LTerm :=
  .app (.app (fvar varZStar) (fvar (varP 1))) (exampleTermM3 ^* varP 2).abs

/-- The term `M_1 = z_* p_0 (λ p_1. M_2)` from Examples `xmp:G_R` and `xmp:inh_R`. -/
@[expose] def exampleTermM1 : LTerm :=
  .app (.app (fvar varZStar) (fvar (varP 0))) (exampleTermM2 ^* varP 1).abs

/-- Example `xmp:inh_Q`: all five intersection typing judgments `(0)`–`(4)` for `exampleTermN`
over `exampleSSTS`. -/
theorem exampleInhQ_judgments :
    ITyping (iGammaCtx exampleSSTS 3 0) exampleTermN (atomSym 1) ∧
    (∀ i : Fin 4, ITyping (iGammaCtx exampleSSTS 3 (i.1 + 1)) exampleTermN (atomSym 0)) := by
  have hK : maxSymbol exampleSSTS = 2 := by decide
  have hN_step : ∀ (t s0 s1 s2 s3 : ℕ),
      (iArr2 (posAtom 2 t) (atomSym s0) (atomSym s1) ∈ ityR 2 exampleSSTS[2]) →
      (iArr2 (posAtom 0 t) (atomSym s1) (atomSym s2) ∈ ityR 2 exampleSSTS[1]) →
      (iArr2 (posAtom 1 t) (atomSym s2) (atomSym s3) ∈ ityR 2 exampleSSTS[0]) →
      s0 = 1 →
      ITyping (iGammaCtx exampleSSTS 3 t) exampleTermN (atomSym s3) := by
    intro t s0 s1 s2 s3 h2 h1 h0 hs0
    subst hs0
    have hz1 : ITyping (iGammaCtx exampleSSTS 3 t) (fvar varZ1) (atomSym 1) :=
      ITyping.var (iGammaCtx_lookup_z1 exampleSSTS 3 t) List.mem_cons_self
    have hstep2 : ITyping (iGammaCtx exampleSSTS 3 t)
        (.app (.app (fvar (varR 2)) (fvar (varP 2))) (fvar varZ1)) (atomSym s1) :=
      ITyping.app
        (ITyping.app (ITyping.var (by rw [iGammaCtx_lookup_r (k := 2) (by decide), hK]) h2)
          (LC.fvar _) fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 2) (by omega)) List.mem_cons_self)
        (LC.fvar _) fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hz1
    have hstep1 : ITyping (iGammaCtx exampleSSTS 3 t)
        (.app (.app (fvar (varR 1)) (fvar (varP 0)))
          (.app (.app (fvar (varR 2)) (fvar (varP 2))) (fvar varZ1))) (atomSym s2) :=
      ITyping.app
        (ITyping.app (ITyping.var (by rw [iGammaCtx_lookup_r (k := 1) (by decide), hK]) h1)
          (LC.fvar _) fun φ hφ ↦ by
            rw [List.mem_singleton.mp hφ]
            exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 0) (by omega)) List.mem_cons_self)
        hstep2.lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hstep2
    exact ITyping.app
      (ITyping.app (ITyping.var (by rw [iGammaCtx_lookup_r (k := 0) (by decide), hK]) h0)
        (LC.fvar _) fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 1) (by omega)) List.mem_cons_self)
      hstep1.lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hstep1
  refine ⟨hN_step 0 1 1 1 1 (by decide) (by decide) (by decide) rfl, fun i ↦ ?_⟩
  fin_cases i
  · exact hN_step 1 1 1 0 0 (by decide) (by decide) (by decide) rfl
  · exact hN_step 2 1 1 2 0 (by decide) (by decide) (by decide) rfl
  · exact hN_step 3 1 2 2 0 (by decide) (by decide) (by decide) rfl
  · exact hN_step 4 1 0 0 0 (by decide) (by decide) (by decide) rfl

/-- Example `xmp:inh_R`: the intersection typing judgments for `M_3`, `M_2`, and `M_1` over
`exampleSSTS`. -/
theorem exampleInhR_judgments :
    (ITyping (iGammaCtx exampleSSTS 3 0) exampleTermM3 (atomDollar (maxSymbol exampleSSTS)) ∧
      (∀ i ∈ [1, 2, 3], ITyping (iGammaCtx exampleSSTS 3 i) exampleTermM3 (atomSym 0)) ∧
      ITyping (iGammaCtx exampleSSTS 3 4) exampleTermM3 (atomSym 1)) ∧
    (ITyping (iGammaCtx exampleSSTS 2 0) exampleTermM2 (atomDollar (maxSymbol exampleSSTS)) ∧
      ITyping (iGammaCtx exampleSSTS 2 1) exampleTermM2 (atomSym 0) ∧
      ITyping (iGammaCtx exampleSSTS 2 2) exampleTermM2 (atomSym 0) ∧
      ITyping (iGammaCtx exampleSSTS 2 3) exampleTermM2 (atomSym 1)) ∧
    (ITyping (iGammaCtx exampleSSTS 1 0) exampleTermM1 (atomDollar (maxSymbol exampleSSTS)) ∧
      ITyping (iGammaCtx exampleSSTS 1 1) exampleTermM1 (atomSym 0) ∧
      ITyping (iGammaCtx exampleSSTS 1 2) exampleTermM1 (atomSym 1)) := by
  obtain ⟨hN0, hNi⟩ := exampleInhQ_judgments
  have hN_lc : exampleTermN.LC := hN0.lc
  have hM3_0 : ITyping (iGammaCtx exampleSSTS 3 0) exampleTermM3
      (atomDollar (maxSymbol exampleSSTS)) :=
    ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 exampleSSTS 3 0)
          (List.mem_cons_of_mem _ List.mem_cons_self)) (LC.fvar _) fun φ hφ ↦ by
        rw [List.mem_singleton.mp hφ]
        exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 2) (by omega)) List.mem_cons_self)
      hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hN0
  have hM3_1 : ITyping (iGammaCtx exampleSSTS 3 1) exampleTermM3 (atomSym 0) :=
    ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 exampleSSTS 3 1) List.mem_cons_self)
        (LC.fvar _) fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 2) (by omega)) List.mem_cons_self)
      hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi ⟨0, by omega⟩
  have hM3_2 : ITyping (iGammaCtx exampleSSTS 3 2) exampleTermM3 (atomSym 0) :=
    ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 exampleSSTS 3 2) List.mem_cons_self)
        (LC.fvar _) fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 2) (by omega)) List.mem_cons_self)
      hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi ⟨1, by omega⟩
  have hM3_3 : ITyping (iGammaCtx exampleSSTS 3 3) exampleTermM3 (atomSym 0) :=
    ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 exampleSSTS 3 3)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))) (LC.fvar _) fun φ hφ ↦ by
        rw [List.mem_singleton.mp hφ]
        exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 2) (by omega)) List.mem_cons_self)
      hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi ⟨2, by omega⟩
  have hM3_4 : ITyping (iGammaCtx exampleSSTS 3 4) exampleTermM3 (atomSym 1) :=
    ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_z0 exampleSSTS 3 4)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (LC.fvar _)
        fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 2) (by omega)) List.mem_cons_self)
      hN_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hNi ⟨3, by omega⟩
  have hM3_open : (exampleTermM3 ^* varP 2) ^ fvar (varP 2) = exampleTermM3 := by
    rw [close_open_to_subst _ _ _ hM3_0.lc (LC.fvar _), subst_refl]
  have hM3_abs_lc : (exampleTermM3 ^* varP 2).abs.LC :=
    LC.abs {varP 2} _ fun w _ ↦ by
      rw [close_open_to_subst _ _ _ hM3_0.lc (LC.fvar w)]; exact subst_lc hM3_0.lc (LC.fvar w)
  have hctx24 : iGammaCtx exampleSSTS 2 4 = iGammaCtx exampleSSTS 2 0 := by decide
  have hM2_0 : ITyping (iGammaCtx exampleSSTS 2 0) exampleTermM2
      (atomDollar (maxSymbol exampleSSTS)) := by
    have hb : ITyping (iGammaCtx exampleSSTS 2 0) (exampleTermM3 ^* varP 2).abs
        (iArr1 atomPosBullet (atomDollar (maxSymbol exampleSSTS))) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 2 0)
        (by simp [close_var_not_fvar]) (by simpa [posAtom_zero, hM3_open] using hM3_0)
    have h0 : ITyping (iGammaCtx exampleSSTS 2 0) (exampleTermM3 ^* varP 2).abs
        (iArr1 atomPos0 (atomSym 1)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 2 0)
        (by simp [close_var_not_fvar])
        (by
          rw [hM3_open]
          rw [iGammaCtx_succ, posAtom_hit_zero (j := 2) (t := 4) rfl, hctx24] at hM3_4
          exact hM3_4)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 2 0)
          (List.mem_cons_of_mem _ List.mem_cons_self)) (LC.fvar _) fun φ hφ ↦ by
        rw [List.mem_singleton.mp hφ]
        exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 1) (by omega)) List.mem_cons_self)
      hM3_abs_lc fun φ hφ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl <;> assumption
  have hM2_1 : ITyping (iGammaCtx exampleSSTS 2 1) exampleTermM2 (atomSym 0) := by
    have hb : ITyping (iGammaCtx exampleSSTS 2 1) (exampleTermM3 ^* varP 2).abs
        (iArr1 atomPosBullet (atomSym 0)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 2 1)
        (by simp [close_var_not_fvar])
        (by simpa [posAtom_bullet (j := 2) (t := 1) (by omega) (by omega), hM3_open] using hM3_1)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 2 1) List.mem_cons_self)
        (LC.fvar _) fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 1) (by omega)) List.mem_cons_self)
      hM3_abs_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hb
  have hM2_2 : ITyping (iGammaCtx exampleSSTS 2 2) exampleTermM2 (atomSym 0) := by
    have hb : ITyping (iGammaCtx exampleSSTS 2 2) (exampleTermM3 ^* varP 2).abs
        (iArr1 atomPosBullet (atomSym 0)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 2 2)
        (by simp [close_var_not_fvar])
        (by simpa [posAtom_bullet (j := 2) (t := 2) (by omega) (by omega), hM3_open] using hM3_2)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 2 2)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))) (LC.fvar _) fun φ hφ ↦ by
        rw [List.mem_singleton.mp hφ]
        exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 1) (by omega)) List.mem_cons_self)
      hM3_abs_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hb
  have hM2_3 : ITyping (iGammaCtx exampleSSTS 2 3) exampleTermM2 (atomSym 1) := by
    have h1 : ITyping (iGammaCtx exampleSSTS 2 3) (exampleTermM3 ^* varP 2).abs
        (iArr1 atomPos1 (atomSym 0)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 2 3)
        (by simp [close_var_not_fvar])
        (by simpa [posAtom_hit_one (j := 2) (t := 3) rfl, hM3_open] using hM3_3)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 2 3)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (LC.fvar _)
        fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 1) (by omega)) List.mem_cons_self)
      hM3_abs_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact h1
  have hM2_open : (exampleTermM2 ^* varP 1) ^ fvar (varP 1) = exampleTermM2 := by
    rw [close_open_to_subst _ _ _ hM2_0.lc (LC.fvar _), subst_refl]
  have hM2_abs_lc : (exampleTermM2 ^* varP 1).abs.LC :=
    LC.abs {varP 1} _ fun w _ ↦ by
      rw [close_open_to_subst _ _ _ hM2_0.lc (LC.fvar w)]; exact subst_lc hM2_0.lc (LC.fvar w)
  have hctx13 : iGammaCtx exampleSSTS 1 3 = iGammaCtx exampleSSTS 1 0 := by decide
  have hM1_0 : ITyping (iGammaCtx exampleSSTS 1 0) exampleTermM1
      (atomDollar (maxSymbol exampleSSTS)) := by
    have hb : ITyping (iGammaCtx exampleSSTS 1 0) (exampleTermM2 ^* varP 1).abs
        (iArr1 atomPosBullet (atomDollar (maxSymbol exampleSSTS))) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 1 0)
        (by simp [close_var_not_fvar]) (by simpa [posAtom_zero, hM2_open] using hM2_0)
    have h0 : ITyping (iGammaCtx exampleSSTS 1 0) (exampleTermM2 ^* varP 1).abs
        (iArr1 atomPos0 (atomSym 1)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 1 0)
        (by simp [close_var_not_fvar])
        (by
          rw [hM2_open]
          rw [iGammaCtx_succ, posAtom_hit_zero (j := 1) (t := 3) rfl, hctx13] at hM2_3
          exact hM2_3)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 1 0)
          (List.mem_cons_of_mem _ List.mem_cons_self)) (LC.fvar _) fun φ hφ ↦ by
        rw [List.mem_singleton.mp hφ]
        exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 0) (by omega)) List.mem_cons_self)
      hM2_abs_lc fun φ hφ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl <;> assumption
  have hM1_1 : ITyping (iGammaCtx exampleSSTS 1 1) exampleTermM1 (atomSym 0) := by
    have hb : ITyping (iGammaCtx exampleSSTS 1 1) (exampleTermM2 ^* varP 1).abs
        (iArr1 atomPosBullet (atomSym 0)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 1 1)
        (by simp [close_var_not_fvar])
        (by simpa [posAtom_bullet (j := 1) (t := 1) (by omega) (by omega), hM2_open] using hM2_1)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 1 1)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)))) (LC.fvar _) fun φ hφ ↦ by
        rw [List.mem_singleton.mp hφ]
        exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 0) (by omega)) List.mem_cons_self)
      hM2_abs_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact hb
  have hM1_2 : ITyping (iGammaCtx exampleSSTS 1 2) exampleTermM1 (atomSym 1) := by
    have h1 : ITyping (iGammaCtx exampleSSTS 1 2) (exampleTermM2 ^* varP 1).abs
        (iArr1 atomPos1 (atomSym 0)) :=
      ityping_abs_of_fresh (iGammaCtx_dom_fresh exampleSSTS 1 2)
        (by simp [close_var_not_fvar])
        (by simpa [posAtom_hit_one (j := 1) (t := 2) rfl, hM2_open] using hM2_2)
    exact ITyping.app
      (ITyping.app (ITyping.var (iGammaCtx_lookup_zStar exampleSSTS 1 2)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (LC.fvar _)
        fun φ hφ ↦ by
          rw [List.mem_singleton.mp hφ]
          exact ITyping.var (iGammaCtx_lookup_p_of_lt (j := 0) (by omega)) List.mem_cons_self)
      hM2_abs_lc fun φ hφ ↦ by rw [List.mem_singleton.mp hφ]; exact h1
  exact ⟨⟨hM3_0, fun i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> assumption, hM3_4⟩,
    ⟨hM2_0, hM2_1, hM2_2, hM2_3⟩, ⟨hM1_0, hM1_1, hM1_2⟩⟩

/-- Witness for `main.tex` L899: in Bakel's intersection type system with empty intersections
(`n ≥ 0`, Definition `def:itypes`), the term `M = (λ _. x) ((λ y. y y) (λ y. y y))` is typable
with `[(0, [atom 0])] ⊢_∩ M : atom 0` yet admits a self-looping β-reduction step `BetaStep M M`.
Weak normalization (`ityping_exists_normal`) holds unconditionally and suffices for all results. -/
theorem exists_ityped_betaStep_self :
    ∃ M : LTerm, ITyping [(0, [ITy.atom 0])] M (ITy.atom 0) ∧ BetaStep M M := by
  let ω : LTerm := Term.abs (.app (.bvar 0) (.bvar 0))
  let Ω : LTerm := .app ω ω
  let M : LTerm := .app (Term.abs (fvar 0)) Ω
  have hω_lc : ω.LC :=
    LC.abs ∅ (.app (.bvar 0) (.bvar 0)) fun x _ ↦ by
      simp only [open', openRec_app, openRec_bvar, ↓reduceIte]
      exact LC.app (LC.fvar x) (LC.fvar x)
  have hΩ_lc : Ω.LC := LC.app hω_lc hω_lc
  have hAbs_lc : (Term.abs (fvar 0)).LC :=
    LC.abs ∅ (fvar 0) fun _ _ ↦ by simp only [open', openRec_fvar]; exact LC.fvar 0
  have hΩ_step : BetaStep Ω Ω := by
    refine Xi.base ?_
    have hopen : (.app (.bvar 0) (.bvar 0) : LTerm) ^ ω = Ω := by
      simp [open', openRec_app, openRec_bvar, Ω]
    rw [← hopen]
    exact Beta.beta hω_lc hω_lc
  have hM_ty : ITyping [(0, [ITy.atom 0])] M (ITy.atom 0) := by
    have hAbs : ITyping [(0, [ITy.atom 0])] (Term.abs (fvar 0)) (ITy.arrow [] (ITy.atom 0)) := by
      refine ITyping.abs {0} fun x hx ↦ ?_
      have hx0 : (0 == x) = false := beq_false_of_ne (Ne.symm (by simpa using hx))
      simp only [open', openRec_fvar]
      exact ITyping.var (φs := [ITy.atom 0]) (by simp [List.lookup, hx0]) List.mem_cons_self
    exact ITyping.app hAbs hΩ_lc (fun _ h ↦ nomatch h)
  exact ⟨M, hM_ty, Xi.appL hAbs_lc hΩ_step⟩

end Papers.arxiv_2602_02091
