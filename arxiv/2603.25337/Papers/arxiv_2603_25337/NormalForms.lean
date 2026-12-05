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

public import Papers.arxiv_2603_25337.BaseValues
public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Normal Forms of the Base Type `T_r` (Section 3, `main.tex:207-210`)

This module proves the exact normal-form cardinality theorem stated at `main.tex:208`:
the base type `T_r = ∀ 'a. ('a -> 'a)^r -> ('a -> 'a)` has exactly `r!` closed linear `βη`-normal
forms for every `r : ℕ` (`normalBetaEta_baseType_equiv`, `card_normalBetaEta_baseType`).
Moreover, for every `r ≠ 1` (in particular all `r ≥ 2` and `r = 0`), every closed linear
`β`-normal form of type `T_r` is already `βη`-normal and equals `permComb r π` for a unique
permutation `π : Equiv.Perm (Fin r)` (`normalBeta_baseType_equiv`, `card_normalBeta_baseType`).
For `r = 1`, the two `β`-normal forms are `permComb 1 1` and `idComb`, linked by a single
`η₁`-step (`stepEta1_permComb_one`).
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Injectivity of `permComb` and `valComb` -/

private theorem absN_injective : ∀ {n : ℕ} {t₁ t₂ : Term},
    Term.absN n t₁ = Term.absN n t₂ → t₁ = t₂
  | 0, _, _, h => h
  | _ + 1, _, _, h => absN_injective (Term.abs.inj h)

private theorem composeChain_bvar_injective : ∀ {ns₁ ns₂ : List ℕ} {m : ℕ},
    composeChain (ns₁.map Term.bvar) (.bvar m) = composeChain (ns₂.map Term.bvar) (.bvar m) →
    ns₁ = ns₂
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | a :: ns₁, b :: ns₂, _, h => by
    simp only [List.map_cons, composeChain] at h
    have h1 := Term.app.inj h
    exact congrArg₂ List.cons (Term.bvar.inj h1.1) (composeChain_bvar_injective h1.2)

/-- Distinct permutations produce distinct combinators `permComb r π`. -/
public theorem permComb_injective (r : ℕ) : Function.Injective (permComb r) := by
  intro π₁ π₂ h
  have hbody : permBody r π₁ (.bvar 0) = permBody r π₂ (.bvar 0) := absN_injective h
  have hmap : ∀ π : Equiv.Perm (Fin r),
      ((List.finRange r).map fun k ↦ Term.bvar ((π k).val + 1)) =
        (((List.finRange r).map fun k ↦ (π k).val + 1)).map Term.bvar := by
    intro π; simp [List.map_map, Function.comp_def]
  simp only [permBody_eq_composeChain, hmap] at hbody
  have hlist := composeChain_bvar_injective hbody
  ext k
  have hk : k.val < ((List.finRange r).map fun m ↦ (π₁ m).val + 1).length := by simp
  have hget := congrArg (fun l : List ℕ ↦ l[k.val]?) hlist
  simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlist ▸ hk),
    List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.some.injEq] at hget
  omega

/-- Distinct values in `Fin r` produce distinct base-value combinators `valComb r i`. -/
public theorem valComb_injective (r : ℕ) : Function.Injective (valComb r) := by
  intro i j h
  have hperm := permComb_injective r h
  have h0 : cyclicPerm r i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ =
      cyclicPerm r j ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ :=
    congrArg (fun π ↦ π ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩) hperm
  ext
  have hval := congrArg Fin.val h0
  simp only [cyclicPerm_apply, finAddMod_val, Nat.add_zero, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at hval
  exact hval

/-! ### Normality of `permComb`, `valComb`, and `idComb` -/

private theorem normal_beta_composeChain_fvar (fs : List ℕ) (x : ℕ) :
    Relation.Normal StepBeta (composeChain (fs.map Term.fvar) (.fvar x)) := by
  induction fs with
  | nil =>
    intro ⟨u, hu⟩
    cases hu with
    | head hr =>
      rcases hr with h1 | h2
      · cases h1
      · cases h2
  | cons f fs ih =>
    intro ⟨u, hu⟩
    cases hu with
    | head hr =>
      rcases hr with h1 | h2
      · cases h1
      · cases h2
    | appL hstep _ =>
      cases hstep with
      | head hr =>
        rcases hr with h1 | h2
        · cases h1
        · cases h2
    | appR _ hstep => exact ih ⟨_, hstep⟩

private theorem normal_betaEta_composeChain_fvar (fs : List ℕ) (x : ℕ) :
    Relation.Normal StepBetaEta (composeChain (fs.map Term.fvar) (.fvar x)) := by
  induction fs with
  | nil =>
    intro ⟨u, hu⟩
    cases hu with
    | head hr =>
      rcases hr with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · cases h4
  | cons f fs ih =>
    intro ⟨u, hu⟩
    cases hu with
    | head hr =>
      rcases hr with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · cases h4
    | appL hstep _ =>
      cases hstep with
      | head hr =>
        rcases hr with h1 | h2 | h3 | h4
        · cases h1
        · cases h2
        · cases h3
        · cases h4
    | appR _ hstep => exact ih ⟨_, hstep⟩

private theorem normal_beta_absN_of_open : ∀ (n : ℕ) (body : Term),
    (∀ (xs : List ℕ), xs.length = n →
      Relation.Normal StepBeta (openListDesc (xs.map Term.fvar) body)) →
    Relation.Normal StepBeta (Term.absN n body)
  | 0, body, h => by simpa using h [] rfl
  | n + 1, body, h => by
    intro ⟨u, hu⟩
    cases hu with
    | head hr =>
      rcases hr with h1 | h2
      · cases h1
      · cases h2
    | abs L hstep =>
      let x := freshNat L
      have hx : x ∉ L := freshNat_not_mem L
      have h1 := hstep x hx
      rw [openTm_absN] at h1
      refine normal_beta_absN_of_open n (body.openTmRec n (.fvar x)) ?_ ⟨_, h1⟩
      intro xs hlen
      have hxs := h (x :: xs) (by simp [hlen])
      simpa [hlen] using hxs

/-- Every permutation combinator `permComb r π` is `β`-normal (`StepBeta`). -/
public theorem normal_permComb (r : ℕ) (π : Equiv.Perm (Fin r)) :
    Relation.Normal StepBeta (permComb r π) := by
  refine normal_beta_absN_of_open (r + 1) (permBody r π (.bvar 0)) fun xs hlen ↦ ?_
  have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
  have hopen : openListDesc (xs.map Term.fvar) (permBody r π (.bvar 0)) =
      composeChain (((List.finRange r).map fun k ↦ xs[r - (π k).val - 1]'(by omega)).map Term.fvar)
        (.fvar (xs[r]'(by omega))) := by
    simp only [permBody_eq_composeChain, openListDesc_composeChain, List.map_map]
    have hx0 : openListDesc (xs.map Term.fvar) (.bvar 0) = .fvar (xs[r]'(by omega)) := by
      rw [openListDesc_bvar_lt hss_lc (by simp [hlen])]
      simp only [List.getElem_map, List.length_map, hlen, Nat.add_sub_cancel, Nat.sub_zero]
    rw [hx0]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
    rw [openListDesc_bvar_lt hss_lc (by simp [hlen])]
    simp only [List.getElem_map, List.length_map, hlen]
    congr 1
  rw [hopen]
  exact normal_beta_composeChain_fvar _ _

/-- Every base value `valComb r i` is `β`-normal (`StepBeta`). -/
public theorem normal_valComb (r : ℕ) (i : Fin r) :
    Relation.Normal StepBeta (valComb r i) :=
  normal_permComb r (cyclicPerm r i)

/-- The identity combinator `idComb` is `βη`-normal (`StepBetaEta`). -/
public theorem normalBetaEta_idComb : Relation.Normal StepBetaEta idComb := by
  intro ⟨u, hu⟩
  cases hu with
  | head hr =>
    rcases hr with h1 | h2 | h3 | h4
    · cases h1
    · cases h2
    · cases h3
    · cases h4
  | abs L hstep =>
    let x := freshNat L
    have h1 := hstep x (freshNat_not_mem L)
    simp only [Term.openTm_bvar, ↓reduceIte] at h1
    exact normal_betaEta_composeChain_fvar [] x ⟨_, h1⟩

/-- For `r = 1`, `permComb 1 π` reduces to `idComb` in one `η₁`-step. -/
public theorem stepEta1_permComb_one (π : Equiv.Perm (Fin 1)) :
    StepEta1 (permComb 1 π) idComb := by
  have hπ : π = 1 := Subsingleton.elim _ _
  subst hπ
  have hperm1 : permComb 1 1 = .abs (.abs (.app (.bvar 1) (.bvar 0))) := by
    simp [permComb_eq_absN, permBody_eq_composeChain, List.finRange_succ]
  rw [hperm1, idComb_eq_abs]
  refine CongClosure.abs ∅ fun f _ ↦ ?_
  have hopen1 : (Term.abs (.app (.bvar 1) (.bvar 0))).openTm (.fvar f) =
      .abs (.app (.fvar f) (.bvar 0)) := by
    simp
  have hopen2 : (Term.bvar 0).openTm (.fvar f) = .fvar f := by
    simp
  rw [hopen1, hopen2]
  exact CongClosure.head (Eta1Head.eta1 trivial)

/-- For `r = 1`, `idComb` is monomorphically typed with `T_1`. -/
public theorem hasMonoType_idComb_baseType_one : HasMonoType [] idComb (Ty.baseType 1) := by
  refine .allIntro ∅ fun a _ _ ↦ ?_
  rw [Ty.openTy_baseType_body]
  refine HasTypeGen.abs ∅ ⟨trivial, trivial⟩ fun f _ ↦ ?_
  simpa using
    HasTypeGen.id (mono := true) (x := f) (A := .arr (.fvar a) (.fvar a)) ⟨trivial, trivial⟩

private def openListAt (base : ℕ) : List Term → Term → Term
  | [], t => t
  | s :: ss, t => openListAt base ss (t.openTmRec (base + ss.length) s)

private theorem openListAt_composeChain (base : ℕ) (ss fs : List Term) (x : Term) :
    openListAt base ss (composeChain fs x) =
      composeChain (fs.map (openListAt base ss)) (openListAt base ss x) := by
  induction ss generalizing fs x with
  | nil => simp [openListAt]
  | cons s ss ih =>
    simp only [openListAt, openTmRec_composeChain, ih, List.map_map, Function.comp_def]

private theorem openListAt_bvar_zero (ss : List Term) :
    openListAt 1 ss (.bvar 0) = .bvar 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp [openListAt]
    have hne : (0 : ℕ) ≠ 1 + ss.length := by omega
    simp [hne, ih]

private theorem openListAt_bvar_succ {ss : List Term} (hss : ∀ s ∈ ss, s.LC) {k : ℕ}
    (hk : k < ss.length) :
    openListAt 1 ss (.bvar (k + 1)) = ss[ss.length - 1 - k]'(by omega) := by
  induction ss generalizing k with
  | nil => simp at hk
  | cons s ss ih =>
    simp only [openListAt, Term.openTmRec_bvar, List.length_cons, add_tsub_cancel_right]
    by_cases hkeq : k = ss.length
    · subst hkeq
      have heq : ss.length + 1 = 1 + ss.length := by omega
      simp only [heq, ↓reduceIte]
      have hs_lc : s.LC := hss s List.mem_cons_self
      have hopen : ∀ (us : List Term) (u : Term), u.LC → openListAt 1 us u = u := by
        intro us
        induction us with
        | nil => intro _ _; rfl
        | cons a us ihu =>
          intro u hu
          simp only [openListAt, Term.openTmRec_of_lc hu]
          exact ihu u hu
      rw [hopen ss s hs_lc]
      simp
    · have hne : k + 1 ≠ 1 + ss.length := by omega
      simp only [hne, ↓reduceIte]
      have hk' : k < ss.length := by simp only [List.length_cons] at hk; omega
      rw [ih (fun u hu ↦ hss u (List.mem_cons_of_mem _ hu)) hk']
      have hidx' : ss.length - k = (ss.length - 1 - k) + 1 := by omega
      simp only [hidx', List.getElem_cons_succ]

private theorem normal_betaEta_absN_succ_of_open : ∀ (m : ℕ) (body : Term),
    (∀ (xs : List ℕ), xs.length = m →
      Relation.Normal StepBetaEta (.abs (openListAt 1 (xs.map Term.fvar) body))) →
    Relation.Normal StepBetaEta (Term.absN (m + 1) body)
  | 0, body, h => by simpa [openListAt] using h [] rfl
  | m + 1, body, h => by
    intro ⟨u, hu⟩
    cases hu with
    | head hr =>
      rcases hr with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · cases h4
    | abs L hstep =>
      let x := freshNat L
      have h1 := hstep x (freshNat_not_mem L)
      rw [openTm_absN] at h1
      refine normal_betaEta_absN_succ_of_open m (body.openTmRec (m + 1) (.fvar x)) ?_ ⟨_, h1⟩
      intro xs hlen
      have hxs := h (x :: xs) (by simp [hlen])
      have heq : 1 + xs.length = m + 1 := by omega
      simpa [openListAt, heq] using hxs

/-- Every permutation combinator `permComb r π` is `βη`-normal whenever `r ≠ 1`. -/
public theorem normalBetaEta_permComb (r : ℕ) (hr : r ≠ 1) (π : Equiv.Perm (Fin r)) :
    Relation.Normal StepBetaEta (permComb r π) := by
  cases r with
  | zero =>
    have h0 : permComb 0 π = idComb := by
      simp [permComb_eq_absN, permBody_eq_composeChain, idComb_eq_abs]
    rw [h0]
    exact normalBetaEta_idComb
  | succ m =>
    cases m with
    | zero => exact False.elim (hr rfl)
    | succ k =>
      refine normal_betaEta_absN_succ_of_open (k + 2) (permBody (k + 2) π (.bvar 0))
        fun xs hlen ↦ ?_
      have hss_lc : ∀ s ∈ xs.map Term.fvar, s.LC := by
        intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
      let fs : List ℕ := (List.finRange (k + 2)).map fun j ↦ xs[k + 1 - (π j).val]'(by omega)
      have hopen : openListAt 1 (xs.map Term.fvar) (permBody (k + 2) π (.bvar 0)) =
          composeChain (fs.map Term.fvar) (.bvar 0) := by
        simp only [permBody_eq_composeChain, openListAt_composeChain, openListAt_bvar_zero,
          List.map_map]
        congr 1
        apply List.ext_getElem (by simp [fs])
        intro j hj₁ hj₂
        simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, fs]
        rw [openListAt_bvar_succ hss_lc (by simp [hlen])]
        simp only [List.getElem_map, List.length_map, hlen]
        congr 1
      rw [hopen]
      have hfs : ∃ f₁ f₂ rest, fs = f₁ :: f₂ :: rest := by
        have hlen_fs : fs.length = k + 2 := by simp [fs]
        rcases fs with _ | ⟨f₁, _ | ⟨f₂, rest⟩⟩ <;> simp at hlen_fs
        exact ⟨f₁, f₂, rest, rfl⟩
      rcases hfs with ⟨f₁, f₂, rest, hfs_eq⟩
      rw [hfs_eq]
      intro ⟨u, hu⟩
      cases hu with
      | head hr' =>
        rcases hr' with h1 | h2 | h3 | h4
        · cases h1
        · cases h2
        · cases h3
        · cases h4
      | abs L hstep =>
        let y := freshNat L
        have h1 := hstep y (freshNat_not_mem L)
        have hopen_y : (composeChain ((f₁ :: f₂ :: rest).map Term.fvar) (.bvar 0)).openTm
            (.fvar y) = composeChain ((f₁ :: f₂ :: rest).map Term.fvar) (.fvar y) := by
          rw [Term.openTm_eq_openTmRec, openTmRec_composeChain]
          simp [Function.comp_def]
        rw [hopen_y] at h1
        exact normal_betaEta_composeChain_fvar (f₁ :: f₂ :: rest) y ⟨_, h1⟩

/-! ### Type substitution and inversion lemmas for `HasType` -/

private theorem ctxDom_substTy (a : ℕ) (U : Ty) (Γ : Ctx) :
    ctxDom (ctxSubstTy a U Γ) = ctxDom Γ :=
  ctxDom_ctxSubstTy a U Γ

private theorem ctxSubstTy_append' (a : ℕ) (U : Ty) (Γ Δ : Ctx) :
    ctxSubstTy a U (Γ ++ Δ) = ctxSubstTy a U Γ ++ ctxSubstTy a U Δ :=
  ctxSubstTy_append a U Γ Δ

/-- Type substitution preserves typing in `HasType` (`mono = false`). -/
public theorem HasType.substTy {Γ : Ctx} {t : Term} {A U : Ty} (a : ℕ)
    (h : HasType Γ t A) (hU : U.LC) :
    HasType (ctxSubstTy a U Γ) t (A.substTy a U) := by
  induction h with
  | id hA => exact .id (Ty.lcAt_substTy hA hU)
  | ex _ ih =>
    simpa [List.map_append, List.map_cons] using
      HasTypeGen.ex (by simpa [List.map_append, List.map_cons] using ih)
  | abs L hA _ ih =>
    exact .abs L (Ty.lcAt_substTy hA hU) fun x hx ↦ ih x hx
  | app _ _ hdisj ih₁ ih₂ =>
    rw [ctxSubstTy_append']
    exact .app ih₁ ih₂ (by simpa [ctxDom_substTy] using hdisj)
  | pair _ _ hdisj ih₁ ih₂ =>
    rw [ctxSubstTy_append']
    exact .pair ih₁ ih₂ (by simpa [ctxDom_substTy] using hdisj)
  | letPair L _ _ hdisj ihs iht =>
    rw [ctxSubstTy_append']
    exact .letPair L ihs (fun x y hx hy hxy ↦ iht x y hx hy hxy)
      (by simpa [ctxDom_substTy] using hdisj)
  | allInst _ hB _ ih =>
    rw [Ty.substTy_openTy hU]
    exact .allInst ih (Ty.lcAt_substTy hB hU) (by simp)
  | @allIntro L Γ _ A _ ih =>
    refine .allIntro (insert a (L ∪ U.ftv ∪ ctxFtv Γ)) fun b hb _ ↦ ?_
    have hba : b ≠ a := fun heq ↦ hb (heq.symm ▸ Finset.mem_insert_self a _)
    have hb' : b ∉ L ∪ U.ftv ∪ ctxFtv Γ := fun hm ↦ hb (Finset.mem_insert_of_mem hm)
    have hbL : b ∉ L := fun hm ↦ hb' (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hbG : b ∉ ctxFtv Γ := fun hm ↦ hb' (Finset.mem_union_right _ hm)
    have h1 := ih b hbL hbG
    rw [Ty.substTy_openTy hU] at h1
    have hfb : (Ty.fvar b).substTy a U = .fvar b := by simp [hba]
    rwa [hfb] at h1

private def Ty.IsAllProd : Ty → Prop
  | .prod _ _ => True
  | .all A => A.IsAllProd
  | _ => False

private def Ty.IsAllArr : Ty → Prop
  | .arr _ _ => True
  | .all A => A.IsAllArr
  | _ => False

private theorem isAllProd_openTyRec {A B : Ty} {k : ℕ} (h : A.IsAllProd) :
    (A.openTyRec k B).IsAllProd := by
  induction A generalizing k with
  | bvar _ => cases h
  | fvar _ => cases h
  | prod _ _ => trivial
  | arr _ _ => cases h
  | all A ih => exact ih h

private theorem isAllProd_of_openTyRec_fvar {A : Ty} {k a : ℕ}
    (h : (A.openTyRec k (.fvar a)).IsAllProd) : A.IsAllProd := by
  induction A generalizing k with
  | bvar i =>
    simp only [Ty.openTyRec_bvar] at h
    split at h <;> cases h
  | fvar _ => cases h
  | prod _ _ => trivial
  | arr _ _ => cases h
  | all A ih => exact ih h

private theorem isAllArr_openTyRec {A B : Ty} {k : ℕ} (h : A.IsAllArr) :
    (A.openTyRec k B).IsAllArr := by
  induction A generalizing k with
  | bvar _ => cases h
  | fvar _ => cases h
  | prod _ _ => cases h
  | arr _ _ => trivial
  | all A ih => exact ih h

private theorem isAllArr_of_openTyRec_fvar {A : Ty} {k a : ℕ}
    (h : (A.openTyRec k (.fvar a)).IsAllArr) : A.IsAllArr := by
  induction A generalizing k with
  | bvar i =>
    simp only [Ty.openTyRec_bvar] at h
    split at h <;> cases h
  | fvar _ => cases h
  | prod _ _ => cases h
  | arr _ _ => trivial
  | all A ih => exact ih h

private theorem HasType.pair_isAllProd {Γ : Ctx} {s t : Term} {T : Ty}
    (h : HasType Γ (.pair s t) T) : T.IsAllProd := by
  generalize heq : Term.pair s t = u at h
  induction h with
  | id _ => cases heq
  | ex _ ih => exact ih heq
  | abs _ _ _ _ => cases heq
  | app _ _ _ _ _ => cases heq
  | pair _ _ _ _ _ => trivial
  | letPair _ _ _ _ _ _ => cases heq
  | allInst _ _ _ ih => exact isAllProd_openTyRec (ih heq)
  | @allIntro L Γ _ A _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    change A.IsAllProd
    exact isAllProd_of_openTyRec_fvar (k := 0) (a := a)
      (ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
        (fun hm ↦ ha (Finset.mem_union_right _ hm)) heq)

private theorem HasType.abs_isAllArr {Γ : Ctx} {body : Term} {T : Ty}
    (h : HasType Γ (.abs body) T) : T.IsAllArr := by
  generalize heq : Term.abs body = u at h
  induction h with
  | id _ => cases heq
  | ex _ ih => exact ih heq
  | abs _ _ _ _ => trivial
  | app _ _ _ _ _ => cases heq
  | pair _ _ _ _ _ => cases heq
  | letPair _ _ _ _ _ _ => cases heq
  | allInst _ _ _ ih => exact isAllArr_openTyRec (ih heq)
  | @allIntro L Γ _ A _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    change A.IsAllArr
    exact isAllArr_of_openTyRec_fvar (k := 0) (a := a)
      (ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
        (fun hm ↦ ha (Finset.mem_union_right _ hm)) heq)

private inductive AbsTypeOk (Γ : Ctx) (body : Term) : Ty → Prop where
  | arr (L : Finset ℕ) (C D : Ty) :
      (∀ x, x ∉ L → HasType ((x, C) :: Γ) (body.openTm (.fvar x)) D) →
      AbsTypeOk Γ body (.arr C D)
  | all (L : Finset ℕ) (A : Ty) :
      (∀ a, a ∉ L → a ∉ ctxFtv Γ → AbsTypeOk Γ body (A.openTy (.fvar a))) →
      AbsTypeOk Γ body (.all A)

private theorem AbsTypeOk.perm {Γ Γ' : Ctx} {body : Term} {T : Ty}
    (h : AbsTypeOk Γ body T) (hp : Γ.Perm Γ') : AbsTypeOk Γ' body T := by
  induction h with
  | arr L C D hbody =>
    exact .arr L C D fun x hx ↦ (hbody x hx).perm (hp.cons _)
  | all L A _ ih =>
    have hftv : ctxFtv Γ = ctxFtv Γ' := by
      have hsub : ∀ {Δ₁ Δ₂ : Ctx}, Δ₁.Perm Δ₂ → ctxFtv Δ₁ ⊆ ctxFtv Δ₂ := by
        intro Δ₁ Δ₂ hperm
        induction hperm with
        | nil => exact Finset.Subset.refl _
        | cons _ _ ihp => exact Finset.union_subset_union_right ihp
        | swap p q Δ =>
          rcases p with ⟨x, A⟩
          rcases q with ⟨y, B⟩
          intro v hv
          simp only [ctxFtv_cons, Finset.mem_union] at hv ⊢
          rcases hv with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h3)
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact Finset.Subset.antisymm (hsub hp) (hsub hp.symm)
    exact .all L A fun a ha hfa ↦ ih a ha (hftv ▸ hfa)

private theorem AbsTypeOk.substTy {Γ : Ctx} {body : Term} {T U : Ty} (a : ℕ)
    (h : AbsTypeOk Γ body T) (hU : U.LC) :
    AbsTypeOk (ctxSubstTy a U Γ) body (T.substTy a U) := by
  induction h with
  | arr L C D hbody =>
    exact .arr L (C.substTy a U) (D.substTy a U) fun x hx ↦ (hbody x hx).substTy a hU
  | all L A _ ih =>
    refine .all (insert a (L ∪ U.ftv ∪ ctxFtv Γ)) (A.substTy a U) fun b hb _ ↦ ?_
    have hba : b ≠ a := fun heq ↦ hb (heq.symm ▸ Finset.mem_insert_self a _)
    have hb' : b ∉ L ∪ U.ftv ∪ ctxFtv Γ := fun hm ↦ hb (Finset.mem_insert_of_mem hm)
    have hbL : b ∉ L := fun hm ↦ hb' (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hbG : b ∉ ctxFtv Γ := fun hm ↦ hb' (Finset.mem_union_right _ hm)
    have h1 := ih b hbL hbG
    rw [Ty.substTy_openTy hU] at h1
    have hfb : (Ty.fvar b).substTy a U = .fvar b := by simp [hba]
    rwa [hfb] at h1

private theorem AbsTypeOk.allInst {Γ : Ctx} {body : Term} {A B : Ty}
    (h : AbsTypeOk Γ body (.all A)) (hB : B.LC) :
    AbsTypeOk Γ body (A.openTy B) := by
  cases h with
  | all L _ hbody =>
    let a := freshNat (L ∪ ctxFtv Γ ∪ A.ftv)
    have ha : a ∉ L ∪ ctxFtv Γ ∪ A.ftv := freshNat_not_mem _
    have haL : a ∉ L := fun hm ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have haG : a ∉ ctxFtv Γ := fun hm ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have haA : a ∉ A.ftv := fun hm ↦ ha (Finset.mem_union_right _ hm)
    have h1 := (hbody a haL haG).substTy a hB
    rw [ctxSubstTy_of_not_mem_ftv haG, ← Ty.openTy_eq_substTy haA hB] at h1
    exact h1

private theorem HasType.abs_typeOk {Γ : Ctx} {body : Term} {T : Ty}
    (h : HasType Γ (.abs body) T) : AbsTypeOk Γ body T := by
  generalize heq : Term.abs body = u at h
  induction h with
  | id _ => cases heq
  | ex _ ih => exact (ih heq).perm ((List.Perm.swap _ _ _).append_left _)
  | abs L _ hbody _ =>
    cases heq
    exact .arr L _ _ hbody
  | app _ _ _ _ _ => cases heq
  | pair _ _ _ _ _ => cases heq
  | letPair _ _ _ _ _ _ => cases heq
  | allInst _ hB _ ih => exact (ih heq).allInst hB
  | allIntro L _ ih => exact .all L _ fun a ha hfa ↦ ih a ha hfa heq

/-- Inversion of lambda-abstraction typing at an arrow type (modulo arbitrary `∀`-rules). -/
public theorem HasType.inv_abs_arr {Γ : Ctx} {body : Term} {C D : Ty}
    (h : HasType Γ (.abs body) (.arr C D)) :
    ∃ L : Finset ℕ, ∀ x, x ∉ L → HasType ((x, C) :: Γ) (body.openTm (.fvar x)) D := by
  cases h.abs_typeOk with
  | arr L _ _ hbody => exact ⟨L, hbody⟩

/-! ### Neutral-term characterization in `a`-atomic contexts -/

private def IsAtomOrEndo (a : ℕ) (T : Ty) : Prop :=
  T = .fvar a ∨ T = .arr (.fvar a) (.fvar a)

private def IsBaseCtx (a : ℕ) (Γ : Ctx) : Prop :=
  ∀ p ∈ Γ, IsAtomOrEndo a p.2

private inductive IsVacAll (P : Ty → Prop) : Ty → Prop where
  | base {A : Ty} : P A → IsVacAll P A
  | all {A : Ty} : A.LC → IsVacAll P A → IsVacAll P (.all A)

private theorem isVacAll_atomOrEndo_lc {a : ℕ} {T : Ty} (h : IsVacAll (IsAtomOrEndo a) T) :
    T.LC := by
  induction h with
  | base hA =>
    rcases hA with rfl | rfl
    · trivial
    · exact ⟨trivial, trivial⟩
  | all hlc _ =>
    change Ty.LCAt _ 1
    exact Ty.lcAt_mono hlc (Nat.zero_le 1)

private theorem isVacAll_atomOrEndo_ftv {a : ℕ} {T : Ty} (h : IsVacAll (IsAtomOrEndo a) T) :
    T.ftv ⊆ {a} := by
  induction h with
  | base hA =>
    rcases hA with rfl | rfl <;> simp
  | all _ _ ih => exact ih

private theorem openTyRec_eq_self_of_not_mem_ftv {A : Ty} {k b : ℕ}
    (hlc : (A.openTyRec k (.fvar b)).LCAt k) (hb : b ∉ (A.openTyRec k (.fvar b)).ftv) :
    A.LCAt k ∧ A.openTyRec k (.fvar b) = A := by
  induction A generalizing k with
  | bvar i =>
    simp only [Ty.openTyRec_bvar, Ty.lcAt_bvar_iff] at hlc hb ⊢
    by_cases hik : i = k
    · subst hik
      simp at hb
    · simp only [hik, ↓reduceIte, Ty.lcAt_bvar_iff] at hlc ⊢
      exact ⟨hlc, trivial⟩
  | fvar _ => exact ⟨trivial, rfl⟩
  | prod A B ihA ihB =>
    simp only [Ty.openTyRec_prod, Ty.lcAt_prod_iff, Ty.ftv_prod, Finset.mem_union, not_or]
      at hlc hb ⊢
    have h1 := ihA hlc.1 hb.1
    have h2 := ihB hlc.2 hb.2
    exact ⟨⟨h1.1, h2.1⟩, congrArg₂ Ty.prod h1.2 h2.2⟩
  | arr A B ihA ihB =>
    simp only [Ty.openTyRec_arr, Ty.lcAt_arr_iff, Ty.ftv_arr, Finset.mem_union, not_or]
      at hlc hb ⊢
    have h1 := ihA hlc.1 hb.1
    have h2 := ihB hlc.2 hb.2
    exact ⟨⟨h1.1, h2.1⟩, congrArg₂ Ty.arr h1.2 h2.2⟩
  | all A ih =>
    simp only [Ty.openTyRec_all, Ty.lcAt_all_iff, Ty.ftv_all] at hlc hb ⊢
    have h1 := ih hlc hb
    exact ⟨h1.1, congrArg Ty.all h1.2⟩

private theorem isBaseCtx_perm {a : ℕ} {Γ Γ' : Ctx} (h : IsBaseCtx a Γ) (hp : Γ.Perm Γ') :
    IsBaseCtx a Γ' := fun p hp' ↦ h p (hp.symm.subset hp')

private theorem normal_beta_appL {s t : Term} (ht : t.LC)
    (h : Relation.Normal StepBeta (.app s t)) : Relation.Normal StepBeta s :=
  fun ⟨_, hs⟩ ↦ h ⟨_, CongClosure.appL hs ht⟩

private theorem normal_beta_appR {s t : Term} (hs : s.LC)
    (h : Relation.Normal StepBeta (.app s t)) : Relation.Normal StepBeta t :=
  fun ⟨_, ht⟩ ↦ h ⟨_, CongClosure.appR hs ht⟩

private theorem normal_beta_letPairL {s t : Term} (ht : t.LCAt 2)
    (h : Relation.Normal StepBeta (.letPair s t)) : Relation.Normal StepBeta s :=
  fun ⟨_, hs⟩ ↦ h ⟨_, CongClosure.letPairL hs ht⟩

private theorem normal_beta_abs_open {body : Term} (h : Relation.Normal StepBeta (.abs body))
    {x : ℕ} (hx : x ∉ body.fv) : Relation.Normal StepBeta (body.openTm (.fvar x)) := by
  intro ⟨u, hu⟩
  have h1 := CongClosure.abs_close (fun _ _ ↦ BetaHead.lc) (fun _ _ ↦ BetaHead.subst_fvar) x hu
  rw [Term.closeTm_openTm hx] at h1
  exact h ⟨_, h1⟩

private def IsNeutralShape (u : Term) : Prop :=
  (∀ b, u ≠ .abs b) ∧ (∀ s t, u ≠ .pair s t)

private theorem isVacAll_mono {P Q : Ty → Prop} (himp : ∀ A, P A → Q A) {T : Ty}
    (h : IsVacAll P T) : IsVacAll Q T := by
  induction h with
  | base hA => exact .base (himp _ hA)
  | all hlc _ ih => exact .all hlc ih

private theorem neutral_baseCtx_inv {a : ℕ} {Γ : Ctx} {u : Term} {T : Ty}
    (h : HasType Γ u T) (hΓ : IsBaseCtx a Γ) (hn : Relation.Normal StepBeta u)
    (hneu : IsNeutralShape u) :
    (IsVacAll (fun X ↦ X = .arr (.fvar a) (.fvar a)) T ∧
      ∃ f, Γ = [(f, .arr (.fvar a) (.fvar a))] ∧ u = .fvar f) ∨
    (IsVacAll (fun X ↦ X = .fvar a) T ∧
      ∃ (fs : List ℕ) (x : ℕ),
        Γ.Perm (fs.map (fun f ↦ (f, .arr (.fvar a) (.fvar a))) ++ [(x, .fvar a)]) ∧
        u = composeChain (fs.map Term.fvar) (.fvar x)) := by
  induction h with
  | @id x A _ =>
    rcases hΓ (x, A) List.mem_cons_self with rfl | rfl
    · exact Or.inr ⟨.base rfl, [], x, List.Perm.refl _, rfl⟩
    · exact Or.inl ⟨.base rfl, x, rfl, rfl⟩
  | @ex Γ₁ Γ₂ x y A B t T _ ih =>
    have hp : (Γ₁ ++ (x, A) :: (y, B) :: Γ₂).Perm (Γ₁ ++ (y, B) :: (x, A) :: Γ₂) :=
      (List.Perm.swap _ _ _).append_left _
    rcases ih (isBaseCtx_perm hΓ hp.symm) hn hneu with ⟨_, f, hlen, _⟩ | ⟨hvac, fs, z, hperm, hu⟩
    · have := congrArg List.length hlen; simp at this
      exact False.elim (by omega)
    · exact Or.inr ⟨hvac, fs, z, hp.symm.trans hperm, hu⟩
  | abs _ _ _ _ => exact False.elim (hneu.1 _ rfl)
  | @app Γ₁ Γ₂ s t A B hs ht _ ih₁ ih₂ =>
    have hΓ₁ : IsBaseCtx a Γ₁ := fun p hp ↦ hΓ p (List.mem_append_left _ hp)
    have hΓ₂ : IsBaseCtx a Γ₂ := fun p hp ↦ hΓ p (List.mem_append_right _ hp)
    have hns : Relation.Normal StepBeta s := normal_beta_appL ht.lc_term hn
    have hnt : Relation.Normal StepBeta t := normal_beta_appR hs.lc_term hn
    have hs_neu : IsNeutralShape s := by
      refine ⟨fun b heq ↦ ?_, fun s₁ s₂ heq ↦ ?_⟩
      · subst heq
        exact hn ⟨_, CongClosure.head (Or.inl (Beta1Head.beta1 hs.lc_term ht.lc_term))⟩
      · subst heq
        exact HasType.pair_isAllProd hs
    rcases ih₁ hΓ₁ hns hs_neu with ⟨hvac₁, f, rfl, rfl⟩ | ⟨hvac₁, _⟩
    · cases hvac₁ with
      | base hAB =>
        cases hAB
        have ht_neu : IsNeutralShape t := by
          refine ⟨fun b heq ↦ ?_, fun s₁ s₂ heq ↦ ?_⟩
          · subst heq; exact HasType.abs_isAllArr ht
          · subst heq; exact HasType.pair_isAllProd ht
        rcases ih₂ hΓ₂ hnt ht_neu with ⟨hvac₂, _⟩ | ⟨_, fs, x, hperm₂, rfl⟩
        · cases hvac₂ with | base hbad => cases hbad
        · refine Or.inr ⟨.base rfl, f :: fs, x, ?_, rfl⟩
          simpa [List.map_cons] using hperm₂.cons (f, Ty.arr (.fvar a) (.fvar a))
    · cases hvac₁ with | base hbad => cases hbad
  | pair _ _ _ _ _ => exact False.elim (hneu.2 _ _ rfl)
  | @letPair L Γ₁ Γ₂ s t A B C hs ht _ ihs _ =>
    have hΓ₁ : IsBaseCtx a Γ₁ := fun p hp ↦ hΓ p (List.mem_append_left _ hp)
    have hlc_t : t.LCAt 2 := by
      let x := freshNat L
      have hx : x ∉ L := freshNat_not_mem L
      let y := freshNat (insert x L)
      have hy' : y ∉ insert x L := freshNat_not_mem (insert x L)
      have hy : y ∉ L := fun hm ↦ hy' (Finset.mem_insert_of_mem hm)
      have hxy : x ≠ y := fun heq ↦ hy' (heq ▸ Finset.mem_insert_self x L)
      exact Term.lcAt_of_openTmRec_fvar (Term.lcAt_of_openTmRec_fvar (ht x y hx hy hxy).lc_term)
    have hns : Relation.Normal StepBeta s := normal_beta_letPairL hlc_t hn
    have hs_neu : IsNeutralShape s := by
      refine ⟨fun b heq ↦ ?_, fun s₁ s₂ heq ↦ ?_⟩
      · subst heq; exact HasType.abs_isAllArr hs
      · subst heq
        have ⟨h1, h2⟩ := hs.lc_term
        exact hn ⟨_, CongClosure.head (Or.inr (Beta2Head.beta2 h1 h2 hlc_t))⟩
    rcases ihs hΓ₁ hns hs_neu with ⟨hvac₁, _⟩ | ⟨hvac₁, _⟩
    · cases hvac₁ with | base hbad => cases hbad
    · cases hvac₁ with | base hbad => cases hbad
  | @allInst Γ t A B _ _ _ ih =>
    rcases ih hΓ hn hneu with ⟨hvac, hrest⟩ | ⟨hvac, hrest⟩
    · cases hvac with
      | base hbad => cases hbad
      | all hlc hvac' =>
        rw [Ty.openTy_of_lc hlc]
        exact Or.inl ⟨hvac', hrest⟩
    · cases hvac with
      | base hbad => cases hbad
      | all hlc hvac' =>
        rw [Ty.openTy_of_lc hlc]
        exact Or.inr ⟨hvac', hrest⟩
  | @allIntro L Γ t A _ ih =>
    let b := freshNat (insert a (L ∪ ctxFtv Γ))
    have hb : b ∉ insert a (L ∪ ctxFtv Γ) := freshNat_not_mem _
    have hba : b ≠ a := fun heq ↦ hb (heq.symm ▸ Finset.mem_insert_self a _)
    have hb' : b ∉ L ∪ ctxFtv Γ := fun hm ↦ hb (Finset.mem_insert_of_mem hm)
    have hbL : b ∉ L := fun hm ↦ hb' (Finset.mem_union_left _ hm)
    have hbG : b ∉ ctxFtv Γ := fun hm ↦ hb' (Finset.mem_union_right _ hm)
    rcases ih b hbL hbG hΓ hn hneu with ⟨hvac, hrest⟩ | ⟨hvac, hrest⟩
    · have hvac0 : IsVacAll (IsAtomOrEndo a) (A.openTy (.fvar b)) :=
        isVacAll_mono (fun _ h ↦ Or.inr h) hvac
      have hb_not_ftv : b ∉ (A.openTy (.fvar b)).ftv := fun hm ↦
        hba (Finset.mem_singleton.mp (isVacAll_atomOrEndo_ftv hvac0 hm))
      rcases openTyRec_eq_self_of_not_mem_ftv (isVacAll_atomOrEndo_lc hvac0) hb_not_ftv with
        ⟨hAlc, hAeq⟩
      rw [Ty.openTy_eq_openTyRec, hAeq] at hvac
      exact Or.inl ⟨.all hAlc hvac, hrest⟩
    · have hvac0 : IsVacAll (IsAtomOrEndo a) (A.openTy (.fvar b)) :=
        isVacAll_mono (fun _ h ↦ Or.inl h) hvac
      have hb_not_ftv : b ∉ (A.openTy (.fvar b)).ftv := fun hm ↦
        hba (Finset.mem_singleton.mp (isVacAll_atomOrEndo_ftv hvac0 hm))
      rcases openTyRec_eq_self_of_not_mem_ftv (isVacAll_atomOrEndo_lc hvac0) hb_not_ftv with
        ⟨hAlc, hAeq⟩
      rw [Ty.openTy_eq_openTyRec, hAeq] at hvac
      exact Or.inr ⟨.all hAlc hvac, hrest⟩

private theorem peel_lambdas (a : ℕ) : ∀ (k : ℕ) (Γ : Ctx) (t : Term),
    IsBaseCtx a Γ →
    HasType Γ t (Ty.iterArr k (.arr (.fvar a) (.fvar a)) (.arr (.fvar a) (.fvar a))) →
    Relation.Normal StepBeta t →
    ∃ (fs : List ℕ) (body : Term),
      fs.length = k ∧ fs.Nodup ∧ (∀ f ∈ fs, f ∉ ctxDom Γ ∪ body.fv) ∧
      t = Term.absN k body ∧
      HasType (fs.reverse.map (fun f ↦ (f, Ty.arr (.fvar a) (.fvar a))) ++ Γ)
        (openListDesc (fs.map Term.fvar) body) (.arr (.fvar a) (.fvar a)) ∧
      Relation.Normal StepBeta (openListDesc (fs.map Term.fvar) body)
  | 0, Γ, t, _, ht, hn =>
    ⟨[], t, rfl, List.nodup_nil, by simp, rfl, by simpa using ht,
      by simpa using hn⟩
  | k + 1, Γ, t, hΓ, ht, hn => by
    have hAbs : ∃ u, t = .abs u := by
      cases t with
      | abs u => exact ⟨u, rfl⟩
      | pair _ _ => exact False.elim (HasType.pair_isAllProd ht)
      | bvar _ => exact False.elim (by simpa using ht.lc_term)
      | fvar z =>
        have hneu : IsNeutralShape (.fvar z) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
        rcases neutral_baseCtx_inv ht hΓ hn hneu with ⟨hvac, _⟩ | ⟨hvac, _⟩
        · cases hvac with | base hbad => cases hbad
        · cases hvac with | base hbad => cases hbad
      | app s₁ s₂ =>
        have hneu : IsNeutralShape (.app s₁ s₂) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
        rcases neutral_baseCtx_inv ht hΓ hn hneu with ⟨hvac, _⟩ | ⟨hvac, _⟩
        · cases hvac with | base hbad => cases hbad
        · cases hvac with | base hbad => cases hbad
      | letPair s₁ s₂ =>
        have hneu : IsNeutralShape (.letPair s₁ s₂) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
        rcases neutral_baseCtx_inv ht hΓ hn hneu with ⟨hvac, _⟩ | ⟨hvac, _⟩
        · cases hvac with | base hbad => cases hbad
        · cases hvac with | base hbad => cases hbad
    rcases hAbs with ⟨u, rfl⟩
    rcases HasType.inv_abs_arr ht with ⟨L, hbody⟩
    let f := freshNat (L ∪ ctxDom Γ ∪ u.fv)
    have hf : f ∉ L ∪ ctxDom Γ ∪ u.fv := freshNat_not_mem _
    have hfL : f ∉ L := fun hm ↦ hf (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hfG : f ∉ ctxDom Γ := fun hm ↦ hf (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hfu : f ∉ u.fv := fun hm ↦ hf (Finset.mem_union_right _ hm)
    have hΓ' : IsBaseCtx a ((f, .arr (.fvar a) (.fvar a)) :: Γ) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inr rfl
      · exact hΓ p hp'
    have h1 := hbody f hfL
    have hn1 := normal_beta_abs_open hn hfu
    rcases peel_lambdas a k ((f, .arr (.fvar a) (.fvar a)) :: Γ) (u.openTm (.fvar f))
      hΓ' h1 hn1 with ⟨fs, body', hlen, hnd, hfresh, hu_eq, hder, hnorm⟩
    let body := body'.closeTmRec k f
    have hu_absN : u = Term.absN k body := by
      have hc := congrArg (fun z ↦ z.closeTm f) hu_eq
      rw [Term.closeTm_openTm hfu, closeTm_absN] at hc
      exact hc
    have hbody_open : body.openTmRec k (.fvar f) = body' := by
      have h2 := congrArg (fun z ↦ z.openTm (.fvar f)) hu_absN
      rw [hu_eq, openTm_absN] at h2
      exact (absN_injective h2).symm
    have hf_not_fs : f ∉ fs := fun hm ↦
      hfresh f hm (Finset.mem_union_left _ (by simp [ctxDom_cons]))
    have hopen_eq : openListDesc ((f :: fs).map Term.fvar) body =
        openListDesc (fs.map Term.fvar) body' := by
      simp [List.map_cons, List.length_map, hlen, hbody_open]
    refine ⟨f :: fs, body, by simp [hlen], List.nodup_cons.mpr ⟨hf_not_fs, hnd⟩, ?_,
      congrArg Term.abs hu_absN, ?_, ?_⟩
    · intro g hg hm
      rcases List.mem_cons.mp hg with rfl | hg'
      · rcases Finset.mem_union.mp hm with hG | hb
        · exact hfG hG
        · simp [body, Term.fv_closeTmRec] at hb
      · rcases Finset.mem_union.mp hm with hG | hb
        · exact hfresh g hg' (Finset.mem_union_left _ (by simp [ctxDom_cons, hG]))
        · simp only [body, Term.fv_closeTmRec, Finset.mem_erase] at hb
          exact hfresh g hg' (Finset.mem_union_right _ hb.2)
    · rw [hopen_eq]
      simpa [List.reverse_cons, List.map_append, List.map_cons, List.append_assoc] using hder
    · rwa [hopen_eq]

private theorem perm_of_nodup_perm {fs gs : List ℕ} {r : ℕ}
    (hfs_len : fs.length = r) (hfs_nd : fs.Nodup) (hperm : gs.Perm fs) :
    ∃ π : Equiv.Perm (Fin r), ∀ k : Fin r,
      gs[k.val]'(by rw [hperm.length_eq, hfs_len]; exact k.isLt) =
        fs[r - 1 - (π k).val]'(by omega) := by
  have hgs_len : gs.length = r := hperm.length_eq.trans hfs_len
  have hgs_nd : gs.Nodup := hperm.nodup_iff.mpr hfs_nd
  have hfind : ∀ k : Fin r, ∃ j : Fin r, gs[k.val]'(by omega) = fs[r - 1 - j.val]'(by omega) := by
    intro k
    have hmem : gs[k.val]'(by omega) ∈ fs := hperm.subset (List.getElem_mem _)
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    refine ⟨⟨r - 1 - i, by omega⟩, ?_⟩
    have hidx : r - 1 - (r - 1 - i) = i := by omega
    simpa [hidx] using heq.symm
  let f : Fin r → Fin r := fun k ↦ Classical.choose (hfind k)
  have hf_spec : ∀ k : Fin r, gs[k.val]'(by omega) = fs[r - 1 - (f k).val]'(by omega) :=
    fun k ↦ Classical.choose_spec (hfind k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have h1 := hf_spec k₁
    have h2 := hf_spec k₂
    simp only [heq] at h1
    have hge : gs[k₁.val]'(by omega) = gs[k₂.val]'(by omega) := h1.trans h2.symm
    have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hgs_nd)
      (a₁ := ⟨k₁.val, by omega⟩) (a₂ := ⟨k₂.val, by omega⟩) hge)
    exact Fin.ext hidx
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), hf_spec⟩

private theorem openListDesc_abs_eq (xs : List ℕ) (t : Term) :
    openListDesc (xs.map Term.fvar) (.abs t) = .abs (openListAt 1 (xs.map Term.fvar) t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, openListDesc_cons, openListAt, List.length_map, Term.openTmRec_abs]
    rw [ih, Nat.add_comm 1 xs.length]

private theorem openTm_openListAt_one (ss : List Term) (u t : Term) :
    (openListAt 1 ss t).openTm u = openListDesc (ss ++ [u]) t := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    simp only [openListAt, List.cons_append, openListDesc_cons, List.length_append,
      List.length_singleton]
    rw [ih, Nat.add_comm 1 ss.length]

private theorem isAbs_of_openListDesc_fvar {xs : List ℕ} {t u : Term}
    (h : openListDesc (xs.map Term.fvar) t = .abs u) : ∃ t0, t = .abs t0 := by
  induction xs generalizing t with
  | nil => exact ⟨u, h⟩
  | cons x xs ih =>
    simp only [List.map_cons, openListDesc_cons, List.length_map] at h
    rcases ih h with ⟨t0, ht0⟩
    cases t with
    | abs s => exact ⟨s, rfl⟩
    | bvar i =>
      simp only [Term.openTmRec_bvar] at ht0
      split at ht0 <;> cases ht0
    | fvar _ | app _ _ | pair _ _ | letPair _ _ => simp at ht0

private theorem absN_add_one (n : ℕ) (t : Term) :
    Term.absN (n + 1) t = Term.absN n (.abs t) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.abs ih

/-- Complete classification of closed linear `β`-normal forms of type `T_r`: every closed linear
`β`-normal term of type `T_r` is either `permComb r π` for some `π : Equiv.Perm (Fin r)`, or
(exclusively when `r = 1`) `idComb`. -/
public theorem normalBeta_baseType_char (r : ℕ) {t : Term}
    (ht : HasType [] t (Ty.baseType r)) (hn : Relation.Normal StepBeta t) :
    (∃ π : Equiv.Perm (Fin r), t = permComb r π) ∨ (r = 1 ∧ t = idComb) := by
  have ht_inst :
      HasType [] t (Ty.iterArr r (.arr (.fvar 0) (.fvar 0)) (.arr (.fvar 0) (.fvar 0))) := by
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst ht (B := .fvar 0) trivial (by simp)
  rcases peel_lambdas 0 r [] t (by intro p hp; cases hp) ht_inst hn with
    ⟨fs, body, hfs_len, hfs_nd, hfs_fresh, ht_eq, hder, hnorm⟩
  rw [List.append_nil] at hder
  have hΓf : IsBaseCtx 0 (fs.reverse.map fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))) := by
    intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; exact Or.inr rfl
  generalize hw : openListDesc (fs.map Term.fvar) body = w at hder hnorm
  cases w with
  | abs inner =>
    rcases isAbs_of_openListDesc_fvar hw with ⟨inner0, rfl⟩
    rw [openListDesc_abs_eq] at hw
    have hinner_eq : openListAt 1 (fs.map Term.fvar) inner0 = inner := Term.abs.inj hw
    rcases HasType.inv_abs_arr hder with ⟨L, hinner⟩
    let x := freshNat (L ∪ fs.toFinset ∪ inner.fv ∪ inner0.fv)
    have hx : x ∉ L ∪ fs.toFinset ∪ inner.fv ∪ inner0.fv := freshNat_not_mem _
    have hxL : x ∉ L := fun hm ↦
      hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hx_fs : x ∉ fs := fun hm ↦
      hx (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))))
    have hx_inner : x ∉ inner.fv := fun hm ↦
      hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hx_inner0 : x ∉ inner0.fv := fun hm ↦ hx (Finset.mem_union_right _ hm)
    have hder_x := hinner x hxL
    have hnorm_x := normal_beta_abs_open hnorm hx_inner
    have hΓx : IsBaseCtx 0
        ((x, .fvar 0) :: fs.reverse.map fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl rfl
      · exact hΓf p hp'
    have hneu_x : IsNeutralShape (inner.openTm (.fvar x)) := by
      refine ⟨fun b heq ↦ ?_, fun s₁ s₂ heq ↦ ?_⟩
      · rw [heq] at hder_x; exact HasType.abs_isAllArr hder_x
      · rw [heq] at hder_x; exact HasType.pair_isAllProd hder_x
    rcases neutral_baseCtx_inv hder_x hΓx hnorm_x hneu_x with ⟨hvac, _⟩ | ⟨_, gs, y, hperm, hchain⟩
    · cases hvac with | base hbad => cases hbad
    · have hy_mem : (y, Ty.fvar 0) ∈
          (x, Ty.fvar 0) :: fs.reverse.map (fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))) :=
        hperm.symm.subset (List.mem_append_right _ (List.mem_singleton_self _))
      have hyx : y = x := by
        rcases List.mem_cons.mp hy_mem with h1 | h2
        · exact (Prod.mk.inj h1).1
        · simp only [List.mem_map] at h2
          rcases h2 with ⟨_, _, heq⟩
          cases (Prod.mk.inj heq).2
      subst hyx
      have hperm_map : (fs.reverse.map fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))).Perm
          (gs.map fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))) := by
        have h1 : ((x, Ty.fvar 0) :: fs.reverse.map fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))).Perm
            ((x, Ty.fvar 0) :: gs.map fun f ↦ (f, Ty.arr (.fvar 0) (.fvar 0))) :=
          hperm.trans (List.perm_append_comm (l₂ := [(x, Ty.fvar 0)]))
        exact (List.perm_cons (x, Ty.fvar 0)).mp h1
      have hgs_perm_fs : gs.Perm fs := by
        have h1 := (hperm_map.symm.map Prod.fst)
        simp only [List.map_map, Function.comp_def, List.map_id'] at h1
        exact h1.trans (List.reverse_perm fs)
      rcases perm_of_nodup_perm hfs_len hfs_nd hgs_perm_fs with ⟨π, hπ⟩
      left
      refine ⟨π, ?_⟩
      have hss_lc : ∀ s ∈ (fs ++ [x]).map Term.fvar, s.LC := by
        intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
      have hopen_perm : openListDesc ((fs ++ [x]).map Term.fvar) (permBody r π (.bvar 0)) =
          composeChain (gs.map Term.fvar) (.fvar x) := by
        simp only [permBody_eq_composeChain, openListDesc_composeChain, List.map_map]
        have hx0 : openListDesc ((fs ++ [x]).map Term.fvar) (.bvar 0) = .fvar x := by
          rw [openListDesc_bvar_lt hss_lc (by simp [hfs_len])]
          simp [hfs_len]
        rw [hx0]
        congr 1
        apply List.ext_getElem (by simp [hgs_perm_fs.length_eq, hfs_len])
        intro k hk₁ hk₂
        simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
        rw [openListDesc_bvar_lt hss_lc (by simp [hfs_len])]
        simp only [List.getElem_map, List.length_map, List.length_append, List.length_singleton,
          hfs_len, Fin.cast_mk]
        have hidx_lt : r + 1 - 1 - ((π ⟨k, by simpa using hk₁⟩).val + 1) < fs.length := by
          rw [hfs_len]; omega
        rw [List.getElem_append_left hidx_lt]
        have hEq := hπ ⟨k, by simpa using hk₁⟩
        have hsub : r + 1 - 1 - ((π ⟨k, by simpa using hk₁⟩).val + 1) =
            r - 1 - (π ⟨k, by simpa using hk₁⟩).val := by omega
        simp only [hsub, hEq]
      have hopen_eq : openListDesc ((fs ++ [x]).map Term.fvar) inner0 =
          openListDesc ((fs ++ [x]).map Term.fvar) (permBody r π (.bvar 0)) := by
        rw [hopen_perm, ← hchain, ← hinner_eq, openTm_openListAt_one]
        simp [List.map_append]
      have hnd_fx : (fs ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hfs_nd, List.nodup_singleton x, fun a ha b hb heq ↦ ?_⟩
        rw [List.mem_singleton.mp hb] at heq
        exact hx_fs (heq ▸ ha)
      have hinner0_fv : ∀ z ∈ fs ++ [x], z ∉ inner0.fv := by
        intro z hz
        rcases List.mem_append.mp hz with hzf | hzx
        · exact fun hm ↦ hfs_fresh z hzf (Finset.mem_union_right _ hm)
        · rw [List.mem_singleton.mp hzx]; exact hx_inner0
      have hperm_fv : ∀ z ∈ fs ++ [x], z ∉ (permBody r π (.bvar 0)).fv := by
        intro z _; simp
      have hclose := congrArg (closeListDesc (fs ++ [x])) hopen_eq
      rw [closeListDesc_openListDesc hnd_fx hinner0_fv,
        closeListDesc_openListDesc hnd_fx hperm_fv] at hclose
      have hlen_fx : (fs ++ [x]).length = r + 1 := by simp [hfs_len]
      rw [hlen_fx] at hclose
      rw [ht_eq, ← absN_add_one, hclose]
      rfl
  | pair _ _ =>
    exact False.elim (HasType.pair_isAllProd hder)
  | bvar _ =>
    exact False.elim (by simpa using hder.lc_term)
  | fvar z =>
    have hneu : IsNeutralShape (.fvar z) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
    rcases neutral_baseCtx_inv hder hΓf hnorm hneu with ⟨_, f, hctx_eq, hw_f⟩ | ⟨hvac, _⟩
    · have hlen1 : r = 1 := by
        have hlen := congrArg List.length hctx_eq
        simpa [hfs_len] using hlen
      subst hlen1
      rcases fs with _ | ⟨f0, _ | ⟨_, _⟩⟩
      · simp at hfs_len
      · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hctx_eq
        rcases hctx_eq with rfl
        right
        refine ⟨rfl, ?_⟩
        have hopen1 : body.openTm (.fvar f0) = .fvar f0 := by
          simpa [Term.openTm_eq_openTmRec] using hw.trans hw_f
        have hf0_not_fv : f0 ∉ body.fv := fun hm ↦
          hfs_fresh f0 List.mem_cons_self (Finset.mem_union_right _ hm)
        have hbody0 : body = .bvar 0 := by
          have hc := congrArg (fun z ↦ z.closeTm f0) hopen1
          rw [Term.closeTm_openTm hf0_not_fv] at hc
          simpa using hc
        simp [ht_eq, hbody0, idComb_eq_abs]
      · simp at hfs_len
    · cases hvac with | base hbad => cases hbad
  | app s₁ s₂ =>
    have hneu : IsNeutralShape (.app s₁ s₂) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
    rcases neutral_baseCtx_inv hder hΓf hnorm hneu with ⟨_, _, _, hw_f⟩ | ⟨hvac, _⟩
    · cases hw_f
    · cases hvac with | base hbad => cases hbad
  | letPair s₁ s₂ =>
    have hneu : IsNeutralShape (.letPair s₁ s₂) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
    rcases neutral_baseCtx_inv hder hΓf hnorm hneu with ⟨_, _, _, hw_f⟩ | ⟨hvac, _⟩
    · cases hw_f
    · cases hvac with | base hbad => cases hbad

/-- Bijection between `Equiv.Perm (Fin r)` and closed linear `β`-normal forms of `T_r`
for all `r ≠ 1` (`main.tex:208`). -/
public noncomputable def normalBeta_baseType_equiv (r : ℕ) (hr : r ≠ 1) :
    Equiv.Perm (Fin r) ≃
      { t : Term // HasType [] t (Ty.baseType r) ∧ Relation.Normal StepBeta t } :=
  Equiv.ofBijective
    (fun π ↦ ⟨permComb r π, (hasMonoType_permComb r π).mono_to_poly, normal_permComb r π⟩)
    ⟨fun _ _ h ↦ permComb_injective r (Subtype.ext_iff.mp h),
     fun ⟨t, ht, hn⟩ ↦ by
       rcases normalBeta_baseType_char r ht hn with ⟨π, rfl⟩ | ⟨rfl, _⟩
       · exact ⟨π, rfl⟩
       · exact False.elim (hr rfl)⟩

/-- For all `r ≠ 1` (in particular all `r ≥ 2` and `r = 0`), there are exactly `r!` closed linear
`β`-normal terms of type `T_r` (`main.tex:208`). -/
public theorem card_normalBeta_baseType (r : ℕ) (hr : r ≠ 1) :
    Nat.card { t : Term // HasType [] t (Ty.baseType r) ∧ Relation.Normal StepBeta t } =
      r.factorial := by
  rw [← Nat.card_congr (normalBeta_baseType_equiv r hr), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Bijection between `Equiv.Perm (Fin r)` and closed linear `βη`-normal forms of `T_r`
for EVERY `r : ℕ` (`main.tex:208`). -/
public noncomputable def normalBetaEta_baseType_equiv (r : ℕ) :
    Equiv.Perm (Fin r) ≃
      { t : Term // HasType [] t (Ty.baseType r) ∧ Relation.Normal StepBetaEta t } :=
  Equiv.ofBijective
    (fun π ↦
      if hr : r = 1 then
        ⟨idComb, hr ▸ hasMonoType_idComb_baseType_one.mono_to_poly, normalBetaEta_idComb⟩
      else
        ⟨permComb r π, (hasMonoType_permComb r π).mono_to_poly, normalBetaEta_permComb r hr π⟩)
    ⟨fun π₁ π₂ h ↦ by
      by_cases hr : r = 1
      · subst hr; exact Subsingleton.elim _ _
      · simp only [hr, ↓reduceDIte, Subtype.mk.injEq] at h
        exact permComb_injective r h,
     fun ⟨t, ht, hn⟩ ↦ by
      have hnβ : Relation.Normal StepBeta t :=
        fun ⟨u, hu⟩ ↦ hn ⟨u, CongClosure.mono (fun _ _ hr ↦ hr.elim Or.inl (Or.inr ∘ Or.inl)) hu⟩
      rcases normalBeta_baseType_char r ht hnβ with ⟨π, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hr : r = 1
        · subst hr
          exact False.elim (hn ⟨idComb,
            CongClosure.mono (fun _ _ h ↦ Or.inr (Or.inr (Or.inl h))) (stepEta1_permComb_one π)⟩)
        · exact ⟨π, by simp [hr]⟩
      · exact ⟨1, by simp⟩⟩

/-- Main normal-form cardinality theorem (`main.tex:208`): for EVERY `r : ℕ`, the number of
closed linear `βη`-normal terms of type `T_r` is exactly `r!`. -/
public theorem card_normalBetaEta_baseType (r : ℕ) :
    Nat.card { t : Term // HasType [] t (Ty.baseType r) ∧ Relation.Normal StepBetaEta t } =
      r.factorial := by
  rw [← Nat.card_congr (normalBetaEta_baseType_equiv r), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end Papers.arxiv_2603_25337




