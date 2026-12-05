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

public import Papers.arxiv_2602_02091.AlphabetGadgets
import Papers.arxiv_2602_02091.TermCoding

/-!
# Syntactic Constraint Terms and Environments (`def:H`, `def:SF_SH`)

This module defines the syntactic constraint terms $H_\star, H_0, H_R$ (`def:H`), the
substitutions $S_F, S_H$ (`def:SF_SH`), the argument lists for Theorem `thm:shape`, and the
shared head-output classification lemma `substSH_head_range` used in `SyntacticConstraints`.

## Main definitions

* `Papers.arxiv_2602_02091.termHStar`, `termH0`, `termHR`: syntactic constraint terms (`def:H`).
* `Papers.arxiv_2602_02091.envSF`, `substSF`, `envSH`, `substSH`: substitutions $S_F$ and $S_H$
  (`def:SF_SH`).
* `Papers.arxiv_2602_02091.sfArgs`, `shArgs`: argument lists for Theorem `thm:shape`.

## Main results

* `Papers.arxiv_2602_02091.termHStar_typing`, `termH0_typing`, `termHR_typing`: typing of
  $H_\star, H_0, H_R$.
* `Papers.arxiv_2602_02091.termHStar_app_betaSteps`, `termH0_app_betaSteps`,
  `termHR_app_betaSteps`: evaluation of $H_\star, H_0, H_R$.
* `Papers.arxiv_2602_02091.substSH_head_range`: output classification for neutral heads under
  $S_H$.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Small Helper Lemmas -/

theorem HasType.multiApp_fvar_inv {Γ : Ctx} {x : ℕ} {Ns : List LTerm} {τ : STy}
    (h : HasType Γ (Term.multiApp (fvar x) Ns) τ) :
    ∃ σs : List STy, ∃ hlen : σs.length = Ns.length,
      (⟨x, arrList σs τ⟩ : (_ : ℕ) × STy) ∈ Γ ∧
      ∀ (i : ℕ) (hi : i < Ns.length), HasType Γ Ns[i] (σs[i]'(hlen.symm ▸ hi)) := by
  obtain ⟨σs, hlen, hvar, hargs⟩ := h.multiApp_inv
  exact ⟨σs, hlen, hvar.var_inv, hargs⟩

theorem open_lc_of_abs {M N : LTerm} (hM : M.abs.LC) (hN : N.LC) : (M ^ N).LC := by
  cases hM with
  | abs L _ hb =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ M.fv)
    have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ hc)
    have hxM : x ∉ M.fv := fun hc ↦ hx (Finset.mem_union_right _ hc)
    rw [subst_intro x N M hxM]
    exact subst_lc (hb x hxL) hN

theorem fv_subst_subset (M N : LTerm) (x : ℕ) : M[x := N].fv ⊆ M.fv ∪ N.fv := by
  intro y hy
  rcases subst_preserve_not_fvar (y := x) M N with h | h
  · rw [h] at hy
    exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hy)
  · rw [h] at hy
    rcases Finset.mem_union.mp hy with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h1)
    · exact Finset.mem_union_right _ h2

theorem not_abs_betaEq_fvar {B : LTerm} {u : ℕ} (h : BetaEq B.abs (fvar u)) : False := by
  have hnorm : IsNormal (fvar u) := fun ⟨_, hs⟩ ↦ by cases hs with | base hb => cases hb
  have hred : BetaSteps B.abs (fvar u) := betaEq_normal_to_steps hnorm h
  have haux : ∀ M N : LTerm, BetaSteps M N → (∃ C : LTerm, M = C.abs) → ∃ D : LTerm, N = D.abs := by
    intro M N hst
    induction hst with
    | refl => exact id
    | tail _ hstep ih =>
      intro hM
      obtain ⟨C, rfl⟩ := ih hM
      cases hstep with
      | base hb => cases hb
      | abs _ _ => exact ⟨_, rfl⟩
  obtain ⟨D, hEq⟩ := haux _ _ hred ⟨B, rfl⟩
  cases hEq

/-! ### Syntactic Constraint Terms `H_*`, `H_0`, `H_R` (`def:H`) -/

/-- Term `H_* := λ h g s_0 ... s_{K+4}. [g δ_•, $ ↦ s_$, _ ↦ s_⊥]` (`def:H`). -/
@[expose] def termHStar (K : ℕ) : LTerm :=
  absN (K + 7) (caseTerm K (.app (.bvar (K + 5)) (delta K (symBullet K)))
    [(symDollar K, .bvar (K + 4 - symDollar K))] (.bvar 0))

/-- Term `H_0 := λ h x s_0 ... s_{K+4}. [x, 1 ↦ s_$, _ ↦ s_⊥]` (`def:H`). -/
@[expose] def termH0 (K : ℕ) : LTerm :=
  absN (K + 7) (caseTerm K (.bvar (K + 5))
    [(1, .bvar (K + 4 - symDollar K))] (.bvar 0))

/-- Term `H_R := λ h x s_0 ... s_{K+4}. [h π_⊤, • ↦ [x, 1 ↦ s_1, _ ↦ s_⊥], _ ↦ s_⊥]` (`def:H`). -/
@[expose] def termHR (K : ℕ) : LTerm :=
  absN (K + 7) (caseTerm K (.app (.bvar (K + 6)) (pi K (symTop K)))
    [(symBullet K, caseTerm K (.bvar (K + 5)) [(1, .bvar (K + 4 - 1))] (.bvar 0))] (.bvar 0))

private lemma openMany_fvar_bvar_at {xs : List ℕ} {n i j : ℕ}
    (hlen : xs.length = n) (hi : i < n) (hj : j = n - 1 - i) :
    openMany (xs.map fvar) (.bvar j) = fvar (xs[i]'(hlen ▸ hi)) := by
  have hlc : ∀ u ∈ xs.map fvar, u.LC := by
    intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y
  have h := openMany_bvar (xs.map fvar) hlc (i := i)
    (by simp only [List.length_map, hlen]; exact hi)
  subst hj; simpa [hlen] using h

private lemma typing_ctx_extend_iota {K : ℕ} {Γ : Ctx} {σ₀ σ₁ : STy} {xs : List ℕ}
    (hlen : xs.length = (σ₀ :: σ₁ :: List.replicate (K + 5) iota).length)
    (hwf : (((xs.zip (σ₀ :: σ₁ :: List.replicate (K + 5) iota)).reverse.map
      fun p ↦ (⟨p.1, p.2⟩ : (_ : ℕ) × STy)) ++ Γ)✓)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i < K + 7) :
    HasType (((xs.zip (σ₀ :: σ₁ :: List.replicate (K + 5) iota)).reverse.map
      fun p ↦ ⟨p.1, p.2⟩) ++ Γ) (fvar (xs[i]'(by simp at hlen; omega))) iota := by
  have hm := mem_ctx_extend (Γ := Γ) (i := i)
    (by simp only [List.length_cons, List.length_replicate] at hlen; omega) hlen
  have hget : (σ₀ :: σ₁ :: List.replicate (K + 5) iota)[i]'(by simp; omega) = iota := by
    rcases i with _ | _ | k
    · omega
    · omega
    · simp
  rw [hget] at hm
  exact Typing.var hwf hm

theorem termHStar_typing {K : ℕ} {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termHStar K) (tyZStar (kappa K)) := by
  unfold termHStar; rw [tyZStar_eq]
  have hty_eq : (kappa K ⤳ kappa K) ⤳ ((kappa K ⤳ kappa K) ⤳ kappa K) ⤳ kappa K =
      arrList ((kappa K ⤳ kappa K) :: ((kappa K ⤳ kappa K) ⤳ kappa K) ::
        List.replicate (K + 5) iota) iota := by
    simp [kappa_eq_arrN, arrList_replicate]
  rw [hty_eq]
  have hmain := HasType.absN_intro (Γ := Γ)
    (M := caseTerm K (.app (.bvar (K + 5)) (delta K (symBullet K)))
      [(symDollar K, .bvar (K + 4 - symDollar K))] (.bvar 0))
    (σs := (kappa K ⤳ kappa K) :: ((kappa K ⤳ kappa K) ⤳ kappa K) ::
      List.replicate (K + 5) iota) (τ := iota) fun xs hlen hnd hfresh ↦ by
      have hlen' : xs.length = K + 7 := hlen.trans (by simp)
      have hwf := ctx_wf_extend hΓ hlen hnd fun x hx hc ↦ hfresh x hx (Finset.mem_union_left _ hc)
      have hs := sym_order K
      rw [openMany_caseTerm, openMany_app, openMany_lc _ (delta_lc (by omega))]
      have hg := openMany_fvar_bvar_at hlen' (i := 1) (j := K + 5) (by omega) (by omega)
      have hsd := openMany_fvar_bvar_at hlen' (i := symDollar K + 2)
        (j := K + 4 - symDollar K) (by omega) (by omega)
      have hsb := openMany_fvar_bvar_at hlen' (i := K + 6) (j := 0) (by omega) (by omega)
      simp only [List.map_cons, List.map_nil, hg, hsd, hsb]
      apply caseTerm_typing
      · exact Typing.app (Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 1) (by omega) hlen))
          (delta_typing (by omega) hwf)
      · exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp
        exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
  simpa only [List.length_cons, List.length_replicate] using hmain

theorem termH0_typing {K : ℕ} (hK : 1 ≤ K) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termH0 K) (tyZ0 (kappa K)) := by
  unfold termH0; rw [tyZ0_eq]
  have hty_eq : (kappa K ⤳ kappa K) ⤳ kappa K ⤳ kappa K =
      arrList ((kappa K ⤳ kappa K) :: kappa K :: List.replicate (K + 5) iota) iota := by
    simp [kappa_eq_arrN, arrList_replicate]
  rw [hty_eq]
  have hmain := HasType.absN_intro (Γ := Γ)
    (M := caseTerm K (.bvar (K + 5)) [(1, .bvar (K + 4 - symDollar K))] (.bvar 0))
    (σs := (kappa K ⤳ kappa K) :: kappa K :: List.replicate (K + 5) iota) (τ := iota)
    fun xs hlen hnd hfresh ↦ by
      have hlen' : xs.length = K + 7 := hlen.trans (by simp)
      have hwf := ctx_wf_extend hΓ hlen hnd fun x hx hc ↦ hfresh x hx (Finset.mem_union_left _ hc)
      have hs := sym_order K
      rw [openMany_caseTerm]
      have hx := openMany_fvar_bvar_at hlen' (i := 1) (j := K + 5) (by omega) (by omega)
      have hsd := openMany_fvar_bvar_at hlen' (i := symDollar K + 2)
        (j := K + 4 - symDollar K) (by omega) (by omega)
      have hsb := openMany_fvar_bvar_at hlen' (i := K + 6) (j := 0) (by omega) (by omega)
      simp only [List.map_cons, List.map_nil, hx, hsd, hsb]
      apply caseTerm_typing
      · exact Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 1) (by omega) hlen)
      · exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp
        exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
  simpa only [List.length_cons, List.length_replicate] using hmain

theorem termHR_typing {K : ℕ} (hK : 1 ≤ K) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termHR K) (tyR (kappa K)) := by
  unfold termHR; rw [tyR_eq]
  have hty_eq : (kappa K ⤳ kappa K) ⤳ kappa K ⤳ kappa K =
      arrList ((kappa K ⤳ kappa K) :: kappa K :: List.replicate (K + 5) iota) iota := by
    simp [kappa_eq_arrN, arrList_replicate]
  rw [hty_eq]
  have hmain := HasType.absN_intro (Γ := Γ)
    (M := caseTerm K (.app (.bvar (K + 6)) (pi K (symTop K)))
      [(symBullet K, caseTerm K (.bvar (K + 5)) [(1, .bvar (K + 4 - 1))] (.bvar 0))] (.bvar 0))
    (σs := (kappa K ⤳ kappa K) :: kappa K :: List.replicate (K + 5) iota) (τ := iota)
    fun xs hlen hnd hfresh ↦ by
      have hlen' : xs.length = K + 7 := hlen.trans (by simp)
      have hwf := ctx_wf_extend hΓ hlen hnd fun x hx hc ↦ hfresh x hx (Finset.mem_union_left _ hc)
      have hs := sym_order K
      rw [openMany_caseTerm, openMany_app, openMany_lc _ (pi_lc (by omega))]
      have hh := openMany_fvar_bvar_at hlen' (i := 0) (j := K + 6) (by omega) (by omega)
      have hx := openMany_fvar_bvar_at hlen' (i := 1) (j := K + 5) (by omega) (by omega)
      have hs1 := openMany_fvar_bvar_at hlen' (i := 3) (j := K + 4 - 1) (by omega) (by omega)
      have hsb := openMany_fvar_bvar_at hlen' (i := K + 6) (j := 0) (by omega) (by omega)
      simp only [List.map_cons, List.map_nil, openMany_caseTerm, hh, hx, hs1, hsb]
      apply caseTerm_typing
      · exact Typing.app (Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 0) (by omega) hlen))
          (pi_typing (by omega) hwf)
      · exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp
        apply caseTerm_typing
        · exact Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 1) (by omega) hlen)
        · exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
        · intro q hq; simp only [List.mem_singleton] at hq; subst hq
          exact typing_ctx_extend_iota hlen hwf (by omega) (by omega)
  simpa only [List.length_cons, List.length_replicate] using hmain

private lemma betaSteps_app2_absN_if_pi {K a : ℕ} {P : Prop} [Decidable P]
    {body A B : LTerm} (hlc : (absN (K + 7) body).LC) (hA : A.LC) (hB : B.LC) (ha : a < K + 5)
    (hstep : ∀ (xs : List ℕ) (hlen : xs.length = K + 5),
      (∀ u ∈ A :: B :: xs.map fvar, u.LC) →
      BetaSteps (openMany (A :: B :: xs.map fvar) body)
        (if P then fvar (xs[a]'(by omega)) else fvar (xs[K + 4]'(by omega)))) :
    BetaSteps (.app (.app (absN (K + 7) body) A) B)
      (if P then pi K a else pi K (symBot K)) := by
  have hs := sym_order K
  refine (betaSteps_app2_absN (n := K + 5) hlc hA hB).trans ?_
  have htarget : (if P then pi K a else pi K (symBot K)) =
      absN (K + 5) (if P then .bvar (K + 4 - a) else .bvar 0) := by
    split_ifs <;> simp [pi_eq_absN, show K + 4 - symBot K = 0 by omega]
  rw [htarget]
  refine betaSteps_absN_intro (n := K + 5) ∅ fun xs hlen _ _ ↦ ?_
  have hlc_all : ∀ u ∈ A :: B :: xs.map fvar, u.LC := by
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact hA
    · exact hB
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y
  have hcomb : openMany (xs.map fvar) (body⟦K + 5 + 1 ↝ A⟧⟦K + 5 ↝ B⟧) =
      openMany (A :: B :: xs.map fvar) body := by simp [hlen]
  rw [hcomb]
  have h := hstep xs hlen hlc_all
  split_ifs with hP
  · rw [openMany_fvar_bvar_at hlen ha (j := K + 4 - a) (by omega)]; simpa [hP] using h
  · rw [openMany_fvar_bvar_at hlen (i := K + 4) (j := 0) (by omega) (by omega)]
    simpa [hP] using h

private lemma openMany_ab_bvar {A B : LTerm} {xs : List ℕ} {K i j : ℕ}
    (hlen : xs.length = K + 5) (hlc : ∀ u ∈ A :: B :: xs.map fvar, u.LC)
    (hi : i < K + 7) (hj : j = K + 6 - i) :
    openMany (A :: B :: xs.map fvar) (.bvar j) =
      (A :: B :: xs.map fvar)[i]'(by
        simp only [List.length_cons, List.length_map, hlen]; omega) := by
  have h := openMany_bvar (A :: B :: xs.map fvar) hlc (i := i)
    (by simp only [List.length_cons, List.length_map, hlen]; omega)
  have hsub : (A :: B :: xs.map fvar).length - 1 - i = j := by
    simp only [List.length_cons, List.length_map, hlen]; omega
  rwa [hsub] at h

theorem termHStar_app_betaSteps {K c : ℕ} {A B : LTerm} (hA : A.LC) (hB : B.LC)
    (hc : c < K + 5) (hBc : BetaSteps (.app B (delta K (symBullet K))) (pi K c)) :
    BetaSteps (.app (.app (termHStar K) A) B)
      (if c = symDollar K then pi K (symDollar K) else pi K (symBot K)) := by
  have hs := sym_order K
  refine betaSteps_app2_absN_if_pi (termHStar_typing List.nodupKeys_nil).lc hA hB (by omega)
    fun xs hlen hlc_all ↦ ?_
  rw [openMany_caseTerm, openMany_app, openMany_lc _ (delta_lc (by omega))]
  have hBopen := openMany_ab_bvar hlen hlc_all (i := 1) (j := K + 5) (by omega) (by omega)
  have hsd := openMany_ab_bvar hlen hlc_all (i := symDollar K + 2) (j := K + 4 - symDollar K)
    (by omega) (by omega)
  have hsb := openMany_ab_bvar hlen hlc_all (i := K + 4 + 2) (j := 0) (by omega) (by omega)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_map] at hBopen hsd hsb
  simp only [List.map_cons, List.map_nil, hBopen, hsd, hsb]
  let bs : List (ℕ × LTerm) := [(symDollar K, fvar (xs[symDollar K]'(by omega)))]
  have hbs : ∀ p ∈ bs, p.2.LC := fun p hp ↦ by
    simp only [bs, List.mem_singleton] at hp; subst hp; exact LC.fvar _
  have hstep := (betaSteps_caseTerm_scrut (bs := bs) hBc (LC.fvar (xs[K + 4]'(by omega))) hbs).trans
    (caseTerm_pi_betaSteps (branches := bs) hc (LC.fvar (xs[K + 4]'(by omega))) hbs)
  split_ifs with hcd
  · simpa [bs, hcd] using hstep
  · have hbeq : (c == symDollar K) = false := beq_false_of_ne hcd
    simpa [bs, List.lookup_cons, hbeq] using hstep

theorem termH0_app_betaSteps {K c : ℕ} (hK : 1 ≤ K) {A B : LTerm} (hA : A.LC) (hB : B.LC)
    (hc : c < K + 5) (hBc : BetaSteps B (pi K c)) :
    BetaSteps (.app (.app (termH0 K) A) B)
      (if c = 1 then pi K (symDollar K) else pi K (symBot K)) := by
  have hs := sym_order K
  refine betaSteps_app2_absN_if_pi (termH0_typing hK List.nodupKeys_nil).lc hA hB (by omega)
    fun xs hlen hlc_all ↦ ?_
  rw [openMany_caseTerm]
  have hBopen := openMany_ab_bvar hlen hlc_all (i := 1) (j := K + 5) (by omega) (by omega)
  have hsd := openMany_ab_bvar hlen hlc_all (i := symDollar K + 2) (j := K + 4 - symDollar K)
    (by omega) (by omega)
  have hsb := openMany_ab_bvar hlen hlc_all (i := K + 4 + 2) (j := 0) (by omega) (by omega)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_map] at hBopen hsd hsb
  simp only [List.map_cons, List.map_nil, hBopen, hsd, hsb]
  let bs : List (ℕ × LTerm) := [(1, fvar (xs[symDollar K]'(by omega)))]
  have hbs : ∀ p ∈ bs, p.2.LC := fun p hp ↦ by
    simp only [bs, List.mem_singleton] at hp; subst hp; exact LC.fvar _
  have hstep := (betaSteps_caseTerm_scrut (bs := bs) hBc (LC.fvar (xs[K + 4]'(by omega))) hbs).trans
    (caseTerm_pi_betaSteps (branches := bs) hc (LC.fvar (xs[K + 4]'(by omega))) hbs)
  split_ifs with hc1
  · simpa [bs, hc1] using hstep
  · have hbeq : (c == 1) = false := beq_false_of_ne hc1
    simpa [bs, List.lookup_cons, hbeq] using hstep

theorem termHR_app_betaSteps {K c₁ c₂ : ℕ} (hK : 1 ≤ K) {A B : LTerm} (hA : A.LC) (hB : B.LC)
    (hc₁ : c₁ < K + 5) (hc₂ : c₂ < K + 5)
    (hAc : BetaSteps (.app A (pi K (symTop K))) (pi K c₁))
    (hBc : BetaSteps B (pi K c₂)) :
    BetaSteps (.app (.app (termHR K) A) B)
      (if c₁ = symBullet K ∧ c₂ = 1 then pi K 1 else pi K (symBot K)) := by
  have hs := sym_order K
  refine betaSteps_app2_absN_if_pi (termHR_typing hK List.nodupKeys_nil).lc hA hB (by omega)
    fun xs hlen hlc_all ↦ ?_
  rw [openMany_caseTerm, openMany_app, openMany_lc _ (pi_lc (by omega))]
  have hAopen := openMany_ab_bvar hlen hlc_all (i := 0) (j := K + 6) (by omega) (by omega)
  have hBopen := openMany_ab_bvar hlen hlc_all (i := 1) (j := K + 5) (by omega) (by omega)
  have hs1 := openMany_ab_bvar hlen hlc_all (i := 3) (j := K + 4 - 1) (by omega) (by omega)
  have hsb := openMany_ab_bvar hlen hlc_all (i := K + 4 + 2) (j := 0) (by omega) (by omega)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hAopen hBopen
  simp only [List.getElem_cons_succ, List.getElem_map] at hs1 hsb
  simp only [List.map_cons, List.map_nil, openMany_caseTerm, hAopen, hBopen, hs1, hsb]
  let bsInner : List (ℕ × LTerm) := [(1, fvar (xs[1]'(by omega)))]
  have hbsInner : ∀ p ∈ bsInner, p.2.LC := fun p hp ↦ by
    simp only [bsInner, List.mem_singleton] at hp; subst hp; exact LC.fvar _
  have hinner_lc : (caseTerm K B bsInner (fvar (xs[K + 4]'(by omega)))).LC := by
    rw [caseTerm_eq_multiApp]
    refine lc_multiApp hB fun N hN ↦ ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hN
    cases ha : (a == 1) <;> simp [bsInner, List.lookup_cons, ha, LC.fvar]
  let bsOuter : List (ℕ × LTerm) :=
    [(symBullet K, caseTerm K B bsInner (fvar (xs[K + 4]'(by omega))))]
  have hbsOuter : ∀ p ∈ bsOuter, p.2.LC := fun p hp ↦ by
    simp only [bsOuter, List.mem_singleton] at hp; subst hp; exact hinner_lc
  have hstep1 := (betaSteps_caseTerm_scrut (bs := bsOuter) hAc
    (LC.fvar (xs[K + 4]'(by omega))) hbsOuter).trans
    (caseTerm_pi_betaSteps (branches := bsOuter) hc₁ (LC.fvar (xs[K + 4]'(by omega))) hbsOuter)
  by_cases h1b : c₁ = symBullet K
  · subst h1b
    simp only [bsOuter, List.lookup_cons_self, Option.getD_some, true_and] at hstep1 ⊢
    have hstep2 := (betaSteps_caseTerm_scrut (bs := bsInner) hBc
      (LC.fvar (xs[K + 4]'(by omega))) hbsInner).trans
      (caseTerm_pi_betaSteps (branches := bsInner) hc₂ (LC.fvar (xs[K + 4]'(by omega))) hbsInner)
    split_ifs with hc2
    · exact hstep1.trans (by simpa [bsInner, hc2] using hstep2)
    · have hbeq : (c₂ == 1) = false := beq_false_of_ne hc2
      exact hstep1.trans (by simpa [bsInner, List.lookup_cons, hbeq] using hstep2)
  · have hbeq : (c₁ == symBullet K) = false := beq_false_of_ne h1b
    simp only [bsOuter, List.lookup_cons, hbeq, List.lookup_nil, Option.getD_none, h1b, false_and,
      ↓reduceIte] at hstep1 ⊢
    exact hstep1

/-! ### Substitutions `S_F` and `S_H` (`def:SF_SH`) -/

/-- Environment for `S_F` (`def:SF_SH`) extended with `p_{m-1} := I, ..., p_0 := I`. -/
@[expose] def envSF (L : ℕ) : ℕ → List (ℕ × LTerm)
  | 0 => ((List.range L).map fun i ↦ (varR i, termI)) ++
      [(varZ0, Term.abs termI), (varZ1, fvar varU),
       (varZStar, Term.abs (Term.abs (.app (.bvar 0) termI)))]
  | m + 1 => (varP m, termI) :: envSF L m

/-- Substitution `S_F(M)[p_0 := I, ..., p_{m-1} := I]` (`def:SF_SH`). -/
@[expose] def substSF (L m : ℕ) (M : LTerm) : LTerm := applyEnv (envSF L m) M

/-- Environment for `S_H` (`def:SF_SH`) extended with `p_{m-1} := δ_•, ..., p_0 := δ_•`. -/
@[expose] def envSH (K L : ℕ) : ℕ → List (ℕ × LTerm)
  | 0 => ((List.range L).map fun i ↦ (varR i, termHR K)) ++
      [(varZ0, termH0 K), (varZ1, pi K 1), (varZStar, termHStar K)]
  | m + 1 => (varP m, delta K (symBullet K)) :: envSH K L m

/-- Substitution `S_H(M)[p_0 := δ_•, ..., p_{m-1} := δ_•]` (`def:SF_SH`). -/
@[expose] def substSH (K L m : ℕ) (M : LTerm) : LTerm := applyEnv (envSH K L m) M

/-- Argument list for `S_F` in Theorem `thm:shape`. -/
@[expose] def sfArgs (L : ℕ) : List LTerm :=
  List.replicate L termI ++
    [Term.abs termI, fvar varU, Term.abs (Term.abs (.app (.bvar 0) termI)), termI]

/-- Argument list for `S_H` in Theorem `thm:shape`. -/
@[expose] def shArgs (K L : ℕ) : List LTerm :=
  List.replicate L (termHR K) ++
    [termH0 K, pi K 1, termHStar K, delta K (symBullet K)]

theorem envSF_succ (L m : ℕ) : envSF L (m + 1) = (varP m, termI) :: envSF L m := rfl
theorem envSF_zero_keys (L : ℕ) :
    (envSF L 0).map Prod.fst = ((List.range L).map varR) ++ [varZ0, varZ1, varZStar] := by
  simp [envSF, List.map_map, Function.comp_def]
theorem envSH_succ (K L m : ℕ) :
    envSH K L (m + 1) = (varP m, delta K (symBullet K)) :: envSH K L m := rfl
theorem substSF_eq_applyEnv (L m : ℕ) (M : LTerm) :
    substSF L m M = applyEnv (envSF L m) M := rfl
theorem substSH_eq_applyEnv (K L m : ℕ) (M : LTerm) :
    substSH K L m M = applyEnv (envSH K L m) M := rfl
theorem substSF_app (L m : ℕ) (M N : LTerm) :
    substSF L m (.app M N) = .app (substSF L m M) (substSF L m N) := applyEnv_app _ _ _
theorem substSF_abs (L m : ℕ) (M : LTerm) :
    substSF L m M.abs = (substSF L m M).abs := applyEnv_abs _ _
theorem substSF_succ (L m : ℕ) (M : LTerm) :
    substSF L (m + 1) M = (substSF L m M)[varP m := termI] := rfl
theorem substSH_app (K L m : ℕ) (M N : LTerm) :
    substSH K L m (.app M N) = .app (substSH K L m M) (substSH K L m N) := applyEnv_app _ _ _
theorem substSH_abs (K L m : ℕ) (M : LTerm) :
    substSH K L m M.abs = (substSH K L m M).abs := applyEnv_abs _ _
theorem substSH_succ (K L m : ℕ) (M : LTerm) :
    substSH K L (m + 1) M = (substSH K L m M)[varP m := delta K (symBullet K)] := rfl

@[simp] theorem sfArgs_length (L : ℕ) : (sfArgs L).length = L + 4 := by simp [sfArgs]
@[simp] theorem shArgs_length (K L : ℕ) : (shArgs K L).length = L + 4 := by simp [shArgs]

theorem sfArgs_eq_append (L : ℕ) :
    sfArgs L = List.replicate L termI ++
      [Term.abs termI, fvar varU, Term.abs (Term.abs (.app (.bvar 0) termI)), termI] := rfl
theorem shArgs_eq_append (K L : ℕ) :
    shArgs K L = List.replicate L (termHR K) ++
      [termH0 K, pi K 1, termHStar K, delta K (symBullet K)] := rfl

theorem shapeVars_zip_sfArgs_perm (L : ℕ) : ((shapeVars L).zip (sfArgs L)).Perm (envSF L 1) := by
  rw [shapeVars_eq_append, sfArgs_eq_append, envSF_succ]
  unfold envSF
  have hzip_r : ((List.range L).map varR).zip (List.replicate L termI) =
      (List.range L).map fun i ↦ (varR i, termI) := by
    apply List.ext_getElem <;> simp
  rw [List.zip_append (by simp), hzip_r]
  simp only [List.zip_cons_cons, List.zip_nil_right]
  refine List.perm_append_comm.trans ?_
  have h4 : ([(varZ0, Term.abs termI), (varZ1, fvar varU),
      (varZStar, Term.abs (Term.abs (.app (.bvar 0) termI))), (varP 0, termI)] :
      List (ℕ × LTerm)).Perm
      ((varP 0, termI) :: [(varZ0, Term.abs termI), (varZ1, fvar varU),
        (varZStar, Term.abs (Term.abs (.app (.bvar 0) termI)))]) := by
    refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans ?_
    refine (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ?_
    exact List.Perm.swap _ _ _
  exact (h4.append_right _).trans (List.Perm.cons _ List.perm_append_comm)

theorem shapeVars_zip_shArgs_perm (K L : ℕ) :
    ((shapeVars L).zip (shArgs K L)).Perm (envSH K L 1) := by
  rw [shapeVars_eq_append, shArgs_eq_append, envSH_succ]
  unfold envSH
  have hzip_r : ((List.range L).map varR).zip (List.replicate L (termHR K)) =
      (List.range L).map fun i ↦ (varR i, termHR K) := by
    apply List.ext_getElem <;> simp
  rw [List.zip_append (by simp), hzip_r]
  simp only [List.zip_cons_cons, List.zip_nil_right]
  refine List.perm_append_comm.trans ?_
  have h4 : ([(varZ0, termH0 K), (varZ1, pi K 1), (varZStar, termHStar K),
      (varP 0, delta K (symBullet K))] : List (ℕ × LTerm)).Perm
      ((varP 0, delta K (symBullet K)) ::
        [(varZ0, termH0 K), (varZ1, pi K 1), (varZStar, termHStar K)]) := by
    refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans ?_
    refine (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ?_
    exact List.Perm.swap _ _ _
  exact (h4.append_right _).trans (List.Perm.cons _ List.perm_append_comm)

/-! ### Basic Properties of `envSF` and `envSH` -/

theorem envSF_keys_nodup (L m : ℕ) : ((envSF L m).map Prod.fst).Nodup := by
  induction m with
  | zero =>
    have hsub : ((envSF L 0).map Prod.fst).Sublist (shapeVars L) := by
      rw [shapeVars_eq_append]
      simp only [envSF, List.map_append, List.map_map, Function.comp_def,
        List.map_cons, List.map_nil]
      exact (List.Sublist.refl _).append (by simp)
    exact (shapeVars_nodup L).sublist hsub
  | succ m ih =>
    simp only [envSF, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    suffices ∀ k ≤ m, varP m ∉ (envSF L k).map Prod.fst from this m le_rfl
    intro k hk
    induction k with
    | zero =>
      simp only [envSF, List.map_append, List.map_map, List.map_cons, List.map_nil,
        List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, not_exists, not_and, Function.comp_apply,
        varR_ne_varP, varP_ne_varZ0, varP_ne_varZ1, varP_ne_varZStar, not_false_eq_true,
        implies_true]
    | succ k ihk =>
      simp only [envSF, List.map_cons, List.mem_cons, not_or, varP_eq_iff]
      exact ⟨by omega, ihk (by omega)⟩

theorem envSF_fst_mem_gammaCtx_dom (L m : ℕ) (α : STy) {q : ℕ × LTerm} (hq : q ∈ envSF L m) :
    q.1 ∈ Context.dom (gammaCtx L α m) := by
  induction m with
  | zero =>
    rw [Context.dom, List.mem_toFinset, List.mem_keys]
    simp only [envSF, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact ⟨tyR α, mem_gammaCtx_r hk 0 _⟩
    · exact ⟨tyZ0 α, mem_gammaCtx_z0 L 0 _⟩
    · exact ⟨tyZ1 α, mem_gammaCtx_z1 L 0 _⟩
    · exact ⟨tyZStar α, mem_gammaCtx_zStar L 0 _⟩
  | succ k ihk =>
    simp only [envSF, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [Context.dom, List.mem_toFinset, List.mem_keys]
      exact ⟨tyP α, List.mem_cons_self⟩
    · simp only [gammaCtx_succ, Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert]
      exact Or.inr (ihk hq)

theorem envSH_keys_eq_envSF (K L m : ℕ) :
    (envSH K L m).map Prod.fst = (envSF L m).map Prod.fst := by
  induction m with
  | zero => simp [envSH, envSF, List.map_map, Function.comp_def]
  | succ m ih => simp [envSH, envSF, ih]

theorem envSH_keys_nodup (K L m : ℕ) : ((envSH K L m).map Prod.fst).Nodup := by
  rw [envSH_keys_eq_envSF]; exact envSF_keys_nodup L m

theorem envSF_rhs_lc (L m : ℕ) : ∀ p ∈ envSF L m, p.2.LC := by
  induction m with
  | zero =>
    intro p hp
    simp only [envSF, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl | rfl | rfl
    · exact termI_lc
    · exact LC.abs ∅ _ fun _ _ ↦ by simpa [open'] using termI_lc
    · exact LC.fvar varU
    · refine LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ ?_
      simpa [open', openRec_abs, openRec_app, openRec_bvar] using
        LC.app (LC.fvar g) termI_lc
  | succ m ih =>
    intro p hp
    simp only [envSF, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact termI_lc
    · exact ih p hp

theorem envSH_rhs_lc {K : ℕ} (hK : 1 ≤ K) (L m : ℕ) : ∀ p ∈ envSH K L m, p.2.LC := by
  induction m with
  | zero =>
    intro p hp
    simp only [envSH, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl | rfl | rfl
    · exact (termHR_typing hK List.nodupKeys_nil).lc
    · exact (termH0_typing hK List.nodupKeys_nil).lc
    · exact pi_lc (by omega)
    · exact (termHStar_typing List.nodupKeys_nil).lc
  | succ m ih =>
    intro p hp
    simp only [envSH, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact delta_lc (by have := sym_order K; omega)
    · exact ih p hp

theorem envSF_rhs_fv (L m : ℕ) : ∀ p ∈ envSF L m, p.2.fv ⊆ {varU} := by
  induction m with
  | zero =>
    intro p hp
    simp only [envSF, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl | rfl | rfl <;> simp [termI_fv, fv]
  | succ m ih =>
    intro p hp
    simp only [envSF, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [termI_fv]
    · exact ih p hp

theorem envSH_rhs_fv {K : ℕ} (hK : 1 ≤ K) (L m : ℕ) : ∀ p ∈ envSH K L m, p.2.fv = ∅ := by
  induction m with
  | zero =>
    intro p hp
    simp only [envSH, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl | rfl | rfl
    · exact (termHR_typing hK List.nodupKeys_nil).fv_empty
    · exact (termH0_typing hK List.nodupKeys_nil).fv_empty
    · exact pi_fv
    · exact (termHStar_typing List.nodupKeys_nil).fv_empty
  | succ m ih =>
    intro p hp
    simp only [envSH, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact delta_fv (by have := sym_order K; omega)
    · exact ih p hp

theorem envSF_key_ne_varU (L m : ℕ) : ∀ p ∈ envSF L m, p.1 ≠ varU := by
  induction m with
  | zero =>
    intro p hp
    simp only [envSF, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl | rfl | rfl <;> simp
  | succ m ih =>
    intro p hp
    simp only [envSF, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact ih p hp

theorem envSF_disj (L m : ℕ) : ∀ p ∈ envSF L m, ∀ q ∈ envSF L m, p.1 ∉ q.2.fv := by
  intro p hp q hq hc
  have h1 := envSF_rhs_fv L m q hq hc
  rw [Finset.mem_singleton] at h1
  exact envSF_key_ne_varU L m p hp h1

theorem envSH_disj {K : ℕ} (hK : 1 ≤ K) (L m : ℕ) :
    ∀ p ∈ envSH K L m, ∀ q ∈ envSH K L m, p.1 ∉ q.2.fv := by
  intro p _ q hq hc
  rw [envSH_rhs_fv hK L m q hq] at hc
  exact Finset.notMem_empty _ hc

theorem substSF_z1 (L m : ℕ) : substSF L m (fvar varZ1) = fvar varU := by
  refine applyEnv_fvar_of_mem (envSF_keys_nodup L m) (envSF_disj L m) ?_
  induction m with | zero => simp [envSF] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSF_z0 (L m : ℕ) : substSF L m (fvar varZ0) = Term.abs termI := by
  refine applyEnv_fvar_of_mem (envSF_keys_nodup L m) (envSF_disj L m) ?_
  induction m with | zero => simp [envSF] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSF_zStar (L m : ℕ) :
    substSF L m (fvar varZStar) = Term.abs (Term.abs (.app (.bvar 0) termI)) := by
  refine applyEnv_fvar_of_mem (envSF_keys_nodup L m) (envSF_disj L m) ?_
  induction m with | zero => simp [envSF] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSF_r {L m i : ℕ} (hi : i < L) : substSF L m (fvar (varR i)) = termI := by
  refine applyEnv_fvar_of_mem (envSF_keys_nodup L m) (envSF_disj L m) ?_
  induction m with
  | zero =>
    simp only [envSF, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨i, hi, rfl⟩
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSF_p {L m j : ℕ} (hj : j < m) : substSF L m (fvar (varP j)) = termI := by
  refine applyEnv_fvar_of_mem (envSF_keys_nodup L m) (envSF_disj L m) ?_
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem substSH_z1 {K : ℕ} (hK : 1 ≤ K) (L m : ℕ) : substSH K L m (fvar varZ1) = pi K 1 := by
  refine applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m) ?_
  induction m with | zero => simp [envSH] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSH_z0 {K : ℕ} (hK : 1 ≤ K) (L m : ℕ) : substSH K L m (fvar varZ0) = termH0 K := by
  refine applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m) ?_
  induction m with | zero => simp [envSH] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSH_zStar {K : ℕ} (hK : 1 ≤ K) (L m : ℕ) :
    substSH K L m (fvar varZStar) = termHStar K := by
  refine applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m) ?_
  induction m with | zero => simp [envSH] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSH_r {K L m i : ℕ} (hK : 1 ≤ K) (hi : i < L) :
    substSH K L m (fvar (varR i)) = termHR K := by
  refine applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m) ?_
  induction m with
  | zero =>
    simp only [envSH, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨i, hi, rfl⟩
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSH_p {K L m j : ℕ} (hK : 1 ≤ K) (hj : j < m) :
    substSH K L m (fvar (varP j)) = delta K (symBullet K) := by
  refine applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m) ?_
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem substSF_lc {L m : ℕ} {M : LTerm} (hM : M.LC) : (substSF L m M).LC :=
  applyEnv_lc hM (envSF_rhs_lc L m)

theorem substSF_fv_subset {L m : ℕ} (M : LTerm) : (substSF L m M).fv ⊆ M.fv ∪ {varU} := by
  unfold substSF
  have hgen : ∀ env : List (ℕ × LTerm), (∀ p ∈ env, p.2.fv ⊆ {varU}) →
      (applyEnv env M).fv ⊆ M.fv ∪ {varU} := by
    intro env; induction env with
    | nil => intro _; exact Finset.subset_union_left
    | cons p ps ih =>
      intro hfv z hz
      rcases Finset.mem_union.mp (fv_subst_subset (applyEnv ps M) p.2 p.1 hz) with hz1 | hz2
      · exact ih (fun q hq ↦ hfv q (List.mem_cons_of_mem _ hq)) hz1
      · exact Finset.mem_union_right _ (hfv p List.mem_cons_self hz2)
  exact hgen (envSF L m) (envSF_rhs_fv L m)

private lemma mem_envSH_z1 (K L m : ℕ) : (varZ1, pi K 1) ∈ envSH K L m := by
  induction m with | zero => simp [envSH] | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSH_z0 (K L m : ℕ) : (varZ0, termH0 K) ∈ envSH K L m := by
  induction m with | zero => simp [envSH] | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSH_zStar (K L m : ℕ) : (varZStar, termHStar K) ∈ envSH K L m := by
  induction m with | zero => simp [envSH] | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSH_r {K L i : ℕ} (hi : i < L) (m : ℕ) :
    (varR i, termHR K) ∈ envSH K L m := by
  induction m with
  | zero =>
    simp only [envSH, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨i, hi, rfl⟩
  | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSH_p {K L m j : ℕ} (hj : j < m) :
    (varP j, delta K (symBullet K)) ∈ envSH K L m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private lemma envSH_key_mem_gammaCtx_dom {K L m : ℕ} {p : ℕ × LTerm}
    (hp : p ∈ envSH K L m) : p.1 ∈ Context.dom (gammaCtx L (kappa K) m) := by
  rw [Context.dom, List.mem_toFinset, List.mem_keys]
  induction m with
  | zero =>
    simp only [envSH, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨i, hi, rfl⟩ | rfl | rfl | rfl
    · exact ⟨tyR (kappa K), mem_gammaCtx_r hi 0 _⟩
    · exact ⟨tyZ0 (kappa K), mem_gammaCtx_z0 L 0 _⟩
    · exact ⟨tyZ1 (kappa K), mem_gammaCtx_z1 L 0 _⟩
    · exact ⟨tyZStar (kappa K), mem_gammaCtx_zStar L 0 _⟩
  | succ m ih =>
    simp only [envSH, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨tyP (kappa K), List.mem_cons_self⟩
    · obtain ⟨σ, hσ⟩ := ih hp
      exact ⟨σ, List.mem_cons_of_mem _ hσ⟩

theorem substSH_typing {K L m : ℕ} (hK : 1 ≤ K) {M : LTerm} {τ : STy}
    (hM : HasType (gammaCtx L (kappa K) m) M τ) :
    HasType [] (substSH K L m M) τ := by
  refine HasType.applyEnv_typing List.nodupKeys_nil hM (envSH_keys_nodup K L m)
    (fun _ _ h ↦ by simp [Context.dom] at h) ?_ ?_
  · intro p hp σ hpΓ
    rcases mem_gammaCtx_cases hpΓ with
      ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨i, hi, hx, rfl⟩ | ⟨j, hj, hx, rfl⟩
    · have hEq : p.2 = pi K 1 :=
        (applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m)
          (hx ▸ hp : (varZ1, p.2) ∈ envSH K L m)).symm.trans (substSH_z1 hK L m)
      rw [hEq]; exact pi_typing (by omega) List.nodupKeys_nil
    · have hEq : p.2 = termH0 K :=
        (applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m)
          (hx ▸ hp : (varZ0, p.2) ∈ envSH K L m)).symm.trans (substSH_z0 hK L m)
      rw [hEq]; exact termH0_typing hK List.nodupKeys_nil
    · have hEq : p.2 = termHStar K :=
        (applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m)
          (hx ▸ hp : (varZStar, p.2) ∈ envSH K L m)).symm.trans (substSH_zStar hK L m)
      rw [hEq]; exact termHStar_typing List.nodupKeys_nil
    · have hEq : p.2 = termHR K :=
        (applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m)
          (hx ▸ hp : (varR i, p.2) ∈ envSH K L m)).symm.trans (substSH_r hK hi)
      rw [hEq]; exact termHR_typing hK List.nodupKeys_nil
    · have hEq : p.2 = delta K (symBullet K) :=
        (applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m)
          (hx ▸ hp : (varP j, p.2) ∈ envSH K L m)).symm.trans (substSH_p hK hj)
      rw [hEq]; exact delta_typing (by have := sym_order K; omega) List.nodupKeys_nil
  · intro x σ hxΓ hne
    exfalso
    rcases mem_gammaCtx_cases hxΓ with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, hi, rfl, _⟩ | ⟨j, hj, rfl, _⟩
    · exact hne _ (mem_envSH_z1 K L m) rfl
    · exact hne _ (mem_envSH_z0 K L m) rfl
    · exact hne _ (mem_envSH_zStar K L m) rfl
    · exact hne _ (mem_envSH_r hi m) rfl
    · exact hne _ (mem_envSH_p hj) rfl

theorem substSH_typing_ext {K L m w : ℕ} (hK : 1 ≤ K) {M : LTerm} {τ : STy}
    (hw : w ∉ (gammaCtx L (kappa K) m).dom)
    (hM : HasType (⟨w, kappa K⟩ :: gammaCtx L (kappa K) m) M τ) :
    HasType [⟨w, kappa K⟩] (substSH K L m M) τ := by
  have hw_not_env : ∀ p ∈ envSH K L m, p.1 ≠ w := fun p hp hEq ↦
    hw (hEq ▸ envSH_key_mem_gammaCtx_dom hp)
  refine HasType.applyEnv_typing (List.nodupKeys_singleton _) hM (envSH_keys_nodup K L m)
    (fun p hp hc ↦ by
      simp only [Context.dom, List.keys_cons, List.keys_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hc
      exact hw_not_env p hp hc) ?_ ?_
  · intro p hp σ hpΓ
    simp only [List.mem_cons] at hpΓ
    rcases hpΓ with h1 | h2
    · exact absurd (congrArg Sigma.fst h1) (hw_not_env p hp)
    · have hclosed : HasType [] p.2 σ := by
        have hsub := substSH_typing hK (Typing.var (gammaCtx_wf L (kappa K) m) h2)
        rwa [substSH, applyEnv_fvar_of_mem (envSH_keys_nodup K L m) (envSH_disj hK L m) hp] at hsub
      exact Typing.weaken (Δ := [⟨w, kappa K⟩]) hclosed (List.nodupKeys_singleton _)
  · intro x σ hxΓ hne
    simp only [List.mem_cons] at hxΓ
    rcases hxΓ with h1 | hxΓ
    · exact h1 ▸ List.mem_cons_self
    · exfalso
      rcases mem_gammaCtx_cases hxΓ with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, hi, rfl, _⟩ | ⟨j, hj, rfl, _⟩
      · exact hne _ (mem_envSH_z1 K L m) rfl
      · exact hne _ (mem_envSH_z0 K L m) rfl
      · exact hne _ (mem_envSH_zStar K L m) rfl
      · exact hne _ (mem_envSH_r hi m) rfl
      · exact hne _ (mem_envSH_p hj) rfl

/-! ### Type-Shape Classification and Shared `S_H` Elimination Helper -/

private lemma tySize_arrList (σs : List STy) (τ : STy) :
    tySize (arrList σs τ) = (σs.map tySize).sum + σs.length + tySize τ := by
  induction σs with
  | nil => simp
  | cons σ σs ih => simp [ih]; omega

theorem arrList_eq_self_iff {σs : List STy} {α : STy} : arrList σs α = α ↔ σs = [] := by
  constructor
  · intro h
    have hsz := congrArg tySize h; rw [tySize_arrList] at hsz
    cases σs with
    | nil => rfl
    | cons _ _ => simp at hsz
  · rintro rfl; rfl

theorem arrList_eq_arrow_self_iff {σs : List STy} {α β : STy} :
    arrList σs α = β ⤳ α ↔ σs = [β] := by
  constructor
  · intro h
    cases σs with
    | nil =>
      have hsz := congrArg tySize h; simp at hsz
    | cons σ₁ σs =>
      simp only [arrList_cons, Ty.arrow.injEq] at h
      rcases h with ⟨rfl, h2⟩
      rw [arrList_eq_self_iff.mp h2]
  · rintro rfl; rfl

theorem arrList_eq_arrow2_self_iff {σs : List STy} {α β γ : STy} :
    arrList σs α = β ⤳ γ ⤳ α ↔ σs = [β, γ] := by
  constructor
  · intro h
    cases σs with
    | nil =>
      have hsz := congrArg tySize h; simp at hsz; have := tySize_pos β; omega
    | cons σ₁ σs =>
      simp only [arrList_cons, Ty.arrow.injEq] at h
      rcases h with ⟨rfl, h2⟩
      rw [arrList_eq_arrow_self_iff.mp h2]
  · rintro rfl; rfl

theorem arrList_ne_tyZStar_arg {σs : List STy} {α τ : STy}
    (hτ : τ = tyZ1 α ∨ τ = tyZ0 α ∨ τ = tyZStar α ∨ τ = tyR α ∨ τ = tyP α)
    (heq : arrList σs ((α ⤳ α) ⤳ α) = τ) : False := by
  have hsz := congrArg tySize heq
  rw [tySize_arrList] at hsz
  rcases hτ with rfl | rfl | rfl | rfl | rfl
  · simp at hsz; omega
  · rw [tyZ0_eq] at heq
    cases σs with
    | nil =>
      simp only [arrList_nil, Ty.arrow.injEq] at heq
      have := congrArg tySize heq.2; simp at this
    | cons σ₁ σs =>
      simp only [arrList_cons, Ty.arrow.injEq] at heq
      have h2 := congrArg tySize heq.2; rw [tySize_arrList] at h2
      simp only [tySize_arrow] at h2; have := tySize_pos α; omega
  · rw [tyZStar_eq] at heq
    cases σs with
    | nil =>
      simp only [arrList_nil, Ty.arrow.injEq] at heq
      have h2 := congrArg tySize heq.2; simp only [tySize_arrow] at h2; have := tySize_pos α; omega
    | cons σ₁ σs =>
      simp only [arrList_cons, Ty.arrow.injEq] at heq
      cases σs with
      | nil =>
        simp only [arrList_nil, Ty.arrow.injEq] at heq
        have h1 := congrArg tySize heq.2.1.1; simp only [tySize_arrow] at h1
        have := tySize_pos α; omega
      | cons σ₂ σs =>
        simp only [arrList_cons, Ty.arrow.injEq] at heq
        have h2 := congrArg tySize heq.2.2; rw [tySize_arrList] at h2
        simp only [tySize_arrow] at h2; have := tySize_pos α; omega
  · rw [tyR_eq] at heq
    cases σs with
    | nil =>
      simp only [arrList_nil, Ty.arrow.injEq] at heq
      have := congrArg tySize heq.2; simp at this
    | cons σ₁ σs =>
      simp only [arrList_cons, Ty.arrow.injEq] at heq
      have h2 := congrArg tySize heq.2; rw [tySize_arrList] at h2
      simp only [tySize_arrow] at h2; have := tySize_pos α; omega
  · rw [tyP_eq] at heq
    cases σs with
    | nil =>
      simp only [arrList_nil, Ty.arrow.injEq] at heq
      have := congrArg tySize heq.1; simp at this
    | cons σ₁ σs =>
      simp only [arrList_cons, Ty.arrow.injEq] at heq
      have h2 := congrArg tySize heq.2; rw [tySize_arrList] at h2
      simp only [tySize_arrow] at h2; have := tySize_pos α; omega

/-- Shared `S_H` output characterization for any neutral term `multiApp (fvar x) Ns` typed `κ`
in `⟨w, κ⟩ :: Γ_m` with `x ∈ Γ_m` (substituted with `w := π_⊤`). -/
theorem substSH_head_range {K L m w x : ℕ} (hK : 1 ≤ K)
    (hw : w ∉ (gammaCtx L (kappa K) m).dom)
    {Ns : List LTerm}
    (hM : HasType (⟨w, kappa K⟩ :: gammaCtx L (kappa K) m) (multiApp (fvar x) Ns) (kappa K))
    (hxw : x ≠ w) :
    (x = varZ1 ∧
      BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)]) (pi K 1)) ∨
    ((x = varZ0 ∨ x = varZStar) ∧
      (BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)])
          (pi K (symDollar K)) ∨
       BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)])
          (pi K (symBot K)))) ∨
    ((∃ i < L, x = varR i) ∧
      (BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)]) (pi K 1) ∨
       BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)])
          (pi K (symBot K)))) ∨
    ((∃ j < m, x = varP j) ∧
      (BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)])
          (pi K (symBullet K)) ∨
       BetaSteps ((substSH K L m (multiApp (fvar x) Ns))[w := pi K (symTop K)])
          (pi K (symBot K)))) := by
  have hs := sym_order K
  have hSub : ∀ {T : LTerm} {ρ : STy},
      HasType (⟨w, kappa K⟩ :: gammaCtx L (kappa K) m) T ρ →
      HasType [] ((substSH K L m T)[w := pi K (symTop K)]) ρ := fun hT ↦
    Typing.typing_subst_head (substSH_typing_ext hK hw hT)
      (pi_typing (by omega) List.nodupKeys_nil)
  obtain ⟨σs, hlen, hx_mem, hNs_ty⟩ := hM.multiApp_fvar_inv
  simp only [List.mem_cons] at hx_mem
  rcases hx_mem with h1 | hxΓ
  · exact absurd (congrArg Sigma.fst h1) hxw
  · rcases mem_gammaCtx_cases hxΓ with
      ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨i, hi, rfl, hτ⟩ | ⟨j, hj, rfl, hτ⟩
    · have hσs : σs = [] := arrList_eq_self_iff.mp hτ; subst hσs
      cases Ns with
      | nil =>
        refine Or.inl ⟨rfl, ?_⟩
        simp only [multiApp, substSH_z1 hK]
        rw [subst_fresh w (pi K 1) _ (by rw [pi_fv]; exact Finset.notMem_empty _)]
      | cons _ _ => simp at hlen
    · have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
      subst hσs
      rcases Ns with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
      have hA := hSub (hNs_ty 0 (by simp)); have hB := hSub (hNs_ty 1 (by simp))
      obtain ⟨c, hc, hBred⟩ := closed_typed_kappa_reduces_pi hB
      have hred : BetaSteps ((substSH K L m (multiApp (fvar varZ0) [A, B]))[w := pi K (symTop K)])
          (if c = 1 then pi K (symDollar K) else pi K (symBot K)) := by
        simp only [multiApp, substSH, applyEnv_app, subst_app]
        rw [← substSH, substSH_z0 hK,
          subst_fresh w (termH0 K) _
            (by rw [(termH0_typing hK List.nodupKeys_nil).fv_empty]; exact Finset.notMem_empty _)]
        exact termH0_app_betaSteps hK hA.lc hB.lc hc hBred
      refine Or.inr (Or.inl ⟨Or.inl rfl, ?_⟩)
      split_ifs at hred
      · exact Or.inl hred
      · exact Or.inr hred
    · have hσs : σs = [kappa K ⤳ kappa K, (kappa K ⤳ kappa K) ⤳ kappa K] :=
        arrList_eq_arrow2_self_iff.mp hτ
      subst hσs
      rcases Ns with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
      have hA := hSub (hNs_ty 0 (by simp)); have hB := hSub (hNs_ty 1 (by simp))
      obtain ⟨c, hc, hBd_red⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hB
          (delta_typing (i := symBullet K) (by omega) List.nodupKeys_nil))
      have hred :
          BetaSteps ((substSH K L m (multiApp (fvar varZStar) [A, B]))[w := pi K (symTop K)])
            (if c = symDollar K then pi K (symDollar K) else pi K (symBot K)) := by
        simp only [multiApp, substSH, applyEnv_app, subst_app]
        rw [← substSH, substSH_zStar hK,
          subst_fresh w (termHStar K) _
            (by rw [(termHStar_typing List.nodupKeys_nil).fv_empty]; exact Finset.notMem_empty _)]
        exact termHStar_app_betaSteps hA.lc hB.lc hc hBd_red
      refine Or.inr (Or.inl ⟨Or.inr rfl, ?_⟩)
      split_ifs at hred
      · exact Or.inl hred
      · exact Or.inr hred
    · have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
      subst hσs
      rcases Ns with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
      have hA := hSub (hNs_ty 0 (by simp)); have hB := hSub (hNs_ty 1 (by simp))
      obtain ⟨c₁, hc₁, hAred⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hA (pi_typing (i := symTop K) (by omega) List.nodupKeys_nil))
      obtain ⟨c₂, hc₂, hBred⟩ := closed_typed_kappa_reduces_pi hB
      have hred :
          BetaSteps ((substSH K L m (multiApp (fvar (varR i)) [A, B]))[w := pi K (symTop K)])
            (if c₁ = symBullet K ∧ c₂ = 1 then pi K 1 else pi K (symBot K)) := by
        simp only [multiApp, substSH, applyEnv_app, subst_app]
        rw [← substSH, substSH_r hK hi,
          subst_fresh w (termHR K) _
            (by rw [(termHR_typing hK List.nodupKeys_nil).fv_empty]; exact Finset.notMem_empty _)]
        exact termHR_app_betaSteps hK hA.lc hB.lc hc₁ hc₂ hAred hBred
      refine Or.inr (Or.inr (Or.inl ⟨⟨i, hi, rfl⟩, ?_⟩))
      split_ifs at hred
      · exact Or.inl hred
      · exact Or.inr hred
    · have hσs : σs = [kappa K] := arrList_eq_arrow_self_iff.mp hτ
      subst hσs
      rcases Ns with _ | ⟨A, _ | _⟩ <;> simp at hlen
      have hA := hSub (hNs_ty 0 (by simp))
      obtain ⟨c, hc, hAred⟩ := closed_typed_kappa_reduces_pi hA
      have hred :
          BetaSteps ((substSH K L m (multiApp (fvar (varP j)) [A]))[w := pi K (symTop K)])
            (if c = symTop K then pi K (symBullet K) else pi K (symBot K)) := by
        simp only [multiApp, substSH, applyEnv_app, subst_app]
        rw [← substSH, substSH_p hK hj,
          subst_fresh w (delta K (symBullet K)) _
            (by rw [delta_fv (by omega)]; exact Finset.notMem_empty _)]
        exact (betaSteps_app_r (delta_lc (by omega)) hAred).trans
          (delta_app_pi_gen (by omega) hc)
      refine Or.inr (Or.inr (Or.inr ⟨⟨j, hj, rfl⟩, ?_⟩))
      split_ifs at hred
      · exact Or.inl hred
      · exact Or.inr hred

end Papers.arxiv_2602_02091
