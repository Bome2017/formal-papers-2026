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

public import Papers.arxiv_2602_02091.SSTS
public import Papers.arxiv_2602_02091.SyntacticConstraints

/-!
# Semantic Constraint Terms and Environments (`def:G`, `def:S_G`, `xmp:rule`)

This module defines the semantic constraint terms $G_\star, G_0, G_{ab \Rightarrow cd}, G_j^i$
(`def:G`), the substitution $S_G$ (`def:S_G`), their typing and $\beta$-evaluation lemmas, and
Example `xmp:rule` from Section 3.3 of `arXiv:2602.02091`.

## Main definitions

* `Papers.arxiv_2602_02091.termGStar`, `termG0`, `termGR`, `termGij`: semantic constraint terms
  (`def:G`).
* `Papers.arxiv_2602_02091.envSG`, `substSG`, `sgArgs`: substitution $S_G$ (`def:S_G`) and
  argument list for the matching instance.

## Main results

* `Papers.arxiv_2602_02091.termGStar_typing`, `termG0_typing`, `termGR_typing`,
  `termGij_typing`: typing derivations for `def:G`.
* `Papers.arxiv_2602_02091.termGStar_app_betaSteps`, `termG0_app_betaSteps`,
  `termGR_app_betaSteps`: evaluation lemmas for $G_\star$, $G_0$, and $G_{ab \Rightarrow cd}$.
* `Papers.arxiv_2602_02091.exampleRule_pos1`..`exampleRule_illegal`: Example `xmp:rule`.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Helper for `caseTerm` LC -/

private lemma caseTerm_lc {K : ℕ} {x d : LTerm} {bs : List (ℕ × LTerm)}
    (hx : x.LC) (hd : d.LC) (hb : ∀ p ∈ bs, p.2.LC) :
    (caseTerm K x bs d).LC := by
  rw [caseTerm_eq_multiApp]
  refine lc_multiApp hx fun N hN ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hN
  cases hlu : bs.lookup a with
  | none => simpa [hlu] using hd
  | some t => simpa [hlu] using hb (a, t) (mem_of_lookup_eq_some hlu)

/-! ### Semantic Constraint Terms `G_*`, `G_0`, `G_{ab⇒cd}`, `G_j^i` (`def:G`) -/

/-- Term `G_*` realizing word expansion (`def:G`). -/
@[expose] def termGStar (K : ℕ) : LTerm :=
  absN (K + 7) (caseTerm K (.app (.bvar (K + 6)) (pi K (symTop K)))
    [(symBullet K, caseTerm K (.app (.bvar (K + 5)) (delta K (symBullet K)))
        [(0, .bvar (K + 4)),
         (symDollar K, caseTerm K (.app (.bvar (K + 5)) (delta K 0))
           [(1, .bvar (K + 4 - symDollar K))] (.bvar 0))] (.bvar 0)),
     (0, caseTerm K (.app (.bvar (K + 5)) (delta K 1)) [(0, .bvar (K + 4 - 1))] (.bvar 0)),
     (1, caseTerm K (.app (.bvar (K + 5)) (delta K (symBullet K))) [(0, .bvar (K + 4))] (.bvar 0))]
    (.bvar 0))

/-- Term `G_0` realizing initialization with `0`s (`def:G`). -/
@[expose] def termG0 (K : ℕ) : LTerm :=
  absN (K + 7) (caseTerm K (.app (.bvar (K + 6)) (pi K (symTop K)))
    [(symBullet K, caseTerm K (.bvar (K + 5))
        [(0, .bvar (K + 4)), (1, .bvar (K + 4 - symDollar K))] (.bvar 0)),
     (0, caseTerm K (.bvar (K + 5)) [(0, .bvar (K + 4 - 1))] (.bvar 0)),
     (1, caseTerm K (.bvar (K + 5)) [(0, .bvar (K + 4))] (.bvar 0))]
    (.bvar 0))

/-- Term `G_{ab ⇒ cd}` realizing SSTS rule application (`def:G`). -/
@[expose] def termGR (K : ℕ) (r : SSTSRule) : LTerm :=
  absN (K + 7) (caseTerm K (.app (.bvar (K + 6)) (pi K (symTop K)))
    [(symBullet K, multiApp (.bvar (K + 5)) ((List.range (K + 5)).map fun k ↦ .bvar (K + 4 - k))),
     (0, caseTerm K (.bvar (K + 5)) [(r.d, .bvar (K + 4 - r.b))] (.bvar 0)),
     (1, caseTerm K (.bvar (K + 5)) [(r.c, .bvar (K + 4 - r.a))] (.bvar 0))]
    (.bvar 0))

/-- Position selector `G_{j+1}^i` (0-indexed `j : ℕ`, `i : ℕ`) (`def:G`). -/
@[expose] def termGij (K j i : ℕ) : LTerm :=
  if i = j + 1 then delta K 1
  else if i = j + 2 then delta K 0
  else delta K (symBullet K)

/-- Substitution environment `S_G(M)[p_0 := G_1^i, ..., p_{m-1} := G_m^i]` (`def:S_G`). -/
@[expose] def envSG (R : SSTS) (K : ℕ) : ℕ → ℕ → List (ℕ × LTerm)
  | 0, _ =>
      ((List.range R.length).map fun k ↦ (varR k, termGR K (R.getD k ⟨0, 0, 0, 0⟩))) ++
        [(varZ0, termG0 K), (varZ1, pi K 1), (varZStar, termGStar K)]
  | m + 1, i => (varP m, termGij K m i) :: envSG R K m i

/-- Substitution `S_G(M)[p_0 := G_1^i, ..., p_{m-1} := G_m^i]` (`def:S_G`). -/
@[expose] def substSG (R : SSTS) (K m i : ℕ) (M : LTerm) : LTerm :=
  applyEnv (envSG R K m i) M

/-- Argument list for `S_G` with `p_0 := pTerm` in `lem:ssts_to_constr` / `thm:ssts_to_hom`. -/
@[expose] def sgArgs (R : SSTS) (K : ℕ) (pTerm : LTerm) : List LTerm :=
  R.map (termGR K) ++ [termG0 K, pi K 1, termGStar K, pTerm]

theorem termGij_eq_one {K j i : ℕ} (h : i = j + 1) : termGij K j i = delta K 1 := by
  simp [termGij, h]

theorem termGij_eq_zero {K j i : ℕ} (h : i = j + 2) : termGij K j i = delta K 0 := by
  simp [termGij, h]

theorem termGij_eq_bullet {K j i : ℕ} (h1 : i ≠ j + 1) (h2 : i ≠ j + 2) :
    termGij K j i = delta K (symBullet K) := by
  simp [termGij, h1, h2]

theorem envSG_succ (R : SSTS) (K m i : ℕ) :
    envSG R K (m + 1) i = (varP m, termGij K m i) :: envSG R K m i := rfl

theorem substSG_eq_applyEnv (R : SSTS) (K m i : ℕ) (M : LTerm) :
    substSG R K m i M = applyEnv (envSG R K m i) M := rfl

theorem substSG_succ (R : SSTS) (K m i : ℕ) (M : LTerm) :
    substSG R K (m + 1) i M = (substSG R K m i M)[varP m := termGij K m i] := rfl

@[simp] theorem sgArgs_length (R : SSTS) (K : ℕ) (pTerm : LTerm) :
    (sgArgs R K pTerm).length = R.length + 4 := by simp [sgArgs]

theorem sgArgs_eq_append (R : SSTS) (K : ℕ) (pTerm : LTerm) :
    sgArgs R K pTerm = R.map (termGR K) ++ [termG0 K, pi K 1, termGStar K, pTerm] := rfl

theorem shapeVars_zip_sgArgs_perm (R : SSTS) (K i : ℕ) :
    ((shapeVars R.length).zip (sgArgs R K (termGij K 0 i))).Perm (envSG R K 1 i) := by
  rw [shapeVars_eq_append, sgArgs_eq_append, envSG_succ]
  unfold envSG
  have hzip_r : ((List.range R.length).map varR).zip (R.map (termGR K)) =
      (List.range R.length).map fun k ↦ (varR k, termGR K (R.getD k ⟨0, 0, 0, 0⟩)) := by
    apply List.ext_getElem
    · simp
    · intro k h1 _
      have hk : k < R.length := by
        simpa only [List.length_zip, List.length_map, List.length_range, min_self] using h1
      simp [List.getD_eq_getElem?_getD, hk]
  rw [List.zip_append (by simp), hzip_r]
  simp only [List.zip_cons_cons, List.zip_nil_right]
  refine List.perm_append_comm.trans ?_
  have h4 : ([(varZ0, termG0 K), (varZ1, pi K 1), (varZStar, termGStar K),
      (varP 0, termGij K 0 i)] : List (ℕ × LTerm)).Perm
      ((varP 0, termGij K 0 i) ::
        [(varZ0, termG0 K), (varZ1, pi K 1), (varZStar, termGStar K)]) := by
    refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans ?_
    refine (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ?_
    exact List.Perm.swap _ _ _
  exact (h4.append_right _).trans (List.Perm.cons _ List.perm_append_comm)

/-! ### Typing of `G_*`, `G_0`, `G_{ab⇒cd}`, `G_j^i` -/

theorem termGij_typing {K : ℕ} (hK : 1 ≤ K) (j i : ℕ) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termGij K j i) (tyP (kappa K)) := by
  have hs := sym_order K
  unfold termGij; rw [tyP_eq]
  split_ifs
  · exact delta_typing (by omega) hΓ
  · exact delta_typing (by omega) hΓ
  · exact delta_typing (by omega) hΓ

theorem termGij_lc {K : ℕ} (hK : 1 ≤ K) (j i : ℕ) : (termGij K j i).LC :=
  (termGij_typing hK j i List.nodupKeys_nil).lc

theorem termGij_fv {K : ℕ} (hK : 1 ≤ K) (j i : ℕ) : (termGij K j i).fv = ∅ :=
  (termGij_typing hK j i List.nodupKeys_nil).fv_empty

private lemma termG_absN_typing {K : ℕ} {Γ : Ctx} (hΓ : Γ✓) {σ₀ σ₁ : STy} {body : LTerm}
    (hbody : ∀ (xs : List ℕ) (hlen : xs.length = K + 7),
      let Γ' := ((xs.zip (σ₀ :: σ₁ :: List.replicate (K + 5) iota)).reverse.map
        fun p ↦ (⟨p.1, p.2⟩ : (_ : ℕ) × STy)) ++ Γ
      Γ'✓ →
      (∀ k (hk : k < K + 5),
        openMany (xs.map fvar) (.bvar (K + 4 - k)) = fvar (xs[k + 2]'(by omega))) →
      openMany (xs.map fvar) (.bvar (K + 6)) = fvar (xs[0]'(by omega)) →
      openMany (xs.map fvar) (.bvar (K + 5)) = fvar (xs[1]'(by omega)) →
      (∀ k (hk : k < K + 5), HasType Γ' (fvar (xs[k + 2]'(by omega))) iota) →
      HasType Γ' (fvar (xs[0]'(by omega))) σ₀ →
      HasType Γ' (fvar (xs[1]'(by omega))) σ₁ →
      HasType Γ' (openMany (xs.map fvar) body) iota) :
    HasType Γ (absN (K + 7) body) (σ₀ ⤳ σ₁ ⤳ kappa K) := by
  have hty_eq : σ₀ ⤳ σ₁ ⤳ kappa K =
      arrList (σ₀ :: σ₁ :: List.replicate (K + 5) iota) iota := by
    rw [kappa_eq_arrN, ← arrList_replicate]; simp
  rw [hty_eq]
  have hmain := HasType.absN_intro (Γ := Γ) (σs := σ₀ :: σ₁ :: List.replicate (K + 5) iota)
    (τ := iota) (M := body) fun xs hlen hnd hfresh ↦ by
      have hlen' : xs.length = K + 7 := hlen.trans (by simp)
      have hwf := ctx_wf_extend hΓ hlen hnd fun x hx hc ↦ hfresh x hx (Finset.mem_union_left _ hc)
      have hlc_xs : ∀ u ∈ xs.map fvar, u.LC := by
        intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y
      have hvar_k : ∀ k (hk : k < K + 5),
          openMany (xs.map fvar) (.bvar (K + 4 - k)) = fvar (xs[k + 2]'(by omega)) := by
        intro k hk
        have h := openMany_bvar (xs.map fvar) hlc_xs (i := k + 2)
          (by simp only [List.length_map, hlen']; omega)
        have hsub : K + 7 - 1 - (k + 2) = K + 4 - k := by omega
        simpa [hlen', hsub] using h
      have hh : openMany (xs.map fvar) (.bvar (K + 6)) = fvar (xs[0]'(by omega)) := by
        have h := openMany_bvar (xs.map fvar) hlc_xs (i := 0)
          (by simp only [List.length_map, hlen']; omega)
        simpa [hlen'] using h
      have hg : openMany (xs.map fvar) (.bvar (K + 5)) = fvar (xs[1]'(by omega)) := by
        have h := openMany_bvar (xs.map fvar) hlc_xs (i := 1)
          (by simp only [List.length_map, hlen']; omega)
        have hsub : K + 7 - 1 - 1 = K + 5 := by omega
        simpa [hlen', hsub] using h
      have hty_s : ∀ k (hk : k < K + 5), HasType _ (fvar (xs[k + 2]'(by omega))) iota :=
        fun k hk ↦ by
          have hm := mem_ctx_extend (Γ := Γ) (i := k + 2) (by omega) hlen
          simp only [List.getElem_cons_succ, List.getElem_replicate] at hm
          exact Typing.var hwf hm
      exact hbody xs hlen' hwf hvar_k hh hg hty_s
        (Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 0) (by omega) hlen))
        (Typing.var hwf (mem_ctx_extend (Γ := Γ) (i := 1) (by omega) hlen))
  simpa only [List.length_cons, List.length_replicate] using hmain

theorem termGStar_typing {K : ℕ} (hK : 1 ≤ K) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termGStar K) (tyZStar (kappa K)) := by
  have hs := sym_order K
  unfold termGStar; rw [tyZStar_eq]
  refine termG_absN_typing hΓ fun xs hlen hwf hvar_k hh hg hty_s hty_h hty_g ↦ ?_
  have hs0 : openMany (xs.map fvar) (.bvar (K + 4)) = fvar (xs[2]'(by omega)) := by
    simpa using hvar_k 0 (by omega)
  have hs1 := hvar_k 1 (by omega)
  have hsd := hvar_k (symDollar K) (by omega)
  have hsb : openMany (xs.map fvar) (.bvar 0) = fvar (xs[K + 6]'(by omega)) := by
    simpa [show K + 4 - (K + 4) = 0 by omega] using hvar_k (K + 4) (by omega)
  simp only [openMany_caseTerm, openMany_app, List.map_cons, List.map_nil,
    openMany_lc _ (pi_lc (K := K) (i := symTop K) (by omega)),
    openMany_lc _ (delta_lc (K := K) (i := symBullet K) (by omega)),
    openMany_lc _ (delta_lc (K := K) (i := 0) (by omega)),
    openMany_lc _ (delta_lc (K := K) (i := 1) (by omega)),
    hh, hg, hs0, hs1, hsd, hsb]
  apply caseTerm_typing
  · exact Typing.app hty_h (pi_typing (by omega) hwf)
  · exact hty_s (K + 4) (by omega)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · apply caseTerm_typing
      · exact Typing.app hty_g (delta_typing (by omega) hwf)
      · exact hty_s (K + 4) (by omega)
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hty_s 0 (by omega)
        · apply caseTerm_typing
          · exact Typing.app hty_g (delta_typing (by omega) hwf)
          · exact hty_s (K + 4) (by omega)
          · intro r hr; simp only [List.mem_singleton] at hr; subst hr
            exact hty_s (symDollar K) (by omega)
    · apply caseTerm_typing
      · exact Typing.app hty_g (delta_typing (by omega) hwf)
      · exact hty_s (K + 4) (by omega)
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact hty_s 1 (by omega)
    · apply caseTerm_typing
      · exact Typing.app hty_g (delta_typing (by omega) hwf)
      · exact hty_s (K + 4) (by omega)
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact hty_s 0 (by omega)

theorem termG0_typing {K : ℕ} (hK : 1 ≤ K) {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termG0 K) (tyZ0 (kappa K)) := by
  have hs := sym_order K
  unfold termG0; rw [tyZ0_eq]
  refine termG_absN_typing hΓ fun xs hlen hwf hvar_k hh hx hty_s hty_h hty_x ↦ ?_
  have hs0 : openMany (xs.map fvar) (.bvar (K + 4)) = fvar (xs[2]'(by omega)) := by
    simpa using hvar_k 0 (by omega)
  have hs1 := hvar_k 1 (by omega)
  have hsd := hvar_k (symDollar K) (by omega)
  have hsb : openMany (xs.map fvar) (.bvar 0) = fvar (xs[K + 6]'(by omega)) := by
    simpa [show K + 4 - (K + 4) = 0 by omega] using hvar_k (K + 4) (by omega)
  simp only [openMany_caseTerm, openMany_app, List.map_cons, List.map_nil,
    openMany_lc _ (pi_lc (K := K) (i := symTop K) (by omega)),
    hh, hx, hs0, hs1, hsd, hsb]
  apply caseTerm_typing
  · exact Typing.app hty_h (pi_typing (by omega) hwf)
  · exact hty_s (K + 4) (by omega)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · apply caseTerm_typing hty_x (hty_s (K + 4) (by omega))
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hty_s 0 (by omega)
      · exact hty_s (symDollar K) (by omega)
    · apply caseTerm_typing hty_x (hty_s (K + 4) (by omega))
      intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact hty_s 1 (by omega)
    · apply caseTerm_typing hty_x (hty_s (K + 4) (by omega))
      intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact hty_s 0 (by omega)

theorem termGR_typing {K : ℕ} {r : SSTSRule} (ha : r.a ≤ K) (hb : r.b ≤ K)
    {Γ : Ctx} (hΓ : Γ✓) :
    HasType Γ (termGR K r) (tyR (kappa K)) := by
  have hs := sym_order K
  unfold termGR; rw [tyR_eq]
  refine termG_absN_typing hΓ fun xs hlen hwf hvar_k hh hx hty_s hty_h hty_x ↦ ?_
  have hsa := hvar_k r.a (by omega)
  have hsb_r := hvar_k r.b (by omega)
  have hsbot : openMany (xs.map fvar) (.bvar 0) = fvar (xs[K + 6]'(by omega)) := by
    simpa [show K + 4 - (K + 4) = 0 by omega] using hvar_k (K + 4) (by omega)
  simp only [openMany_caseTerm, openMany_app, openMany_multiApp, List.map_cons, List.map_nil,
    openMany_lc _ (pi_lc (K := K) (i := symTop K) (by omega)),
    hh, hx, hsa, hsb_r, hsbot]
  apply caseTerm_typing
  · exact Typing.app hty_h (pi_typing (by omega) hwf)
  · exact hty_s (K + 4) (by omega)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · apply HasType.multiApp_const (σ := iota)
      · simpa only [List.length_map, List.length_range, ← kappa_eq_arrN] using hty_x
      · intro N hN
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hN
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
        simp only [List.mem_range] at hk
        rw [hvar_k k hk]
        exact hty_s k hk
    · apply caseTerm_typing hty_x (hty_s (K + 4) (by omega))
      intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact hty_s r.b (by omega)
    · apply caseTerm_typing hty_x (hty_s (K + 4) (by omega))
      intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact hty_s r.a (by omega)

/-! ### Evaluation Lemmas for `G_*`, `G_0`, and `G_{ab⇒cd}` -/

private lemma betaSteps_app2_absN_pi {K c : ℕ} {body A B : LTerm}
    (hlc : (absN (K + 7) body).LC) (hA : A.LC) (hB : B.LC) (hc : c < K + 5)
    (hstep : ∀ (xs : List ℕ) (hlen : xs.length = K + 5),
      (∀ u ∈ xs.map fvar, u.LC) →
      openMany (A :: B :: xs.map fvar) (.bvar (K + 6)) = A →
      openMany (A :: B :: xs.map fvar) (.bvar (K + 5)) = B →
      (∀ k (hk : k < K + 5),
        openMany (A :: B :: xs.map fvar) (.bvar (K + 4 - k)) = fvar (xs[k]'(by omega))) →
      BetaSteps (openMany (A :: B :: xs.map fvar) body) (fvar (xs[c]'(by omega)))) :
    BetaSteps (.app (.app (absN (K + 7) body) A) B) (pi K c) := by
  refine (betaSteps_app2_absN (n := K + 5) hlc hA hB).trans ?_
  rw [pi_eq_absN]
  refine betaSteps_absN_intro (n := K + 5) ∅ fun xs hlen _ _ ↦ ?_
  have hlc_xs : ∀ u ∈ xs.map fvar, u.LC := by
    intro u hu; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu; exact LC.fvar y
  have hlc_all : ∀ u ∈ A :: B :: xs.map fvar, u.LC := by
    intro u hu; simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact hA
    · exact hB
    · exact hlc_xs u hu
  have hcomb : openMany (xs.map fvar) (body⟦K + 5 + 1 ↝ A⟧⟦K + 5 ↝ B⟧) =
      openMany (A :: B :: xs.map fvar) body := by simp [hlen]
  rw [hcomb]
  have hAopen : openMany (A :: B :: xs.map fvar) (.bvar (K + 6)) = A := by
    have h := openMany_bvar (A :: B :: xs.map fvar) hlc_all (i := 0)
      (by simp only [List.length_cons, List.length_map, hlen]; omega)
    simpa [hlen] using h
  have hBopen : openMany (A :: B :: xs.map fvar) (.bvar (K + 5)) = B := by
    have h := openMany_bvar (A :: B :: xs.map fvar) hlc_all (i := 1)
      (by simp only [List.length_cons, List.length_map, hlen]; omega)
    have hsub : K + 5 + 2 - 1 - 1 = K + 5 := by omega
    simpa [hlen, hsub] using h
  have hvar : ∀ k (hk : k < K + 5),
      openMany (A :: B :: xs.map fvar) (.bvar (K + 4 - k)) = fvar (xs[k]'(by omega)) := by
    intro k hk
    have h := openMany_bvar (A :: B :: xs.map fvar) hlc_all (i := k + 2)
      (by simp only [List.length_cons, List.length_map, hlen]; omega)
    have hsub : K + 5 + 2 - 1 - (k + 2) = K + 4 - k := by omega
    simpa [hlen, hsub] using h
  have hrhs : openMany (xs.map fvar) (.bvar (K + 4 - c)) = fvar (xs[c]'(by omega)) := by
    have h := openMany_bvar (xs.map fvar) hlc_xs (i := c)
      (by simp only [List.length_map, hlen]; omega)
    have hsub : K + 5 - 1 - c = K + 4 - c := by omega
    simpa [hlen, hsub] using h
  rw [hrhs]
  exact hstep xs hlen hlc_xs hAopen hBopen hvar

/-- Exact symbol computed by `G_* A B` from `A π_⊤ ↠ π_{c_h}`, `B δ_• ↠ π_{c_b}`,
`B δ_0 ↠ π_{c_0}`, `B δ_1 ↠ π_{c_1}`. -/
@[expose] def evalGStar (K c_h c_b c_0 c_1 : ℕ) : ℕ :=
  if c_h = symBullet K then
    if c_b = 0 then 0
    else if c_b = symDollar K then
      if c_0 = 1 then symDollar K else symBot K
    else symBot K
  else if c_h = 0 then
    if c_1 = 0 then 1 else symBot K
  else if c_h = 1 then
    if c_b = 0 then 0 else symBot K
  else symBot K

theorem evalGStar_lt {K c_h c_b c_0 c_1 : ℕ} (hK : 1 ≤ K) :
    evalGStar K c_h c_b c_0 c_1 < K + 5 := by
  have hs := sym_order K
  unfold evalGStar
  split_ifs <;> omega

theorem evalGStar_bullet_zero (K c_0 c_1 : ℕ) : evalGStar K (symBullet K) 0 c_0 c_1 = 0 := by
  simp [evalGStar]

theorem evalGStar_bullet_dollar_one (K c_1 : ℕ) :
    evalGStar K (symBullet K) (symDollar K) 1 c_1 = symDollar K := by
  have hs := sym_order K
  have hne : symDollar K ≠ 0 := by omega
  simp [evalGStar, hne]

theorem evalGStar_zero_zero (K c_b c_0 : ℕ) : evalGStar K 0 c_b c_0 0 = 1 := by
  have hs := sym_order K
  have hne : (0 : ℕ) ≠ symBullet K := by omega
  simp [evalGStar, hne]

theorem evalGStar_one_zero (K c_0 c_1 : ℕ) : evalGStar K 1 0 c_0 c_1 = 0 := by
  have hs := sym_order K
  have hne : (1 : ℕ) ≠ symBullet K := by omega
  simp [evalGStar, hne]

theorem evalGStar_eq_dollar_inv {K c_h c_b c_0 c_1 : ℕ} (hK : 1 ≤ K)
    (h : evalGStar K c_h c_b c_0 c_1 = symDollar K) : c_b = symDollar K ∧ c_0 = 1 := by
  have hs := sym_order K
  unfold evalGStar at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  · omega
  · exact ⟨h3, h4⟩
  all_goals omega

theorem evalGStar_eq_zero_inv {K c_h c_b c_0 c_1 : ℕ}
    (h : evalGStar K c_h c_b c_0 c_1 = 0) : c_b = 0 := by
  have hs := sym_order K
  unfold evalGStar at h
  split_ifs at h <;> (first | assumption | omega)

theorem evalGStar_eq_one_inv {K c_h c_b c_0 c_1 : ℕ} (hK : 1 ≤ K)
    (h : evalGStar K c_h c_b c_0 c_1 = 1) : c_1 = 0 := by
  have hs := sym_order K
  unfold evalGStar at h
  split_ifs at h <;> (first | assumption | omega)

theorem termGStar_app_betaSteps {K c_h c_b c_0 c_1 : ℕ} (hK : 1 ≤ K) {A B : LTerm}
    (hA : A.LC) (hB : B.LC)
    (hh : c_h < K + 5) (hb : c_b < K + 5) (h0 : c_0 < K + 5) (h1 : c_1 < K + 5)
    (hAh : BetaSteps (.app A (pi K (symTop K))) (pi K c_h))
    (hBb : BetaSteps (.app B (delta K (symBullet K))) (pi K c_b))
    (hB0 : BetaSteps (.app B (delta K 0)) (pi K c_0))
    (hB1 : BetaSteps (.app B (delta K 1)) (pi K c_1)) :
    BetaSteps (.app (.app (termGStar K) A) B) (pi K (evalGStar K c_h c_b c_0 c_1)) := by
  have hs := sym_order K
  have hbot : symBot K = K + 4 := by omega
  refine betaSteps_app2_absN_pi (termGStar_typing hK List.nodupKeys_nil).lc hA hB
    (evalGStar_lt hK) fun xs hlen _ hAopen hBopen hvar ↦ ?_
  have hs0 : openMany (A :: B :: xs.map fvar) (.bvar (K + 4)) = fvar (xs[0]'(by omega)) := by
    simpa using hvar 0 (by omega)
  have hs1 := hvar 1 (by omega)
  have hsd := hvar (symDollar K) (by omega)
  have hsbot : openMany (A :: B :: xs.map fvar) (.bvar 0) = fvar (xs[K + 4]'(by omega)) := by
    simpa [show K + 4 - (K + 4) = 0 by omega] using hvar (K + 4) (by omega)
  simp only [openMany_caseTerm, openMany_app, List.map_cons, List.map_nil,
    openMany_lc _ (pi_lc (K := K) (i := symTop K) (by omega)),
    openMany_lc _ (delta_lc (K := K) (i := symBullet K) (by omega)),
    openMany_lc _ (delta_lc (K := K) (i := 0) (by omega)),
    openMany_lc _ (delta_lc (K := K) (i := 1) (by omega)),
    hAopen, hBopen, hs0, hs1, hsd, hsbot]
  let d := fvar (xs[K + 4]'(by omega))
  have hd_lc : d.LC := LC.fvar _
  let br0d : List (ℕ × LTerm) := [(1, fvar (xs[symDollar K]'(by omega)))]
  have hlc_0d : (caseTerm K (.app B (delta K 0)) br0d d).LC :=
    caseTerm_lc (LC.app hB (delta_lc (K := K) (i := 0) (by omega))) hd_lc
      fun p hp ↦ by simp only [br0d, List.mem_singleton] at hp; subst hp; exact LC.fvar _
  let brB : List (ℕ × LTerm) :=
    [(0, fvar (xs[0]'(by omega))), (symDollar K, caseTerm K (.app B (delta K 0)) br0d d)]
  have hlc_brB : ∀ p ∈ brB, p.2.LC := fun p hp ↦ by
    simp only [brB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact LC.fvar _
    · exact hlc_0d
  let br0 : List (ℕ × LTerm) := [(0, fvar (xs[1]'(by omega)))]
  let br1 : List (ℕ × LTerm) := [(0, fvar (xs[0]'(by omega)))]
  let brOuter : List (ℕ × LTerm) :=
    [(symBullet K, caseTerm K (.app B (delta K (symBullet K))) brB d),
     (0, caseTerm K (.app B (delta K 1)) br0 d),
     (1, caseTerm K (.app B (delta K (symBullet K))) br1 d)]
  have hlc_outer : ∀ p ∈ brOuter, p.2.LC := fun p hp ↦ by
    simp only [brOuter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact caseTerm_lc (LC.app hB (delta_lc (K := K) (i := symBullet K) (by omega)))
        hd_lc hlc_brB
    · exact caseTerm_lc (LC.app hB (delta_lc (K := K) (i := 1) (by omega))) hd_lc
        fun q hq ↦ by simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _
    · exact caseTerm_lc (LC.app hB (delta_lc (K := K) (i := symBullet K) (by omega)))
        hd_lc fun q hq ↦ by simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _
  have hstep1 := (betaSteps_caseTerm_scrut (bs := brOuter) hAh hd_lc hlc_outer).trans
    (caseTerm_pi_betaSteps (branches := brOuter) hh hd_lc hlc_outer)
  unfold evalGStar
  by_cases hchb : c_h = symBullet K
  · subst hchb
    simp only [brOuter, List.lookup_cons_self, Option.getD_some, ↓reduceIte] at hstep1 ⊢
    have hstep2 := (betaSteps_caseTerm_scrut (bs := brB) hBb hd_lc hlc_brB).trans
      (caseTerm_pi_betaSteps (branches := brB) hb hd_lc hlc_brB)
    refine hstep1.trans (hstep2.trans ?_)
    by_cases hcb0 : c_b = 0
    · subst hcb0; simp only [brB, List.lookup_cons_self, Option.getD_some, ↓reduceIte]; rfl
    · have hne0 : (c_b == 0) = false := beq_false_of_ne hcb0
      simp only [brB, List.lookup_cons, hne0, hcb0, ↓reduceIte]
      by_cases hcbd : c_b = symDollar K
      · subst hcbd
        simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte]
        have hstep3 := (betaSteps_caseTerm_scrut (bs := br0d) hB0 hd_lc (fun p hp ↦ by
          simp only [br0d, List.mem_singleton] at hp; subst hp; exact LC.fvar _)).trans
          (caseTerm_pi_betaSteps (branches := br0d) h0 hd_lc (fun p hp ↦ by
            simp only [br0d, List.mem_singleton] at hp; subst hp; exact LC.fvar _))
        by_cases hc01 : c_0 = 1
        · subst hc01; simpa [br0d] using hstep3
        · have hne1 : (c_0 == 1) = false := beq_false_of_ne hc01
          simpa [br0d, List.lookup_cons, hne1, hc01, d, hbot] using hstep3
      · have hned : (c_b == symDollar K) = false := beq_false_of_ne hcbd
        simp only [hned, hcbd, ↓reduceIte, List.lookup_nil, Option.getD_none, d, hbot]; rfl
  · have hneb : (c_h == symBullet K) = false := beq_false_of_ne hchb
    simp only [brOuter, List.lookup_cons, hneb, hchb, ↓reduceIte] at hstep1 ⊢
    by_cases hch0 : c_h = 0
    · subst hch0
      simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte] at hstep1 ⊢
      have hstep2 := (betaSteps_caseTerm_scrut (bs := br0) hB1 hd_lc (fun p hp ↦ by
        simp only [br0, List.mem_singleton] at hp; subst hp; exact LC.fvar _)).trans
        (caseTerm_pi_betaSteps (branches := br0) h1 hd_lc (fun p hp ↦ by
          simp only [br0, List.mem_singleton] at hp; subst hp; exact LC.fvar _))
      refine hstep1.trans ?_
      by_cases hc10 : c_1 = 0
      · subst hc10; simpa [br0] using hstep2
      · have hne0 : (c_1 == 0) = false := beq_false_of_ne hc10
        simpa [br0, List.lookup_cons, hne0, hc10, d, hbot] using hstep2
    · have hne0 : (c_h == 0) = false := beq_false_of_ne hch0
      simp only [hne0, hch0, ↓reduceIte] at hstep1 ⊢
      by_cases hch1 : c_h = 1
      · subst hch1
        simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte] at hstep1 ⊢
        have hstep2 := (betaSteps_caseTerm_scrut (bs := br1) hBb hd_lc (fun p hp ↦ by
          simp only [br1, List.mem_singleton] at hp; subst hp; exact LC.fvar _)).trans
          (caseTerm_pi_betaSteps (branches := br1) hb hd_lc (fun p hp ↦ by
            simp only [br1, List.mem_singleton] at hp; subst hp; exact LC.fvar _))
        refine hstep1.trans ?_
        by_cases hcb0 : c_b = 0
        · subst hcb0; simpa [br1] using hstep2
        · have hneb0 : (c_b == 0) = false := beq_false_of_ne hcb0
          simpa [br1, List.lookup_cons, hneb0, hcb0, d, hbot] using hstep2
      · have hne1 : (c_h == 1) = false := beq_false_of_ne hch1
        simpa [hne1, hch1, d, hbot] using hstep1

/-- Exact symbol computed by `G_0 A B` from `A π_⊤ ↠ π_{c_h}` and `B ↠ π_{c_x}`. -/
@[expose] def evalG0 (K c_h c_x : ℕ) : ℕ :=
  if c_h = symBullet K then
    if c_x = 0 then 0 else if c_x = 1 then symDollar K else symBot K
  else if c_h = 0 then
    if c_x = 0 then 1 else symBot K
  else if c_h = 1 then
    if c_x = 0 then 0 else symBot K
  else symBot K

theorem evalG0_lt {K c_h c_x : ℕ} (hK : 1 ≤ K) : evalG0 K c_h c_x < K + 5 := by
  have hs := sym_order K
  unfold evalG0
  split_ifs <;> omega

theorem evalG0_bullet_zero (K : ℕ) : evalG0 K (symBullet K) 0 = 0 := by simp [evalG0]

theorem evalG0_bullet_one (K : ℕ) : evalG0 K (symBullet K) 1 = symDollar K := by simp [evalG0]

theorem evalG0_zero_zero (K : ℕ) : evalG0 K 0 0 = 1 := by
  have hs := sym_order K
  simp [evalG0, show (0 : ℕ) ≠ symBullet K by omega]

theorem evalG0_one_zero (K : ℕ) : evalG0 K 1 0 = 0 := by
  have hs := sym_order K
  simp [evalG0, show (1 : ℕ) ≠ symBullet K by omega]

theorem evalG0_eq_dollar_inv {K c_h c_x : ℕ} (hK : 1 ≤ K)
    (h : evalG0 K c_h c_x = symDollar K) : c_x = 1 := by
  have hs := sym_order K
  unfold evalG0 at h
  split_ifs at h with h1 h2 h3 <;> (first | exact h3 | omega)

theorem evalG0_eq_zero_inv {K c_h c_x : ℕ} (h : evalG0 K c_h c_x = 0) : c_x = 0 := by
  have hs := sym_order K
  unfold evalG0 at h
  split_ifs at h <;> (first | assumption | omega)

theorem evalG0_eq_one_inv {K c_h c_x : ℕ} (hK : 1 ≤ K) (h : evalG0 K c_h c_x = 1) : c_x = 0 := by
  have hs := sym_order K
  unfold evalG0 at h
  split_ifs at h <;> (first | assumption | omega)

theorem termG0_app_betaSteps {K c_h c_x : ℕ} (hK : 1 ≤ K) {A B : LTerm}
    (hA : A.LC) (hB : B.LC)
    (hh : c_h < K + 5) (hx : c_x < K + 5)
    (hAh : BetaSteps (.app A (pi K (symTop K))) (pi K c_h))
    (hBx : BetaSteps B (pi K c_x)) :
    BetaSteps (.app (.app (termG0 K) A) B) (pi K (evalG0 K c_h c_x)) := by
  have hs := sym_order K
  have hbot : symBot K = K + 4 := by omega
  refine betaSteps_app2_absN_pi (termG0_typing hK List.nodupKeys_nil).lc hA hB
    (evalG0_lt hK) fun xs hlen _ hAopen hBopen hvar ↦ ?_
  have hs0 : openMany (A :: B :: xs.map fvar) (.bvar (K + 4)) = fvar (xs[0]'(by omega)) := by
    simpa using hvar 0 (by omega)
  have hs1 := hvar 1 (by omega)
  have hsd := hvar (symDollar K) (by omega)
  have hsbot : openMany (A :: B :: xs.map fvar) (.bvar 0) = fvar (xs[K + 4]'(by omega)) := by
    simpa [show K + 4 - (K + 4) = 0 by omega] using hvar (K + 4) (by omega)
  simp only [openMany_caseTerm, openMany_app, List.map_cons, List.map_nil,
    openMany_lc _ (pi_lc (K := K) (i := symTop K) (by omega)),
    hAopen, hBopen, hs0, hs1, hsd, hsbot]
  let d := fvar (xs[K + 4]'(by omega))
  have hd_lc : d.LC := LC.fvar _
  let brB : List (ℕ × LTerm) :=
    [(0, fvar (xs[0]'(by omega))), (1, fvar (xs[symDollar K]'(by omega)))]
  let br0 : List (ℕ × LTerm) := [(0, fvar (xs[1]'(by omega)))]
  let br1 : List (ℕ × LTerm) := [(0, fvar (xs[0]'(by omega)))]
  have hlc_brB : ∀ p ∈ brB, p.2.LC := fun p hp ↦ by
    simp only [brB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact LC.fvar _
  let brOuter : List (ℕ × LTerm) :=
    [(symBullet K, caseTerm K B brB d),
     (0, caseTerm K B br0 d),
     (1, caseTerm K B br1 d)]
  have hlc_outer : ∀ p ∈ brOuter, p.2.LC := fun p hp ↦ by
    simp only [brOuter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact caseTerm_lc hB hd_lc hlc_brB
    · exact caseTerm_lc hB hd_lc
        fun q hq ↦ by simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _
    · exact caseTerm_lc hB hd_lc
        fun q hq ↦ by simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _
  have hstep1 := (betaSteps_caseTerm_scrut (bs := brOuter) hAh hd_lc hlc_outer).trans
    (caseTerm_pi_betaSteps (branches := brOuter) hh hd_lc hlc_outer)
  unfold evalG0
  by_cases hchb : c_h = symBullet K
  · subst hchb
    simp only [brOuter, List.lookup_cons_self, Option.getD_some, ↓reduceIte] at hstep1 ⊢
    have hstep2 := (betaSteps_caseTerm_scrut (bs := brB) hBx hd_lc hlc_brB).trans
      (caseTerm_pi_betaSteps (branches := brB) hx hd_lc hlc_brB)
    refine hstep1.trans ?_
    by_cases hcx0 : c_x = 0
    · subst hcx0; simpa [brB] using hstep2
    · have hne0 : (c_x == 0) = false := beq_false_of_ne hcx0
      by_cases hcx1 : c_x = 1
      · subst hcx1; simpa [brB, List.lookup_cons, hne0, hcx0] using hstep2
      · have hne1 : (c_x == 1) = false := beq_false_of_ne hcx1
        simpa [brB, List.lookup_cons, hne0, hne1, hcx0, hcx1, d, hbot] using hstep2
  · have hneb : (c_h == symBullet K) = false := beq_false_of_ne hchb
    simp only [brOuter, List.lookup_cons, hneb, hchb, ↓reduceIte] at hstep1 ⊢
    by_cases hch0 : c_h = 0
    · subst hch0
      simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte] at hstep1 ⊢
      have hstep2 := (betaSteps_caseTerm_scrut (bs := br0) hBx hd_lc (fun q hq ↦ by
        simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _)).trans
        (caseTerm_pi_betaSteps (branches := br0) hx hd_lc (fun q hq ↦ by
          simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _))
      refine hstep1.trans ?_
      by_cases hcx0 : c_x = 0
      · subst hcx0; simpa [br0] using hstep2
      · have hne0 : (c_x == 0) = false := beq_false_of_ne hcx0
        simpa [br0, List.lookup_cons, hne0, hcx0, d, hbot] using hstep2
    · have hne0 : (c_h == 0) = false := beq_false_of_ne hch0
      simp only [hne0, hch0, ↓reduceIte] at hstep1 ⊢
      by_cases hch1 : c_h = 1
      · subst hch1
        simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte] at hstep1 ⊢
        have hstep2 := (betaSteps_caseTerm_scrut (bs := br1) hBx hd_lc (fun q hq ↦ by
          simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _)).trans
          (caseTerm_pi_betaSteps (branches := br1) hx hd_lc (fun q hq ↦ by
            simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _))
        refine hstep1.trans ?_
        by_cases hcx0 : c_x = 0
        · subst hcx0; simpa [br1] using hstep2
        · have hne0x : (c_x == 0) = false := beq_false_of_ne hcx0
          simpa [br1, List.lookup_cons, hne0x, hcx0, d, hbot] using hstep2
      · have hne1 : (c_h == 1) = false := beq_false_of_ne hch1
        simpa [hne1, hch1, d, hbot] using hstep1

/-- Exact symbol computed by `G_{ab⇒cd} A B` from `A π_⊤ ↠ π_{c_h}` and `B ↠ π_{c_x}`. -/
@[expose] def evalGR (K : ℕ) (r : SSTSRule) (c_h c_x : ℕ) : ℕ :=
  if c_h = symBullet K then c_x
  else if c_h = 0 then
    if c_x = r.d then r.b else symBot K
  else if c_h = 1 then
    if c_x = r.c then r.a else symBot K
  else symBot K

theorem evalGR_lt {K : ℕ} {r : SSTSRule} {c_h c_x : ℕ}
    (ha : r.a ≤ K) (hb : r.b ≤ K) (hx : c_x < K + 5) :
    evalGR K r c_h c_x < K + 5 := by
  have hs := sym_order K
  unfold evalGR
  split_ifs <;> omega

theorem evalGR_bullet (K : ℕ) (r : SSTSRule) (c_x : ℕ) :
    evalGR K r (symBullet K) c_x = c_x := by simp [evalGR]

theorem evalGR_zero (K : ℕ) (r : SSTSRule) (c_x : ℕ) :
    evalGR K r 0 c_x = if c_x = r.d then r.b else symBot K := by
  have hs := sym_order K
  simp [evalGR, show (0 : ℕ) ≠ symBullet K by omega]

theorem evalGR_one (K : ℕ) (r : SSTSRule) (c_x : ℕ) :
    evalGR K r 1 c_x = if c_x = r.c then r.a else symBot K := by
  have hs := sym_order K
  simp [evalGR, show (1 : ℕ) ≠ symBullet K by omega]

theorem termGR_app_betaSteps {K c_h c_x : ℕ} {r : SSTSRule} (ha : r.a ≤ K) (hb : r.b ≤ K)
    {A B : LTerm} (hA : A.LC) (hB : B.LC)
    (hh : c_h < K + 5) (hx : c_x < K + 5)
    (hAh : BetaSteps (.app A (pi K (symTop K))) (pi K c_h))
    (hBx : BetaSteps B (pi K c_x)) :
    BetaSteps (.app (.app (termGR K r) A) B) (pi K (evalGR K r c_h c_x)) := by
  have hs := sym_order K
  have hbot : symBot K = K + 4 := by omega
  refine betaSteps_app2_absN_pi (termGR_typing ha hb List.nodupKeys_nil).lc hA hB
    (evalGR_lt ha hb hx) fun xs hlen hlc_xs hAopen hBopen hvar ↦ ?_
  have hlist_open :
      (((List.range (K + 5)).map fun k ↦ .bvar (K + 4 - k)).map
        (openMany (A :: B :: xs.map fvar))) = xs.map fvar := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k h1 _
      have hk : k < K + 5 := by simpa only [List.length_map, List.length_range] using h1
      simp only [List.getElem_map, List.getElem_range]
      exact hvar k hk
  have hsa := hvar r.a (by omega)
  have hsb_r := hvar r.b (by omega)
  have hsbot : openMany (A :: B :: xs.map fvar) (.bvar 0) = fvar (xs[K + 4]'(by omega)) := by
    simpa [show K + 4 - (K + 4) = 0 by omega] using hvar (K + 4) (by omega)
  simp only [openMany_caseTerm, openMany_app, openMany_multiApp, List.map_cons, List.map_nil,
    openMany_lc _ (pi_lc (K := K) (i := symTop K) (by omega)),
    hAopen, hBopen, hlist_open, hsa, hsb_r, hsbot]
  let d := fvar (xs[K + 4]'(by omega))
  have hd_lc : d.LC := LC.fvar _
  let br0 : List (ℕ × LTerm) := [(r.d, fvar (xs[r.b]'(by omega)))]
  let br1 : List (ℕ × LTerm) := [(r.c, fvar (xs[r.a]'(by omega)))]
  let brOuter : List (ℕ × LTerm) :=
    [(symBullet K, multiApp B (xs.map fvar)),
     (0, caseTerm K B br0 d),
     (1, caseTerm K B br1 d)]
  have hlc_outer : ∀ p ∈ brOuter, p.2.LC := fun p hp ↦ by
    simp only [brOuter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact lc_multiApp hB hlc_xs
    · exact caseTerm_lc hB hd_lc
        fun q hq ↦ by simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _
    · exact caseTerm_lc hB hd_lc
        fun q hq ↦ by simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _
  have hstep1 := (betaSteps_caseTerm_scrut (bs := brOuter) hAh hd_lc hlc_outer).trans
    (caseTerm_pi_betaSteps (branches := brOuter) hh hd_lc hlc_outer)
  unfold evalGR
  by_cases hchb : c_h = symBullet K
  · subst hchb
    simp only [brOuter, List.lookup_cons_self, Option.getD_some, ↓reduceIte] at hstep1 ⊢
    have hstep2 := (betaSteps_multiApp_l hBx hlc_xs).trans
      (pi_multiApp_betaSteps hx (by simp [hlen]) hlc_xs)
    simpa only [List.getElem_map] using hstep1.trans hstep2
  · have hneb : (c_h == symBullet K) = false := beq_false_of_ne hchb
    simp only [brOuter, List.lookup_cons, hneb, hchb, ↓reduceIte] at hstep1 ⊢
    by_cases hch0 : c_h = 0
    · subst hch0
      simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte] at hstep1 ⊢
      have hstep2 := (betaSteps_caseTerm_scrut (bs := br0) hBx hd_lc (fun q hq ↦ by
        simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _)).trans
        (caseTerm_pi_betaSteps (branches := br0) hx hd_lc (fun q hq ↦ by
          simp only [br0, List.mem_singleton] at hq; subst hq; exact LC.fvar _))
      refine hstep1.trans ?_
      by_cases hcd : c_x = r.d
      · subst hcd; simpa [br0] using hstep2
      · have hned : (c_x == r.d) = false := beq_false_of_ne hcd
        simpa [br0, List.lookup_cons, hned, hcd, d, hbot] using hstep2
    · have hne0 : (c_h == 0) = false := beq_false_of_ne hch0
      simp only [hne0, hch0, ↓reduceIte] at hstep1 ⊢
      by_cases hch1 : c_h = 1
      · subst hch1
        simp only [beq_self_eq_true, Option.getD_some, ↓reduceIte] at hstep1 ⊢
        have hstep2 := (betaSteps_caseTerm_scrut (bs := br1) hBx hd_lc (fun q hq ↦ by
          simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _)).trans
          (caseTerm_pi_betaSteps (branches := br1) hx hd_lc (fun q hq ↦ by
            simp only [br1, List.mem_singleton] at hq; subst hq; exact LC.fvar _))
        refine hstep1.trans ?_
        by_cases hcc : c_x = r.c
        · subst hcc; simpa [br1] using hstep2
        · have hnec : (c_x == r.c) = false := beq_false_of_ne hcc
          simpa [br1, List.lookup_cons, hnec, hcc, d, hbot] using hstep2
      · have hne1 : (c_h == 1) = false := beq_false_of_ne hch1
        simpa [hne1, hch1, d, hbot] using hstep1

/-! ### Basic Properties of `envSG` and `substSG` -/

theorem envSG_keys_eq_envSF (R : SSTS) (K m i : ℕ) :
    (envSG R K m i).map Prod.fst = (envSF R.length m).map Prod.fst := by
  induction m with
  | zero => rw [envSF_zero_keys]; simp [envSG, List.map_map, Function.comp_def]
  | succ m ih => rw [envSF_succ]; simp [envSG, ih]

theorem envSG_keys_nodup (R : SSTS) (K m i : ℕ) : ((envSG R K m i).map Prod.fst).Nodup := by
  rw [envSG_keys_eq_envSF]; exact envSF_keys_nodup R.length m

theorem rule_le_maxSymbol {R : SSTS} {r : SSTSRule} (hr : r ∈ R) :
    r.a ≤ maxSymbol R ∧ r.b ≤ maxSymbol R ∧ r.c ≤ maxSymbol R ∧ r.d ≤ maxSymbol R := by
  induction R with
  | nil => cases hr
  | cons s R ih =>
    simp only [List.mem_cons] at hr
    rw [maxSymbol_cons]
    rcases hr with rfl | hr
    · cases r; simp
    · have := ih hr; omega

theorem maxSymbol_pos (R : SSTS) : 1 ≤ maxSymbol R := by
  induction R with
  | nil => simp
  | cons s R ih => rw [maxSymbol_cons]; omega

theorem envSG_rhs_typing {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) (m i : ℕ) :
    ∀ p ∈ envSG R K m i, p.2.LC ∧ p.2.fv = ∅ := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  induction m with
  | zero =>
    intro p hp
    simp only [envSG, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · have hget : R.getD k ⟨0, 0, 0, 0⟩ = R[k] := by simp [List.getD_eq_getElem?_getD, hk]
      have hbd := rule_le_maxSymbol (List.getElem_mem hk)
      have hty := termGR_typing (K := K) (r := R[k]) (by omega) (by omega) List.nodupKeys_nil
      rw [hget]; exact ⟨hty.lc, hty.fv_empty⟩
    · have hty := termG0_typing hK1 List.nodupKeys_nil; exact ⟨hty.lc, hty.fv_empty⟩
    · exact ⟨pi_lc (by omega), pi_fv⟩
    · have hty := termGStar_typing hK1 List.nodupKeys_nil; exact ⟨hty.lc, hty.fv_empty⟩
  | succ m ih =>
    intro p hp
    simp only [envSG, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨termGij_lc hK1 m i, termGij_fv hK1 m i⟩
    · exact ih p hp

theorem envSG_disj {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) (m i : ℕ) :
    ∀ p ∈ envSG R K m i, ∀ q ∈ envSG R K m i, p.1 ∉ q.2.fv := by
  intro p _ q hq hc
  rw [(envSG_rhs_typing hK m i q hq).2] at hc
  exact Finset.notMem_empty _ hc

theorem substSG_app (R : SSTS) (K m i : ℕ) (A B : LTerm) :
    substSG R K m i (.app A B) = .app (substSG R K m i A) (substSG R K m i B) :=
  applyEnv_app _ _ _

theorem substSG_abs (R : SSTS) (K m i : ℕ) (A : LTerm) :
    substSG R K m i A.abs = (substSG R K m i A).abs :=
  applyEnv_abs _ _

theorem substSG_z1 {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) (m i : ℕ) :
    substSG R K m i (fvar varZ1) = pi K 1 := by
  refine applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i) ?_
  induction m with | zero => simp [envSG] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSG_z0 {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) (m i : ℕ) :
    substSG R K m i (fvar varZ0) = termG0 K := by
  refine applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i) ?_
  induction m with | zero => simp [envSG] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSG_zStar {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) (m i : ℕ) :
    substSG R K m i (fvar varZStar) = termGStar K := by
  refine applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i) ?_
  induction m with | zero => simp [envSG] | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSG_r {R : SSTS} {K m i k : ℕ} (hK : maxSymbol R ≤ K) (hk : k < R.length) :
    substSG R K m i (fvar (varR k)) = termGR K R[k] := by
  refine applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i) ?_
  have hget : R.getD k ⟨0, 0, 0, 0⟩ = R[k] := by simp [List.getD_eq_getElem?_getD, hk]
  induction m with
  | zero =>
    simp only [envSG, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨k, hk, by rw [hget]⟩
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem substSG_p {R : SSTS} {K m i j : ℕ} (hK : maxSymbol R ≤ K) (hj : j < m) :
    substSG R K m i (fvar (varP j)) = termGij K j i := by
  refine applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i) ?_
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private lemma mem_envSG_z1 (R : SSTS) (K m i : ℕ) : (varZ1, pi K 1) ∈ envSG R K m i := by
  induction m with | zero => simp [envSG] | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSG_z0 (R : SSTS) (K m i : ℕ) : (varZ0, termG0 K) ∈ envSG R K m i := by
  induction m with | zero => simp [envSG] | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSG_zStar (R : SSTS) (K m i : ℕ) : (varZStar, termGStar K) ∈ envSG R K m i := by
  induction m with | zero => simp [envSG] | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSG_r {R : SSTS} {K k : ℕ} (hk : k < R.length) (m i : ℕ) :
    (varR k, termGR K R[k]) ∈ envSG R K m i := by
  have hget : R.getD k ⟨0, 0, 0, 0⟩ = R[k] := by simp [List.getD_eq_getElem?_getD, hk]
  induction m with
  | zero =>
    simp only [envSG, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨k, hk, by rw [hget]⟩
  | succ m ih => exact List.mem_cons_of_mem _ ih

private lemma mem_envSG_p {R : SSTS} {K m i j : ℕ} (hj : j < m) :
    (varP j, termGij K j i) ∈ envSG R K m i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j = m
    · subst hjm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem substSG_typing {R : SSTS} {K m i : ℕ} (hK : maxSymbol R ≤ K) {M : LTerm} {τ : STy}
    (hM : HasType (gammaCtx R.length (kappa K) m) M τ) :
    HasType [] (substSG R K m i M) τ := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  refine HasType.applyEnv_typing List.nodupKeys_nil hM (envSG_keys_nodup R K m i)
    (fun _ _ h ↦ by simp [Context.dom] at h) ?_ ?_
  · intro p hp σ hpΓ
    rcases mem_gammaCtx_cases hpΓ with
      ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨k, hk, hx, rfl⟩ | ⟨j, hj, hx, rfl⟩
    · have hEq : p.2 = pi K 1 :=
        (applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i)
          (hx ▸ hp : (varZ1, p.2) ∈ envSG R K m i)).symm.trans (substSG_z1 hK m i)
      rw [hEq]; exact pi_typing (by omega) List.nodupKeys_nil
    · have hEq : p.2 = termG0 K :=
        (applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i)
          (hx ▸ hp : (varZ0, p.2) ∈ envSG R K m i)).symm.trans (substSG_z0 hK m i)
      rw [hEq]; exact termG0_typing hK1 List.nodupKeys_nil
    · have hEq : p.2 = termGStar K :=
        (applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i)
          (hx ▸ hp : (varZStar, p.2) ∈ envSG R K m i)).symm.trans (substSG_zStar hK m i)
      rw [hEq]; exact termGStar_typing hK1 List.nodupKeys_nil
    · have hEq : p.2 = termGR K R[k] :=
        (applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i)
          (hx ▸ hp : (varR k, p.2) ∈ envSG R K m i)).symm.trans (substSG_r hK hk)
      have hbd := rule_le_maxSymbol (List.getElem_mem hk)
      rw [hEq]; exact termGR_typing (by omega) (by omega) List.nodupKeys_nil
    · have hEq : p.2 = termGij K j i :=
        (applyEnv_fvar_of_mem (envSG_keys_nodup R K m i) (envSG_disj hK m i)
          (hx ▸ hp : (varP j, p.2) ∈ envSG R K m i)).symm.trans (substSG_p hK hj)
      rw [hEq]; exact termGij_typing hK1 j i List.nodupKeys_nil
  · intro x σ hxΓ hne
    exfalso
    rcases mem_gammaCtx_cases hxΓ with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨k, hk, rfl, _⟩ | ⟨j, hj, rfl, _⟩
    · exact hne _ (mem_envSG_z1 R K m i) rfl
    · exact hne _ (mem_envSG_z0 R K m i) rfl
    · exact hne _ (mem_envSG_zStar R K m i) rfl
    · exact hne _ (mem_envSG_r hk m i) rfl
    · exact hne _ (mem_envSG_p hj) rfl

/-! ### Example `xmp:rule` (`main.tex` L623–634) -/

/-- Example `xmp:rule` (position 1): `G_{12 ⇒ 45} G_2^1 π_0 ↠ π_0`. -/
theorem exampleRule_pos1 :
    BetaSteps (.app (.app (termGR 5 ⟨1, 2, 4, 5⟩) (termGij 5 1 1)) (pi 5 0)) (pi 5 0) := by
  have hs := sym_order 5
  have hAh : BetaSteps (.app (termGij 5 1 1) (pi 5 (symTop 5))) (pi 5 (symBullet 5)) := by
    simpa [termGij] using delta_pi_top_betaSteps (K := 5) (i := symBullet 5) (by omega)
  simpa [evalGR] using termGR_app_betaSteps (K := 5) (r := ⟨1, 2, 4, 5⟩) (by decide) (by decide)
    (termGij_lc (by omega) 1 1) (pi_lc (by omega))
    (by omega) (by omega) hAh Relation.ReflTransGen.refl

/-- Example `xmp:rule` (position 2): `G_{12 ⇒ 45} G_2^2 π_4 ↠ π_1`. -/
theorem exampleRule_pos2 :
    BetaSteps (.app (.app (termGR 5 ⟨1, 2, 4, 5⟩) (termGij 5 1 2)) (pi 5 4)) (pi 5 1) := by
  have hAh : BetaSteps (.app (termGij 5 1 2) (pi 5 (symTop 5))) (pi 5 1) := by
    simpa [termGij] using delta_pi_top_betaSteps (K := 5) (i := 1) (by omega)
  have h := termGR_app_betaSteps (K := 5) (c_h := 1) (c_x := 4) (r := ⟨1, 2, 4, 5⟩)
    (by decide) (by decide) (termGij_lc (by omega) 1 2) (pi_lc (K := 5) (i := 4) (by omega))
    (by omega) (by omega) hAh Relation.ReflTransGen.refl
  exact (show evalGR 5 ⟨1, 2, 4, 5⟩ 1 4 = 1 by decide) ▸ h

/-- Example `xmp:rule` (position 3): `G_{12 ⇒ 45} G_2^3 π_5 ↠ π_2`. -/
theorem exampleRule_pos3 :
    BetaSteps (.app (.app (termGR 5 ⟨1, 2, 4, 5⟩) (termGij 5 1 3)) (pi 5 5)) (pi 5 2) := by
  have hAh : BetaSteps (.app (termGij 5 1 3) (pi 5 (symTop 5))) (pi 5 0) := by
    simpa [termGij] using delta_pi_top_betaSteps (K := 5) (i := 0) (by omega)
  have h := termGR_app_betaSteps (K := 5) (c_h := 0) (c_x := 5) (r := ⟨1, 2, 4, 5⟩)
    (by decide) (by decide) (termGij_lc (by omega) 1 3) (pi_lc (K := 5) (i := 5) (by omega))
    (by omega) (by omega) hAh Relation.ReflTransGen.refl
  exact (show evalGR 5 ⟨1, 2, 4, 5⟩ 0 5 = 2 by decide) ▸ h

/-- Example `xmp:rule` (position 4): `G_{12 ⇒ 45} G_2^4 π_3 ↠ π_3`. -/
theorem exampleRule_pos4 :
    BetaSteps (.app (.app (termGR 5 ⟨1, 2, 4, 5⟩) (termGij 5 1 4)) (pi 5 3)) (pi 5 3) := by
  have hs := sym_order 5
  have hAh : BetaSteps (.app (termGij 5 1 4) (pi 5 (symTop 5))) (pi 5 (symBullet 5)) := by
    simpa [termGij] using delta_pi_top_betaSteps (K := 5) (i := symBullet 5) (by omega)
  simpa [evalGR] using termGR_app_betaSteps (K := 5) (r := ⟨1, 2, 4, 5⟩) (by decide) (by decide)
    (termGij_lc (by omega) 1 4) (pi_lc (by omega))
    (by omega) (by omega) hAh Relation.ReflTransGen.refl

/-- Example `xmp:rule` (illegal rule application at position 1): `G_{12 ⇒ 45} G_1^1 π_0 ↠ π_⊥`. -/
theorem exampleRule_illegal :
    BetaSteps (.app (.app (termGR 5 ⟨1, 2, 4, 5⟩) (termGij 5 0 1)) (pi 5 0)) (pi 5 (symBot 5)) := by
  have hAh : BetaSteps (.app (termGij 5 0 1) (pi 5 (symTop 5))) (pi 5 1) := by
    simpa [termGij] using delta_pi_top_betaSteps (K := 5) (i := 1) (by omega)
  have h := termGR_app_betaSteps (K := 5) (c_h := 1) (c_x := 0) (r := ⟨1, 2, 4, 5⟩)
    (by decide) (by decide) (termGij_lc (by omega) 0 1) (pi_lc (K := 5) (i := 0) (by omega))
    (by omega) (by omega) hAh Relation.ReflTransGen.refl
  exact (show evalGR 5 ⟨1, 2, 4, 5⟩ 1 0 = symBot 5 by decide) ▸ h

end Papers.arxiv_2602_02091
