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

public import Papers.arxiv_2602_02091.PrimcodableHOM
public import Papers.arxiv_2602_02091.SSTSUndec
public import Papers.arxiv_2602_02091.SemanticConstraints

/-!
# Undecidability of Higher-Order $\beta$-Matching (`thm:ssts_to_hom`, `thm:hom_undec`)

This module formalizes Section 3.4 of `arXiv:2602.02091`, combining the syntactic and semantic
constraints of Lemma `lem:ssts_to_constr` into a single higher-order $\beta$-matching instance
$F_\mathfrak{R}\,\mathsf{X} =_\beta N_\mathfrak{R}$ and establishing primitive recursive
many-one reducibility from Problem $\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$ (`SSTS01`) to
higher-order $\beta$-matching (`HOMbeta`), hence undecidability of `HOMbeta`.

## Main definitions

* `Papers.arxiv_2602_02091.homSigma`, `homTau`, `homF`, `homN`, `homInstance`: the
  higher-order $\beta$-matching instance $(F_\mathfrak{R}, N_\mathfrak{R})$ constructed from
  a simple semi-Thue system $\mathfrak{R}$ (Section 3.4).

## Main results

* `Papers.arxiv_2602_02091.ssts01_iff_hombeta`: `SSTS01 R ↔ HOMbeta (homInstance R)`.
* `Papers.arxiv_2602_02091.primrec_homInstance`: `homInstance` is primitive recursive.
* `Papers.arxiv_2602_02091.ssts01_manyOneReducible_hombeta`: Theorem `thm:ssts_to_hom`.
* `Papers.arxiv_2602_02091.not_computablePred_hombeta`: Theorem `thm:hom_undec`.
* `Papers.arxiv_2602_02091.hombeta_exampleSSTS`, `not_hombeta_exampleNegSSTS`: positive and
  negative non-vacuity witnesses on `exampleSSTS` and `exampleNegSSTS`.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Matching Instance Construction (`main.tex` L752–766) -/

/-- Argument list for the `S_F` constraint with bound variable `.bvar 0` representing `u`. -/
@[expose] def sfArgsBound (L : ℕ) : List LTerm :=
  List.replicate L termI ++
    [Term.abs termI, .bvar 0, Term.abs (Term.abs (.app (.bvar 0) termI)), termI]

/-- Argument type `σ_R` of the higher-order `β`-matching instance (`main.tex` L762). -/
@[expose] def homSigma (R : SSTS) : STy :=
  sigmaType R.length (kappa (maxSymbol R))

/-- Result type `τ_R` of the higher-order `β`-matching instance (`main.tex` L763). -/
@[expose] def homTau (R : SSTS) : STy :=
  let K := maxSymbol R
  ((kappa K ⤳ kappa K) ⤳ kappa K ⤳ kappa K ⤳ kappa K ⤳ kappa K ⤳ iota) ⤳ iota

/-- Function term `F_R` of the higher-order `β`-matching instance (`main.tex` L754–760). -/
@[expose] def homF (R : SSTS) : LTerm :=
  let K := maxSymbol R
  let L := R.length
  Term.abs (Term.abs (multiApp (.bvar 0)
    [Term.abs (multiApp (.bvar 2) (sfArgsBound L)),
     multiApp (.bvar 1) (shArgs K L),
     multiApp (.bvar 1) (sgArgs R K (delta K (symBullet K))),
     multiApp (.bvar 1) (sgArgs R K (delta K 1)),
     multiApp (.bvar 1) (sgArgs R K (delta K 0))]))

/-- Target term `N_R` of the higher-order `β`-matching instance (`main.tex` L761). -/
@[expose] def homN (R : SSTS) : LTerm :=
  let K := maxSymbol R
  Term.abs (multiApp (.bvar 0) [termI, pi K (symDollar K), pi K (symDollar K), pi K 0, pi K 1])

/-! ### Locally Nameless Opening Helpers for `homF` and `homN` -/

private lemma sfArgs_with_var (L u : ℕ) :
    (sfArgsBound L).map (fun t ↦ t⟦0 ↝ fvar u⟧) =
      List.replicate L termI ++
        [Term.abs termI, fvar u, Term.abs (Term.abs (.app (.bvar 0) termI)), termI] := by
  have h1 : (Term.abs termI).LC := LC.abs ∅ _ fun _ _ ↦ termI_lc
  have h2 : (Term.abs (Term.abs (.app (.bvar 0) termI))).LC :=
    LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ by
      simpa [open', openRec_app, openRec_bvar, open_lc 1 _ _ termI_lc, open_lc 0 _ _ termI_lc] using
        LC.app (LC.fvar g) termI_lc
  simp only [sfArgsBound, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    open_lc 0 _ _ termI_lc, open_lc 0 _ _ h1, open_lc 0 _ _ h2, openRec_bvar, ↓reduceIte]

private lemma sfArgsBound_open_pos (L : ℕ) {k : ℕ} (hk : 0 < k) (u : LTerm) :
    (sfArgsBound L).map (fun t ↦ t⟦k ↝ u⟧) = sfArgsBound L := by
  have h1 : (Term.abs termI).LC := LC.abs ∅ _ fun _ _ ↦ termI_lc
  have h2 : (Term.abs (Term.abs (.app (.bvar 0) termI))).LC :=
    LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ by
      simpa [open', openRec_app, openRec_bvar, open_lc 1 _ _ termI_lc, open_lc 0 _ _ termI_lc] using
        LC.app (LC.fvar g) termI_lc
  have hne : k ≠ 0 := Nat.ne_of_gt hk
  simp only [sfArgsBound, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    open_lc k _ _ termI_lc, open_lc k _ _ h1, open_lc k _ _ h2, openRec_bvar, hne, ↓reduceIte]

private lemma shArgs_lc {K L : ℕ} (hK : 1 ≤ K) : ∀ t ∈ shArgs K L, t.LC := by
  have hs := sym_order K
  intro t ht
  rw [shArgs_eq_append] at ht
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
  · exact (termHR_typing hK List.nodupKeys_nil).lc
  · exact (termH0_typing hK List.nodupKeys_nil).lc
  · exact pi_lc (by omega)
  · exact (termHStar_typing List.nodupKeys_nil).lc
  · exact delta_lc (by omega)

private lemma sgArgs_lc {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) {p : LTerm} (hp : p.LC) :
    ∀ t ∈ sgArgs R K p, t.LC := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  intro t ht
  rw [sgArgs_eq_append] at ht
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨r, hr, rfl⟩ | rfl | rfl | rfl | rfl
  · have hbd := rule_le_maxSymbol hr
    exact (termGR_typing (by omega) (by omega) List.nodupKeys_nil).lc
  · exact (termG0_typing hK1 List.nodupKeys_nil).lc
  · exact pi_lc (by omega)
  · exact (termGStar_typing hK1 List.nodupKeys_nil).lc
  · exact hp

private lemma map_open_of_lc {k : ℕ} {u : LTerm} {ls : List LTerm} (hlc : ∀ t ∈ ls, t.LC) :
    ls.map (fun t ↦ t⟦k ↝ u⟧) = ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons, open_lc k u a (hlc a List.mem_cons_self),
      ih fun t ht ↦ hlc t (List.mem_cons_of_mem _ ht)]

private lemma homF_body_open_x (R : SSTS) {M : LTerm} (_hM : M.LC) :
    (Term.abs (multiApp (.bvar 0)
      [Term.abs (multiApp (.bvar 2) (sfArgsBound R.length)),
       multiApp (.bvar 1) (shArgs (maxSymbol R) R.length),
       multiApp (.bvar 1) (sgArgs R (maxSymbol R) (delta (maxSymbol R) (symBullet (maxSymbol R)))),
       multiApp (.bvar 1) (sgArgs R (maxSymbol R) (delta (maxSymbol R) 1)),
       multiApp (.bvar 1) (sgArgs R (maxSymbol R) (delta (maxSymbol R) 0))])) ^ M =
    Term.abs (multiApp (.bvar 0)
      [Term.abs (multiApp M (sfArgsBound R.length)),
       multiApp M (shArgs (maxSymbol R) R.length),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) (symBullet (maxSymbol R)))),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) 1)),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) 0))]) := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  have hdB : (delta (maxSymbol R) (symBullet (maxSymbol R))).LC := delta_lc (by omega)
  have hd1 : (delta (maxSymbol R) 1).LC := delta_lc (by omega)
  have hd0 : (delta (maxSymbol R) 0).LC := delta_lc (by omega)
  simp only [open', openRec_abs, openRec_multiApp, openRec_bvar, List.map_cons, List.map_nil,
    Nat.reduceEqDiff, ↓reduceIte, sfArgsBound_open_pos R.length (by omega : 0 < 2),
    map_open_of_lc (shArgs_lc hK1),
    map_open_of_lc (sgArgs_lc le_rfl hdB),
    map_open_of_lc (sgArgs_lc le_rfl hd1),
    map_open_of_lc (sgArgs_lc le_rfl hd0)]

private lemma homF_body_open_xy (R : SSTS) {M : LTerm} (hM : M.LC) (y : ℕ) :
    (multiApp (.bvar 0)
      [Term.abs (multiApp M (sfArgsBound R.length)),
       multiApp M (shArgs (maxSymbol R) R.length),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) (symBullet (maxSymbol R)))),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) 1)),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) 0))]) ^ fvar y =
    multiApp (fvar y)
      [Term.abs (multiApp M (sfArgsBound R.length)),
       multiApp M (shArgs (maxSymbol R) R.length),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) (symBullet (maxSymbol R)))),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) 1)),
       multiApp M (sgArgs R (maxSymbol R) (delta (maxSymbol R) 0))] := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  have hdB : (delta (maxSymbol R) (symBullet (maxSymbol R))).LC := delta_lc (by omega)
  have hd1 : (delta (maxSymbol R) 1).LC := delta_lc (by omega)
  have hd0 : (delta (maxSymbol R) 0).LC := delta_lc (by omega)
  simp only [open', openRec_multiApp, openRec_abs, openRec_bvar, List.map_cons, List.map_nil,
    ↓reduceIte, open_lc _ _ M hM, sfArgsBound_open_pos R.length (by omega : 0 < 1),
    map_open_of_lc (shArgs_lc hK1),
    map_open_of_lc (sgArgs_lc le_rfl hdB),
    map_open_of_lc (sgArgs_lc le_rfl hd1),
    map_open_of_lc (sgArgs_lc le_rfl hd0)]

private lemma homN_body_open (R : SSTS) (y : ℕ) :
    (multiApp (.bvar 0)
      [termI, pi (maxSymbol R) (symDollar (maxSymbol R)),
       pi (maxSymbol R) (symDollar (maxSymbol R)),
       pi (maxSymbol R) 0, pi (maxSymbol R) 1]) ^ fvar y =
    multiApp (fvar y)
      [termI, pi (maxSymbol R) (symDollar (maxSymbol R)),
       pi (maxSymbol R) (symDollar (maxSymbol R)),
       pi (maxSymbol R) 0, pi (maxSymbol R) 1] := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  have hpd : (pi (maxSymbol R) (symDollar (maxSymbol R))).LC := pi_lc (by omega)
  have hp0 : (pi (maxSymbol R) 0).LC := pi_lc (by omega)
  have hp1 : (pi (maxSymbol R) 1).LC := pi_lc (by omega)
  simp only [open', openRec_multiApp, openRec_bvar, List.map_cons, List.map_nil, ↓reduceIte,
    open_lc 0 _ _ termI_lc, open_lc 0 _ _ hpd, open_lc 0 _ _ hp0, open_lc 0 _ _ hp1]

/-! ### Typing and Normality of `homF` and `homN` -/

private lemma multiApp_typing_shape {R : SSTS} {Γ : Ctx} {M : LTerm} {rArgs : List LTerm}
    {a0 a1 a2 a3 : LTerm}
    (hM : HasType Γ M (homSigma R)) (hlen : rArgs.length = R.length)
    (hR : ∀ i (hi : i < rArgs.length), HasType Γ rArgs[i] (tyR (kappa (maxSymbol R))))
    (hZ0 : HasType Γ a0 (tyZ0 (kappa (maxSymbol R))))
    (hZ1 : HasType Γ a1 (tyZ1 (kappa (maxSymbol R))))
    (hZStar : HasType Γ a2 (tyZStar (kappa (maxSymbol R))))
    (hP : HasType Γ a3 (tyP (kappa (maxSymbol R)))) :
    HasType Γ (multiApp M (rArgs ++ [a0, a1, a2, a3])) (kappa (maxSymbol R)) := by
  have hlen' : (shapeTypes R.length (kappa (maxSymbol R))).length =
      (rArgs ++ [a0, a1, a2, a3]).length := by simp [hlen]
  refine HasType.multiApp hlen' (by rwa [arrList_shapeTypes]) fun i hi ↦ ?_
  by_cases h1 : i < R.length
  · have hlt_rep : i < (List.replicate R.length (tyR (kappa (maxSymbol R)))).length := by
      simp [h1]
    have hlt_r : i < rArgs.length := hlen.symm ▸ h1
    rw [List.getElem_append_left hlt_r]
    simp only [shapeTypes_eq_append, List.getElem_append_left hlt_rep, List.getElem_replicate]
    exact hR i hlt_r
  · have hcases : i = R.length ∨ i = R.length + 1 ∨ i = R.length + 2 ∨ i = R.length + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlen] at hi
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [List.getElem_append_right (by omega)]
      simp only [shapeTypes_eq_append,
        List.getElem_append_right (by simp : (List.replicate R.length _).length ≤ R.length),
        List.length_replicate, hlen, Nat.sub_self, List.getElem_cons_zero]
      exact hZ0
    · rw [List.getElem_append_right (by omega)]
      simp only [shapeTypes_eq_append,
        List.getElem_append_right (by simp : (List.replicate R.length _).length ≤ R.length + 1),
        List.length_replicate, hlen, Nat.add_sub_cancel_left, List.getElem_cons_succ,
        List.getElem_cons_zero]
      exact hZ1
    · rw [List.getElem_append_right (by omega)]
      simp only [shapeTypes_eq_append,
        List.getElem_append_right (by simp : (List.replicate R.length _).length ≤ R.length + 2),
        List.length_replicate, hlen, Nat.add_sub_cancel_left, List.getElem_cons_succ,
        List.getElem_cons_zero]
      exact hZStar
    · rw [List.getElem_append_right (by omega)]
      simp only [shapeTypes_eq_append,
        List.getElem_append_right (by simp : (List.replicate R.length _).length ≤ R.length + 3),
        List.length_replicate, hlen, Nat.add_sub_cancel_left, List.getElem_cons_succ,
        List.getElem_cons_zero]
      exact hP

/-- Typing of `F_R`: `∅ ⊢ F_R : σ_R → τ_R` (`main.tex` L764). -/
theorem homF_typing (R : SSTS) : HasType [] (homF R) (homSigma R ⤳ homTau R) := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  refine Typing.abs ∅ fun x _ ↦ ?_
  rw [homF_body_open_x R (LC.fvar x)]
  refine Typing.abs {x} fun y hy ↦ ?_
  rw [homF_body_open_xy R (LC.fvar x) y]
  have hxy : y ≠ x := by simpa using hy
  set K := maxSymbol R
  set tyY : STy := (kappa K ⤳ kappa K) ⤳ kappa K ⤳ kappa K ⤳ kappa K ⤳ kappa K ⤳ iota
  set Γ : Ctx := [⟨y, tyY⟩, ⟨x, homSigma R⟩]
  have hwf : Γ✓ := by
    rw [Context.haswellformed_def, List.nodupKeys_cons]
    exact ⟨by simpa using hxy, List.nodupKeys_singleton _⟩
  have hx : HasType Γ (fvar x) (homSigma R) :=
    Typing.var hwf (List.mem_cons_of_mem _ List.mem_cons_self)
  have hy_ty : HasType Γ (fvar y) tyY := Typing.var hwf List.mem_cons_self
  have harg0 :
      HasType Γ (Term.abs (multiApp (fvar x) (sfArgsBound R.length))) (kappa K ⤳ kappa K) := by
    refine Typing.abs {x, y} fun u hu ↦ ?_
    have hux : u ≠ x := fun h ↦ hu (by simp [h])
    have huy : u ≠ y := fun h ↦ hu (by simp [h])
    have hwfU : (⟨u, kappa K⟩ :: Γ)✓ := by
      rw [Context.haswellformed_def, List.nodupKeys_cons]
      exact ⟨by simp [Γ, huy, hux], hwf⟩
    have hxU : HasType (⟨u, kappa K⟩ :: Γ) (fvar x) (homSigma R) :=
      Typing.var hwfU (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have huU : HasType (⟨u, kappa K⟩ :: Γ) (fvar u) (kappa K) :=
      Typing.var hwfU List.mem_cons_self
    simp only [open', openRec_multiApp, openRec_fvar, sfArgs_with_var R.length u]
    refine multiApp_typing_shape hxU (by simp) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [List.getElem_replicate]
      exact termI_typing hwfU (kappa K ⤳ kappa K)
    · refine Typing.abs {u, y, x} fun h hh ↦ ?_
      have hwfH : (⟨h, kappa K ⤳ kappa K⟩ :: ⟨u, kappa K⟩ :: Γ)✓ := by
        rw [Context.haswellformed_def, List.nodupKeys_cons]
        refine ⟨?_, hwfU⟩
        simp only [Γ, List.keys_cons, List.keys_nil, List.mem_cons, List.not_mem_nil, or_false]
        intro hc; exact hh (by simp [hc])
      simpa [open', open_lc 0 _ _ termI_lc] using termI_typing hwfH (kappa K)
    · exact huU
    · refine Typing.abs {u, y, x} fun h hh ↦ ?_
      have hwfH : (⟨h, kappa K ⤳ kappa K⟩ :: ⟨u, kappa K⟩ :: Γ)✓ := by
        rw [Context.haswellformed_def, List.nodupKeys_cons]
        refine ⟨?_, hwfU⟩
        simp only [Γ, List.keys_cons, List.keys_nil, List.mem_cons, List.not_mem_nil, or_false]
        intro hc; exact hh (by simp [hc])
      simp only [open', openRec_abs, openRec_app, openRec_bvar, Nat.reduceEqDiff, ↓reduceIte,
        open_lc 1 _ _ termI_lc]
      refine Typing.abs {h, u, y, x} fun g hg ↦ ?_
      have hwfG : (⟨g, (kappa K ⤳ kappa K) ⤳ kappa K⟩ ::
          ⟨h, kappa K ⤳ kappa K⟩ :: ⟨u, kappa K⟩ :: Γ)✓ := by
        rw [Context.haswellformed_def, List.nodupKeys_cons]
        refine ⟨?_, hwfH⟩
        simp only [Γ, List.keys_cons, List.keys_nil, List.mem_cons, List.not_mem_nil, or_false]
        intro hc; exact hg (by simp [hc])
      simp only [open', openRec_app, openRec_bvar, ↓reduceIte, open_lc 0 _ _ termI_lc]
      exact Typing.app (Typing.var hwfG List.mem_cons_self) (termI_typing hwfG (kappa K))
    · exact termI_typing hwfU (kappa K)
  have hs := sym_order K
  have harg1 : HasType Γ (multiApp (fvar x) (shArgs K R.length)) (kappa K) := by
    rw [shArgs_eq_append]
    refine multiApp_typing_shape hx (by simp) ?_ (termH0_typing hK1 hwf)
      (pi_typing (by omega) hwf) (termHStar_typing hwf) (delta_typing (by omega) hwf)
    intro i hi
    simp only [List.getElem_replicate]
    exact termHR_typing hK1 hwf
  have hargG : ∀ c < K + 5, HasType Γ (multiApp (fvar x) (sgArgs R K (delta K c))) (kappa K) := by
    intro c hc
    rw [sgArgs_eq_append]
    refine multiApp_typing_shape hx (by simp) ?_ (termG0_typing hK1 hwf)
      (pi_typing (by omega) hwf) (termGStar_typing hK1 hwf) (delta_typing hc hwf)
    intro i hi
    simp only [List.getElem_map]
    have hiR : i < R.length := by simpa only [List.length_map] using hi
    have hbd := rule_le_maxSymbol (List.getElem_mem hiR)
    exact termGR_typing hbd.1 hbd.2.1 hwf
  exact Typing.app (Typing.app (Typing.app (Typing.app (Typing.app hy_ty harg0) harg1)
    (hargG (symBullet K) (by omega)))
    (hargG 1 (by omega)))
    (hargG 0 (by omega))

/-- Typing of `N_R`: `∅ ⊢ N_R : τ_R` (`main.tex` L765). -/
theorem homN_typing (R : SSTS) : HasType [] (homN R) (homTau R) := by
  set K := maxSymbol R
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  refine Typing.abs ∅ fun y _ ↦ ?_
  rw [homN_body_open R y]
  set tyY : STy := (kappa K ⤳ kappa K) ⤳ kappa K ⤳ kappa K ⤳ kappa K ⤳ kappa K ⤳ iota
  have hwf : ([⟨y, tyY⟩] : Ctx)✓ := List.nodupKeys_singleton _
  exact Typing.app (Typing.app (Typing.app (Typing.app (Typing.app
    (Typing.var hwf List.mem_cons_self)
    (termI_typing hwf (kappa K)))
    (pi_typing (by omega) hwf))
    (pi_typing (by omega) hwf))
    (pi_typing (by omega) hwf))
    (pi_typing (by omega) hwf)

/-- The well-typed higher-order `β`-matching instance associated to an SSTS `R`
(`main.tex` L752–766). -/
@[expose] def homInstance (R : SSTS) : HOMInstance where
  σ := homSigma R
  τ := homTau R
  F := homF R
  N := homN R
  hF := homF_typing R
  hN := homN_typing R

private lemma isNormal_termI : IsNormal termI := by
  rintro ⟨N, hs⟩
  cases hs with
  | base hb => cases hb
  | abs L hL =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
    have hstep := hL x hx
    simp only [open', openRec_bvar, ↓reduceIte] at hstep
    cases hstep with | base hb => cases hb

private lemma isNormal_multiApp_fvar {y : ℕ} {args : List LTerm} (hargs : ∀ t ∈ args, IsNormal t) :
    IsNormal (multiApp (fvar y) args) := by
  rintro ⟨N, hs⟩
  obtain ⟨_, _, ⟨i, hi, hstep, _⟩, _⟩ := betaStep_neutral_multiApp_inv hs
  exact hargs args[i] (List.getElem_mem hi) ⟨_, hstep⟩

private lemma homN_normal (R : SSTS) : IsNormal (homN R) := by
  rintro ⟨T, hs⟩
  cases hs with
  | base hb => cases hb
  | abs L hL =>
    obtain ⟨y, hy⟩ := HasFresh.fresh_exists L
    have hstep := hL y hy
    rw [homN_body_open R y] at hstep
    refine isNormal_multiApp_fvar (y := y) (args := [termI, pi (maxSymbol R)
      (symDollar (maxSymbol R)), pi (maxSymbol R) (symDollar (maxSymbol R)),
      pi (maxSymbol R) 0, pi (maxSymbol R) 1]) ?_ ⟨_, hstep⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact isNormal_termI
    · exact pi_normal (maxSymbol R) (symDollar (maxSymbol R))
    · exact pi_normal (maxSymbol R) (symDollar (maxSymbol R))
    · exact pi_normal (maxSymbol R) 0
    · exact pi_normal (maxSymbol R) 1

/-! ### Correctness of the Reduction (`SSTS01 R ↔ HOMbeta (homInstance R)`) -/

private lemma multiApp_fvar_five_inj {y : ℕ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : LTerm}
    (h : multiApp (fvar y) [a0, a1, a2, a3, a4] = multiApp (fvar y) [b0, b1, b2, b3, b4]) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  simp only [multiApp] at h
  injection h with h4 ha4
  injection h4 with h3 ha3
  injection h3 with h2 ha2
  injection h2 with h1 ha1
  injection h1 with _ ha0
  exact ⟨ha0, ha1, ha2, ha3, ha4⟩

/-- Soundness and completeness of the reduction from `SSTS01` to `HOMbeta` (`thm:ssts_to_hom`). -/
theorem ssts01_iff_hombeta (R : SSTS) : SSTS01 R ↔ HOMbeta (homInstance R) := by
  set K := maxSymbol R
  set L := R.length
  have hK1 : 1 ≤ K := maxSymbol_pos R
  have hK1' : 1 ≤ maxSymbol R := hK1
  have hs := sym_order K
  have hs' := sym_order (maxSymbol R)
  rw [ssts01_iff_constraints (K := K) le_rfl]
  constructor
  · rintro ⟨M, _, hM_ty, hSF, hSH, hSGb, hSG1, hSG0⟩
    refine ⟨M, hM_ty, ?_⟩
    have hM_lc : M.LC := hM_ty.lc
    have hM_fv : M.fv = ∅ := hM_ty.fv_empty
    have hhead : BetaStep (.app (homF R) M)
        (Term.abs (multiApp (.bvar 0)
          [Term.abs (multiApp M (sfArgsBound L)),
           multiApp M (shArgs K L),
           multiApp M (sgArgs R K (delta K (symBullet K))),
           multiApp M (sgArgs R K (delta K 1)),
           multiApp M (sgArgs R K (delta K 0))])) := by
      have h := Xi.base (Beta.beta (homF_typing R).lc hM_lc)
      rwa [homF_body_open_x R hM_lc] at h
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hhead) ?_
    refine betaEq_abs ∅ fun y _ ↦ ?_
    rw [homF_body_open_xy R hM_lc y, homN_body_open R y]
    have h0 : BetaEq (Term.abs (multiApp M (sfArgsBound L))) termI := by
      refine betaEq_abs ∅ fun u _ ↦ ?_
      simp only [open', openRec_multiApp, openRec_bvar, ↓reduceIte, open_lc 0 _ M hM_lc,
        sfArgs_with_var L u]
      have hsub := betaEq_subst_l varU hSF (LC.fvar u)
      rw [subst_multiApp, subst_fresh varU M (fvar u) (by simp [hM_fv])] at hsub
      have hsf_map : (sfArgs L).map (fun t ↦ t[varU := fvar u]) =
          List.replicate L termI ++
            [Term.abs termI, fvar u, Term.abs (Term.abs (.app (.bvar 0) termI)), termI] := by
        have hI : termI[varU := fvar u] = termI :=
          subst_fresh varU termI (fvar u) (by simp [termI_fv])
        have h1 : (Term.abs termI)[varU := fvar u] = Term.abs termI :=
          subst_fresh varU _ (fvar u) (by simp [termI_fv, fv])
        have h2 : (Term.abs (Term.abs (.app (.bvar 0) termI)))[varU := fvar u] =
            Term.abs (Term.abs (.app (.bvar 0) termI)) :=
          subst_fresh varU _ (fvar u) (by simp [termI_fv, fv])
        rw [sfArgs_eq_append]
        simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
          hI, h1, h2, subst_fvar, ↓reduceIte]
      rw [hsf_map] at hsub
      simpa [subst_fvar] using hsub
    have hlc0 : (Term.abs (multiApp M (sfArgsBound L))).LC := by
      refine LC.abs ∅ _ fun u _ ↦ ?_
      simp only [open', openRec_multiApp, open_lc 0 _ M hM_lc, sfArgs_with_var L u]
      refine lc_multiApp hM_lc fun t ht ↦ ?_
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
      · exact termI_lc
      · exact LC.abs ∅ _ fun _ _ ↦ termI_lc
      · exact LC.fvar u
      · exact LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ by
          simpa [open', openRec_app, openRec_bvar, open_lc 1 _ _ termI_lc,
            open_lc 0 _ _ termI_lc] using LC.app (LC.fvar g) termI_lc
      · exact termI_lc
    have hlc1 : (multiApp M (shArgs K L)).LC := lc_multiApp hM_lc (shArgs_lc hK1)
    have hlc2 : (multiApp M (sgArgs R K (delta K (symBullet K)))).LC :=
      lc_multiApp hM_lc (sgArgs_lc le_rfl (delta_lc (by omega)))
    have hlc3 : (multiApp M (sgArgs R K (delta K 1))).LC :=
      lc_multiApp hM_lc (sgArgs_lc le_rfl (delta_lc (by omega)))
    have hlc4 : (multiApp M (sgArgs R K (delta K 0))).LC :=
      lc_multiApp hM_lc (sgArgs_lc le_rfl (delta_lc (by omega)))
    simp only [multiApp]
    exact betaEq_app
      (LC.app (LC.app (LC.app (LC.app (LC.fvar y) hlc0) hlc1) hlc2) hlc3)
      (pi_lc (by omega))
      (betaEq_app
        (LC.app (LC.app (LC.app (LC.fvar y) hlc0) hlc1) hlc2)
        (pi_lc (by omega))
        (betaEq_app
          (LC.app (LC.app (LC.fvar y) hlc0) hlc1)
          (pi_lc (by omega))
          (betaEq_app
            (LC.app (LC.fvar y) hlc0)
            (pi_lc (by omega))
            (betaEq_app (LC.fvar y) termI_lc (Relation.EqvGen.refl _) h0)
            hSH)
          hSGb)
        hSG1)
      hSG0
  · rintro ⟨M, hM_ty, hEq⟩
    obtain ⟨M', hM_steps, hM'_norm, hM'_ty⟩ := hM_ty.exists_normal
    have hM'_lc : M'.LC := hM'_ty.lc
    have hEq' : BetaEq (.app (homF R) M') (homN R) :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _
          (betaEq_app_r (homF_typing R).lc (betaSteps_to_betaEq hM_steps)))
        hEq
    have hhead : BetaStep (.app (homF R) M')
        (Term.abs (multiApp (.bvar 0)
          [Term.abs (multiApp M' (sfArgsBound L)),
           multiApp M' (shArgs K L),
           multiApp M' (sgArgs R K (delta K (symBullet K))),
           multiApp M' (sgArgs R K (delta K 1)),
           multiApp M' (sgArgs R K (delta K 0))])) := by
      have h := Xi.base (Beta.beta (homF_typing R).lc hM'_lc)
      rwa [homF_body_open_x R hM'_lc] at h
    have hEqBody : BetaEq
        (Term.abs (multiApp (.bvar 0)
          [Term.abs (multiApp M' (sfArgsBound L)),
           multiApp M' (shArgs K L),
           multiApp M' (sgArgs R K (delta K (symBullet K))),
           multiApp M' (sgArgs R K (delta K 1)),
           multiApp M' (sgArgs R K (delta K 0))]))
        (homN R) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hhead)) hEq'
    have hSteps : BetaSteps
        (Term.abs (multiApp (.bvar 0)
          [Term.abs (multiApp M' (sfArgsBound L)),
           multiApp M' (shArgs K L),
           multiApp M' (sgArgs R K (delta K (symBullet K))),
           multiApp M' (sgArgs R K (delta K 1)),
           multiApp M' (sgArgs R K (delta K 0))]))
        (homN R) :=
      betaEq_normal_to_steps (homN_normal R) hEqBody
    have hStepsY := betaSteps_abs_inv hSteps 0
    rw [homF_body_open_xy R hM'_lc 0, homN_body_open R 0] at hStepsY
    obtain ⟨args', hlen', hcomp, hEqArgs⟩ := betaSteps_neutral_multiApp_inv hStepsY
    cases args' with
    | nil => simp at hlen'
    | cons b0 t1 => cases t1 with
      | nil => simp at hlen'
      | cons b1 t2 => cases t2 with
        | nil => simp at hlen'
        | cons b2 t3 => cases t3 with
          | nil => simp at hlen'
          | cons b3 t4 => cases t4 with
            | nil => simp at hlen'
            | cons b4 t5 => cases t5 with
              | cons _ _ => simp at hlen'
              | nil =>
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := multiApp_fvar_five_inj hEqArgs.symm
                have hSF_abs : BetaSteps (Term.abs (multiApp M' (sfArgsBound L))) termI :=
                  hcomp 0 (by simp)
                have hSF_u := betaSteps_abs_inv hSF_abs varU
                simp only [open', openRec_multiApp, openRec_bvar, ↓reduceIte,
                  open_lc 0 _ M' hM'_lc, sfArgs_with_var L varU] at hSF_u
                exact ⟨M', hM'_norm, hM'_ty,
                  betaSteps_to_betaEq hSF_u,
                  betaSteps_to_betaEq (hcomp 1 (by simp)),
                  betaSteps_to_betaEq (hcomp 2 (by simp)),
                  betaSteps_to_betaEq (hcomp 3 (by simp)),
                  betaSteps_to_betaEq (hcomp 4 (by simp))⟩

/-! ### Primitive Recursiveness of `homInstance` -/

private lemma primrec_list_range : Primrec List.range := by
  have hrec : Primrec (fun n : ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) [] (fun k ih ↦ ih ++ [k]) n) :=
    Primrec.nat_rec' Primrec.id (.const [])
      (Primrec.to₂ (Primrec.list_append.comp (Primrec.snd.comp .snd)
        (Primrec.list_cons.comp (Primrec.fst.comp .snd) (.const []))))
  exact hrec.of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [List.range_succ, ← ih]

private lemma primrec_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fx : α → β} (hn : Primrec fn) (hx : Primrec fx) :
    Primrec fun a ↦ List.replicate (fn a) (fx a) := by
  have hrec : Primrec (fun a ↦
      Nat.rec (motive := fun _ ↦ List β) [] (fun _ ih ↦ fx a :: ih) (fn a)) :=
    Primrec.nat_rec' hn (.const [])
      (Primrec.to₂ (Primrec.list_cons.comp (hx.comp .fst) (Primrec.snd.comp .snd)))
  exact hrec.of_eq fun a ↦ by
    induction fn a with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]

private lemma primrec_encodeTy_arrow {α : Type*} [Primcodable α] {f g : α → STy}
    (hf : Primrec fun a ↦ encodeTy (f a)) (hg : Primrec fun a ↦ encodeTy (g a)) :
    Primrec fun a ↦ encodeTy (f a ⤳ g a) :=
  (Primrec.succ.comp (Primrec₂.natPair.comp hf hg)).of_eq fun _ ↦ rfl

private lemma primrec_encodeTerm_bvar {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a ↦ encodeTerm (.bvar (f a)) :=
  (Primrec₂.natPair.comp (.const 0) hf).of_eq fun _ ↦ rfl

private lemma primrec_encodeTerm_abs {α : Type*} [Primcodable α] {f : α → LTerm}
    (hf : Primrec fun a ↦ encodeTerm (f a)) :
    Primrec fun a ↦ encodeTerm (Term.abs (f a)) :=
  (Primrec₂.natPair.comp (.const 2) hf).of_eq fun _ ↦ rfl

private lemma primrec_encodeTerm_app {α : Type*} [Primcodable α] {f g : α → LTerm}
    (hf : Primrec fun a ↦ encodeTerm (f a)) (hg : Primrec fun a ↦ encodeTerm (g a)) :
    Primrec fun a ↦ encodeTerm (Term.app (f a) (g a)) :=
  (Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp hf hg)).of_eq fun _ ↦ rfl

private lemma primrec_encodeTy_kappa {α : Type*} [Primcodable α] {fK : α → ℕ} (hK : Primrec fK) :
    Primrec fun a ↦ encodeTy (kappa (fK a)) :=
  primrec_encodeTy_arrN (Primrec.nat_add.comp hK (.const 5)) (.const (encodeTy iota))
    (.const (encodeTy iota))

private lemma primrec_encodeTerm_pi {α : Type*} [Primcodable α] {fK fi : α → ℕ}
    (hK : Primrec fK) (hi : Primrec fi) :
    Primrec fun a ↦ encodeTerm (pi (fK a) (fi a)) :=
  primrec_encodeTerm_absN (Primrec.nat_add.comp hK (.const 5))
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) hi))

private lemma encodeTerm_caseTerm_eq (K : ℕ) (bs : List (ℕ × LTerm)) (d : LTerm) :
    ((List.range (K + 5)).map fun k ↦ (bs.lookup k).getD d).map encodeTerm =
      (List.range (K + 5)).map fun k ↦
        (bs.map fun p ↦ (p.1, encodeTerm p.2)).reverse.foldl
          (fun acc p ↦ if k = p.1 then p.2 else acc) (encodeTerm d) := by
  rw [List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply]
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    rcases p with ⟨a, v⟩
    simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.lookup_cons]
    by_cases hka : k = a
    · subst hka; simp
    · have hbeq : (k == a) = false := beq_false_of_ne hka
      simp only [hbeq, hka, ↓reduceIte]; exact ih

private lemma primrec_encodeTerm_caseTerm {α : Type*} [Primcodable α]
    {fK : α → ℕ} {fx fd : α → LTerm} {fBs : α → List (ℕ × LTerm)}
    (hK : Primrec fK) (hx : Primrec fun a ↦ encodeTerm (fx a))
    (hd : Primrec fun a ↦ encodeTerm (fd a))
    (hBs : Primrec fun a ↦ (fBs a).map fun p ↦ (p.1, encodeTerm p.2)) :
    Primrec fun a ↦ encodeTerm (caseTerm (fK a) (fx a) (fBs a) (fd a)) := by
  refine primrec_encodeTerm_multiApp hx ?_
  have hrev : Primrec fun a ↦ ((fBs a).map fun p ↦ (p.1, encodeTerm p.2)).reverse :=
    Primrec.list_reverse.comp hBs
  have hfold : Primrec fun p : α × ℕ ↦
      ((fBs p.1).map fun q ↦ (q.1, encodeTerm q.2)).reverse.foldl
        (fun acc q ↦ if p.2 = q.1 then q.2 else acc) (encodeTerm (fd p.1)) :=
    Primrec.list_foldl (hrev.comp .fst) (hd.comp .fst)
      (Primrec.to₂ (Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp .fst) (Primrec.fst.comp (Primrec.snd.comp .snd)))
        (Primrec.snd.comp (Primrec.snd.comp .snd))
        (Primrec.fst.comp .snd)))
  have hmap := Primrec.list_map
    (primrec_list_range.comp (Primrec.nat_add.comp hK (.const 5)))
    (Primrec.to₂ hfold)
  exact hmap.of_eq fun a ↦ (encodeTerm_caseTerm_eq (fK a) (fBs a) (fd a)).symm

private lemma primrec_encodeTerm_delta {α : Type*} [Primcodable α] {fK fi : α → ℕ}
    (hK : Primrec fK) (hi : Primrec fi) :
    Primrec fun a ↦ encodeTerm (delta (fK a) (fi a)) := by
  refine primrec_encodeTerm_absN (Primrec.nat_add.comp hK (.const 6)) ?_
  refine primrec_encodeTerm_caseTerm hK
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
    (primrec_encodeTerm_bvar (.const 0)) ?_
  have hpair : Primrec fun a ↦
      (symTop (fK a), encodeTerm (.bvar (fK a + 4 - fi a))) :=
    (Primrec.nat_add.comp hK (.const 3)).pair
      (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) hi))
  exact (Primrec.list_cons.comp hpair (.const [])).of_eq fun _ ↦ rfl

private lemma primrec_encodeTerm_caseTop {α : Type*} [Primcodable α] {fK : α → ℕ}
    {fBs : α → List (ℕ × LTerm)} (hK : Primrec fK)
    (hBs : Primrec fun a ↦ (fBs a).map fun p ↦ (p.1, encodeTerm p.2)) :
    Primrec fun a ↦ encodeTerm (absN (fK a + 7)
      (caseTerm (fK a) (.app (.bvar (fK a + 6)) (pi (fK a) (symTop (fK a))))
        (fBs a) (.bvar 0))) :=
  primrec_encodeTerm_absN (Primrec.nat_add.comp hK (.const 7))
    (primrec_encodeTerm_caseTerm hK
      (primrec_encodeTerm_app (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 6)))
        (primrec_encodeTerm_pi hK (Primrec.nat_add.comp hK (.const 3))))
      (primrec_encodeTerm_bvar (.const 0)) hBs)

private lemma primrec_encodeTerm_case1 {α : Type*} [Primcodable α] {fK fk : α → ℕ}
    {fx fv : α → LTerm} (hK : Primrec fK) (hx : Primrec fun a ↦ encodeTerm (fx a))
    (hk : Primrec fk) (hv : Primrec fun a ↦ encodeTerm (fv a)) :
    Primrec fun a ↦ encodeTerm (caseTerm (fK a) (fx a) [(fk a, fv a)] (.bvar 0)) :=
  primrec_encodeTerm_caseTerm hK hx (primrec_encodeTerm_bvar (.const 0))
    ((Primrec.list_cons.comp (hk.pair hv) (.const [])).of_eq fun _ ↦ rfl)

private lemma primrec_encodeTerm_termHR {α : Type*} [Primcodable α] {fK : α → ℕ}
    (hK : Primrec fK) :
    Primrec fun a ↦ encodeTerm (termHR (fK a)) := by
  have hinner := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) (.const 1)
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) (.const 1)))
  exact primrec_encodeTerm_caseTop hK
    ((Primrec.list_cons.comp ((Primrec.nat_add.comp hK (.const 2)).pair hinner)
      (.const [])).of_eq fun _ ↦ rfl)

private lemma primrec_encodeTerm_termH0 {α : Type*} [Primcodable α] {fK : α → ℕ}
    (hK : Primrec fK) :
    Primrec fun a ↦ encodeTerm (termH0 (fK a)) :=
  primrec_encodeTerm_absN (Primrec.nat_add.comp hK (.const 7))
    (primrec_encodeTerm_case1 hK
      (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) (.const 1)
      (primrec_encodeTerm_bvar (Primrec.nat_sub.comp
        (Primrec.nat_add.comp hK (.const 4)) (Primrec.nat_add.comp hK (.const 1)))))

private lemma primrec_encodeTerm_termHStar {α : Type*} [Primcodable α] {fK : α → ℕ}
    (hK : Primrec fK) :
    Primrec fun a ↦ encodeTerm (termHStar (fK a)) :=
  primrec_encodeTerm_absN (Primrec.nat_add.comp hK (.const 7))
    (primrec_encodeTerm_case1 hK
      (primrec_encodeTerm_app (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
        (primrec_encodeTerm_delta hK (Primrec.nat_add.comp hK (.const 2))))
      (Primrec.nat_add.comp hK (.const 1))
      (primrec_encodeTerm_bvar (Primrec.nat_sub.comp
        (Primrec.nat_add.comp hK (.const 4)) (Primrec.nat_add.comp hK (.const 1)))))

private lemma primrec_encodeTerm_termGR {α : Type*} [Primcodable α]
    {fK : α → ℕ} {fr : α → SSTSRule} (hK : Primrec fK) (hr : Primrec fr) :
    Primrec fun a ↦ encodeTerm (termGR (fK a) (fr a)) := by
  have ha : Primrec fun a ↦ (fr a).a := primrec_sstsRule_a.comp hr
  have hb : Primrec fun a ↦ (fr a).b := primrec_sstsRule_b.comp hr
  have hc : Primrec fun a ↦ (fr a).c := primrec_sstsRule_c.comp hr
  have hd : Primrec fun a ↦ (fr a).d := primrec_sstsRule_d.comp hr
  have hbrB : Primrec fun a ↦
      encodeTerm (multiApp (.bvar (fK a + 5))
        ((List.range (fK a + 5)).map fun k ↦ .bvar (fK a + 4 - k))) := by
    refine primrec_encodeTerm_multiApp
      (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) ?_
    have hm := Primrec.list_map (primrec_list_range.comp (Primrec.nat_add.comp hK (.const 5)))
      (Primrec.to₂ (primrec_encodeTerm_bvar
        (Primrec.nat_sub.comp (Primrec.nat_add.comp (hK.comp .fst) (.const 4)) .snd)))
    exact hm.of_eq fun a ↦ by rw [List.map_map]; rfl
  have hbr0 := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) hd
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) hb))
  have hbr1 := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) hc
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) ha))
  exact primrec_encodeTerm_caseTop hK
    ((Primrec.list_cons.comp ((Primrec.nat_add.comp hK (.const 2)).pair hbrB)
      (Primrec.list_cons.comp ((Primrec.const 0).pair hbr0)
        (Primrec.list_cons.comp ((Primrec.const 1).pair hbr1) (.const [])))).of_eq fun _ ↦ rfl)

private lemma primrec_encodeTerm_termG0 {α : Type*} [Primcodable α] {fK : α → ℕ}
    (hK : Primrec fK) :
    Primrec fun a ↦ encodeTerm (termG0 (fK a)) := by
  have hbrB : Primrec fun a ↦
      encodeTerm (caseTerm (fK a) (.bvar (fK a + 5))
        [(0, .bvar (fK a + 4)), (1, .bvar (fK a + 4 - symDollar (fK a)))] (.bvar 0)) := by
    refine primrec_encodeTerm_caseTerm hK
      (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
      (primrec_encodeTerm_bvar (.const 0)) ?_
    exact (Primrec.list_cons.comp
      ((Primrec.const 0).pair (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 4))))
      (Primrec.list_cons.comp
        ((Primrec.const 1).pair (primrec_encodeTerm_bvar (Primrec.nat_sub.comp
          (Primrec.nat_add.comp hK (.const 4)) (Primrec.nat_add.comp hK (.const 1)))))
        (.const []))).of_eq fun _ ↦ rfl
  have hbr0 := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) (.const 0)
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) (.const 1)))
  have hbr1 := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5))) (.const 0)
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 4)))
  exact primrec_encodeTerm_caseTop hK
    ((Primrec.list_cons.comp ((Primrec.nat_add.comp hK (.const 2)).pair hbrB)
      (Primrec.list_cons.comp ((Primrec.const 0).pair hbr0)
        (Primrec.list_cons.comp ((Primrec.const 1).pair hbr1) (.const [])))).of_eq fun _ ↦ rfl)

private lemma primrec_encodeTerm_termGStar {α : Type*} [Primcodable α] {fK : α → ℕ}
    (hK : Primrec fK) :
    Primrec fun a ↦ encodeTerm (termGStar (fK a)) := by
  have hbrBd := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_app (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
      (primrec_encodeTerm_delta hK (.const 0)))
    (.const 1)
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp
      (Primrec.nat_add.comp hK (.const 4)) (Primrec.nat_add.comp hK (.const 1))))
  have hbrB : Primrec fun a ↦
      encodeTerm (caseTerm (fK a) (.app (.bvar (fK a + 5)) (delta (fK a) (symBullet (fK a))))
        [(0, .bvar (fK a + 4)),
         (symDollar (fK a), caseTerm (fK a) (.app (.bvar (fK a + 5)) (delta (fK a) 0))
           [(1, .bvar (fK a + 4 - symDollar (fK a)))] (.bvar 0))]
        (.bvar 0)) := by
    refine primrec_encodeTerm_caseTerm hK
      (primrec_encodeTerm_app (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
        (primrec_encodeTerm_delta hK (Primrec.nat_add.comp hK (.const 2))))
      (primrec_encodeTerm_bvar (.const 0)) ?_
    exact (Primrec.list_cons.comp
      ((Primrec.const 0).pair (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 4))))
      (Primrec.list_cons.comp ((Primrec.nat_add.comp hK (.const 1)).pair hbrBd)
        (.const []))).of_eq fun _ ↦ rfl
  have hbr0 := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_app (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
      (primrec_encodeTerm_delta hK (.const 1)))
    (.const 0)
    (primrec_encodeTerm_bvar (Primrec.nat_sub.comp (Primrec.nat_add.comp hK (.const 4)) (.const 1)))
  have hbr1 := primrec_encodeTerm_case1 hK
    (primrec_encodeTerm_app (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 5)))
      (primrec_encodeTerm_delta hK (Primrec.nat_add.comp hK (.const 2))))
    (.const 0)
    (primrec_encodeTerm_bvar (Primrec.nat_add.comp hK (.const 4)))
  exact primrec_encodeTerm_caseTop hK
    ((Primrec.list_cons.comp ((Primrec.nat_add.comp hK (.const 2)).pair hbrB)
      (Primrec.list_cons.comp ((Primrec.const 0).pair hbr0)
        (Primrec.list_cons.comp ((Primrec.const 1).pair hbr1) (.const [])))).of_eq fun _ ↦ rfl)

/-- The reduction `homInstance : SSTS → HOMInstance` is primitive recursive. -/
theorem primrec_homInstance : Primrec homInstance := by
  rw [primrec_homInstance_iff]
  have hK : Primrec maxSymbol := primrec_maxSymbol
  have hL : Primrec (List.length (α := SSTSRule)) := Primrec.list_length
  have hκ : Primrec fun R : SSTS ↦ encodeTy (kappa (maxSymbol R)) := primrec_encodeTy_kappa hK
  have hκ2 : Primrec fun R : SSTS ↦ encodeTy (kappa (maxSymbol R) ⤳ kappa (maxSymbol R)) :=
    primrec_encodeTy_arrow hκ hκ
  have hσ : Primrec fun R : SSTS ↦ encodeTy (homSigma R) := by
    have htyR : Primrec fun R : SSTS ↦ encodeTy (tyR (kappa (maxSymbol R))) :=
      primrec_encodeTy_arrow hκ2 hκ2
    have htail : Primrec fun R : SSTS ↦
        encodeTy (tyZ0 (kappa (maxSymbol R)) ⤳ tyZ1 (kappa (maxSymbol R)) ⤳
          tyZStar (kappa (maxSymbol R)) ⤳ tyP (kappa (maxSymbol R)) ⤳ kappa (maxSymbol R)) :=
      primrec_encodeTy_arrow (primrec_encodeTy_arrow hκ2 hκ2)
        (primrec_encodeTy_arrow hκ
          (primrec_encodeTy_arrow
            (primrec_encodeTy_arrow hκ2
              (primrec_encodeTy_arrow (primrec_encodeTy_arrow hκ2 hκ) hκ))
            (primrec_encodeTy_arrow hκ2 hκ)))
    exact (primrec_encodeTy_arrN hL htyR htail).of_eq fun _ ↦ rfl
  have hτ : Primrec fun R : SSTS ↦ encodeTy (homTau R) :=
    primrec_encodeTy_arrow
      (primrec_encodeTy_arrow hκ2
        (primrec_encodeTy_arrow hκ
          (primrec_encodeTy_arrow hκ
            (primrec_encodeTy_arrow hκ
              (primrec_encodeTy_arrow hκ (.const (encodeTy iota)))))))
      (.const (encodeTy iota))
  have hF : Primrec fun R : SSTS ↦ encodeTerm (homF R) := by
    have hsf : Primrec fun R : SSTS ↦ (sfArgsBound R.length).map encodeTerm := by
      have hrep := primrec_list_replicate hL (.const (encodeTerm termI))
      let htail : List ℕ :=
        [Term.abs termI, .bvar 0, Term.abs (Term.abs (.app (.bvar 0) termI)), termI].map encodeTerm
      exact (Primrec.list_append.comp hrep (.const htail)).of_eq fun R ↦ by
        simp [sfArgsBound, htail]
    have hsh : Primrec fun R : SSTS ↦ (shArgs (maxSymbol R) R.length).map encodeTerm := by
      have hrep := primrec_list_replicate hL (primrec_encodeTerm_termHR hK)
      have htail : Primrec fun R : SSTS ↦
          [encodeTerm (termH0 (maxSymbol R)), encodeTerm (pi (maxSymbol R) 1),
           encodeTerm (termHStar (maxSymbol R)),
           encodeTerm (delta (maxSymbol R) (symBullet (maxSymbol R)))] :=
        Primrec.list_cons.comp (primrec_encodeTerm_termH0 hK)
          (Primrec.list_cons.comp (primrec_encodeTerm_pi hK (.const 1))
            (Primrec.list_cons.comp (primrec_encodeTerm_termHStar hK)
              (Primrec.list_cons.comp
                (primrec_encodeTerm_delta hK (Primrec.nat_add.comp hK (.const 2)))
                (.const []))))
      exact (Primrec.list_append.comp hrep htail).of_eq fun R ↦ by rw [shArgs_eq_append]; simp
    have hsg : ∀ {fc : SSTS → ℕ}, Primrec fc →
        Primrec fun R : SSTS ↦
          (sgArgs R (maxSymbol R) (delta (maxSymbol R) (fc R))).map encodeTerm := by
      intro fc hfc
      have hmapR : Primrec fun R : SSTS ↦ (R.map (termGR (maxSymbol R))).map encodeTerm := by
        have hm := Primrec.list_map Primrec.id
          (Primrec.to₂ (primrec_encodeTerm_termGR (hK.comp .fst) .snd))
        exact hm.of_eq fun R ↦ by rw [List.map_map]; rfl
      have htail : Primrec fun R : SSTS ↦
          [encodeTerm (termG0 (maxSymbol R)), encodeTerm (pi (maxSymbol R) 1),
           encodeTerm (termGStar (maxSymbol R)),
           encodeTerm (delta (maxSymbol R) (fc R))] :=
        Primrec.list_cons.comp (primrec_encodeTerm_termG0 hK)
          (Primrec.list_cons.comp (primrec_encodeTerm_pi hK (.const 1))
            (Primrec.list_cons.comp (primrec_encodeTerm_termGStar hK)
              (Primrec.list_cons.comp (primrec_encodeTerm_delta hK hfc) (.const []))))
      exact (Primrec.list_append.comp hmapR htail).of_eq fun R ↦ by rw [sgArgs_eq_append]; simp
    have h0 := primrec_encodeTerm_abs (primrec_encodeTerm_multiApp
      (primrec_encodeTerm_bvar (.const 2)) hsf)
    have h1 := primrec_encodeTerm_multiApp (primrec_encodeTerm_bvar (.const 1)) hsh
    have h2 := primrec_encodeTerm_multiApp (primrec_encodeTerm_bvar (.const 1))
      (hsg (Primrec.nat_add.comp hK (.const 2)))
    have h3 := primrec_encodeTerm_multiApp (primrec_encodeTerm_bvar (.const 1)) (hsg (.const 1))
    have h4 := primrec_encodeTerm_multiApp (primrec_encodeTerm_bvar (.const 1)) (hsg (.const 0))
    have hlist : Primrec fun R : SSTS ↦
        [Term.abs (multiApp (.bvar 2) (sfArgsBound R.length)),
         multiApp (.bvar 1) (shArgs (maxSymbol R) R.length),
         multiApp (.bvar 1)
           (sgArgs R (maxSymbol R) (delta (maxSymbol R) (symBullet (maxSymbol R)))),
         multiApp (.bvar 1) (sgArgs R (maxSymbol R) (delta (maxSymbol R) 1)),
         multiApp (.bvar 1) (sgArgs R (maxSymbol R) (delta (maxSymbol R) 0))].map encodeTerm :=
      (Primrec.list_cons.comp h0
        (Primrec.list_cons.comp h1
          (Primrec.list_cons.comp h2
            (Primrec.list_cons.comp h3
              (Primrec.list_cons.comp h4 (.const [])))))).of_eq fun _ ↦ rfl
    exact primrec_encodeTerm_abs (primrec_encodeTerm_abs
      (primrec_encodeTerm_multiApp (primrec_encodeTerm_bvar (.const 0)) hlist))
  have hN : Primrec fun R : SSTS ↦ encodeTerm (homN R) := by
    have hlist : Primrec fun R : SSTS ↦
        [termI, pi (maxSymbol R) (symDollar (maxSymbol R)),
         pi (maxSymbol R) (symDollar (maxSymbol R)),
         pi (maxSymbol R) 0, pi (maxSymbol R) 1].map encodeTerm :=
      (Primrec.list_cons.comp (.const (encodeTerm termI))
        (Primrec.list_cons.comp (primrec_encodeTerm_pi hK (Primrec.nat_add.comp hK (.const 1)))
          (Primrec.list_cons.comp (primrec_encodeTerm_pi hK (Primrec.nat_add.comp hK (.const 1)))
            (Primrec.list_cons.comp (primrec_encodeTerm_pi hK (.const 0))
              (Primrec.list_cons.comp (primrec_encodeTerm_pi hK (.const 1))
                (.const [])))))).of_eq fun _ ↦ rfl
    exact primrec_encodeTerm_abs
      (primrec_encodeTerm_multiApp (primrec_encodeTerm_bvar (.const 0)) hlist)
  exact ⟨hσ, hτ, hF, hN⟩

/-! ### Main Theorems (`thm:ssts_to_hom`, `thm:hom_undec`) and Non-Vacuity Witnesses -/

/-- **Theorem `thm:ssts_to_hom` (`arXiv:2602.02091`, Section 3.4)**: Problem `0^+ ⇒^* 1^+`
many-one reduces to higher-order `β`-matching. -/
theorem ssts01_manyOneReducible_hombeta : SSTS01 ≤₀ HOMbeta :=
  ⟨homInstance, primrec_homInstance.to_comp, ssts01_iff_hombeta⟩

/-- The halting problem for partial recursive codes on `0` many-one reduces to higher-order
`β`-matching. -/
theorem halting_manyOneReducible_hombeta :
    (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀ HOMbeta :=
  halting_manyOneReducible_ssts01.trans ssts01_manyOneReducible_hombeta

/-- **Theorem `thm:hom_undec` (`arXiv:2602.02091`, Section 3.4)**: Higher-order `β`-matching
(Problem `prb:hom`) is undecidable. -/
theorem not_computablePred_hombeta : ¬ ComputablePred HOMbeta := fun h ↦
  not_computablePred_ssts01
    (ComputablePred.computable_of_manyOneReducible ssts01_manyOneReducible_hombeta h)

/-- Positive non-vacuity witness: the reduced matching instance for `exampleSSTS` (`xmp:ssts`)
is solvable. -/
theorem hombeta_exampleSSTS : HOMbeta (homInstance exampleSSTS) :=
  (ssts01_iff_hombeta exampleSSTS).mp ssts01_exampleSSTS

/-- Negative non-vacuity witness: the reduced matching instance for `exampleNegSSTS`
(`xmp:neg-ssts`) is unsolvable. -/
theorem not_hombeta_exampleNegSSTS : ¬ HOMbeta (homInstance exampleNegSSTS) := fun h ↦
  not_ssts01_exampleNegSSTS ((ssts01_iff_hombeta exampleNegSSTS).mpr h)

end Papers.arxiv_2602_02091
