module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04014.Streams

/-!
# Bisimilar Boolean Streams in $\lambda P2$

This module formalizes the two concrete boolean streams $s_1$ and $s_2$, the closed $\lambda P2$
derivation that $s_1 \sim s_2$ is inhabited (Part (1) of Theorem 4.3), and the normal-form
$\beta$-inconvertibility $s_1 \neq_\beta s_2$ (Footnote 5 of Theorem 4.3) under standard Lean
axioms, following Section 4 (Theorem 4.3) of Herman Geuvers, *Non-Derivability Results
in Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.s1Stream`, `LambdaP2.s2Stream`: the two boolean streams $s_1$ and $s_2$.
* `LambdaP2.R_s1_s2`, `LambdaP2.s1_bisim_s2_term`, `LambdaP2.hasType_s1_bisim_s2`: explicit
  4-pair bisimulation relation and closed $\lambda P2$ term proving $s_1 \sim s_2$ (Theorem 4.3(1)).
* `LambdaP2.not_betaConv_s1Stream_s2Stream`: normal-form proof that $s_1 \neq_\beta s_2$
  (Footnote 5).

## Source correspondence

- `arXiv:2603.04014` (v1), Section 4, Theorem 4.3 (`SBpaper.tex`, lines 1258–1289):
  `LambdaP2.s1Stream`, `LambdaP2.s2Stream`, `LambdaP2.hasType_s1_bisim_s2`,
  `LambdaP2.not_betaConv_s1Stream_s2Stream`.
-/


namespace Papers.arxiv_2603_04014

namespace LambdaP2

open PTerm

public section

private lemma subst_eq_ren {σt σc : ℕ → PTerm} {ft fc : ℕ → ℕ}
    (ht : ∀ n, σt n = .tvar (ft n)) (hc : ∀ n, σc n = .cvar (fc n)) (M : PTerm) :
    M.subst σt σc = M.ren ft fc := by
  have h1 : σt = fun n ↦ (PTerm.tvar n).ren ft fc := funext ht
  have h2 : σc = fun n ↦ (PTerm.cvar n).ren ft fc := funext hc
  rw [h1, h2, ← ren_subst, subst_id]
private lemma betaTerm_eq {U b a R : PTerm} (h : PTerm.substT0 a b = R) :
    BetaConv (.app (.lam .term U b) a) R := h ▸ (BetaStep.betaTerm U b a).toBetaConv
private lemma stepApp1 {f f' a R : PTerm} (hf : BetaConv f f') (k : BetaConv (.app f' a) R) :
    BetaConv (.app f a) R := (BetaConv.app hf (.refl a)).trans k

section BooleanStreamsAndBisim

/-- First concrete boolean stream $s_1 := \mathsf{pack}\ \mathsf{bool}\
\langle \mathsf{true}, \mathsf{neg}, \mathsf{neg} \rangle$ (Theorem 4.3, `SBpaper.tex`, line 1260).
-/
@[expose] def s1Stream : PTerm := packStream boolType boolType trueTerm negTerm negTerm
theorem s1Stream_def : s1Stream = packStream boolType boolType trueTerm negTerm negTerm := rfl
/-- Second concrete boolean stream $s_2 := \mathsf{pack}\ \mathsf{bool}\
\langle \mathsf{false}, \mathsf{I}_{\mathsf{bool}}, \mathsf{neg} \rangle$
(Theorem 4.3, `SBpaper.tex`, line 1261). -/
@[expose] def s2Stream : PTerm := packStream boolType boolType falseTerm (idTerm boolType) negTerm
theorem s2Stream_def :
    s2Stream = packStream boolType boolType falseTerm (idTerm boolType) negTerm := rfl
@[simp, grind =] theorem ren_s1Stream (ft fc : ℕ → ℕ) : s1Stream.ren ft fc = s1Stream := rfl
@[simp, grind =] theorem shiftT1_s1Stream : s1Stream.shiftT1 = s1Stream := rfl
@[simp, grind =] theorem shiftC1_s1Stream : s1Stream.shiftC1 = s1Stream := rfl
@[simp, grind =] theorem subst_s1Stream (σt σc : ℕ → PTerm) : s1Stream.subst σt σc = s1Stream :=
  rfl
@[simp, grind =] theorem ren_s2Stream (ft fc : ℕ → ℕ) : s2Stream.ren ft fc = s2Stream := rfl
@[simp, grind =] theorem shiftT1_s2Stream : s2Stream.shiftT1 = s2Stream := rfl
@[simp, grind =] theorem shiftC1_s2Stream : s2Stream.shiftC1 = s2Stream := rfl
@[simp, grind =] theorem subst_s2Stream (σt σc : ℕ → PTerm) : s2Stream.subst σt σc = s2Stream :=
  rfl
/-- Closed typing $\vdash s_1 : \mathsf{Stream}_{\mathsf{bool}}$. -/
theorem hasType_s1Stream : HasType [] s1Stream (streamType boolType) :=
  hasType_packStream hasType_boolType hasType_boolType hasType_trueTerm hasType_negTerm
    hasType_negTerm
/-- Closed typing $\vdash s_2 : \mathsf{Stream}_{\mathsf{bool}}$. -/
theorem hasType_s2Stream : HasType [] s2Stream (streamType boolType) :=
  hasType_packStream hasType_boolType hasType_boolType hasType_falseTerm
    (hasType_idTerm hasType_boolType) hasType_negTerm
/-- $\beta$-conversion $\mathsf{hd}\ s_1 =_\beta \mathsf{false}$ (`SBpaper.tex`, line 1266). -/
theorem betaConv_hd_s1Stream : BetaConv (.app (hdStream boolType) s1Stream) falseTerm :=
  (betaConv_hdStream_packStream boolType boolType trueTerm negTerm negTerm).trans
    betaConv_app_negTerm_trueTerm
/-- $\beta$-conversion $\mathsf{hd}\ s_2 =_\beta \mathsf{false}$ (`SBpaper.tex`, line 1266). -/
theorem betaConv_hd_s2Stream : BetaConv (.app (hdStream boolType) s2Stream) falseTerm :=
  (betaConv_hdStream_packStream boolType boolType falseTerm (idTerm boolType) negTerm).trans
    (betaConv_app_idTerm boolType falseTerm)
/-- $\beta$-conversion $\mathsf{hd}\ (\mathsf{tl}\ s_1) =_\beta \mathsf{true}$
(`SBpaper.tex`, line 1266). -/
theorem betaConv_hd_tl_s1Stream :
    BetaConv (.app (hdStream boolType) (.app (tlStream boolType) s1Stream)) trueTerm :=
  ((BetaConv.app (.refl _) (betaConv_tlStream_packStream boolType boolType trueTerm negTerm
    negTerm)).trans (betaConv_hdStream_packStream boolType boolType (.app negTerm trueTerm) negTerm
      negTerm)).trans betaConv_app_negTerm_app_negTerm_trueTerm
/-- $\beta$-conversion $\mathsf{hd}\ (\mathsf{tl}\ s_2) =_\beta \mathsf{true}$
(`SBpaper.tex`, line 1267). -/
theorem betaConv_hd_tl_s2Stream :
    BetaConv (.app (hdStream boolType) (.app (tlStream boolType) s2Stream)) trueTerm :=
  (((BetaConv.app (.refl _) (betaConv_tlStream_packStream boolType boolType falseTerm
    (idTerm boolType) negTerm)).trans
    (betaConv_hdStream_packStream boolType boolType (.app negTerm falseTerm) (idTerm boolType)
      negTerm)).trans (betaConv_app_idTerm boolType (.app negTerm falseTerm))).trans
    betaConv_app_negTerm_falseTerm
/-- $\beta$-conversion $\mathsf{tl}\ (\mathsf{tl}\ s_1) =_\beta s_1$ (`SBpaper.tex`, line 1274). -/
theorem betaConv_tl_tl_s1Stream :
    BetaConv (.app (tlStream boolType) (.app (tlStream boolType) s1Stream)) s1Stream :=
  ((BetaConv.app (.refl _) (betaConv_tlStream_packStream boolType boolType trueTerm negTerm
    negTerm)).trans (betaConv_tlStream_packStream boolType boolType (.app negTerm trueTerm) negTerm
      negTerm)).trans (BetaConv.packStream_state betaConv_app_negTerm_app_negTerm_trueTerm)
/-- $\beta$-conversion $\mathsf{tl}\ (\mathsf{tl}\ s_2) =_\beta s_2$ (`SBpaper.tex`, line 1274). -/
theorem betaConv_tl_tl_s2Stream :
    BetaConv (.app (tlStream boolType) (.app (tlStream boolType) s2Stream)) s2Stream :=
  ((BetaConv.app (.refl _) (betaConv_tlStream_packStream boolType boolType falseTerm
    (idTerm boolType) negTerm)).trans
    (betaConv_tlStream_packStream boolType boolType (.app negTerm falseTerm) (idTerm boolType)
      negTerm)).trans (BetaConv.packStream_state betaConv_app_negTerm_app_negTerm_falseTerm)

private abbrev boolStreamTy : PTerm := streamType boolType
private abbrev t1Stream : PTerm := .app (tlStream boolType) s1Stream
private abbrev t2Stream : PTerm := .app (tlStream boolType) s2Stream
private def pairEqB (a b x y : PTerm) : PTerm :=
  prodType (leibnizEq boolStreamTy x a) (leibnizEq boolStreamTy y b)
private def or4Body (x y : PTerm) : PTerm :=
  orType (orType (pairEqB s1Stream s2Stream x y) (pairEqB s2Stream s1Stream x y))
    (orType (pairEqB t1Stream t2Stream x y) (pairEqB t2Stream t1Stream x y))

/-- Explicit 4-pair bisimulation relation $R_{s_1, s_2}$ from the proof of Theorem 4.3
(`SBpaper.tex`, lines 1271–1273). -/
def R_s1_s2 : PTerm :=
  .lam .term boolStreamTy (.lam .term boolStreamTy (or4Body (.tvar 1) (.tvar 0)))

private lemma hasType_boolStreamTy : HasType [] boolStreamTy .star :=
  hasType_streamType hasType_boolType
private lemma hasType_t1Stream : HasType [] t1Stream boolStreamTy :=
  HasType.app_arr (hasType_tlStream hasType_boolType) hasType_s1Stream
private lemma hasType_t2Stream : HasType [] t2Stream boolStreamTy :=
  HasType.app_arr (hasType_tlStream hasType_boolType) hasType_s2Stream
private lemma hasType_pairEqB {Γ : Ctx} {a b x y : PTerm}
    (ha : HasType Γ a boolStreamTy) (hb : HasType Γ b boolStreamTy)
    (hx : HasType Γ x boolStreamTy) (hy : HasType Γ y boolStreamTy) :
    HasType Γ (pairEqB a b x y) .star := by
  have hS := hx.wfCtx.hasType_of_nil hasType_boolStreamTy
  exact hasType_prodType (hasType_leibnizEq hS hx ha) (hasType_leibnizEq hS hy hb)
private lemma hasType_or4Body {Γ : Ctx} {x y : PTerm}
    (hx : HasType Γ x boolStreamTy) (hy : HasType Γ y boolStreamTy) :
    HasType Γ (or4Body x y) .star := by
  have hΓ := hx.wfCtx
  exact hasType_orType
    (hasType_orType (hasType_pairEqB (hΓ.hasType_of_nil hasType_s1Stream)
        (hΓ.hasType_of_nil hasType_s2Stream) hx hy)
      (hasType_pairEqB (hΓ.hasType_of_nil hasType_s2Stream)
        (hΓ.hasType_of_nil hasType_s1Stream) hx hy))
    (hasType_orType (hasType_pairEqB (hΓ.hasType_of_nil hasType_t1Stream)
        (hΓ.hasType_of_nil hasType_t2Stream) hx hy)
      (hasType_pairEqB (hΓ.hasType_of_nil hasType_t2Stream)
        (hΓ.hasType_of_nil hasType_t1Stream) hx hy))
/-- Closed typing $\vdash R_{s_1, s_2} :
\mathsf{Stream}_{\mathsf{bool}} \to \mathsf{Stream}_{\mathsf{bool}} \to \star$. -/
theorem hasType_R_s1_s2 :
    HasType [] R_s1_s2 (arr (streamType boolType) (arr (streamType boolType) .star)) := by
  have hS := hasType_boolStreamTy; have hS1 := HasType.weakTerm hS hS
  exact .lam_arrTK hS (.arrTK hS .ax) (.lam_arrTK hS1 (WfCtx.consTerm hS).hasType_star
    (hasType_or4Body (.weakTerm (.varTerm hS) hS1) (.varTerm hS1)))
@[simp] private lemma subst_R_s1_s2 (σt σc : ℕ → PTerm) : R_s1_s2.subst σt σc = R_s1_s2 := by
  rw [hasType_R_s1_s2.subst_congr_lookup (σt₂ := tvar) (σc₂ := cvar)
    (fun _ _ hk ↦ nomatch hk) (fun _ _ hk ↦ nomatch hk), subst_id]
@[simp] private lemma ren_R_s1_s2 (ft fc : ℕ → ℕ) : R_s1_s2.ren ft fc = R_s1_s2 := by
  rw [← subst_id R_s1_s2, ren_subst, subst_R_s1_s2, subst_id]
@[simp] private lemma shiftT1_R_s1_s2 : R_s1_s2.shiftT1 = R_s1_s2 := ren_R_s1_s2 Nat.succ id
@[simp] private lemma shiftC1_R_s1_s2 : R_s1_s2.shiftC1 = R_s1_s2 := ren_R_s1_s2 id Nat.succ
@[simp] private lemma substT0_R_s1_s2 (a : PTerm) : PTerm.substT0 a R_s1_s2 = R_s1_s2 := by
  rw [substT0_def, subst_R_s1_s2]
@[simp] private lemma substC0_R_s1_s2 (P : PTerm) : PTerm.substC0 P R_s1_s2 = R_s1_s2 := by
  rw [substC0_def, subst_R_s1_s2]
private lemma betaConv_app_R_s1_s2 (u v : PTerm) :
    BetaConv (.app (.app R_s1_s2 u) v) (or4Body u v) := by
  have h1 : PTerm.substT0 u (.lam .term boolStreamTy (or4Body (.tvar 1) (.tvar 0))) =
      .lam .term boolStreamTy (or4Body u.shiftT1 (.tvar 0)) := by
    simp only [or4Body, pairEqB, boolStreamTy, t1Stream, t2Stream, substT0_def, subst_lam_term,
      subst_orType, subst_prodType, subst_leibnizEq, subst_streamType, subst_boolType, subst_app,
      subst_tlStream, subst_s1Stream, subst_s2Stream, subst_tvar, liftSubstT_zero, liftSubstT_succ,
      substT0Env_zero]
  have h2 : PTerm.substT0 v (or4Body u.shiftT1 (.tvar 0)) = or4Body u v := by
    simp only [or4Body, pairEqB, boolStreamTy, t1Stream, t2Stream, substT0_orType, substT0_prodType,
      substT0_leibnizEq, substT0_streamType, substT0_boolType, substT0_shiftT1, substT0_tvar_zero]
    rfl
  exact stepApp1 (betaTerm_eq h1) (betaTerm_eq h2)
private def pairReflB (a b : PTerm) : PTerm :=
  .app (.app (prodPair (leibnizEq boolStreamTy a a) (leibnizEq boolStreamTy b b))
    (leibnizRefl boolStreamTy a)) (leibnizRefl boolStreamTy b)
private lemma hasType_pairReflB {a b : PTerm}
    (ha : HasType [] a boolStreamTy) (hb : HasType [] b boolStreamTy) :
    HasType [] (pairReflB a b) (pairEqB a b a b) :=
  hasType_app_prodPair (hasType_leibnizEq hasType_boolStreamTy ha ha)
    (hasType_leibnizEq hasType_boolStreamTy hb hb)
    (hasType_leibnizRefl hasType_boolStreamTy ha) (hasType_leibnizRefl hasType_boolStreamTy hb)
private lemma hasType_R_of_or4 {a b m : PTerm}
    (ha : HasType [] a boolStreamTy) (hb : HasType [] b boolStreamTy)
    (hm : HasType [] m (or4Body a b)) : HasType [] m (.app (.app R_s1_s2 a) b) :=
  .conv hm (HasType.app_arr (HasType.app_arr hasType_R_s1_s2 ha) hb) isSort_star
    (betaConv_app_R_s1_s2 a b).symm
private def mkR4 (leftBranch firstInBranch : Bool) (x y : PTerm) : PTerm :=
  let A1 := pairEqB s1Stream s2Stream x y; let A2 := pairEqB s2Stream s1Stream x y
  let B1 := pairEqB t1Stream t2Stream x y; let B2 := pairEqB t2Stream t1Stream x y
  let inner := if firstInBranch
    then .app (orInl (if leftBranch then A1 else B1) (if leftBranch then A2 else B2))
      (pairReflB x y)
    else .app (orInr (if leftBranch then A1 else B1) (if leftBranch then A2 else B2))
      (pairReflB x y)
  if leftBranch then .app (orInl (orType A1 A2) (orType B1 B2)) inner
  else .app (orInr (orType A1 A2) (orType B1 B2)) inner
private lemma hasType_mkR4_true_true :
    HasType [] (mkR4 true true s1Stream s2Stream) (.app (.app R_s1_s2 s1Stream) s2Stream) := by
  have hs1 := hasType_s1Stream; have hs2 := hasType_s2Stream
  have ht1 := hasType_t1Stream; have ht2 := hasType_t2Stream
  have hA1 := hasType_pairEqB hs1 hs2 hs1 hs2; have hA2 := hasType_pairEqB hs2 hs1 hs1 hs2
  have hB := hasType_orType (hasType_pairEqB ht1 ht2 hs1 hs2) (hasType_pairEqB ht2 ht1 hs1 hs2)
  exact hasType_R_of_or4 hs1 hs2 (HasType.app_arr (hasType_orInl (hasType_orType hA1 hA2) hB)
    (HasType.app_arr (hasType_orInl hA1 hA2) (hasType_pairReflB hs1 hs2)))
private lemma hasType_mkR4_true_false :
    HasType [] (mkR4 true false s2Stream s1Stream) (.app (.app R_s1_s2 s2Stream) s1Stream) := by
  have hs1 := hasType_s1Stream; have hs2 := hasType_s2Stream
  have ht1 := hasType_t1Stream; have ht2 := hasType_t2Stream
  have hA1 := hasType_pairEqB hs1 hs2 hs2 hs1; have hA2 := hasType_pairEqB hs2 hs1 hs2 hs1
  have hB := hasType_orType (hasType_pairEqB ht1 ht2 hs2 hs1) (hasType_pairEqB ht2 ht1 hs2 hs1)
  exact hasType_R_of_or4 hs2 hs1 (HasType.app_arr (hasType_orInl (hasType_orType hA1 hA2) hB)
    (HasType.app_arr (hasType_orInr hA1 hA2) (hasType_pairReflB hs2 hs1)))
private lemma hasType_mkR4_false_true :
    HasType [] (mkR4 false true t1Stream t2Stream) (.app (.app R_s1_s2 t1Stream) t2Stream) := by
  have hs1 := hasType_s1Stream; have hs2 := hasType_s2Stream
  have ht1 := hasType_t1Stream; have ht2 := hasType_t2Stream
  have hA := hasType_orType (hasType_pairEqB hs1 hs2 ht1 ht2) (hasType_pairEqB hs2 hs1 ht1 ht2)
  have hB1 := hasType_pairEqB ht1 ht2 ht1 ht2; have hB2 := hasType_pairEqB ht2 ht1 ht1 ht2
  exact hasType_R_of_or4 ht1 ht2 (HasType.app_arr (hasType_orInr hA (hasType_orType hB1 hB2))
    (HasType.app_arr (hasType_orInl hB1 hB2) (hasType_pairReflB ht1 ht2)))
private lemma hasType_mkR4_false_false :
    HasType [] (mkR4 false false t2Stream t1Stream) (.app (.app R_s1_s2 t2Stream) t1Stream) := by
  have hs1 := hasType_s1Stream; have hs2 := hasType_s2Stream
  have ht1 := hasType_t1Stream; have ht2 := hasType_t2Stream
  have hA := hasType_orType (hasType_pairEqB hs1 hs2 ht2 ht1) (hasType_pairEqB hs2 hs1 ht2 ht1)
  have hB1 := hasType_pairEqB ht1 ht2 ht2 ht1; have hB2 := hasType_pairEqB ht2 ht1 ht2 ht1
  exact hasType_R_of_or4 ht2 ht1 (HasType.app_arr (hasType_orInr hA (hasType_orType hB1 hB2))
    (HasType.app_arr (hasType_orInr hB1 hB2) (hasType_pairReflB ht2 ht1)))
private def transportPairEq (P a b x y g : PTerm) : PTerm :=
  let Ex := leibnizEq boolStreamTy x.shiftT1 a.shiftT1
  let Ey := leibnizEq boolStreamTy y.shiftT1 b.shiftT1
  let qx := leibnizSymm boolStreamTy x.shiftT1 (.app (prodFst Ex Ey) (.tvar 0))
  let qy := leibnizSymm boolStreamTy y.shiftT1 (.app (prodSnd Ex Ey) (.tvar 0))
  let Qu := PTerm.lam .term boolStreamTy (.app (.app P.shiftT1.shiftT1 (.tvar 0)) b.shiftT1.shiftT1)
  let Qv := PTerm.lam .term boolStreamTy (.app (.app P.shiftT1.shiftT1 x.shiftT1.shiftT1) (.tvar 0))
  .lam .term (pairEqB a b x y) (.app (.app qy Qv) (.app (.app qx Qu) g.shiftT1))
private lemma hasType_transportPairEq {Γ : Ctx} {P a b x y g : PTerm}
    (hP : HasType Γ P (arr boolStreamTy (arr boolStreamTy .star)))
    (ha : HasType Γ a boolStreamTy) (hb : HasType Γ b boolStreamTy)
    (hx : HasType Γ x boolStreamTy) (hy : HasType Γ y boolStreamTy)
    (hg : HasType Γ g (.app (.app P a) b)) :
    HasType Γ (transportPairEq P a b x y g) (arr (pairEqB a b x y) (.app (.app P x) y)) := by
  have hS := hx.wfCtx.hasType_of_nil hasType_boolStreamTy
  have hPair := hasType_pairEqB ha hb hx hy
  have hS1 : HasType ((.term, pairEqB a b x y) :: Γ) boolStreamTy .star := .weakTerm hS hPair
  have hP1 : HasType ((.term, pairEqB a b x y) :: Γ) P.shiftT1
      (arr boolStreamTy (arr boolStreamTy .star)) := by
    simpa only [shiftT1_arr, boolStreamTy, shiftT1_streamType, shiftT1_boolType, shiftT1_star] using
      HasType.weakTerm hP hPair
  have ha1 := HasType.weakTerm ha hPair; have hb1 := HasType.weakTerm hb hPair
  have hx1 := HasType.weakTerm hx hPair; have hy1 := HasType.weakTerm hy hPair
  have hp : HasType ((.term, pairEqB a b x y) :: Γ) (.tvar 0)
      (prodType (leibnizEq boolStreamTy x.shiftT1 a.shiftT1)
        (leibnizEq boolStreamTy y.shiftT1 b.shiftT1)) := by
    simpa only [pairEqB, shiftT1_prodType, shiftT1_leibnizEq, boolStreamTy, shiftT1_streamType,
      shiftT1_boolType] using HasType.varTerm hPair
  have hEx := hasType_leibnizEq hS1 hx1 ha1; have hEy := hasType_leibnizEq hS1 hy1 hb1
  have hqx := hasType_leibnizSymm hS1 hx1 ha1 (HasType.app_arr (hasType_prodFst hEx hEy) hp)
  have hqy := hasType_leibnizSymm hS1 hy1 hb1 (HasType.app_arr (hasType_prodSnd hEx hEy) hp)
  let Qu := PTerm.lam .term boolStreamTy (.app (.app P.shiftT1.shiftT1 (.tvar 0)) b.shiftT1.shiftT1)
  have hP2 : HasType ((.term, boolStreamTy) :: (.term, pairEqB a b x y) :: Γ) P.shiftT1.shiftT1
      (arr boolStreamTy (arr boolStreamTy .star)) := by
    simpa only [shiftT1_arr, boolStreamTy, shiftT1_streamType, shiftT1_boolType, shiftT1_star] using
      HasType.weakTerm hP1 hS1
  have hQu : HasType ((.term, pairEqB a b x y) :: Γ) Qu (arr boolStreamTy .star) :=
    .lam_arrTK hS1 hS1.wfCtx.hasType_star
      (HasType.app_arr (HasType.app_arr hP2 (.varTerm hS1)) (.weakTerm hb1 hS1))
  let Qv := PTerm.lam .term boolStreamTy (.app (.app P.shiftT1.shiftT1 x.shiftT1.shiftT1) (.tvar 0))
  have hQv : HasType ((.term, pairEqB a b x y) :: Γ) Qv (arr boolStreamTy .star) :=
    .lam_arrTK hS1 hS1.wfCtx.hasType_star
      (HasType.app_arr (HasType.app_arr hP2 (.weakTerm hx1 hS1)) (.varTerm hS1))
  have hQu_app : ∀ u, BetaConv (.app Qu u) (.app (.app P.shiftT1 u) b.shiftT1) := fun u ↦
    betaTerm_eq (by simp only [substT0_app, substT0_shiftT1, substT0_tvar_zero])
  have hQv_app : ∀ v, BetaConv (.app Qv v) (.app (.app P.shiftT1 x.shiftT1) v) := fun v ↦
    betaTerm_eq (by simp only [substT0_app, substT0_shiftT1, substT0_tvar_zero])
  have hqxQu : HasType ((.term, pairEqB a b x y) :: Γ) (.app (leibnizSymm boolStreamTy x.shiftT1
      (.app (prodFst (leibnizEq boolStreamTy x.shiftT1 a.shiftT1)
        (leibnizEq boolStreamTy y.shiftT1 b.shiftT1)) (.tvar 0))) Qu)
      (arr (.app Qu a.shiftT1) (.app Qu x.shiftT1)) := by
    simpa only [leibnizEq_def, substC0_arr, substC0_app, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor hqx hQu
  have hqyQv : HasType ((.term, pairEqB a b x y) :: Γ) (.app (leibnizSymm boolStreamTy y.shiftT1
      (.app (prodSnd (leibnizEq boolStreamTy x.shiftT1 a.shiftT1)
        (leibnizEq boolStreamTy y.shiftT1 b.shiftT1)) (.tvar 0))) Qv)
      (arr (.app Qv b.shiftT1) (.app Qv y.shiftT1)) := by
    simpa only [leibnizEq_def, substC0_arr, substC0_app, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor hqy hQv
  have hg1 : HasType ((.term, pairEqB a b x y) :: Γ) g.shiftT1 (.app Qu a.shiftT1) :=
    .conv (by simpa only [shiftT1_app] using HasType.weakTerm hg hPair)
      (HasType.app_arr hQu ha1) isSort_star (hQu_app a.shiftT1).symm
  have hstep1 : HasType ((.term, pairEqB a b x y) :: Γ) _ (.app Qv b.shiftT1) :=
    .conv (HasType.app_arr hqxQu hg1) (HasType.app_arr hQv hb1) isSort_star
      ((hQu_app x.shiftT1).trans (hQv_app b.shiftT1).symm)
  have hPxy := HasType.app_arr (HasType.app_arr hP hx) hy
  exact .lam_arrTT hPair hPxy (.conv (HasType.app_arr hqyQv hstep1)
    (by simpa only [shiftT1_star] using HasType.weakTerm hPxy hPair) isSort_star
    (by simpa only [shiftT1_app] using hQv_app y.shiftT1))
private def or4ElimTerm (A1 A2 A3 A4 G h f1 f2 f3 f4 : PTerm) : PTerm :=
  .app (.app (.app h G) (.lam .term (orType A1 A2)
      (.app (.app (.app (.tvar 0) G.shiftT1) f1.shiftT1) f2.shiftT1)))
    (.lam .term (orType A3 A4) (.app (.app (.app (.tvar 0) G.shiftT1) f3.shiftT1) f4.shiftT1))
private lemma hasType_or4ElimTerm {Γ : Ctx} {A1 A2 A3 A4 G h f1 f2 f3 f4 : PTerm}
    (hA1 : HasType Γ A1 .star) (hA2 : HasType Γ A2 .star) (hA3 : HasType Γ A3 .star)
    (hA4 : HasType Γ A4 .star) (hG : HasType Γ G .star)
    (hh : HasType Γ h (orType (orType A1 A2) (orType A3 A4)))
    (hf1 : HasType Γ f1 (arr A1 G)) (hf2 : HasType Γ f2 (arr A2 G))
    (hf3 : HasType Γ f3 (arr A3 G)) (hf4 : HasType Γ f4 (arr A4 G)) :
    HasType Γ (or4ElimTerm A1 A2 A3 A4 G h f1 f2 f3 f4) G := by
  have h12 := hasType_orType hA1 hA2; have h34 := hasType_orType hA3 hA4
  exact hasType_orElim_app hh hG
    (.lam_arrTT h12 hG (hasType_orElim_app
      (by simpa only [shiftT1_orType] using HasType.varTerm h12)
      (.weakTerm hG h12) (by simpa only [shiftT1_arr] using HasType.weakTerm hf1 h12)
      (by simpa only [shiftT1_arr] using HasType.weakTerm hf2 h12)))
    (.lam_arrTT h34 hG (hasType_orElim_app
      (by simpa only [shiftT1_orType] using HasType.varTerm h34)
      (.weakTerm hG h34) (by simpa only [shiftT1_arr] using HasType.weakTerm hf3 h34)
      (by simpa only [shiftT1_arr] using HasType.weakTerm hf4 h34)))
private def liftFromR4 (P g12 g21 gt12 gt21 : PTerm) : PTerm :=
  .lam .term boolStreamTy (.lam .term boolStreamTy (.lam .term
    (.app (.app R_s1_s2 (.tvar 1)) (.tvar 0))
    (or4ElimTerm (pairEqB s1Stream s2Stream (.tvar 2) (.tvar 1))
      (pairEqB s2Stream s1Stream (.tvar 2) (.tvar 1))
      (pairEqB t1Stream t2Stream (.tvar 2) (.tvar 1))
      (pairEqB t2Stream t1Stream (.tvar 2) (.tvar 1)) (.app (.app P (.tvar 2)) (.tvar 1)) (.tvar 0)
      (transportPairEq P s1Stream s2Stream (.tvar 2) (.tvar 1) g12)
      (transportPairEq P s2Stream s1Stream (.tvar 2) (.tvar 1) g21)
      (transportPairEq P t1Stream t2Stream (.tvar 2) (.tvar 1) gt12)
      (transportPairEq P t2Stream t1Stream (.tvar 2) (.tvar 1) gt21))))
private lemma hasType_liftFromR4 {P G g12 g21 gt12 gt21 : PTerm}
    (hP : HasType [] P (arr boolStreamTy (arr boolStreamTy .star)))
    (hG : HasType [(.term, boolStreamTy), (.term, boolStreamTy)] G .star)
    (hconv : ∀ x y, BetaConv (.app (.app P x) y) (G.subst (fun | 0 => y | _ => x) cvar))
    (hg12 : HasType [] g12 (.app (.app P s1Stream) s2Stream))
    (hg21 : HasType [] g21 (.app (.app P s2Stream) s1Stream))
    (hgt12 : HasType [] gt12 (.app (.app P t1Stream) t2Stream))
    (hgt21 : HasType [] gt21 (.app (.app P t2Stream) t1Stream)) :
    HasType [] (liftFromR4 P g12 g21 gt12 gt21)
      (.pi .term boolStreamTy (.pi .term boolStreamTy
        (arr (.app (.app R_s1_s2 (.tvar 1)) (.tvar 0)) G))) := by
  have hS := hasType_boolStreamTy
  have hS1 : HasType [(.term, boolStreamTy)] boolStreamTy .star := .weakTerm hS hS
  have hΓ₂ : WfCtx [(.term, boolStreamTy), (.term, boolStreamTy)] := .consTerm hS1
  have hx2 : HasType [(.term, boolStreamTy), (.term, boolStreamTy)] (.tvar 1) boolStreamTy :=
    .weakTerm (.varTerm hS) hS1
  have hy2 : HasType [(.term, boolStreamTy), (.term, boolStreamTy)] (.tvar 0) boolStreamTy :=
    .varTerm hS1
  have hRxy : HasType [(.term, boolStreamTy), (.term, boolStreamTy)]
      (.app (.app R_s1_s2 (.tvar 1)) (.tvar 0)) .star :=
    HasType.app_arr (HasType.app_arr (hΓ₂.hasType_of_nil hasType_R_s1_s2) hx2) hy2
  have hΓ₃ : WfCtx ((.term, .app (.app R_s1_s2 (.tvar 1)) (.tvar 0)) ::
      [(.term, boolStreamTy), (.term, boolStreamTy)]) := .consTerm hRxy
  have hx3 : HasType _ (.tvar 2) boolStreamTy := .weakTerm hx2 hRxy
  have hy3 : HasType _ (.tvar 1) boolStreamTy := .weakTerm hy2 hRxy
  have hP3 := hΓ₃.hasType_of_nil hP
  have hh3 := HasType.conv (.varTerm hRxy) (hasType_or4Body hx3 hy3) isSort_star
    (by simpa only [shiftT1_app, shiftT1_R_s1_s2, shiftT1_tvar] using
      betaConv_app_R_s1_s2 (.tvar 2) (.tvar 1))
  have hs1 := hΓ₃.hasType_of_nil hasType_s1Stream; have hs2 := hΓ₃.hasType_of_nil hasType_s2Stream
  have ht1 := hΓ₃.hasType_of_nil hasType_t1Stream; have ht2 := hΓ₃.hasType_of_nil hasType_t2Stream
  have helim := hasType_or4ElimTerm
    (hasType_pairEqB hs1 hs2 hx3 hy3) (hasType_pairEqB hs2 hs1 hx3 hy3)
    (hasType_pairEqB ht1 ht2 hx3 hy3) (hasType_pairEqB ht2 ht1 hx3 hy3)
    (HasType.app_arr (HasType.app_arr hP3 hx3) hy3) hh3
    (hasType_transportPairEq hP3 hs1 hs2 hx3 hy3 (hΓ₃.hasType_of_nil hg12))
    (hasType_transportPairEq hP3 hs2 hs1 hx3 hy3 (hΓ₃.hasType_of_nil hg21))
    (hasType_transportPairEq hP3 ht1 ht2 hx3 hy3 (hΓ₃.hasType_of_nil hgt12))
    (hasType_transportPairEq hP3 ht2 ht1 hx3 hy3 (hΓ₃.hasType_of_nil hgt21))
  have hGeq : G.subst (fun | 0 => .tvar 1 | _ => .tvar 2) cvar = G.shiftT1 := by
    have h1 := hG.subst_congr_lookup (σt₁ := fun | 0 => .tvar 1 | _ => .tvar 2)
      (σt₂ := fun n ↦ .tvar (n + 1)) (σc₁ := cvar) (σc₂ := cvar)
      (fun | 0, _, _ => rfl | 1, _, _ => rfl | _ + 2, _, hk => nomatch hk)
      (fun _ _ hk ↦ nomatch hk)
    rw [h1, shiftT1_def]; exact subst_eq_ren (fun _ ↦ rfl) (fun _ ↦ rfl) G
  have hG3 : HasType ((.term, .app (.app R_s1_s2 (.tvar 1)) (.tvar 0)) ::
      [(.term, boolStreamTy), (.term, boolStreamTy)]) G.shiftT1 .star := by
    simpa only [shiftT1_star] using HasType.weakTerm hG hRxy
  exact .lamTerm (.piTT hS (.piTT hS1 (.arrTT hRxy hG))) isSort_star
    (.lamTerm (.piTT hS1 (.arrTT hRxy hG)) isSort_star (.lam_arrTT hRxy hG
      (.conv helim hG3 isSort_star (hGeq ▸ hconv (.tvar 2) (.tvar 1)))))
private def P_symm : PTerm :=
  .lam .term boolStreamTy (.lam .term boolStreamTy (.app (.app R_s1_s2 (.tvar 0)) (.tvar 1)))
private def P_step : PTerm :=
  .lam .term boolStreamTy (.lam .term boolStreamTy
    (andType (leibnizEq boolType (.app (hdStream boolType) (.tvar 1))
        (.app (hdStream boolType) (.tvar 0)))
      (.app (.app R_s1_s2 (.app (tlStream boolType) (.tvar 1)))
        (.app (tlStream boolType) (.tvar 0)))))
private def stepPairProof (a b rTail : PTerm) : PTerm :=
  .app (.app (prodPair (leibnizEq boolType (.app (hdStream boolType) a)
      (.app (hdStream boolType) b))
    (.app (.app R_s1_s2 (.app (tlStream boolType) a)) (.app (tlStream boolType) b)))
    (leibnizRefl boolType (.app (hdStream boolType) a))) rTail

private def symmPf_s1_s2 : PTerm :=
  liftFromR4 P_symm (mkR4 true false s2Stream s1Stream) (mkR4 true true s1Stream s2Stream)
    (mkR4 false false t2Stream t1Stream) (mkR4 false true t1Stream t2Stream)
private def stepPf_s1_s2 : PTerm :=
  liftFromR4 P_step (stepPairProof s1Stream s2Stream (mkR4 false true t1Stream t2Stream))
    (stepPairProof s2Stream s1Stream (mkR4 false false t2Stream t1Stream))
    (stepPairProof t1Stream t2Stream (mkR4 true true s1Stream s2Stream))
    (stepPairProof t2Stream t1Stream (mkR4 true false s2Stream s1Stream))
private abbrev symmBisimTy : PTerm := .pi .term boolStreamTy (.pi .term boolStreamTy
  (arr (.app (.app R_s1_s2 (.tvar 1)) (.tvar 0)) (.app (.app R_s1_s2 (.tvar 0)) (.tvar 1))))
private abbrev stepBisimTy : PTerm := .pi .term boolStreamTy (.pi .term boolStreamTy
  (arr (.app (.app R_s1_s2 (.tvar 1)) (.tvar 0)) (andType (leibnizEq boolType
      (.app (hdStream boolType) (.tvar 1)) (.app (hdStream boolType) (.tvar 0)))
    (.app (.app R_s1_s2 (.app (tlStream boolType) (.tvar 1)))
      (.app (tlStream boolType) (.tvar 0))))))
private def bisimPf_s1_s2 : PTerm :=
  .app (.app (prodPair symmBisimTy stepBisimTy) symmPf_s1_s2) stepPf_s1_s2

private lemma hasType_symmBisimTy : HasType [] symmBisimTy .star := by
  have hS := hasType_boolStreamTy; have hS1 := HasType.weakTerm hS hS
  let Γ₂ : Ctx := [(.term, boolStreamTy), (.term, boolStreamTy)]
  have hΓ₂ : WfCtx Γ₂ := .consTerm hS1
  have hx := HasType.weakTerm (.varTerm hS) hS1; have hy := HasType.varTerm hS1
  have hR := hΓ₂.hasType_of_nil hasType_R_s1_s2
  exact .piTT hS (.piTT hS1 (.arrTT (HasType.app_arr (HasType.app_arr hR hx) hy)
    (HasType.app_arr (HasType.app_arr hR hy) hx)))
private lemma hasType_stepBisimTy : HasType [] stepBisimTy .star := by
  have hS := hasType_boolStreamTy; have hS1 := HasType.weakTerm hS hS
  let Γ₂ : Ctx := [(.term, boolStreamTy), (.term, boolStreamTy)]
  have hΓ₂ : WfCtx Γ₂ := .consTerm hS1
  have hx := HasType.weakTerm (.varTerm hS) hS1; have hy := HasType.varTerm hS1
  have hR := hΓ₂.hasType_of_nil hasType_R_s1_s2
  have hhd := hasType_hdStream hΓ₂.hasType_boolType
  have htl := hasType_tlStream hΓ₂.hasType_boolType
  exact .piTT hS (.piTT hS1 (.arrTT (HasType.app_arr (HasType.app_arr hR hx) hy)
    (hasType_prodType (hasType_leibnizEq hΓ₂.hasType_boolType (HasType.app_arr hhd hx)
      (HasType.app_arr hhd hy)) (HasType.app_arr (HasType.app_arr hR (HasType.app_arr htl hx))
      (HasType.app_arr htl hy)))))
private lemma hasType_symmPf_s1_s2 : HasType [] symmPf_s1_s2 symmBisimTy := by
  have hS := hasType_boolStreamTy
  have hS1 : HasType [(.term, boolStreamTy)] boolStreamTy .star := .weakTerm hS hS
  let Γ₂ : Ctx := [(.term, boolStreamTy), (.term, boolStreamTy)]
  have hΓ₂ : WfCtx Γ₂ := .consTerm hS1
  have hx2 : HasType Γ₂ (.tvar 1) boolStreamTy := .weakTerm (.varTerm hS) hS1
  have hy2 : HasType Γ₂ (.tvar 0) boolStreamTy := .varTerm hS1
  have hG_symm := HasType.app_arr (HasType.app_arr (hΓ₂.hasType_of_nil hasType_R_s1_s2) hy2) hx2
  have hP_symm : HasType [] P_symm (arr boolStreamTy (arr boolStreamTy .star)) :=
    .lam_arrTK hS (.arrTK hS .ax) (.lam_arrTK hS1 (WfCtx.consTerm hS).hasType_star hG_symm)
  have hconv_symm : ∀ u v, BetaConv (.app (.app P_symm u) v) (.app (.app R_s1_s2 v) u) :=
    fun u v ↦ by
      have h1 : PTerm.substT0 u (.lam .term boolStreamTy (.app (.app R_s1_s2 (.tvar 0)) (.tvar 1)))
          = .lam .term boolStreamTy (.app (.app R_s1_s2 (.tvar 0)) u.shiftT1) := by
        simp only [boolStreamTy, substT0_def, subst_lam_term, subst_streamType, subst_boolType,
          subst_app, subst_R_s1_s2, subst_tvar, liftSubstT_zero, liftSubstT_succ, substT0Env_zero]
      have h2 : PTerm.substT0 v (.app (.app R_s1_s2 (.tvar 0)) u.shiftT1) =
          .app (.app R_s1_s2 v) u := by
        simp only [substT0_app, substT0_R_s1_s2, substT0_tvar_zero, substT0_shiftT1]
      exact stepApp1 (betaTerm_eq h1) (betaTerm_eq h2)
  exact hasType_liftFromR4 hP_symm hG_symm (fun x y ↦ by
      simp only [subst_app, subst_R_s1_s2, subst_tvar]; exact hconv_symm x y)
    (.conv hasType_mkR4_true_false (HasType.app_arr (HasType.app_arr hP_symm hasType_s1Stream)
      hasType_s2Stream) isSort_star (hconv_symm s1Stream s2Stream).symm)
    (.conv hasType_mkR4_true_true (HasType.app_arr (HasType.app_arr hP_symm hasType_s2Stream)
      hasType_s1Stream) isSort_star (hconv_symm s2Stream s1Stream).symm)
    (.conv hasType_mkR4_false_false (HasType.app_arr (HasType.app_arr hP_symm hasType_t1Stream)
      hasType_t2Stream) isSort_star (hconv_symm t1Stream t2Stream).symm)
    (.conv hasType_mkR4_false_true (HasType.app_arr (HasType.app_arr hP_symm hasType_t2Stream)
      hasType_t1Stream) isSort_star (hconv_symm t2Stream t1Stream).symm)

private lemma hasType_stepPf_s1_s2 : HasType [] stepPf_s1_s2 stepBisimTy := by
  have hS := hasType_boolStreamTy
  have hS1 : HasType [(.term, boolStreamTy)] boolStreamTy .star := .weakTerm hS hS
  let Γ₂ : Ctx := [(.term, boolStreamTy), (.term, boolStreamTy)]
  have hΓ₂ : WfCtx Γ₂ := .consTerm hS1
  have hx2 : HasType Γ₂ (.tvar 1) boolStreamTy := .weakTerm (.varTerm hS) hS1
  have hy2 : HasType Γ₂ (.tvar 0) boolStreamTy := .varTerm hS1
  have hR2 := hΓ₂.hasType_of_nil hasType_R_s1_s2
  let G_step := andType (leibnizEq boolType (.app (hdStream boolType) (.tvar 1))
      (.app (hdStream boolType) (.tvar 0)))
    (.app (.app R_s1_s2 (.app (tlStream boolType) (.tvar 1))) (.app (tlStream boolType) (.tvar 0)))
  have hhd2 := hasType_hdStream hΓ₂.hasType_boolType
  have htl2 := hasType_tlStream hΓ₂.hasType_boolType
  have hG_step := hasType_prodType
    (hasType_leibnizEq hΓ₂.hasType_boolType (HasType.app_arr hhd2 hx2) (HasType.app_arr hhd2 hy2))
    (HasType.app_arr (HasType.app_arr hR2 (HasType.app_arr htl2 hx2)) (HasType.app_arr htl2 hy2))
  have hP_step : HasType [] P_step (arr boolStreamTy (arr boolStreamTy .star)) :=
    .lam_arrTK hS (.arrTK hS .ax) (.lam_arrTK hS1 (WfCtx.consTerm hS).hasType_star hG_step)
  have hconv_step : ∀ u v, BetaConv (.app (.app P_step u) v)
      (andType (leibnizEq boolType (.app (hdStream boolType) u) (.app (hdStream boolType) v))
        (.app (.app R_s1_s2 (.app (tlStream boolType) u)) (.app (tlStream boolType) v))) :=
    fun u v ↦ by
      have h1 : PTerm.substT0 u (.lam .term boolStreamTy G_step) =
          .lam .term boolStreamTy (andType (leibnizEq boolType (.app (hdStream boolType) u.shiftT1)
              (.app (hdStream boolType) (.tvar 0)))
            (.app (.app R_s1_s2 (.app (tlStream boolType) u.shiftT1))
              (.app (tlStream boolType) (.tvar 0)))) := by
        simp only [G_step, boolStreamTy, substT0_def, subst_lam_term, subst_streamType,
          subst_prodType, subst_leibnizEq, subst_app, subst_hdStream, subst_tlStream,
          subst_boolType, subst_R_s1_s2, subst_tvar, liftSubstT_zero, liftSubstT_succ,
          substT0Env_zero]
      have h2 : PTerm.substT0 v (andType (leibnizEq boolType (.app (hdStream boolType) u.shiftT1)
            (.app (hdStream boolType) (.tvar 0)))
          (.app (.app R_s1_s2 (.app (tlStream boolType) u.shiftT1))
            (.app (tlStream boolType) (.tvar 0)))) =
          andType (leibnizEq boolType (.app (hdStream boolType) u) (.app (hdStream boolType) v))
            (.app (.app R_s1_s2 (.app (tlStream boolType) u)) (.app (tlStream boolType) v)) := by
        simp only [substT0_prodType, substT0_leibnizEq, substT0_app, substT0_R_s1_s2,
          substT0_shiftT1, substT0_tvar_zero]
        simp only [substT0_def, subst_hdStream, subst_tlStream, subst_boolType]
      exact stepApp1 (betaTerm_eq h1) (betaTerm_eq h2)
  have mkStep : ∀ {a b r : PTerm}, HasType [] a boolStreamTy → HasType [] b boolStreamTy →
      BetaConv (.app (hdStream boolType) a) (.app (hdStream boolType) b) →
      HasType [] r (.app (.app R_s1_s2 (.app (tlStream boolType) a))
        (.app (tlStream boolType) b)) →
      HasType [] (stepPairProof a b r) (.app (.app P_step a) b) :=
    fun {a b r} ha hb hhdEq hr ↦ by
      have hhd0 := hasType_hdStream hasType_boolType
      have htl0 := hasType_tlStream hasType_boolType
      exact .conv (hasType_app_prodPair
        (hasType_leibnizEq hasType_boolType (HasType.app_arr hhd0 ha) (HasType.app_arr hhd0 hb))
        (HasType.app_arr (HasType.app_arr hasType_R_s1_s2 (HasType.app_arr htl0 ha))
          (HasType.app_arr htl0 hb))
        (leibnizOfBetaConv hasType_boolType (HasType.app_arr hhd0 ha) (HasType.app_arr hhd0 hb)
          hhdEq) hr) (HasType.app_arr (HasType.app_arr hP_step ha) hb) isSort_star
        (hconv_step a b).symm
  have htl0 := hasType_tlStream hasType_boolType
  exact hasType_liftFromR4 hP_step hG_step
    (fun x y ↦ by
      simp only [subst_prodType, subst_leibnizEq, subst_app, subst_hdStream, subst_tlStream,
        subst_boolType, subst_R_s1_s2, subst_tvar]; exact hconv_step x y)
    (mkStep hasType_s1Stream hasType_s2Stream (betaConv_hd_s1Stream.trans betaConv_hd_s2Stream.symm)
      hasType_mkR4_false_true)
    (mkStep hasType_s2Stream hasType_s1Stream (betaConv_hd_s2Stream.trans betaConv_hd_s1Stream.symm)
      hasType_mkR4_false_false)
    (mkStep hasType_t1Stream hasType_t2Stream
      (betaConv_hd_tl_s1Stream.trans betaConv_hd_tl_s2Stream.symm)
      (.conv hasType_mkR4_true_true (HasType.app_arr (HasType.app_arr hasType_R_s1_s2
          (HasType.app_arr htl0 hasType_t1Stream)) (HasType.app_arr htl0 hasType_t2Stream))
        isSort_star ((BetaConv.app (BetaConv.app (.refl R_s1_s2) betaConv_tl_tl_s1Stream)
          betaConv_tl_tl_s2Stream).symm)))
    (mkStep hasType_t2Stream hasType_t1Stream
      (betaConv_hd_tl_s2Stream.trans betaConv_hd_tl_s1Stream.symm)
      (.conv hasType_mkR4_true_false (HasType.app_arr (HasType.app_arr hasType_R_s1_s2
          (HasType.app_arr htl0 hasType_t2Stream)) (HasType.app_arr htl0 hasType_t1Stream))
        isSort_star ((BetaConv.app (BetaConv.app (.refl R_s1_s2) betaConv_tl_tl_s2Stream)
          betaConv_tl_tl_s1Stream).symm)))

private lemma hasType_bisimPf_s1_s2 :
    HasType [] bisimPf_s1_s2 (isBisimStream boolType R_s1_s2) := by
  have h1 := hasType_app_prodPair hasType_symmBisimTy hasType_stepBisimTy
    hasType_symmPf_s1_s2 hasType_stepPf_s1_s2
  have heq : prodType symmBisimTy stepBisimTy = isBisimStream boolType R_s1_s2 := by
    rw [isBisimStream_def, symmBisimTy, stepBisimTy, boolStreamTy]
    simp only [shiftT1_boolType, shiftT1_R_s1_s2]
  rwa [heq] at h1

/-- Explicit closed $\lambda P2$ witness that $R_{s_1, s_2}$ is a bisimulation and relates $s_1$
and $s_2$, inhabiting `bisimStream boolType s1Stream s2Stream`
(Part (1) of Theorem 4.3, `SBpaper.tex`, lines 1271–1275). -/
def s1_bisim_s2_term : PTerm :=
  .lam .ctor .star (.lam .term (.pi .ctor (arr boolStreamTy (arr boolStreamTy .star))
      (arr (isBisimStream boolType (.cvar 0))
        (arr (.app (.app (.cvar 0) s1Stream) s2Stream) (.cvar 1))))
    (.app (.app (.app (.tvar 0) R_s1_s2) bisimPf_s1_s2) (mkR4 true true s1Stream s2Stream)))

/-- **Part (1) of Theorem 4.3** (`SBpaper.tex`, lines 1271–1275): `s1_bisim_s2_term` is a closed
$\lambda P2$ proof of $s_1 \sim s_2$. -/
theorem hasType_s1_bisim_s2 :
    HasType [] s1_bisim_s2_term (bisimStream boolType s1Stream s2Stream) := by
  let K := PTerm.pi .ctor (arr boolStreamTy (arr boolStreamTy .star))
    (arr (isBisimStream boolType (.cvar 0)) (arr (.app (.app (.cvar 0) s1Stream) s2Stream)
      (.cvar 1)))
  have hBisimTy := hasType_bisimStream hasType_boolType hasType_s1Stream hasType_s2Stream
  have hRK : HasType [(.ctor, .star)] (arr boolStreamTy (arr boolStreamTy .star)) .box :=
    .arrTK (.weakCtor hasType_boolStreamTy .ax)
      (.arrTK (.weakCtor hasType_boolStreamTy .ax) (HasType.varCtor .ax).wfCtx.hasType_star)
  have hR0 : HasType ((.ctor, arr boolStreamTy (arr boolStreamTy .star)) :: [(.ctor, .star)])
      (.cvar 0) (arr (streamType boolType) (arr (streamType boolType) .star)) := by
    simpa only [shiftC1_arr, boolStreamTy, shiftC1_streamType, shiftC1_boolType, shiftC1_star] using
      HasType.varCtor hRK
  have hK : HasType [(.ctor, .star)] K .star :=
    .piCT hRK (.arrTT (hasType_isBisimStream (.weakCtor (.weakCtor hasType_boolType .ax) hRK) hR0)
      (.arrTT (HasType.app_arr (HasType.app_arr hR0 (.weakCtor (.weakCtor hasType_s1Stream .ax)
        hRK)) (.weakCtor (.weakCtor hasType_s2Stream .ax) hRK))
        (.weakCtor (.varCtor .ax) hRK)))
  have hΓ_in : WfCtx [(.term, K), (.ctor, .star)] := .consTerm hK
  have hk : HasType [(.term, K), (.ctor, .star)] (.tvar 0) K := by
    have hK_shift : K.shiftT1 = K := by
      have h1 := hK.subst_congr_lookup (σt₁ := fun n ↦ .tvar (Nat.succ n)) (σt₂ := tvar)
        (σc₁ := cvar) (σc₂ := cvar) (fun _ _ hk ↦ nomatch hk)
        (fun | 0, _, _ => rfl | _ + 1, _, hk => nomatch hk)
      rw [shiftT1_def, ← subst_eq_ren (fun _ ↦ rfl) (fun _ ↦ rfl) K]; exact h1.trans (subst_id K)
    simpa only [hK_shift] using HasType.varTerm hK
  have hkR : HasType [(.term, K), (.ctor, .star)] (.app (.tvar 0) R_s1_s2)
      (arr (isBisimStream boolType R_s1_s2)
        (arr (.app (.app R_s1_s2 s1Stream) s2Stream) (.cvar 0))) := by
    have h1 := HasType.appCtor hk (hΓ_in.hasType_of_nil hasType_R_s1_s2)
    have hty : PTerm.substC0 R_s1_s2 (arr (isBisimStream boolType (.cvar 0))
          (arr (.app (.app (.cvar 0) s1Stream) s2Stream) (.cvar 1))) =
        arr (isBisimStream boolType R_s1_s2)
          (arr (.app (.app R_s1_s2 s1Stream) s2Stream) (.cvar 0)) := by
      have hs1 : PTerm.substC0 R_s1_s2 s1Stream = s1Stream := rfl
      have hs2 : PTerm.substC0 R_s1_s2 s2Stream = s2Stream := rfl
      rw [substC0_arr, substC0_isBisimStream, substC0_boolType, substC0_arr, substC0_app,
        substC0_app, substC0_cvar_zero, substC0_cvar_succ, hs1, hs2]
    rwa [hty] at h1
  exact .lamCtor hBisimTy isSort_star (.lam_arrTT hK (.varCtor .ax)
    (HasType.app_arr (HasType.app_arr hkR (hΓ_in.hasType_of_nil hasType_bisimPf_s1_s2))
      (hΓ_in.hasType_of_nil hasType_mkR4_true_true)))

private def noRedex : PTerm → Bool
  | .app (.lam _ _ _) _ => false
  | .app f a => noRedex f && noRedex a
  | .pi _ U T => noRedex U && noRedex T
  | .lam _ U b => noRedex U && noRedex b
  | _ => true

private lemma not_betaStep_of_noRedex {M N : PTerm} (h0 : noRedex M = true) (hs : BetaStep M N) :
    False := by
  induction M generalizing N with
  | star | box | tvar _ | cvar _ => cases hs
  | pi _ _ _ ihU ihT =>
    cases hs with
    | piDom _ _ h => exact ihU (Bool.and_eq_true _ _ |>.mp h0).1 h
    | piBody _ _ h => exact ihT (Bool.and_eq_true _ _ |>.mp h0).2 h
  | lam _ _ _ ihU ihb =>
    cases hs with
    | lamDom _ _ h => exact ihU (Bool.and_eq_true _ _ |>.mp h0).1 h
    | lamBody _ _ h => exact ihb (Bool.and_eq_true _ _ |>.mp h0).2 h
  | app f _ ihf iha =>
    cases f with
    | lam _ _ _ => cases h0
    | _ =>
      cases hs with
      | appLeft _ h => exact ihf (Bool.and_eq_true _ _ |>.mp h0).1 h
      | appRight _ h => exact iha (Bool.and_eq_true _ _ |>.mp h0).2 h

private lemma eq_of_reflTransGen_noRedex {M N : PTerm} (h0 : noRedex M = true)
    (h : Relation.ReflTransGen BetaStep M N) : N = M := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact (not_betaStep_of_noRedex h0 hs).elim

/-- Normal-form $\beta$-inconvertibility $s_1 \neq_\beta s_2$ (Footnote 5 of Theorem 4.3,
`SBpaper.tex`, lines 1288–1289). -/
theorem not_betaConv_s1Stream_s2Stream : ¬ BetaConv s1Stream s2Stream := by
  intro h
  rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  have heq : s1Stream = s2Stream :=
    (eq_of_reflTransGen_noRedex rfl h₁).symm.trans (eq_of_reflTransGen_noRedex rfl h₂)
  cases heq

end BooleanStreamsAndBisim


end

end LambdaP2

end Papers.arxiv_2603_04014
