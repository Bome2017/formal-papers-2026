module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01898.EncodedLogic

/-!
# Internal Representability of BRA Functions (Theorem 12, Sections 5.6 & 8.7)

This module proves Guard's Theorem 12 (internal representability / formalized Σ₁-completeness for
equations of primitive recursive functions) for every function symbol in Church's grammar:

- For every unary function `f : Fun₁`, there is an explicit `repFun₁ f : Fun₁` (Guard's `D_f`)
  such that BRA proves `thmT(D_f(x)) = code(f(num(x)) = num(f(x)))` for every term `x`.
- For every binary function `g : Fun₂`, there is an explicit `repFun₂ g : Fun₂` (Guard's `D_g`)
  such that BRA proves `thmT(D_g(x, y)) = code(g(num(x), num(y)) = num(g(x, y)))` for all `x, y`.

In particular, instantiating `repFun₁` at `thmT` and `repFun₂` at `subFun` supplies Steps 1 and 2
of Gödel's Second Incompleteness Theorem (Section 7 of Coquand, `arXiv:2606.01898`).

## Main definitions

- `repFun₁`, `repFun₂`: constructive proof-synthesizing functors `D_f : Fun₁` and `D_g : Fun₂`.

## Main results

- `thmT_repFun₁`: internal representability of every `f : Fun₁`.
- `thmT_repFun₂`: internal representability of every `g : Fun₂`.
-/

public section

namespace Papers.arxiv_2606_01898

private theorem simSubstT_of_closed (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) {t : Term}
    (hc : ClosedT t) : simSubstT k₁ t₁ k₂ t₂ t = t := by
  induction t with
  | O => rfl
  | var _ => exact False.elim hc
  | ap₁ _ _ ih => simp only [simSubstT_ap₁, ih hc]
  | ap₂ _ _ _ iha ihb => simp only [simSubstT_ap₂, iha hc.1, ihb hc.2]

/-! ### Constructive proof-synthesizing functors `repFun₁` and `repFun₂` -/

mutual
  /-- Guard's proof-synthesizing unary functor `D_f : Fun₁` (Theorem 12): on input `x`, builds a
      derivation code of `f(num(x)) = num(f(x))`. -/
  @[expose] def repFun₁ : Fun₁ → Fun₁
    | .s => encEqRefl₁ (comp₁ num .s)
    | .o => mkPair₁ (const₁ tagAx1) num
    | .u => mkPair₁ (const₁ tagAx2) num
    | .C g f₁ f₂ =>
      let cg := codeFun₂Fun g
      let cf₁ := codeFun₁Fun f₁
      let cf₂ := codeFun₁Fun f₂
      let cC := codeFun₁Fun (.C g f₁ f₂)
      let f₁Num := mkAp1₁ cf₁ num
      let f₂Num := mkAp1₁ cf₂ num
      let numF₁ := comp₁ num f₁
      let numF₂ := comp₁ num f₂
      let t₀ := mkAp1₁ cC num
      let t₁ := mkAp2₁ cg f₁Num f₂Num
      let t₂ := mkAp2₁ cg numF₁ f₂Num
      let t₃ := mkAp2₁ cg numF₁ numF₂
      let t₄ := comp₁ num (.C g f₁ f₂)
      let p₁ := mkPair₁ (const₁ tagAx8) (mkPair₁ cg (mkPair₁ cf₁ (mkPair₁ cf₂ num)))
      let p₂ := encEqCongL₁ cg f₁Num numF₁ f₂Num (repFun₁ f₁)
      let p₃ := encEqCongR₁ cg f₂Num numF₂ numF₁ (repFun₁ f₂)
      let p₄ := Fun₁.C (repFun₂ g) f₁ f₂
      encEqTrans₁ t₀ t₁ t₄ p₁ (encEqTrans₁ t₁ t₂ t₄ p₂ (encEqTrans₁ t₂ t₃ t₄ p₃ p₄))

  /-- Guard's proof-synthesizing binary functor `D_g : Fun₂` (Theorem 12): on input `(x, y)`,
      builds a derivation code of `g(num(x), num(y)) = num(g(x, y))`. -/
  @[expose] def repFun₂ : Fun₂ → Fun₂
    | .v => pairWith (mkPair₁ (const₁ tagAx3) (mkPair₁ (comp₁ num fst) (comp₁ num snd)))
    | .R f g₁ g₂ =>
      let h := Fun₂.R f g₁ g₂
      let cf := codeFun₁Fun f
      let cg₁ := codeFun₂Fun g₁
      let cg₂ := codeFun₂Fun g₂
      let ch := codeFun₂Fun h
      -- Base functor on `x`: chains `ax9` with `D_f(x)`.
      let b₀ := mkAp2₁ ch num .o
      let b₁ := mkAp1₁ cf num
      let b₂ := comp₁ num f
      let bp₁ := mkPair₁ (const₁ tagAx9) (mkPair₁ cf (mkPair₁ cg₁ (mkPair₁ cg₂ num)))
      let bp₂ := repFun₁ f
      let baseFun := encEqTrans₁ b₀ b₁ b₂ bp₁ bp₂
      -- Step functor on `st = ⟨⟨x, k⟩, r⟩` where `r = D_h(x, k)`.
      let stX := comp₁ fst fst
      let stK := comp₁ snd fst
      let stRec := snd
      let numX := comp₁ num stX
      let numK := comp₁ num stK
      let stG2 := Fun₁.C g₂ stX stK
      let stH := Fun₁.C h stX stK
      let g₂Num := mkAp2₁ cg₂ numX numK
      let hNum := mkAp2₁ ch numX numK
      let numG2 := comp₁ num stG2
      let numH := comp₁ num stH
      let s₀ := mkAp2₁ ch numX (mkAp1₁ codeSFun numK)
      let s₁ := mkAp2₁ cg₁ g₂Num hNum
      let s₂ := mkAp2₁ cg₁ numG2 hNum
      let s₃ := mkAp2₁ cg₁ numG2 numH
      let s₄ := comp₁ num (.C g₁ stG2 stH)
      let sp₁ := mkPair₁ (const₁ tagAx10)
        (mkPair₁ cf (mkPair₁ cg₁ (mkPair₁ cg₂ (mkPair₁ numX numK))))
      let sp₂ := encEqCongL₁ cg₁ g₂Num numG2 hNum (.C (repFun₂ g₂) stX stK)
      let sp₃ := encEqCongR₁ cg₁ hNum numH numG2 stRec
      let sp₄ := Fun₁.C (repFun₂ g₁) stG2 stH
      let stepFun := encEqTrans₁ s₀ s₁ s₄ sp₁
        (encEqTrans₁ s₁ s₂ s₄ sp₂ (encEqTrans₁ s₂ s₃ s₄ sp₃ sp₄))
      Fun₂.R baseFun (pairWith stepFun) pair
end

/-! ### Proof of Theorem 12 (`thmT_repFun₁` and `thmT_repFun₂`) -/

private def imp_comp₁_eq (f g : Fun₁) {P : Formula} {st u : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ g st) u))) :
    Deriv (.imp P (.eq (.ap₁ (comp₁ f g) st) (.ap₁ f u))) :=
  impEqTrans (impLift P (comp₁_eq f g st)) (impCong₁ f hg)

private def imp_C_eq (g : Fun₂) (f₁ f₂ : Fun₁) {P : Formula} {st u₁ u₂ : Term}
    (h₁ : Deriv (.imp P (.eq (.ap₁ f₁ st) u₁)))
    (h₂ : Deriv (.imp P (.eq (.ap₁ f₂ st) u₂))) :
    Deriv (.imp P (.eq (.ap₁ (.C g f₁ f₂) st) (.ap₂ g u₁ u₂))) :=
  impEqTrans (impLift P (.ax_C g f₁ f₂ st)) (impCong₂ g h₁ h₂)

mutual
  /-- Theorem 12 (unary case): for every `f : Fun₁` and `x : Term`, BRA proves
      `thmT(repFun₁ f (x)) = code(f(num(x)) = num(f(x)))`. -/
  def thmT_repFun₁ : (f : Fun₁) → (x : Term) →
      Deriv (.eq (.ap₁ thmT (.ap₁ (repFun₁ f) x))
        (.ap₂ pair (numeral tagEq)
          (.ap₂ pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ f) (.ap₁ num x)))
                     (.ap₁ num (.ap₁ f x)))))
    | .s, x =>
      let P := Formula.eq .O .O
      let hArg : Deriv (.eq (.ap₁ (repFun₁ .s) x) (encEqReflTerm (.ap₁ num (.ap₁ .s x)))) :=
        .mp (imp_encEqRefl₁_eq (comp₁ num .s) (impLift P (comp₁_eq num .s x))) (eqRefl .O)
      let hThm := .mp (imp_thmT_encEqRefl (impLift P (isTerm_num (.ap₁ .s x)))) (eqRefl .O)
      let hLhs := eqCongR pair (numeral tagEq)
        (eqCongL pair (.ap₁ num (.ap₁ .s x)) (num_at_S x))
      eqTrans (eqCong₁ thmT hArg) (eqTrans hThm hLhs)
    | .o, x =>
      let P := Formula.eq .O .O
      let hArg : Deriv (.eq (.ap₁ (repFun₁ .o) x) (.ap₂ pair (numeral tagAx1) (.ap₁ num x))) :=
        .mp (imp_mkPair₁_eq (const₁ tagAx1) num (impLift P (const₁_eq tagAx1 x))
          (impLift P (eqRefl (.ap₁ num x)))) (eqRefl .O)
      let hThm := .mp (imp_thmT_at_ax1 (impLift P (isTerm_num x))) (eqRefl .O)
      let hRhs := eqCongR pair (numeral tagEq)
        (eqCongR pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .o) (.ap₁ num x)))
          (eqSymm (eqTrans (eqCong₁ num (.ax_o x)) num_at_O)))
      eqTrans (eqCong₁ thmT hArg) (eqTrans hThm hRhs)
    | .u, x =>
      let P := Formula.eq .O .O
      let hArg : Deriv (.eq (.ap₁ (repFun₁ .u) x) (.ap₂ pair (numeral tagAx2) (.ap₁ num x))) :=
        .mp (imp_mkPair₁_eq (const₁ tagAx2) num (impLift P (const₁_eq tagAx2 x))
          (impLift P (eqRefl (.ap₁ num x)))) (eqRefl .O)
      let hThm := .mp (imp_thmT_at_ax2 (impLift P (isTerm_num x))) (eqRefl .O)
      let hRhs := eqCongR pair (numeral tagEq)
        (eqCongR pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .u) (.ap₁ num x)))
          (eqSymm (eqCong₁ num (.ax_u x))))
      eqTrans (eqCong₁ thmT hArg) (eqTrans hThm hRhs)
    | .C g f₁ f₂, x =>
      let P := Formula.eq .O .O
      let nx := Term.ap₁ num x
      let uf₁ := Term.ap₁ f₁ x
      let uf₂ := Term.ap₁ f₂ x
      let nuf₁ := Term.ap₁ num uf₁
      let nuf₂ := Term.ap₁ num uf₂
      let uC := Term.ap₁ (.C g f₁ f₂) x
      let nuC := Term.ap₁ num uC
      let ut₃ := Term.ap₂ pair (numeral tagAp2) (.ap₂ pair (codeFun₂ g) (.ap₂ pair nuf₁ nuf₂))
      -- Term evaluations of all intermediate sub-functors at `x`
      let hcg := impLift P (codeFun₂Fun_eq g x)
      let hcf₁ := impLift P (codeFun₁Fun_eq f₁ x)
      let hcf₂ := impLift P (codeFun₁Fun_eq f₂ x)
      let hcC := impLift P (codeFun₁Fun_eq (.C g f₁ f₂) x)
      let hnx := impLift P (eqRefl nx)
      let hF₁Num := imp_mkAp1₁_eq (codeFun₁Fun f₁) num hcf₁ hnx
      let hF₂Num := imp_mkAp1₁_eq (codeFun₁Fun f₂) num hcf₂ hnx
      let hNumF₁ := impLift P (comp₁_eq num f₁ x)
      let hNumF₂ := impLift P (comp₁_eq num f₂ x)
      let ht₀ := imp_mkAp1₁_eq (codeFun₁Fun (.C g f₁ f₂)) num hcC hnx
      let ht₁ := imp_mkAp2₁_eq (codeFun₂Fun g) _ _ hcg hF₁Num hF₂Num
      let ht₂ := imp_mkAp2₁_eq (codeFun₂Fun g) _ _ hcg hNumF₁ hF₂Num
      let ht₃ := imp_mkAp2₁_eq (codeFun₂Fun g) _ _ hcg hNumF₁ hNumF₂
      let ht₄ := impLift P (comp₁_eq num (.C g f₁ f₂) x)
      let up₁ := Term.ap₂ pair (numeral tagAx8)
        (.ap₂ pair (codeFun₂ g) (.ap₂ pair (codeFun₁ f₁) (.ap₂ pair (codeFun₁ f₂) nx)))
      let hp₁Eq : Deriv (.imp P (.eq (.ap₁ (mkPair₁ (const₁ tagAx8) (mkPair₁ (codeFun₂Fun g)
            (mkPair₁ (codeFun₁Fun f₁) (mkPair₁ (codeFun₁Fun f₂) num)))) x) up₁)) :=
        imp_mkPair₁_eq _ _ (impLift P (const₁_eq tagAx8 x))
          (imp_mkPair₁_eq _ _ hcg (imp_mkPair₁_eq _ _ hcf₁ (imp_mkPair₁_eq _ _ hcf₂ hnx)))
      let hp₂Eq := imp_encEqCongL₁_eq (codeFun₂Fun g) _ _ _ (repFun₁ f₁)
        hcg hF₁Num hNumF₁ hF₂Num (impLift P (eqRefl (.ap₁ (repFun₁ f₁) x)))
      let hp₃Eq := imp_encEqCongR₁_eq (codeFun₂Fun g) _ _ _ (repFun₁ f₂)
        hcg hF₂Num hNumF₂ hNumF₁ (impLift P (eqRefl (.ap₁ (repFun₁ f₂) x)))
      let hp₄Eq : Deriv (.imp P (.eq (.ap₁ (.C (repFun₂ g) f₁ f₂) x)
          (.ap₂ (repFun₂ g) uf₁ uf₂))) :=
        impLift P (.ax_C (repFun₂ g) f₁ f₂ x)
      let hStep3Eq := imp_encEqTrans₁_eq _ _ _ _ _ ht₂ ht₃ ht₄ hp₃Eq hp₄Eq
      let hStep2Eq := imp_encEqTrans₁_eq _ _ _ _ _ ht₁ ht₂ ht₄ hp₂Eq hStep3Eq
      let hFullEq := imp_encEqTrans₁_eq _ _ _ _ _ ht₀ ht₁ ht₄ hp₁Eq hStep2Eq
      -- Well-formedness proofs
      let hIg := impLift P (isFun₂_codeFun₂ g)
      let hIf₁ := impLift P (isFun₁_codeFun₁ f₁)
      let hIf₂ := impLift P (isFun₁_codeFun₁ f₂)
      let hInx := impLift P (isTerm_num x)
      let hIF₁Num := imp_isTerm_ap₁ hIf₁ hInx
      let hIF₂Num := imp_isTerm_ap₁ hIf₂ hInx
      let hINumF₁ := impLift P (isTerm_num uf₁)
      let hINumF₂ := impLift P (isTerm_num uf₂)
      let hIt₀ := imp_isTerm_ap₁ (impLift P (isFun₁_codeFun₁ (.C g f₁ f₂))) hInx
      let hIt₁ := imp_isTerm_ap₂ hIg hIF₁Num hIF₂Num
      let hIt₂ := imp_isTerm_ap₂ hIg hINumF₁ hIF₂Num
      let hIt₃ := imp_isTerm_ap₂ hIg hINumF₁ hINumF₂
      let hIt₄ := impLift P (isTerm_num uC)
      -- Internal verification of the 4 steps
      let hThm1 := imp_thmT_at_ax8 hIg hIf₁ hIf₂ hInx
      let hThm2 := imp_thmT_encEqCongL hIg hIF₁Num hINumF₁ hIF₂Num (impLift P (thmT_repFun₁ f₁ x))
      let hThm3 := imp_thmT_encEqCongR hIg hIF₂Num hINumF₂ hINumF₁ (impLift P (thmT_repFun₁ f₂ x))
      let hThm4 : Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ (repFun₂ g) uf₁ uf₂))
          (.ap₂ pair (numeral tagEq) (.ap₂ pair ut₃ nuC)))) :=
        impLift P (eqTrans (thmT_repFun₂ g uf₁ uf₂)
          (eqCongR pair (numeral tagEq)
            (eqCongR pair ut₃ (eqSymm (eqCong₁ num (.ax_C g f₁ f₂ x))))))
      let hChain3 := imp_thmT_encEqTrans hIt₂ hIt₃ hIt₄ hThm3 hThm4
      let hChain2 := imp_thmT_encEqTrans hIt₁ hIt₂ hIt₄ hThm2 hChain3
      let hChain1 := imp_thmT_encEqTrans hIt₀ hIt₁ hIt₄ hThm1 hChain2
      .mp (impEqTrans (impCong₁ thmT hFullEq) hChain1) (eqRefl .O)

  /-- Theorem 12 (binary case): for every `g : Fun₂` and `x, y : Term`, BRA proves
      `thmT(repFun₂ g (x, y)) = code(g(num(x), num(y)) = num(g(x, y)))`. -/
  def thmT_repFun₂ : (g : Fun₂) → (x y : Term) →
      Deriv (.eq (.ap₁ thmT (.ap₂ (repFun₂ g) x y))
        (.ap₂ pair (numeral tagEq)
          (.ap₂ pair (.ap₂ pair (numeral tagAp2)
                       (.ap₂ pair (codeFun₂ g) (.ap₂ pair (.ap₁ num x) (.ap₁ num y))))
                     (.ap₁ num (.ap₂ g x y)))))
    | .v, x, y =>
      let P := Formula.eq .O .O
      let xy := Term.ap₂ pair x y
      let hPair : Deriv (.eq (.ap₂ (repFun₂ .v) x y)
          (.ap₁ (mkPair₁ (const₁ tagAx3) (mkPair₁ (comp₁ num fst) (comp₁ num snd))) xy)) :=
        pairWith_eq _ x y
      let hFst : Deriv (.imp P (.eq (.ap₁ (comp₁ num fst) xy) (.ap₁ num x))) :=
        impLift P (eqTrans (comp₁_eq num fst xy) (eqCong₁ num (fst_pair x y)))
      let hSnd : Deriv (.imp P (.eq (.ap₁ (comp₁ num snd) xy) (.ap₁ num y))) :=
        impLift P (eqTrans (comp₁_eq num snd xy) (eqCong₁ num (snd_pair x y)))
      let hEval := .mp (imp_mkPair₁_eq (const₁ tagAx3) _ (impLift P (const₁_eq tagAx3 xy))
        (imp_mkPair₁_eq _ _ hFst hSnd)) (eqRefl .O)
      let hThm := .mp (imp_thmT_at_ax3 (impLift P (isTerm_num x)) (impLift P (isTerm_num y)))
        (eqRefl .O)
      let hRhs := eqCongR pair (numeral tagEq)
        (eqCongR pair (.ap₂ pair (numeral tagAp2)
            (.ap₂ pair (codeFun₂ .v) (.ap₂ pair (.ap₁ num x) (.ap₁ num y))))
          (eqSymm (eqCong₁ num (.ax_v x y))))
      eqTrans (eqCong₁ thmT (eqTrans hPair hEval)) (eqTrans hThm hRhs)
    | .R f g₁ g₂, x, y =>
      let h := Fun₂.R f g₁ g₂
      let D := repFun₂ h
      let cf := codeFun₁Fun f
      let cg₁ := codeFun₂Fun g₁
      let cg₂ := codeFun₂Fun g₂
      let ch := codeFun₂Fun h
      let v0 := Term.var 0
      let v1 := Term.var 1
      let A : Formula := .eq (.ap₁ thmT (.ap₂ D v0 v1))
        (.ap₂ pair (numeral tagEq)
          (.ap₂ pair (.ap₂ pair (numeral tagAp2)
                       (.ap₂ pair (codeFun₂ h) (.ap₂ pair (.ap₁ num v0) (.ap₁ num v1))))
                     (.ap₁ num (.ap₂ h v0 v1))))
      -- Base case: `y = O`
      let hBaseRaw : Deriv (.eq (.ap₁ thmT (.ap₂ D v0 .O))
          (.ap₂ pair (numeral tagEq)
            (.ap₂ pair (.ap₂ pair (numeral tagAp2)
                         (.ap₂ pair (codeFun₂ h) (.ap₂ pair (.ap₁ num v0) (.ap₁ num .O))))
                       (.ap₁ num (.ap₂ h v0 .O))))) :=
        let P := Formula.eq .O .O
        let nv0 := Term.ap₁ num v0
        let hcf := impLift P (codeFun₁Fun_eq f v0)
        let hcg₁ := impLift P (codeFun₂Fun_eq g₁ v0)
        let hcg₂ := impLift P (codeFun₂Fun_eq g₂ v0)
        let hch := impLift P (codeFun₂Fun_eq h v0)
        let hnv0 := impLift P (eqRefl nv0)
        let hO := impLift P (.ax_o v0)
        let hb₀ := imp_mkAp2₁_eq ch num .o hch hnv0 hO
        let hb₁ := imp_mkAp1₁_eq cf num hcf hnv0
        let hb₂ := impLift P (comp₁_eq num f v0)
        let hbp₁ := imp_mkPair₁_eq _ _ (impLift P (const₁_eq tagAx9 v0))
          (imp_mkPair₁_eq _ _ hcf (imp_mkPair₁_eq _ _ hcg₁ (imp_mkPair₁_eq _ _ hcg₂ hnv0)))
        let hbp₂ := impLift P (eqRefl (.ap₁ (repFun₁ f) v0))
        let hBaseEval := .mp (imp_encEqTrans₁_eq _ _ _ _ _ hb₀ hb₁ hb₂ hbp₁ hbp₂) (eqRefl .O)
        let hBaseUnf := eqTrans (.ax_R_base _ _ _ v0) hBaseEval
        let hIf := impLift P (isFun₁_codeFun₁ f)
        let hIg₁ := impLift P (isFun₂_codeFun₂ g₁)
        let hIg₂ := impLift P (isFun₂_codeFun₂ g₂)
        let hIh := impLift P (isFun₂_codeFun₂ h)
        let hInv0 := impLift P (isTerm_num v0)
        let hIb₀ := imp_isTerm_ap₂ hIh hInv0 (impLift P isTerm_O)
        let hIb₁ := imp_isTerm_ap₁ hIf hInv0
        let hIb₂ := impLift P (isTerm_num (.ap₁ f v0))
        let hAx9 := imp_thmT_at_ax9 hIf hIg₁ hIg₂ hInv0
        let hDf := impLift P (thmT_repFun₁ f v0)
        let hChain := .mp (imp_thmT_encEqTrans hIb₀ hIb₁ hIb₂ hAx9 hDf) (eqRefl .O)
        let hFix := eqCongR pair (numeral tagEq) (eqCong₂ pair
          (eqCongR pair (numeral tagAp2) (eqCongR pair (codeFun₂ h)
            (eqCongR pair nv0 (eqSymm num_at_O))))
          (eqSymm (eqCong₁ num (.ax_R_base f g₁ g₂ v0))))
        eqTrans (eqCong₁ thmT hBaseUnf) (eqTrans hChain hFix)
      let hBase : Deriv (substF 1 .O A) := by
        have hcF : ClosedT (codeFun₂ h) := closedT_codeFun_both.2 h
        simpa only [A, v0, v1, substF_eq, substT_O, substT_var, substT_ap₁, substT_ap₂,
          substT_numeral, substT_of_closedT hcF, Nat.zero_ne_one, ↓reduceIte] using hBaseRaw
      -- Step case: `A ⊃ A[s(v1)/v1]`
      let hStepRaw : Deriv (.imp A (.eq (.ap₁ thmT (.ap₂ D v0 (.ap₁ .s v1)))
          (.ap₂ pair (numeral tagEq)
            (.ap₂ pair (.ap₂ pair (numeral tagAp2)
                         (.ap₂ pair (codeFun₂ h)
                           (.ap₂ pair (.ap₁ num v0) (.ap₁ num (.ap₁ .s v1)))))
                       (.ap₁ num (.ap₂ h v0 (.ap₁ .s v1))))))) :=
        let st := Term.ap₂ pair (.ap₂ pair v0 v1) (.ap₂ D v0 v1)
        let stX := comp₁ fst fst
        let stK := comp₁ snd fst
        let stRec := snd
        let numX := comp₁ num stX
        let numK := comp₁ num stK
        let stG2 := Fun₁.C g₂ stX stK
        let stH := Fun₁.C h stX stK
        let g₂Num := mkAp2₁ cg₂ numX numK
        let hNum := mkAp2₁ ch numX numK
        let numG2 := comp₁ num stG2
        let numH := comp₁ num stH
        let s₀ := mkAp2₁ ch numX (mkAp1₁ codeSFun numK)
        let s₁ := mkAp2₁ cg₁ g₂Num hNum
        let s₂ := mkAp2₁ cg₁ numG2 hNum
        let s₃ := mkAp2₁ cg₁ numG2 numH
        let s₄ := comp₁ num (.C g₁ stG2 stH)
        let sp₁ := mkPair₁ (const₁ tagAx10)
          (mkPair₁ cf (mkPair₁ cg₁ (mkPair₁ cg₂ (mkPair₁ numX numK))))
        let sp₂ := encEqCongL₁ cg₁ g₂Num numG2 hNum (.C (repFun₂ g₂) stX stK)
        let sp₃ := encEqCongR₁ cg₁ hNum numH numG2 stRec
        let sp₄ := Fun₁.C (repFun₂ g₁) stG2 stH
        let stepFun := encEqTrans₁ s₀ s₁ s₄ sp₁
          (encEqTrans₁ s₁ s₂ s₄ sp₂ (encEqTrans₁ s₂ s₃ s₄ sp₃ sp₄))
        -- Target terms at `st`
        let nv0 := Term.ap₁ num v0
        let ug₂ := Term.ap₂ g₂ v0 v1
        let uh := Term.ap₂ h v0 v1
        -- Projection evaluations on `st`
        let hFstSt := impLift A (fst_pair (.ap₂ pair v0 v1) (.ap₂ D v0 v1))
        let hStX : Deriv (.imp A (.eq (.ap₁ stX st) v0)) :=
          impEqTrans (imp_comp₁_eq fst fst hFstSt) (impLift A (fst_pair v0 v1))
        let hStK : Deriv (.imp A (.eq (.ap₁ stK st) v1)) :=
          impEqTrans (imp_comp₁_eq snd fst hFstSt) (impLift A (snd_pair v0 v1))
        let hStRec : Deriv (.imp A (.eq (.ap₁ stRec st) (.ap₂ D v0 v1))) :=
          impLift A (snd_pair (.ap₂ pair v0 v1) (.ap₂ D v0 v1))
        let hNumX := imp_comp₁_eq num stX hStX
        let hNumK := imp_comp₁_eq num stK hStK
        let hStG2 := imp_C_eq g₂ stX stK hStX hStK
        let hStH := imp_C_eq h stX stK hStX hStK
        let hNumG2 := imp_comp₁_eq num stG2 hStG2
        let hNumH := imp_comp₁_eq num stH hStH
        let hcf := impLift A (codeFun₁Fun_eq f st)
        let hcg₁ := impLift A (codeFun₂Fun_eq g₁ st)
        let hcg₂ := impLift A (codeFun₂Fun_eq g₂ st)
        let hch := impLift A (codeFun₂Fun_eq h st)
        let hcS := impLift A (codeFun₁Fun_eq .s st)
        let hG₂Num := imp_mkAp2₁_eq cg₂ numX numK hcg₂ hNumX hNumK
        let hHNum := imp_mkAp2₁_eq ch numX numK hch hNumX hNumK
        let hs₀ := imp_mkAp2₁_eq ch numX (mkAp1₁ codeSFun numK) hch hNumX
          (imp_mkAp1₁_eq codeSFun numK hcS hNumK)
        let hs₁ := imp_mkAp2₁_eq cg₁ g₂Num hNum hcg₁ hG₂Num hHNum
        let hs₂ := imp_mkAp2₁_eq cg₁ numG2 hNum hcg₁ hNumG2 hHNum
        let hs₃ := imp_mkAp2₁_eq cg₁ numG2 numH hcg₁ hNumG2 hNumH
        let hs₄ := imp_comp₁_eq num (.C g₁ stG2 stH) (imp_C_eq g₁ stG2 stH hStG2 hStH)
        let hsp₁ := imp_mkPair₁_eq _ _ (impLift A (const₁_eq tagAx10 st))
          (imp_mkPair₁_eq _ _ hcf (imp_mkPair₁_eq _ _ hcg₁ (imp_mkPair₁_eq _ _ hcg₂
            (imp_mkPair₁_eq _ _ hNumX hNumK))))
        let hsp₂ := imp_encEqCongL₁_eq cg₁ g₂Num numG2 hNum (.C (repFun₂ g₂) stX stK)
          hcg₁ hG₂Num hNumG2 hHNum (imp_C_eq (repFun₂ g₂) stX stK hStX hStK)
        let hsp₃ := imp_encEqCongR₁_eq cg₁ hNum numH numG2 stRec
          hcg₁ hHNum hNumH hNumG2 hStRec
        let hsp₄ := imp_C_eq (repFun₂ g₁) stG2 stH hStG2 hStH
        let hStepEq3 := imp_encEqTrans₁_eq s₂ s₃ s₄ sp₃ sp₄ hs₂ hs₃ hs₄ hsp₃ hsp₄
        let hStepEq2 := imp_encEqTrans₁_eq s₁ s₂ s₄ sp₂ _ hs₁ hs₂ hs₄ hsp₂ hStepEq3
        let hStepEq1 := imp_encEqTrans₁_eq s₀ s₁ s₄ sp₁ _ hs₀ hs₁ hs₄ hsp₁ hStepEq2
        let hUnfD : Deriv (.imp A (.eq (.ap₂ D v0 (.ap₁ .s v1)) (.ap₁ stepFun st))) :=
          impLift A (eqTrans (.ax_R_step _ (pairWith stepFun) pair v0 v1)
            (pairWith_eq stepFun (.ap₂ pair v0 v1) (.ap₂ D v0 v1)))
        -- Well-formedness proofs
        let hIf := impLift A (isFun₁_codeFun₁ f)
        let hIg₁ := impLift A (isFun₂_codeFun₂ g₁)
        let hIg₂ := impLift A (isFun₂_codeFun₂ g₂)
        let hIh := impLift A (isFun₂_codeFun₂ h)
        let hInv0 := impLift A (isTerm_num v0)
        let hInv1 := impLift A (isTerm_num v1)
        let hIG₂Num := imp_isTerm_ap₂ hIg₂ hInv0 hInv1
        let hIHNum := imp_isTerm_ap₂ hIh hInv0 hInv1
        let hINug₂ := impLift A (isTerm_num ug₂)
        let hINuh := impLift A (isTerm_num uh)
        let hIs₀ := imp_isTerm_ap₂ hIh hInv0
          (imp_isTerm_ap₁ (impLift A (isFun₁_codeFun₁ .s)) hInv1)
        let hIs₁ := imp_isTerm_ap₂ hIg₁ hIG₂Num hIHNum
        let hIs₂ := imp_isTerm_ap₂ hIg₁ hINug₂ hIHNum
        let hIs₃ := imp_isTerm_ap₂ hIg₁ hINug₂ hINuh
        let hIs₄ := impLift A (isTerm_num (.ap₂ g₁ ug₂ uh))
        -- Internal verification of the 4 steps under IH `A`
        let hThm1 := imp_thmT_at_ax10 hIf hIg₁ hIg₂ hInv0 hInv1
        let hThm2 := imp_thmT_encEqCongL hIg₁ hIG₂Num hINug₂ hIHNum
          (impLift A (thmT_repFun₂ g₂ v0 v1))
        let hThm3 := imp_thmT_encEqCongR hIg₁ hIHNum hINuh hINug₂ (impRefl A)
        let hThm4 := impLift A (thmT_repFun₂ g₁ ug₂ uh)
        let hChain3 := imp_thmT_encEqTrans hIs₂ hIs₃ hIs₄ hThm3 hThm4
        let hChain2 := imp_thmT_encEqTrans hIs₁ hIs₂ hIs₄ hThm2 hChain3
        let hChain1 := imp_thmT_encEqTrans hIs₀ hIs₁ hIs₄ hThm1 hChain2
        let hFix := impLift A (eqCongR pair (numeral tagEq) (eqCong₂ pair
          (eqCongR pair (numeral tagAp2) (eqCongR pair (codeFun₂ h)
            (eqCongR pair nv0 (eqSymm (num_at_S v1)))))
          (eqSymm (eqCong₁ num (.ax_R_step f g₁ g₂ v0 v1)))))
        impEqTrans (impCong₁ thmT (impEqTrans hUnfD hStepEq1)) (impEqTrans hChain1 hFix)
      let hStep : Deriv (.imp A (substF 1 (.ap₁ .s (.var 1)) A)) := by
        have hcF : ClosedT (codeFun₂ h) := closedT_codeFun_both.2 h
        simpa only [A, v0, v1, substF_eq, substT_var, substT_ap₁, substT_ap₂, substT_numeral,
          substT_of_closedT hcF, Nat.zero_ne_one, ↓reduceIte] using hStepRaw
      let hAll : Deriv A := .ruleIndNat 1 hBase hStep
      let hInst := ruleInst2 (k₁ := 0) (k₂ := 1) (by decide) x y hAll
      by
        have hcF : ClosedT (codeFun₂ h) := closedT_codeFun_both.2 h
        have hNum : ∀ k, simSubstT 0 x 1 y (numeral k) = numeral k :=
          fun k ↦ simSubstT_of_closed 0 x 1 y (closedT_numeral k)
        simpa only [A, v0, v1, simSubstF_eq, simSubstT_var, simSubstT_ap₁, simSubstT_ap₂, hNum,
          simSubstT_of_closed _ _ _ _ hcF, Nat.one_ne_zero, ↓reduceIte] using hInst
end

end Papers.arxiv_2606_01898
