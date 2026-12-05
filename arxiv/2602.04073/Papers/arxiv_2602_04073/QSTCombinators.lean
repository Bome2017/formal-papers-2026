module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_04073.Logics

/-!
# Generic Hilbert Combinators, Footnote 14, and Bound-Variable $\alpha$-Equivalence

Formalizes generic Hilbert and $\mathsf{C2}$ deduction combinators (`HSys`, `C2Sys`), Footnote 14
($\Box_{\mathrm{ST}} \equiv \Box$ and embedding $\mathsf{C2} \subseteq \mathsf{QST}$ without
Rule 17), syntactic operator depth, and capture-avoiding $\alpha$-equivalence (`Formula.AlphaEquiv`)
for Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`).

## Main declarations

* `Papers.arxiv_2602_04073.QSTWithoutRule17Proves.necST_iff_nec`,
  `Papers.arxiv_2602_04073.C2Proves.toQSTWithoutRule17`: Footnote 14 and $\mathsf{C2}$
  embedding.
* `Papers.arxiv_2602_04073.Formula.depth`, `Papers.arxiv_2602_04073.Formula.AlphaEquiv`:
  operator depth and bound-variable $\alpha$-equivalence with substitution composition laws.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` line 581 (Footnote 14) and Section 3 syntactic preliminaries.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Generic Hilbert Combinators and Footnote 14 -/

/-- Fresh variable strictly greater than `N` and every element of finite set `S`. -/
def extFresh (N : ℕ) (S : Finset ℕ) : ℕ :=
  (insert N S).max' ⟨N, Finset.mem_insert_self N S⟩ + 1

theorem le_extFresh (N : ℕ) (S : Finset ℕ) : N ≤ extFresh N S :=
  Nat.le_succ_of_le (Finset.le_max' (insert N S) N (Finset.mem_insert_self N S))

theorem extFresh_notMem (N : ℕ) (S : Finset ℕ) :
    ∀ u ∈ S, u ≠ extFresh N S := fun _ hu heq ↦
  Nat.lt_irrefl _ (Nat.lt_succ_of_le
    (Finset.le_max' (insert N S) _ (heq ▸ Finset.mem_insert_of_mem hu)))

/-- Classical Hilbert-system interface providing tautology instances and modus ponens. -/
structure HSys {s : LangSig} (P : Formula s → Prop) : Prop where
  /-- Propositional tautology instances. -/
  pl : ∀ {θ : Formula s}, θ.IsTautologyInstance → P θ
  /-- Modus ponens rule. -/
  mp : ∀ {α β : Formula s}, P α → P (.imp α β) → P β

theorem HSys.taut {s : LangSig} {P : Formula s → Prop} (H : HSys P) (p : PForm5)
    (a b c d : Formula s := .top)
    (hp : ∀ b₀ b₁ b₂ b₃ : Bool, p.eval b₀ b₁ b₂ b₃ = true := by decide) :
    P (p.inst a b c d) := H.pl (p.isTautologyInstance a b c d hp)

theorem HSys.top {s : LangSig} {P : Formula s → Prop} (H : HSys P) :
    P (.top : Formula s) := H.taut .top

theorem HSys.id {s : LangSig} {P : Formula s → Prop} (H : HSys P) (α : Formula s) :
    P (.imp α α) := H.taut (.imp .v0 .v0) α

theorem HSys.wk {s : LangSig} {P : Formula s → Prop} (H : HSys P) (α : Formula s)
    {β : Formula s} (h : P β) : P (.imp α β) :=
  H.mp h (H.taut (.imp .v1 (.imp .v0 .v1)) α β)

theorem HSys.tr {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β γ : Formula s}
    (h₁ : P (.imp α β)) (h₂ : P (.imp β γ)) : P (.imp α γ) :=
  H.mp h₂ (H.mp h₁ (H.taut (.imp (.imp .v0 .v1) (.imp (.imp .v1 .v2) (.imp .v0 .v2))) α β γ))

theorem HSys.swap {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β γ : Formula s}
    (h : P (.imp α (.imp β γ))) : P (.imp β (.imp α γ)) :=
  H.mp h (H.taut (.imp (.imp .v0 (.imp .v1 .v2)) (.imp .v1 (.imp .v0 .v2))) α β γ)

theorem HSys.impAnd {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β γ : Formula s}
    (h : P (.imp α (.imp β γ))) : P (.imp (α.and β) γ) :=
  H.mp h (H.taut (.imp (.imp .v0 (.imp .v1 .v2)) (.imp (.and .v0 .v1) .v2)) α β γ)

theorem HSys.andImp {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β γ : Formula s}
    (h : P (.imp (α.and β) γ)) : P (.imp α (.imp β γ)) :=
  H.mp h (H.taut (.imp (.imp (.and .v0 .v1) .v2) (.imp .v0 (.imp .v1 .v2))) α β γ)

theorem HSys.andIntro {s : LangSig} {P : Formula s → Prop} (H : HSys P) {γ α β : Formula s}
    (h₁ : P (.imp γ α)) (h₂ : P (.imp γ β)) : P (.imp γ (α.and β)) :=
  H.mp h₂ (H.mp h₁ (H.taut
    (.imp (.imp .v0 .v1) (.imp (.imp .v0 .v2) (.imp .v0 (.and .v1 .v2)))) γ α β))

theorem HSys.orElim {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β γ : Formula s}
    (h₁ : P (.imp α γ)) (h₂ : P (.imp β γ)) : P (.imp (α.or β) γ) :=
  H.mp h₂ (H.mp h₁ (H.taut
    (.imp (.imp .v0 .v2) (.imp (.imp .v1 .v2) (.imp (.or .v0 .v1) .v2))) α β γ))

theorem HSys.contra {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β : Formula s}
    (h : P (.imp α β)) : P (.imp (.neg β) (.neg α)) :=
  H.mp h (H.taut (.imp (.imp .v0 .v1) (.imp (.neg .v1) (.neg .v0))) α β)

theorem HSys.ctxMP {s : LangSig} {P : Formula s → Prop} (H : HSys P) {γ α β : Formula s}
    (h₁ : P (.imp γ α)) (h₂ : P (.imp γ (.imp α β))) : P (.imp γ β) :=
  H.mp h₂ (H.mp h₁ (H.taut
    (.imp (.imp .v0 .v1) (.imp (.imp .v0 (.imp .v1 .v2)) (.imp .v0 .v2))) γ α β))

theorem HSys.iffRefl {s : LangSig} {P : Formula s → Prop} (H : HSys P) (α : Formula s) :
    P (α.iff α) := H.taut (.iff .v0 .v0) α

theorem HSys.iffIntro {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β : Formula s}
    (h₁ : P (.imp α β)) (h₂ : P (.imp β α)) : P (α.iff β) :=
  H.mp h₂ (H.mp h₁ (H.taut (.imp (.imp .v0 .v1) (.imp (.imp .v1 .v0) (.iff .v0 .v1))) α β))

theorem HSys.iffMp1 {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β : Formula s}
    (h : P (α.iff β)) : P (.imp α β) :=
  H.mp h (H.taut (.imp (.iff .v0 .v1) (.imp .v0 .v1)) α β)

theorem HSys.iffMp2 {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β : Formula s}
    (h : P (α.iff β)) : P (.imp β α) :=
  H.mp h (H.taut (.imp (.iff .v0 .v1) (.imp .v1 .v0)) α β)

theorem HSys.iffSymm {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β : Formula s}
    (h : P (α.iff β)) : P (β.iff α) := H.iffIntro (H.iffMp2 h) (H.iffMp1 h)

theorem HSys.iffTrans {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β γ : Formula s}
    (h₁ : P (α.iff β)) (h₂ : P (β.iff γ)) : P (α.iff γ) :=
  H.iffIntro (H.tr (H.iffMp1 h₁) (H.iffMp1 h₂)) (H.tr (H.iffMp2 h₂) (H.iffMp2 h₁))

theorem HSys.iffNeg {s : LangSig} {P : Formula s → Prop} (H : HSys P) {α β : Formula s}
    (h : P (α.iff β)) : P ((Formula.neg α).iff (.neg β)) :=
  H.iffIntro (H.contra (H.iffMp2 h)) (H.contra (H.iffMp1 h))

theorem HSys.iffImp {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {α₁ α₂ β₁ β₂ : Formula s} (hα : P (α₁.iff α₂)) (hβ : P (β₁.iff β₂)) :
    P ((Formula.imp α₁ β₁).iff (.imp α₂ β₂)) :=
  H.mp hβ (H.mp hα (H.taut
    (.imp (.iff .v0 .v1) (.imp (.iff .v2 .v3) (.iff (.imp .v0 .v2) (.imp .v1 .v3))))
    α₁ α₂ β₁ β₂))

theorem HSys.ctxIffIntro {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α β : Formula s} (h₁ : P (.imp γ (.imp α β))) (h₂ : P (.imp γ (.imp β α))) :
    P (.imp γ (α.iff β)) :=
  H.mp h₂ (H.mp h₁ (H.taut
    (.imp (.imp .v0 (.imp .v1 .v2)) (.imp (.imp .v0 (.imp .v2 .v1)) (.imp .v0 (.iff .v1 .v2))))
    γ α β))

theorem HSys.ctxIffMp1 {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α β : Formula s} (h : P (.imp γ (α.iff β))) : P (.imp γ (.imp α β)) :=
  H.mp h (H.taut (.imp (.imp .v0 (.iff .v1 .v2)) (.imp .v0 (.imp .v1 .v2))) γ α β)

theorem HSys.ctxIffMp2 {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α β : Formula s} (h : P (.imp γ (α.iff β))) : P (.imp γ (.imp β α)) :=
  H.mp h (H.taut (.imp (.imp .v0 (.iff .v1 .v2)) (.imp .v0 (.imp .v2 .v1))) γ α β)

theorem HSys.ctxIffSymm {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α β : Formula s} (h : P (.imp γ (α.iff β))) : P (.imp γ (β.iff α)) :=
  H.ctxIffIntro (H.ctxIffMp2 h) (H.ctxIffMp1 h)

theorem HSys.ctxIffTrans {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α β δ : Formula s} (h₁ : P (.imp γ (α.iff β))) (h₂ : P (.imp γ (β.iff δ))) :
    P (.imp γ (α.iff δ)) :=
  H.mp h₂ (H.mp h₁ (H.taut
    (.imp (.imp .v0 (.iff .v1 .v2)) (.imp (.imp .v0 (.iff .v2 .v3)) (.imp .v0 (.iff .v1 .v3))))
    γ α β δ))

theorem HSys.ctxIffNeg {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α β : Formula s} (h : P (.imp γ (α.iff β))) :
    P (.imp γ ((Formula.neg α).iff (.neg β))) :=
  H.mp h (H.taut (.imp (.imp .v0 (.iff .v1 .v2)) (.imp .v0 (.iff (.neg .v1) (.neg .v2)))) γ α β)

theorem HSys.ctxIffImp {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {γ α₁ α₂ β₁ β₂ : Formula s} (hα : P (.imp γ (α₁.iff α₂))) (hβ : P (.imp γ (β₁.iff β₂))) :
    P (.imp γ ((Formula.imp α₁ β₁).iff (.imp α₂ β₂))) :=
  H.ctxIffTrans
    (H.mp hα (H.taut (.imp (.imp .v0 (.iff .v1 .v2))
      (.imp .v0 (.iff (.imp .v1 .v3) (.imp .v2 .v3)))) γ α₁ α₂ β₁))
    (H.mp hβ (H.taut (.imp (.imp .v0 (.iff .v2 .v3))
      (.imp .v0 (.iff (.imp .v1 .v2) (.imp .v1 .v3)))) γ α₂ β₁ β₂))

/-- Propositional conditional logic $\mathsf{C2}$ Hilbert-system interface extending `HSys`. -/
structure C2Sys {s : LangSig} (P : Formula s → Prop) : Prop extends HSys P where
  /-- Embedding of `C2Proves`. -/
  c2 : ∀ {θ : Formula s}, C2Proves θ → P θ
  /-- Conditional agglomeration/necessitation rule. -/
  cnec : ∀ φ ψs χ, P (.imp (Formula.conjList ψs) χ) →
    P (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))

theorem C2Sys.mono {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (α : Formula s) {β γ : Formula s} (h : P (.imp β γ)) : P (.imp (.would α β) (.would α γ)) := by
  have h1 : P (.imp (Formula.conjList [β]) γ) := by
    rw [Formula.conjList_cons, Formula.conjList_nil]
    exact C.tr (C.taut (.imp (.and .v0 .top) .v0) β) h
  have h2 := C.cnec α [β] γ h1
  rw [List.map_cons, List.map_nil, Formula.conjList_cons, Formula.conjList_nil] at h2
  exact C.tr (C.taut (.imp .v0 (.and .v0 .top)) (.would α β)) h2

theorem C2Sys.wouldMap2 {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (α : Formula s) {ψ₁ ψ₂ χ : Formula s} (h : P (.imp (ψ₁.and ψ₂) χ)) :
    P (.imp ((Formula.would α ψ₁).and (.would α ψ₂)) (.would α χ)) := by
  have h1 : P (.imp (Formula.conjList [ψ₁, ψ₂]) χ) := by
    rw [Formula.conjList_cons, Formula.conjList_cons, Formula.conjList_nil]
    exact C.tr (C.taut (.imp (.and .v0 (.and .v1 .top)) (.and .v0 .v1)) ψ₁ ψ₂) h
  have h2 := C.cnec α [ψ₁, ψ₂] χ h1
  rw [List.map_cons, List.map_cons, List.map_nil, Formula.conjList_cons,
    Formula.conjList_cons, Formula.conjList_nil] at h2
  exact C.tr (C.taut (.imp (.and .v0 .v1) (.and .v0 (.and .v1 .top)))
    (.would α ψ₁) (.would α ψ₂)) h2

theorem C2Sys.wouldMP {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    {γ α β δ : Formula s} (h₁ : P (.imp γ (.would α β)))
    (h₂ : P (.imp γ (.would α (.imp β δ)))) : P (.imp γ (.would α δ)) :=
  C.tr (C.andIntro h₁ h₂) (C.wouldMap2 α (C.taut (.imp (.and .v0 (.imp .v0 .v1)) .v1) β δ))

theorem C2Sys.wouldIntro {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (φ : Formula s) {χ : Formula s} (h : P χ) : P (.would φ χ) :=
  C.mp (C.c2 (.idAx φ)) (C.mono φ (C.wk φ h))

theorem C2Sys.wouldImpOfIff {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    {φ₁ φ₂ ψ₁ ψ₂ : Formula s} (hφ : P (φ₁.iff φ₂)) (hψ : P (.imp ψ₁ ψ₂)) :
    P (.imp (.would φ₁ ψ₁) (.would φ₂ ψ₂)) := by
  have h12 := C.mp (C.c2 (.idAx φ₁)) (C.mono φ₁ (C.iffMp1 hφ))
  have h21 := C.mp (C.c2 (.idAx φ₂)) (C.mono φ₂ (C.iffMp2 hφ))
  exact C.tr (C.mp h21 (C.mp h12 (C.mp (C.c2 (.cso φ₁ φ₂ ψ₁)) (C.taut
    (.imp (.imp (.and .v0 (.and .v1 .v2)) .v3) (.imp .v0 (.imp .v1 (.imp .v2 .v3))))
    (.would φ₁ φ₂) (.would φ₂ φ₁) (.would φ₁ ψ₁) (.would φ₂ ψ₁))))) (C.mono φ₂ hψ)

theorem C2Sys.iffWould {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    {φ₁ φ₂ ψ₁ ψ₂ : Formula s} (hφ : P (φ₁.iff φ₂)) (hψ : P (ψ₁.iff ψ₂)) :
    P ((Formula.would φ₁ ψ₁).iff (.would φ₂ ψ₂)) :=
  C.iffIntro (C.wouldImpOfIff hφ (C.iffMp1 hψ)) (C.wouldImpOfIff (C.iffSymm hφ) (C.iffMp2 hψ))

theorem C2Sys.nestedWouldMono {s : LangSig} {P : Formula s → Prop} (C : C2Sys P) :
    ∀ (αs : List (Formula s)) {ψ χ : Formula s},
      P (.imp ψ χ) → P (.imp (Formula.nestedWould αs ψ) (Formula.nestedWould αs χ))
  | [], _, _, h => by simpa only [Formula.nestedWould_nil] using h
  | α :: αs, _, _, h => by
      simpa only [Formula.nestedWould_cons] using C.mono α (C.nestedWouldMono αs h)

theorem c2Sys {s : LangSig} : C2Sys (@C2Proves s) :=
  ⟨⟨C2Proves.pl, C2Proves.mp⟩, id, C2Proves.cnec⟩

/-- Footnote 14 (`main.tex` line 581): $\Box_{\mathrm{ST}}\phi \coloneqq (\neg\phi > \phi)$ is
provably equivalent in $\mathsf{C2}$ to $\Box\phi \coloneqq (\neg\phi > \bot)$. -/
theorem C2Proves.necST_iff_nec {s : LangSig} (φ : Formula s) :
    C2Proves ((Formula.necST φ).iff (.nec φ)) := by
  rw [Formula.necST_def, Formula.nec_def]
  have hm := C2Proves.would_map2 (.neg φ) (c2Sys.taut (.imp (.and .v0 (.neg .v0)) .bot) φ)
  exact c2Sys.iffIntro (c2Sys.mp (.idAx (.neg φ)) (c2Sys.swap (c2Sys.andImp hm)))
    (C2Proves.would_mono (.neg φ) (c2Sys.taut (.imp .bot .v0) φ))

/-- Footnote 14 (`main.tex` line 581) dual: $\Diamond_{\mathrm{ST}}\phi$ is provably equivalent
in $\mathsf{C2}$ to $\Diamond\phi \coloneqq \neg(\phi > \bot)$. -/
theorem C2Proves.posST_iff_pos {s : LangSig} (φ : Formula s) :
    C2Proves ((Formula.posST φ).iff (.pos φ)) := by
  rw [Formula.posST_def, Formula.pos_def]
  have h1 := C2Proves.necST_iff_nec (.neg φ); rw [Formula.nec_def] at h1
  exact c2Sys.iffNeg (c2Sys.iffTrans h1
    (c2Sys.iffWould (c2Sys.taut (.iff (.neg (.neg .v0)) .v0) φ) (c2Sys.iffRefl .bot)))

theorem qst0H : HSys QSTWithoutRule17Proves :=
  ⟨QSTWithoutRule17Proves.pl, QSTWithoutRule17Proves.mp⟩

/-- Derivation of $\phi > \phi$ in `QSTWithoutRule17Proves` (Rule 14 + Item 3). -/
theorem QSTWithoutRule17Proves.idAx (φ : Formula .withEq) :
    QSTWithoutRule17Proves (.would φ φ) :=
  .mp (by rw [Formula.necST_def]; exact .cnec _ (qst0H.id φ)) (.necImpWould φ φ)

private theorem QSTWithoutRule17Proves.would_exfalso (φ α β : Formula .withEq) :
    QSTWithoutRule17Proves (.imp (.would φ α) (.imp (.would φ (.neg α)) (.would φ β))) := by
  have h1 : QSTWithoutRule17Proves (.necST (.imp (.neg φ) (.imp φ β))) := by
    rw [Formula.necST_def]; exact .cnec _ (qst0H.taut (.imp (.neg .v0) (.imp .v0 .v1)) φ β)
  have hn := qst0H.tr (.mp h1 (.kNec (.neg φ) (.imp φ β))) (.necImpWould φ β)
  have hp := QSTWithoutRule17Proves.posWouldCons φ α; rw [Formula.posST_def] at hp
  exact .mp hn (.mp hp (qst0H.taut
    (.imp (.imp (.neg .v0) (.imp .v1 (.neg .v2))) (.imp (.imp .v0 .v3) (.imp .v1 (.imp .v2 .v3))))
    (.necST (.neg φ)) (.would φ α) (.would φ (.neg α)) (.would φ β)))

/-- Conditional monotonicity in `QSTWithoutRule17Proves`. -/
theorem QSTWithoutRule17Proves.would_mono {ψ χ : Formula .withEq} (φ : Formula .withEq)
    (h : QSTWithoutRule17Proves (.imp ψ χ)) :
    QSTWithoutRule17Proves (.imp (.would φ ψ) (.would φ χ)) := by
  have hor := QSTWithoutRule17Proves.mp
    (.cnec φ (.mp h (qst0H.taut (.imp (.imp .v0 .v1) (.or .v1 (.neg .v0))) ψ χ)))
    (.wouldOr φ χ (.neg ψ))
  exact .mp (.would_exfalso φ ψ χ) (.mp hor (qst0H.taut
    (.imp (.or .v2 .v1) (.imp (.imp .v0 (.imp .v1 .v2)) (.imp .v0 .v2)))
    (.would φ ψ) (.would φ (.neg ψ)) (.would φ χ)))

/-- Conditional excluded middle $(\phi > \psi) \vee (\phi > \neg\psi)$ in
`QSTWithoutRule17Proves` (Rule 14 + Item 5). -/
theorem QSTWithoutRule17Proves.cem (φ ψ : Formula .withEq) :
    QSTWithoutRule17Proves ((Formula.would φ ψ).or (.would φ (.neg ψ))) :=
  .mp (.cnec φ (qst0H.taut (.or .v0 (.neg .v0)) ψ)) (.wouldOr φ ψ (.neg ψ))

private theorem QSTWithoutRule17Proves.would_and (φ ψ χ : Formula .withEq) :
    QSTWithoutRule17Proves (.imp ((Formula.would φ ψ).and (.would φ χ)) (.would φ (ψ.and χ))) := by
  have hor1 := QSTWithoutRule17Proves.mp
    (.cnec φ (qst0H.taut (.or (.and .v0 .v1) (.or (.neg .v0) (.neg .v1))) ψ χ))
    (.wouldOr φ (ψ.and χ) ((Formula.neg ψ).or (.neg χ)))
  have hex1 := qst0H.mp (.would_exfalso φ ψ (ψ.and χ)) (qst0H.taut
    (.imp (.imp .v0 (.imp .v1 .v2)) (.imp .v1 (.imp .v0 (.imp .v3 .v2))))
    (.would φ ψ) (.would φ (.neg ψ)) (.would φ (ψ.and χ)) (.would φ χ))
  have hex2 := qst0H.mp (.would_exfalso φ χ (ψ.and χ)) (qst0H.taut
    (.imp (.imp .v0 (.imp .v1 .v2)) (.imp .v1 (.imp .v3 (.imp .v0 .v2))))
    (.would φ χ) (.would φ (.neg χ)) (.would φ (ψ.and χ)) (.would φ ψ))
  exact qst0H.impAnd (qst0H.mp hor1 (qst0H.orElim
    (qst0H.taut (.imp .v0 (.imp .v1 (.imp .v2 .v0))) (.would φ (ψ.and χ)) (.would φ ψ) (.would φ χ))
    (qst0H.tr (.wouldOr φ (.neg ψ) (.neg χ)) (qst0H.orElim hex1 hex2))))

/-- Conditional agglomeration rule (`rule:cnec`) in `QSTWithoutRule17Proves`. -/
theorem QSTWithoutRule17Proves.cnecList (φ : Formula .withEq) (ψs : List (Formula .withEq))
    (χ : Formula .withEq) (h : QSTWithoutRule17Proves (.imp (Formula.conjList ψs) χ)) :
    QSTWithoutRule17Proves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ)) := by
  suffices hagg : ∀ θs : List (Formula .withEq), QSTWithoutRule17Proves
      (.imp (Formula.conjList (θs.map (Formula.would φ))) (.would φ (Formula.conjList θs))) from
    qst0H.tr (hagg ψs) (.would_mono φ h)
  intro θs; induction θs with
  | nil => simp only [List.map_nil, Formula.conjList_nil]; exact qst0H.wk .top (.cnec φ qst0H.top)
  | cons θ θs ih =>
      simp only [List.map_cons, Formula.conjList_cons]
      exact qst0H.impAnd (qst0H.swap (qst0H.tr ih (qst0H.swap (qst0H.andImp (.would_and φ θ _)))))

/-- Embedding of $\mathsf{C2}$ into `QSTWithoutRule17Proves`. -/
theorem C2Proves.toQSTWithoutRule17 {φ : Formula .withEq} (h : C2Proves φ) :
    QSTWithoutRule17Proves φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact qst0H.mp (.cso α β γ) (qst0H.taut
      (.imp (.imp (.and .v0 .v1) (.imp .v2 .v3)) (.imp (.and .v0 (.and .v1 .v2)) .v3))
      (.would α β) (.would β α) (.would α γ) (.would β γ))
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnecList α ψs χ ih

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QST}$. -/
theorem C2Proves.toQST {φ : Formula .withEq} (h : C2Proves φ) : QSTProves φ :=
  h.toQSTWithoutRule17.toQST

/-- Footnote 14 (`main.tex` line 581): $\Box_{\mathrm{ST}}\phi \equiv \Box\phi$ in
`QSTWithoutRule17Proves`. -/
theorem QSTWithoutRule17Proves.necST_iff_nec (φ : Formula .withEq) :
    QSTWithoutRule17Proves ((Formula.necST φ).iff (.nec φ)) :=
  (C2Proves.necST_iff_nec φ).toQSTWithoutRule17

/-- Footnote 14 (`main.tex` line 581): $\Diamond_{\mathrm{ST}}\phi \equiv \Diamond\phi$ in
`QSTWithoutRule17Proves`. -/
theorem QSTWithoutRule17Proves.posST_iff_pos (φ : Formula .withEq) :
    QSTWithoutRule17Proves ((Formula.posST φ).iff (.pos φ)) :=
  (C2Proves.posST_iff_pos φ).toQSTWithoutRule17

/-- Footnote 14 (`main.tex` line 581): $\Box_{\mathrm{ST}}\phi \equiv \Box\phi$ in
$\mathsf{QST}$. -/
theorem QSTProves.necST_iff_nec (φ : Formula .withEq) :
    QSTProves ((Formula.necST φ).iff (.nec φ)) :=
  (QSTWithoutRule17Proves.necST_iff_nec φ).toQST

/-- Footnote 14 (`main.tex` line 581): $\Diamond_{\mathrm{ST}}\phi \equiv \Diamond\phi$ in
$\mathsf{QST}$. -/
theorem QSTProves.posST_iff_pos (φ : Formula .withEq) :
    QSTProves ((Formula.posST φ).iff (.pos φ)) :=
  (QSTWithoutRule17Proves.posST_iff_pos φ).toQST


/-! ### Formula Depth, Bound-Variable $\alpha$-Equivalence, and Substitution Composition -/

/-- Syntactic operator depth of a formula `φ : Formula s`, invariant under variable renaming. -/
def Formula.depth {s : LangSig} : Formula s → ℕ
  | .pred _ _ _ | .extra _ => 0
  | .neg φ | .all _ φ => φ.depth + 1
  | .imp φ ψ | .would φ ψ => max φ.depth ψ.depth + 1

@[simp] theorem Formula.depth_pred {s : LangSig} (n i : ℕ) (xs : Fin n → ℕ) :
    (Formula.pred n i xs : Formula s).depth = 0 := by rfl
@[simp] theorem Formula.depth_extra {s : LangSig} (a : ExtraAtom s) :
    (Formula.extra a).depth = 0 := by rfl
@[simp] theorem Formula.depth_neg {s : LangSig} (φ : Formula s) :
    (Formula.neg φ).depth = φ.depth + 1 := by rfl
@[simp] theorem Formula.depth_imp {s : LangSig} (φ ψ : Formula s) :
    (Formula.imp φ ψ).depth = max φ.depth ψ.depth + 1 := by rfl
@[simp] theorem Formula.depth_would {s : LangSig} (φ ψ : Formula s) :
    (Formula.would φ ψ).depth = max φ.depth ψ.depth + 1 := by rfl
@[simp] theorem Formula.depth_all {s : LangSig} (x : ℕ) (φ : Formula s) :
    (Formula.all x φ).depth = φ.depth + 1 := by rfl

@[simp] theorem Formula.depth_subst {s : LangSig} (σ : ℕ → ℕ) (φ : Formula s) :
    (φ.subst σ).depth = φ.depth := by
  induction φ generalizing σ with
  | pred _ _ _ | extra _ => simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | would _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all x φ ih => rw [subst_all, depth_all, depth_all, ih]

@[simp] theorem Formula.depth_substSingle {s : LangSig} (φ : Formula s) (x y : ℕ) :
    (φ.substSingle x y).depth = φ.depth := by rw [substSingle_def, depth_subst]

/-- Bound-variable $\alpha$-equivalence between formulas of signature `s`. -/
inductive Formula.AlphaEquiv {s : LangSig} : Formula s → Formula s → Prop
  | pred (n i : ℕ) (xs : Fin n → ℕ) : AlphaEquiv (.pred n i xs) (.pred n i xs)
  | extra (a : ExtraAtom s) : AlphaEquiv (.extra a) (.extra a)
  | neg {φ₁ φ₂ : Formula s} : AlphaEquiv φ₁ φ₂ → AlphaEquiv (.neg φ₁) (.neg φ₂)
  | imp {φ₁ φ₂ ψ₁ ψ₂ : Formula s} :
      AlphaEquiv φ₁ φ₂ → AlphaEquiv ψ₁ ψ₂ → AlphaEquiv (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)
  | would {φ₁ φ₂ ψ₁ ψ₂ : Formula s} :
      AlphaEquiv φ₁ φ₂ → AlphaEquiv ψ₁ ψ₂ → AlphaEquiv (.would φ₁ ψ₁) (.would φ₂ ψ₂)
  | all {x₁ x₂ : ℕ} {φ₁ φ₂ : Formula s} (N : ℕ)
      (ih : ∀ w ≥ N, AlphaEquiv (φ₁.substSingle x₁ w) (φ₂.substSingle x₂ w)) :
      AlphaEquiv (.all x₁ φ₁) (.all x₂ φ₂)

/-- Reflexivity of `Formula.AlphaEquiv`. -/
theorem Formula.AlphaEquiv.refl {s : LangSig} (φ : Formula s) : Formula.AlphaEquiv φ φ := by
  match φ with
  | .pred n i xs => exact .pred n i xs
  | .extra a => exact .extra a
  | .neg ψ => exact .neg (refl ψ)
  | .imp ψ χ => exact .imp (refl ψ) (refl χ)
  | .would ψ χ => exact .would (refl ψ) (refl χ)
  | .all x ψ => exact .all 0 fun w _ ↦ refl (ψ.substSingle x w)
termination_by φ.depth

/-- Symmetry of `Formula.AlphaEquiv`. -/
theorem Formula.AlphaEquiv.symm {s : LangSig} {φ₁ φ₂ : Formula s}
    (h : Formula.AlphaEquiv φ₁ φ₂) : Formula.AlphaEquiv φ₂ φ₁ := by
  induction h with
  | pred n i xs => exact .pred n i xs
  | extra a => exact .extra a
  | neg _ ih => exact .neg ih
  | imp _ _ ih₁ ih₂ | would _ _ ih₁ ih₂ => constructor <;> assumption
  | all N _ ih => exact .all N fun w hw ↦ ih w hw

/-- Transitivity of `Formula.AlphaEquiv`. -/
theorem Formula.AlphaEquiv.trans {s : LangSig} {φ₁ φ₂ φ₃ : Formula s}
    (h₁ : Formula.AlphaEquiv φ₁ φ₂) (h₂ : Formula.AlphaEquiv φ₂ φ₃) :
    Formula.AlphaEquiv φ₁ φ₃ := by
  induction h₁ generalizing φ₃ with
  | pred _ _ _ | extra _ => exact h₂
  | neg _ ih => cases h₂ with | neg h₂' => exact .neg (ih h₂')
  | imp _ _ ih₁ ih₂ => cases h₂ with | imp ha hb => exact .imp (ih₁ ha) (ih₂ hb)
  | would _ _ ih₁ ih₂ => cases h₂ with | would ha hb => exact .would (ih₁ ha) (ih₂ hb)
  | all N₁ _ ih =>
      cases h₂ with
      | all N₂ h₂' =>
          exact .all (max N₁ N₂) fun w hw ↦
            ih w (le_trans (le_max_left _ _) hw) (h₂' w (le_trans (le_max_right _ _) hw))

theorem upd_fresh_ne {s : LangSig} (σ : ℕ → ℕ) (x : ℕ) (ψ : Formula s) {u : ℕ}
    (hu : u ∈ ψ.freeVars) (hux : u ≠ x) : σ u ≠ Formula.freshBoundVar σ x ψ := fun heq ↦
  Formula.freshBoundVar_notMem_image σ x ψ
    (heq ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hux, hu⟩))

/-- Iterated capture-avoiding substitution `(φ.subst τ).subst σ` is $\alpha$-equivalent to
`φ.subst ρ` whenever `σ ∘ τ` and `ρ` agree on `φ.freeVars`. -/
theorem Formula.alphaEquiv_subst_comp {s : LangSig} (φ : Formula s) (τ σ ρ : ℕ → ℕ)
    (h : ∀ u ∈ φ.freeVars, σ (τ u) = ρ u) :
    Formula.AlphaEquiv ((φ.subst τ).subst σ) (φ.subst ρ) := by
  match φ with
  | .pred n i xs =>
      simp only [subst_pred]
      have hfun : (fun k ↦ σ (τ (xs k))) = (fun k ↦ ρ (xs k)) := funext fun k ↦
        h (xs k) (by rw [freeVars_pred]; exact Finset.mem_image_of_mem xs (Finset.mem_univ k))
      rw [hfun]; exact .pred n i _
  | .extra a => cases a with
    | exAtom x =>
        simp only [subst_extra, ExtraAtom.subst_exAtom]; rw [h x (by simp)]; exact .extra _
    | eqAtom x y =>
        simp only [subst_extra, ExtraAtom.subst_eqAtom]
        rw [h x (by simp), h y (by simp)]; exact .extra _
  | .neg ψ =>
      rw [freeVars_neg] at h; simp only [subst_neg]; exact .neg (alphaEquiv_subst_comp ψ τ σ ρ h)
  | .imp ψ χ =>
      rw [freeVars_imp] at h; simp only [subst_imp]
      exact .imp (alphaEquiv_subst_comp ψ τ σ ρ fun u hu ↦ h u (Finset.mem_union_left _ hu))
        (alphaEquiv_subst_comp χ τ σ ρ fun u hu ↦ h u (Finset.mem_union_right _ hu))
  | .would ψ χ =>
      rw [freeVars_would] at h; simp only [subst_would]
      exact .would (alphaEquiv_subst_comp ψ τ σ ρ fun u hu ↦ h u (Finset.mem_union_left _ hu))
        (alphaEquiv_subst_comp χ τ σ ρ fun u hu ↦ h u (Finset.mem_union_right _ hu))
  | .all x ψ =>
      rw [freeVars_all] at h
      set x₁ := freshBoundVar τ x ψ; let τ' := Function.update τ x x₁
      set x₂ := freshBoundVar σ x₁ (ψ.subst τ'); let σ' := Function.update σ x₁ x₂
      set x₃ := freshBoundVar ρ x ψ; let ρ' := Function.update ρ x x₃
      rw [subst_all τ x ψ, subst_all σ x₁ (ψ.subst τ'), subst_all ρ x ψ]
      refine .all 0 fun w _ ↦ ?_
      let υ₂ := Function.update (id : ℕ → ℕ) x₂ w; let υ₃ := Function.update (id : ℕ → ℕ) x₃ w
      have hl1 := alphaEquiv_subst_comp (ψ.subst τ') σ' υ₂ (υ₂ ∘ σ') fun _ _ ↦ rfl
      have hl2 := alphaEquiv_subst_comp ψ τ' (υ₂ ∘ σ') (Function.update ρ x w) fun u hu ↦ by
        by_cases hux : u = x
        · subst hux; simp [τ', σ', υ₂]
        · have hm1 := upd_fresh_ne τ x ψ hu hux
          have hm2 := upd_fresh_ne σ x₁ (ψ.subst τ') (by
            rw [freeVars_subst]; exact Finset.mem_image.mpr ⟨u, hu, Function.update_of_ne hux x₁ τ⟩)
            hm1
          dsimp only [Function.comp_apply, τ', σ', υ₂]
          rw [Function.update_of_ne hux, Function.update_of_ne hm1, Function.update_of_ne hm2,
            Function.update_of_ne hux]
          exact h u (Finset.mem_erase.mpr ⟨hux, hu⟩)
      have hl3 := alphaEquiv_subst_comp ψ ρ' υ₃ (Function.update ρ x w) fun u hu ↦ by
        by_cases hux : u = x
        · subst hux; simp [ρ', υ₃]
        · have hm3 := upd_fresh_ne ρ x ψ hu hux
          dsimp only [ρ', υ₃]
          rw [Function.update_of_ne hux, Function.update_of_ne hm3, Function.update_of_ne hux,
            id_eq]
      rw [substSingle_def, substSingle_def]; exact (hl1.trans hl2).trans hl3.symm
termination_by φ.depth

/-- Iterated capture-avoiding substitution `(φ.subst τ).subst σ` is $\alpha$-equivalent to
`φ.subst (σ ∘ τ)`. -/
theorem Formula.alphaEquiv_subst_subst {s : LangSig} (φ : Formula s) (τ σ : ℕ → ℕ) :
    Formula.AlphaEquiv ((φ.subst τ).subst σ) (φ.subst (σ ∘ τ)) :=
  alphaEquiv_subst_comp φ τ σ (σ ∘ τ) fun _ _ ↦ rfl

theorem Formula.alphaEquiv_subst_substSingle {s : LangSig} (φ : Formula s)
    (σ : ℕ → ℕ) (x v : ℕ) :
    Formula.AlphaEquiv
      ((φ.subst (Function.update σ x (freshBoundVar σ x φ))).substSingle (freshBoundVar σ x φ) v)
      (φ.subst (Function.update σ x v)) := by
  rw [substSingle_def]
  refine alphaEquiv_subst_comp φ (Function.update σ x _) (Function.update id _ v)
    (Function.update σ x v) fun u hu ↦ ?_
  by_cases hux : u = x
  · subst hux; simp
  · rw [Function.update_of_ne hux, Function.update_of_ne (upd_fresh_ne σ x φ hu hux),
      Function.update_of_ne hux, id_eq]

theorem Formula.alphaEquiv_all_substSingle {s : LangSig} {x y : ℕ} {φ : Formula s}
    (hy : y ∉ (Formula.all x φ).freeVars) :
    Formula.AlphaEquiv (.all y (φ.substSingle x y)) (.all x φ) := by
  rw [freeVars_all] at hy; refine .all 0 fun w _ ↦ ?_
  rw [substSingle_def, substSingle_def, substSingle_def]
  refine alphaEquiv_subst_comp φ (Function.update id x y) (Function.update id y w)
    (Function.update id x w) fun u hu ↦ ?_
  by_cases hux : u = x
  · subst hux; simp
  · have huy : u ≠ y := fun h ↦ hy (h ▸ Finset.mem_erase.mpr ⟨hux, hu⟩)
    simp [Function.update_of_ne hux, Function.update_of_ne huy]

theorem Formula.alphaEquiv_substSingle_cancel {s : LangSig} {ψ : Formula s} (x : ℕ)
    {w : ℕ} (hw : w ∉ ψ.freeVars) :
    Formula.AlphaEquiv ((ψ.substSingle x w).substSingle w x) ψ := by
  rw [substSingle_def, substSingle_def]; nth_rw 2 [← ψ.subst_id]
  refine alphaEquiv_subst_comp ψ _ _ _ fun u hu ↦ ?_
  by_cases hux : u = x
  · subst hux; simp
  · simp [Function.update_of_ne hux, Function.update_of_ne (by rintro rfl; exact hw hu : u ≠ w)]

theorem C2Sys.alphaEquivIff {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hall : ∀ {x₁ x₂ w : ℕ} {ψ₁ ψ₂ : Formula s}, w ∉ ψ₁.freeVars → w ∉ ψ₂.freeVars →
      P (.imp (ψ₁.substSingle x₁ w) (ψ₂.substSingle x₂ w)) →
      P (.imp ((ψ₂.substSingle x₂ w).substSingle w x₂) ψ₂) →
      P (.imp (.all x₁ ψ₁) (.all x₂ ψ₂)))
    {φ₁ φ₂ : Formula s} (h : Formula.AlphaEquiv φ₁ φ₂) : P (φ₁.iff φ₂) := by
  match φ₁, φ₂, h with
  | _, _, .pred _ _ _ | _, _, .extra _ => exact C.iffRefl _
  | _, _, .neg h' => exact C.iffNeg (C.alphaEquivIff hall h')
  | _, _, .imp ha hb => exact C.iffImp (C.alphaEquivIff hall ha) (C.alphaEquivIff hall hb)
  | _, _, .would ha hb => exact C.iffWould (C.alphaEquivIff hall ha) (C.alphaEquivIff hall hb)
  | .all x₁ ψ₁, .all x₂ ψ₂, .all N ih =>
      let S := ψ₁.freeVars ∪ ψ₂.freeVars; let w := extFresh N S
      have hw₁ : w ∉ ψ₁.freeVars := fun hm ↦
        extFresh_notMem N S w (Finset.mem_union_left _ hm) rfl
      have hw₂ : w ∉ ψ₂.freeVars := fun hm ↦
        extFresh_notMem N S w (Finset.mem_union_right _ hm) rfl
      have hiff := C.alphaEquivIff hall (ih w (le_extFresh N S))
      have hc₁ := C.alphaEquivIff hall (Formula.alphaEquiv_substSingle_cancel x₁ hw₁)
      have hc₂ := C.alphaEquivIff hall (Formula.alphaEquiv_substSingle_cancel x₂ hw₂)
      exact C.iffIntro (hall hw₁ hw₂ (C.iffMp1 hiff) (C.iffMp1 hc₂))
        (hall hw₂ hw₁ (C.iffMp2 hiff) (C.iffMp1 hc₁))
termination_by max φ₁.depth φ₂.depth

theorem subst_substFormula {s : LangSig} (p : PForm) (τ : ℕ → Formula s) (σ : ℕ → ℕ) :
    (p.substFormula τ).subst σ = p.substFormula (fun k ↦ (τ k).subst σ) := by
  induction p with | var _ => simp | neg _ ih => simp [ih] | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem Formula.IsTautologyInstance.subst {s : LangSig} {φ : Formula s}
    (h : φ.IsTautologyInstance) (σ : ℕ → ℕ) : (φ.subst σ).IsTautologyInstance := by
  rcases isTautologyInstance_iff.mp h with ⟨p, τ, hp, rfl⟩
  exact isTautologyInstance_iff.mpr ⟨p, fun k ↦ (τ k).subst σ, hp, (subst_substFormula p τ σ).symm⟩

theorem Formula.subst_conjList {s : LangSig} (σ : ℕ → ℕ) (ψs : List (Formula s)) :
    (Formula.conjList ψs).subst σ = Formula.conjList (ψs.map (.subst σ)) := by
  induction ψs with | nil => simp | cons _ _ ih => simp [ih]

theorem Formula.subst_nestedWould {s : LangSig} (σ : ℕ → ℕ) (αs : List (Formula s))
    (φ : Formula s) :
    (Formula.nestedWould αs φ).subst σ = Formula.nestedWould (αs.map (.subst σ)) (φ.subst σ) := by
  induction αs with | nil => simp | cons _ _ ih => simp [ih]

theorem subset_freeVars_conjList {s : LangSig} {β : Formula s} :
    ∀ {L : List (Formula s)}, β ∈ L → β.freeVars ⊆ (Formula.conjList L).freeVars
  | [], h => nomatch h
  | _ :: _, h => by
      rw [Formula.conjList_cons, Formula.freeVars_and]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Finset.subset_union_left
      · exact (subset_freeVars_conjList h').trans Finset.subset_union_right

theorem VarDomSig.alphaEquiv_subst_exForm (vs : VarDomSig) (σ : ℕ → ℕ) (y : ℕ) :
    Formula.AlphaEquiv ((vs.exForm y).subst σ) (vs.exForm (σ y)) := by
  cases vs with
  | withE =>
      have hmain : ((Formula.exPred y).subst σ).AlphaEquiv (.exPred (σ y)) := by
        rw [Formula.subst_exPred]; exact .refl _
      exact (exForm_withE y).symm ▸ (exForm_withE (σ y)).symm ▸ hmain
  | withEq =>
      have hmain : ((Formula.exEqAbbrev y).subst σ).AlphaEquiv (.exEqAbbrev (σ y)) := by
        rw [Formula.exEqAbbrev_def, Formula.exEqAbbrev_def,
          Formula.ex_def, Formula.ex_def, Formula.subst_neg, Formula.subst_all]
        set z := Formula.freshBoundVar σ (y + 1) (.neg (.eqPred y (y + 1)))
        have hyz : σ y ≠ z :=
          upd_fresh_ne σ (y + 1) (.neg (.eqPred y (y + 1))) (by simp) (by omega)
        refine .neg (.all 0 fun w _ ↦ ?_)
        have h1 : ((Formula.neg (.eqPred y (y + 1))).subst
            (Function.update σ (y + 1) z)).substSingle z w = .neg (.eqPred (σ y) w) := by
          simp [Formula.substSingle_def, Function.update_of_ne hyz]
        have h2 : (Formula.neg (.eqPred (σ y) (σ y + 1))).substSingle (σ y + 1) w =
            .neg (.eqPred (σ y) w) := by simp [Formula.substSingle_def]
        rw [h1, h2]; exact .refl _
      exact (exForm_withEq y).symm ▸ (exForm_withEq (σ y)).symm ▸ hmain


end Papers.arxiv_2602_04073
