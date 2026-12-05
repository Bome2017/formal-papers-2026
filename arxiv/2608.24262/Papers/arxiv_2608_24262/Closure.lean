module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.NormalForms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Closure Properties and Characterization Theorem

This module formalizes Sections 5.1, 5.3, and 6 (except Corollary 6.4, proved alongside
Theorem 4.1) of Olle Torstensson, *Weighted Alternating Tree Automata* (`arXiv:2608.24262`):

## Main definitions

- `WATA.evalTreeWithVars`: symbolic evaluation `L_{A_Z; q}(s) ∈ Pol(K, X_{Q × [k]})` of a
  variable-indexed tree `s ∈ T_Δ(Z_{[k]})` by a WATA `A` (Section 5.3).
- `WATA.pullbackHom`: the WATA recognizing `h ; L_A = L_A ∘ h` for a tree homomorphism `h`.
- `WTA.mapRingHom`: pushforward of a WTA along a semiring homomorphism `f : K₁ →+* K₂`
  (Borchardt 2006, Lemma 3).

## Main results

- `recAlt_closed_add`, `recAlt_closed_hadamard`, `recAlt_closed_smul`,
  `recAlt_closed_topConcat`: Proposition 5.1(a)–(d)
  (`prop:closure-{sum,hadamard,scalar,topconcat}`).
- `WATA.eval_evalTreeWithVars`: Claim (`claim:closed-inv-homom-helper`).
- `recAlt_closed_invHom`, `invHomImage_recAlt_subset`: Theorem 5.4 (`thm:closed-inv-homom`),
  `HOM ; Rec_alt(K) ⊆ Rec_alt(K)`.
- `recAlt_decomp`, `recAlt_subset_invHomImage_rec`: Proposition 6.1 (`prop:decomp`),
  `Rec_alt(K) ⊆ HOM ; Rec(K)`.
- `recAlt_eq_invHomImage_rec`: Theorem 6.2 (`thm:characterization`),
  `Rec_alt(K) = HOM ; Rec(K)`.
- `rec_closed_ringHom`, `recAlt_closed_ringHom`: Borchardt (2006, Lemma 3) and Proposition 6.3
  (`prop:semiring-homom`), closure of `Rec(_)` and `Rec_alt(_)` under semiring homomorphisms.
-/

public section

namespace Papers.arxiv_2608_24262

universe u v w q q₁ q₂

/-! ### Proposition 5.1: Basic closure properties of `Rec_alt(K)` -/

/-- Helper WATA combining two WATAs on the disjoint union `Q₁ ⊕ Q₂` with an arbitrary initial
polynomial. -/
private noncomputable def wataDisjointUnion {S : RankedAlphabet.{u}} {Q₁ : Type q₁} {Q₂ : Type q₂}
    [Fintype Q₁] [Nonempty Q₁] [Fintype Q₂] [Nonempty Q₂] {K : Type v} [CommSemiring K]
    (A₁ : WATA S Q₁ K) (A₂ : WATA S Q₂ K) (initPol : MvPolynomial (Q₁ ⊕ Q₂) K) :
    WATA S (Q₁ ⊕ Q₂) K where
  init := initPol
  delta q σ :=
    match q with
    | .inl q₁ => MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A₁.delta q₁ σ)
    | .inr q₂ => MvPolynomial.rename (fun p ↦ (.inr p.1, p.2)) (A₂.delta q₂ σ)

private lemma evalState_wataDisjointUnion_inl {S : RankedAlphabet.{u}} {Q₁ : Type q₁}
    {Q₂ : Type q₂} [Fintype Q₁] [Nonempty Q₁] [Fintype Q₂] [Nonempty Q₂] {K : Type v}
    [CommSemiring K] (A₁ : WATA S Q₁ K) (A₂ : WATA S Q₂ K) (initPol : MvPolynomial (Q₁ ⊕ Q₂) K)
    (q₁ : Q₁) (t : Tree S) :
    (wataDisjointUnion A₁ A₂ initPol).evalState (.inl q₁) t = A₁.evalState q₁ t := by
  induction t generalizing q₁ with
  | node σ ts ih =>
    rw [WATA.evalState_node, WATA.evalState_node]
    change MvPolynomial.eval
      (fun p : (Q₁ ⊕ Q₂) × Fin (S.rank σ) ↦
        (wataDisjointUnion A₁ A₂ initPol).evalState p.1 (ts p.2))
      (MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A₁.delta q₁ σ)) = _
    rw [MvPolynomial.eval_rename]
    have hfun :
        (fun p : (Q₁ ⊕ Q₂) × Fin (S.rank σ) ↦
          (wataDisjointUnion A₁ A₂ initPol).evalState p.1 (ts p.2)) ∘
        (fun p : Q₁ × Fin (S.rank σ) ↦ (.inl p.1, p.2)) =
        (fun p : Q₁ × Fin (S.rank σ) ↦ A₁.evalState p.1 (ts p.2)) := by
      funext p
      exact ih p.2 p.1
    rw [hfun]

private lemma evalState_wataDisjointUnion_inr {S : RankedAlphabet.{u}} {Q₁ : Type q₁}
    {Q₂ : Type q₂} [Fintype Q₁] [Nonempty Q₁] [Fintype Q₂] [Nonempty Q₂] {K : Type v}
    [CommSemiring K] (A₁ : WATA S Q₁ K) (A₂ : WATA S Q₂ K) (initPol : MvPolynomial (Q₁ ⊕ Q₂) K)
    (q₂ : Q₂) (t : Tree S) :
    (wataDisjointUnion A₁ A₂ initPol).evalState (.inr q₂) t = A₂.evalState q₂ t := by
  induction t generalizing q₂ with
  | node σ ts ih =>
    rw [WATA.evalState_node, WATA.evalState_node]
    change MvPolynomial.eval
      (fun p : (Q₁ ⊕ Q₂) × Fin (S.rank σ) ↦
        (wataDisjointUnion A₁ A₂ initPol).evalState p.1 (ts p.2))
      (MvPolynomial.rename (fun p ↦ (.inr p.1, p.2)) (A₂.delta q₂ σ)) = _
    rw [MvPolynomial.eval_rename]
    have hfun :
        (fun p : (Q₁ ⊕ Q₂) × Fin (S.rank σ) ↦
          (wataDisjointUnion A₁ A₂ initPol).evalState p.1 (ts p.2)) ∘
        (fun p : Q₂ × Fin (S.rank σ) ↦ (.inr p.1, p.2)) =
        (fun p : Q₂ × Fin (S.rank σ) ↦ A₂.evalState p.1 (ts p.2)) := by
      funext p
      exact ih p.2 p.1
    rw [hfun]

/-- Proposition 5.1(a) (`prop:closure-sum`): `Rec_alt(K)` is closed under pointwise sum. -/
theorem recAlt_closed_add {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    {L₁ L₂ : Tree S → K} (h₁ : IsRecAlt S L₁) (h₂ : IsRecAlt S L₂) :
    IsRecAlt S (langAdd L₁ L₂) := by
  rw [isRecAlt_iff] at h₁ h₂
  rcases h₁ with ⟨Q₁, hF₁, hN₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, hN₂, A₂, rfl⟩
  let A := wataDisjointUnion A₁ A₂
    (MvPolynomial.rename Sum.inl A₁.init + MvPolynomial.rename Sum.inr A₂.init)
  have hlang : A.lang = langAdd A₁.lang A₂.lang := by
    funext t
    rw [WATA.lang_eq, langAdd_eq, WATA.lang_eq, WATA.lang_eq]
    change MvPolynomial.eval (fun q ↦ A.evalState q t)
      (MvPolynomial.rename Sum.inl A₁.init + MvPolynomial.rename Sum.inr A₂.init) = _
    rw [map_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    have h1 : (fun q ↦ A.evalState q t) ∘ Sum.inl = fun q₁ ↦ A₁.evalState q₁ t := by
      funext q₁
      exact evalState_wataDisjointUnion_inl A₁ A₂ _ q₁ t
    have h2 : (fun q ↦ A.evalState q t) ∘ Sum.inr = fun q₂ ↦ A₂.evalState q₂ t := by
      funext q₂
      exact evalState_wataDisjointUnion_inr A₁ A₂ _ q₂ t
    rw [h1, h2]
  rw [← hlang]
  exact A.isRecAlt_lang

/-- Proposition 5.1(b) (`prop:closure-hadamard`): `Rec_alt(K)` is closed under Hadamard product. -/
theorem recAlt_closed_hadamard {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    {L₁ L₂ : Tree S → K} (h₁ : IsRecAlt S L₁) (h₂ : IsRecAlt S L₂) :
    IsRecAlt S (langHadamard L₁ L₂) := by
  rw [isRecAlt_iff] at h₁ h₂
  rcases h₁ with ⟨Q₁, hF₁, hN₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, hN₂, A₂, rfl⟩
  let A := wataDisjointUnion A₁ A₂
    (MvPolynomial.rename Sum.inl A₁.init * MvPolynomial.rename Sum.inr A₂.init)
  have hlang : A.lang = langHadamard A₁.lang A₂.lang := by
    funext t
    rw [WATA.lang_eq, langHadamard_eq, WATA.lang_eq, WATA.lang_eq]
    change MvPolynomial.eval (fun q ↦ A.evalState q t)
      (MvPolynomial.rename Sum.inl A₁.init * MvPolynomial.rename Sum.inr A₂.init) = _
    rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    have h1 : (fun q ↦ A.evalState q t) ∘ Sum.inl = fun q₁ ↦ A₁.evalState q₁ t := by
      funext q₁
      exact evalState_wataDisjointUnion_inl A₁ A₂ _ q₁ t
    have h2 : (fun q ↦ A.evalState q t) ∘ Sum.inr = fun q₂ ↦ A₂.evalState q₂ t := by
      funext q₂
      exact evalState_wataDisjointUnion_inr A₁ A₂ _ q₂ t
    rw [h1, h2]
  rw [← hlang]
  exact A.isRecAlt_lang

/-- Proposition 5.1(c) (`prop:closure-scalar`): `Rec_alt(K)` is closed under scalar
multiplication. -/
theorem recAlt_closed_smul {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (a : K) {L : Tree S → K} (h : IsRecAlt S L) :
    IsRecAlt S (langSMul a L) := by
  rw [isRecAlt_iff] at h
  rcases h with ⟨Q, hF, hN, A, rfl⟩
  let A' : WATA S Q K := { init := MvPolynomial.C a * A.init, delta := A.delta }
  have heval : ∀ (q : Q) (t : Tree S), A'.evalState q t = A.evalState q t := by
    intro q t
    induction t generalizing q with
    | node σ ts ih =>
      rw [WATA.evalState_node, WATA.evalState_node]
      change MvPolynomial.eval (fun p ↦ A'.evalState p.1 (ts p.2)) (A.delta q σ) = _
      have hfun : (fun p : Q × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2)) =
          (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (ts p.2)) := by
        funext p
        exact ih p.2 p.1
      rw [hfun]
  have hlang : A'.lang = langSMul a A.lang := by
    funext t
    rw [WATA.lang_eq, langSMul_eq, WATA.lang_eq]
    change MvPolynomial.eval (fun q ↦ A'.evalState q t) (MvPolynomial.C a * A.init) = _
    rw [map_mul, MvPolynomial.eval_C]
    have hfun : (fun q ↦ A'.evalState q t) = (fun q ↦ A.evalState q t) := by
      funext q
      exact heval q t
    rw [hfun]
  rw [← hlang]
  exact A'.isRecAlt_lang

/-- Proposition 5.1(d) (`prop:closure-topconcat`): `Rec_alt(K)` is closed under
top-concatenation. -/
theorem recAlt_closed_topConcat {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (σ : S.Symbol) (Ls : Fin (S.rank σ) → Tree S → K)
    (hLs : ∀ i : Fin (S.rank σ), IsRecAlt S (Ls i)) :
    IsRecAlt S (topConcat σ Ls) := by
  classical
  choose Q hF hN A hA using fun i ↦ (isRecAlt_iff S (Ls i)).mp (hLs i)
  let : ∀ i : Fin (S.rank σ), Fintype (Q i) := hF
  let : ∀ i : Fin (S.rank σ), Nonempty (Q i) := hN
  let QAll := Option ((i : Fin (S.rank σ)) × Q i)
  let A' : WATA S QAll K :=
    { init := MvPolynomial.X none
      delta := fun q γ ↦
        match q with
        | none =>
          if hγ : γ = σ then
            ∏ i : Fin (S.rank σ),
              MvPolynomial.rename
                (fun q' : Q i ↦ (some ⟨i, q'⟩, i.cast (congrArg S.rank hγ.symm)))
                (A i).init
          else 0
        | some ⟨i, q'⟩ =>
          MvPolynomial.rename (fun p ↦ (some ⟨i, p.1⟩, p.2)) ((A i).delta q' γ) }
  have hsome : ∀ (t : Tree S) (i : Fin (S.rank σ)) (q' : Q i),
      A'.evalState (some ⟨i, q'⟩) t = (A i).evalState q' t := by
    intro t
    induction t with
    | node γ ts ih =>
      intro i q'
      rw [WATA.evalState_node, WATA.evalState_node]
      change MvPolynomial.eval (fun p : QAll × Fin (S.rank γ) ↦ A'.evalState p.1 (ts p.2))
        (MvPolynomial.rename (fun p ↦ (some ⟨i, p.1⟩, p.2)) ((A i).delta q' γ)) = _
      rw [MvPolynomial.eval_rename]
      have hfun : (fun p : QAll × Fin (S.rank γ) ↦ A'.evalState p.1 (ts p.2)) ∘
          (fun p : Q i × Fin (S.rank γ) ↦ (some ⟨i, p.1⟩, p.2)) =
          (fun p : Q i × Fin (S.rank γ) ↦ (A i).evalState p.1 (ts p.2)) := by
        funext p
        exact ih p.2 i p.1
      rw [hfun]
  have hlang : A'.lang = topConcat σ Ls := by
    funext t
    cases t with
    | node γ ts =>
      rw [WATA.lang_eq]
      change MvPolynomial.eval (fun q ↦ A'.evalState q (.node γ ts)) (MvPolynomial.X none) = _
      rw [MvPolynomial.eval_X, WATA.evalState_node]
      by_cases hγ : γ = σ
      · subst hγ
        rw [topConcat_node_self]
        change MvPolynomial.eval (fun p : QAll × Fin (S.rank γ) ↦ A'.evalState p.1 (ts p.2))
          (if h : γ = γ then
            ∏ i : Fin (S.rank γ),
              MvPolynomial.rename
                (fun q' : Q i ↦ (some ⟨i, q'⟩, i.cast (congrArg S.rank h.symm)))
                (A i).init
          else 0) = _
        simp only [↓reduceDIte, Fin.cast_refl, id_eq, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.eval_rename, ← hA i, WATA.lang_eq]
        have hfun : (fun p : QAll × Fin (S.rank γ) ↦ A'.evalState p.1 (ts p.2)) ∘
            (fun q' : Q i ↦ (some ⟨i, q'⟩, i)) =
            (fun q' : Q i ↦ (A i).evalState q' (ts i)) := by
          funext q'
          exact hsome (ts i) i q'
        rw [hfun]
      · rw [topConcat_node_ne σ γ hγ]
        change MvPolynomial.eval (fun p : QAll × Fin (S.rank γ) ↦ A'.evalState p.1 (ts p.2))
          (if h : γ = σ then _ else 0) = 0
        simp [hγ]
  rw [← hlang]
  exact A'.isRecAlt_lang

/-! ### Theorem 5.4 (`thm:closed-inv-homom`): Closure under inverse tree homomorphisms -/

/-- Symbolic evaluation `L_{A_Z; q}(s) ∈ Pol(K, X_{Q × [k]})` of a variable-indexed tree
`s ∈ T_Δ(Z_{[k]})` by a `(Δ, K)`-WATA `A` (Section 5.3). -/
noncomputable def WATA.evalTreeWithVars {Δ : RankedAlphabet.{w}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (k : ℕ) (q : Q) :
    TreeWithVars Δ (Fin k) → MvPolynomial (Q × Fin k) K
  | .var i => MvPolynomial.X (q, i)
  | .node γ ss =>
    MvPolynomial.bind₁ (fun p : Q × Fin (Δ.rank γ) ↦ A.evalTreeWithVars k p.1 (ss p.2))
      (A.delta q γ)

@[simp]
theorem WATA.evalTreeWithVars_var {Δ : RankedAlphabet.{w}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (k : ℕ) (q : Q) (i : Fin k) :
    A.evalTreeWithVars k q (.var i) = MvPolynomial.X (q, i) := by
  rfl

@[simp]
theorem WATA.evalTreeWithVars_node {Δ : RankedAlphabet.{w}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (k : ℕ) (q : Q) (γ : Δ.Symbol)
    (ss : Fin (Δ.rank γ) → TreeWithVars Δ (Fin k)) :
    A.evalTreeWithVars k q (.node γ ss) =
      MvPolynomial.bind₁ (fun p : Q × Fin (Δ.rank γ) ↦ A.evalTreeWithVars k p.1 (ss p.2))
        (A.delta q γ) := by
  rfl

private lemma eval_bind₁ {σ τ : Type*} {K : Type v} [CommSemiring K]
    (f : τ → K) (g : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    MvPolynomial.eval f (MvPolynomial.bind₁ g p) =
      MvPolynomial.eval (fun x ↦ MvPolynomial.eval f (g x)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p x ih => simp [ih]

/-- Claim (`claim:closed-inv-homom-helper`): evaluating the symbolic polynomial
`L_{A_Z; q}(s)` at `x_{(q', i)} ↦ L_{A; q'}(ts_i)` computes `L_{A; q}(s[z_i ← ts_i])`. -/
theorem WATA.eval_evalTreeWithVars {Δ : RankedAlphabet.{w}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (k : ℕ) (q : Q) (s : TreeWithVars Δ (Fin k)) (ts : Fin k → Tree Δ) :
    MvPolynomial.eval (fun p : Q × Fin k ↦ A.evalState p.1 (ts p.2))
      (A.evalTreeWithVars k q s) = A.evalState q (s.eval ts) := by
  induction s generalizing q with
  | var i =>
    simp only [WATA.evalTreeWithVars_var, MvPolynomial.eval_X, TreeWithVars.eval_var]
  | node γ ss ih =>
    simp only [WATA.evalTreeWithVars_node, eval_bind₁, TreeWithVars.eval_node,
      WATA.evalState_node]
    have hfun : (fun p : Q × Fin (Δ.rank γ) ↦
        MvPolynomial.eval (fun r : Q × Fin k ↦ A.evalState r.1 (ts r.2))
          (A.evalTreeWithVars k p.1 (ss p.2))) =
        (fun p : Q × Fin (Δ.rank γ) ↦ A.evalState p.1 ((ss p.2).eval ts)) := by
      funext p
      exact ih p.2 p.1
    rw [hfun]

/-- Pullback of a `(Δ, K)`-WATA along a `(S, Δ)`-tree homomorphism `h` (Theorem 5.4). -/
noncomputable def WATA.pullbackHom {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {Q : Type q} [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (h : TreeHom S Δ) : WATA S Q K where
  init := A.init
  delta q σ := A.evalTreeWithVars (S.rank σ) q (h.map σ)

/-- State evaluation of `A.pullbackHom h` equals state evaluation of `A` after applying `h`. -/
theorem WATA.evalState_pullbackHom {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {Q : Type q} [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (h : TreeHom S Δ) (q : Q) (t : Tree S) :
    (A.pullbackHom h).evalState q t = A.evalState q (h.eval t) := by
  induction t generalizing q with
  | node σ ts ih =>
    rw [WATA.evalState_node, TreeHom.eval_node]
    change MvPolynomial.eval (fun p : Q × Fin (S.rank σ) ↦ (A.pullbackHom h).evalState p.1 (ts p.2))
      (A.evalTreeWithVars (S.rank σ) q (h.map σ)) = _
    have hfun : (fun p : Q × Fin (S.rank σ) ↦ (A.pullbackHom h).evalState p.1 (ts p.2)) =
        (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (h.eval (ts p.2))) := by
      funext p
      exact ih p.2 p.1
    rw [hfun]
    exact A.eval_evalTreeWithVars (S.rank σ) q (h.map σ) (fun i ↦ h.eval (ts i))

/-- `A.pullbackHom h` recognizes `h ; L_A = L_A ∘ h`. -/
theorem WATA.lang_pullbackHom {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {Q : Type q} [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K]
    (A : WATA Δ Q K) (h : TreeHom S Δ) :
    (A.pullbackHom h).lang = A.lang ∘ h.eval := by
  funext t
  rw [WATA.lang_eq, Function.comp_apply, WATA.lang_eq]
  change MvPolynomial.eval (fun q ↦ (A.pullbackHom h).evalState q t) A.init = _
  have hfun : (fun q ↦ (A.pullbackHom h).evalState q t) =
      (fun q ↦ A.evalState q (h.eval t)) := by
    funext q
    exact A.evalState_pullbackHom h q t
  rw [hfun]

/-- Theorem 5.4 (`thm:closed-inv-homom`), language-level form: if `L ∈ Rec_alt(Δ, K)` and
`h` is a `(S, Δ)`-tree homomorphism, then `L ∘ h ∈ Rec_alt(S, K)`. -/
theorem recAlt_closed_invHom {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {K : Type v} [CommSemiring K] (h : TreeHom S Δ) {L : Tree Δ → K}
    (hL : IsRecAlt Δ L) :
    IsRecAlt S (L ∘ h.eval) := by
  rw [isRecAlt_iff] at hL
  rcases hL with ⟨Q, hF, hN, A, rfl⟩
  rw [← A.lang_pullbackHom h]
  exact (A.pullbackHom h).isRecAlt_lang

/-- Theorem 5.4 (`thm:closed-inv-homom`): `HOM ; Rec_alt(K) ⊆ Rec_alt(K)`. -/
theorem invHomImage_recAlt_subset (K : Type v) [CommSemiring K] :
    invHomImage.{u, v} (RecAlt.{u, v} K) ⊆ RecAlt.{u, v} K := by
  intro L hL
  rw [mem_invHomImage_iff] at hL
  rcases hL with ⟨L', hL', h, hwt⟩
  rw [mem_recAlt_iff] at hL' ⊢
  rw [hwt]
  exact recAlt_closed_invHom h hL'

/-! ### Proposition 6.1 (`prop:decomp`) and Theorem 6.2 (`thm:characterization`) -/

/-- Proposition 6.1 (`prop:decomp`), language-level form: every WATA-recognizable language
factors as `h ; L'` for some tree homomorphism `h` and WTA-recognizable language `L'`. -/
theorem recAlt_decomp {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    {L : Tree S → K} (hL : IsRecAlt S L) :
    ∃ (Γ : RankedAlphabet.{u}) (h : TreeHom S Γ) (L' : Tree Γ → K),
      IsRec Γ L' ∧ L = L' ∘ h.eval := by
  classical
  rw [isRecAlt_iff] at hL
  rcases hL with ⟨Q, hF, hN, A₀, rfl⟩
  rcases exists_normalized_wata A₀ with ⟨Q', hF', hN', A, hnorm, hlang⟩
  rw [WATA.isNormalized_iff, WATA.isInitialNormalized_iff, WATA.isDegreeAtMostOne_iff] at hnorm
  rcases hnorm with ⟨⟨Q₀, hinit⟩, hdeg⟩
  let n : ℕ := Fintype.card Q'
  let eQ : Fin n ≃ Q' := (Fintype.equivFin Q').symm
  let Γ : RankedAlphabet.{u} :=
    { Symbol := S.Symbol
      fintype := S.fintype
      rank := fun σ ↦ n * S.rank σ
      exists_rank_zero :=
        let ⟨σ, hσ⟩ := S.exists_rank_zero
        ⟨σ, by simp [hσ]⟩ }
  let h : TreeHom S Γ :=
    { map := fun σ ↦
        .node σ (fun idx : Fin (n * S.rank σ) ↦ .var (finProdFinEquiv.symm idx).2) }
  let tupleOf : (σ : S.Symbol) → (Q' × Fin (S.rank σ) →₀ ℕ) →
      (Fin (n * S.rank σ) → Option Q') :=
    fun σ m idx ↦
      let ij := finProdFinEquiv.symm idx
      if m (eQ ij.1, ij.2) = 0 then none else some (eQ ij.1)
  have htuple_inj : ∀ (q : Q') (σ : S.Symbol),
      Set.InjOn (tupleOf σ) ((A.delta q σ).support : Set (Q' × Fin (S.rank σ) →₀ ℕ)) := by
    intro q σ m₁ hm₁ m₂ hm₂ heq
    ext p
    have hm₁_le : m₁ p ≤ 1 := by
      have h1 : m₁ p ≤ (A.delta q σ).degreeOf p := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : Q' × Fin (S.rank σ) →₀ ℕ ↦ m p) hm₁
      exact le_trans h1 (hdeg q σ p)
    have hm₂_le : m₂ p ≤ 1 := by
      have h1 : m₂ p ≤ (A.delta q σ).degreeOf p := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : Q' × Fin (S.rank σ) →₀ ℕ ↦ m p) hm₂
      exact le_trans h1 (hdeg q σ p)
    have hat := congrFun heq (finProdFinEquiv (eQ.symm p.1, p.2))
    simp only [tupleOf, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hat
    by_cases h1 : m₁ p = 0
    · by_cases h2 : m₂ p = 0
      · omega
      · simp [h1, h2] at hat
    · by_cases h2 : m₂ p = 0
      · simp [h1, h2] at hat
      · omega
  let B : WTA Γ (Option Q') K :=
    { designated := Q₀.image some
      rules := fun q σ ↦
        match q with
        | none => { fun _ ↦ none }
        | some q' => (A.delta q' σ).support.image (tupleOf σ)
      wt := fun q σ qs ↦
        match q with
        | none => 1
        | some q' =>
          ∑ m ∈ (A.delta q' σ).support.filter (fun m ↦ tupleOf σ m = qs),
            (A.delta q' σ).coeff m }
  have hnone : ∀ t : Tree Γ, B.evalState none t = 1 := by
    intro t
    induction t with
    | node σ ts ih =>
      rw [WTA.evalState_node]
      change ∑ qs ∈ ({ fun _ ↦ none } : Finset (Fin (n * S.rank σ) → Option Q')),
        (1 : K) * ∏ i : Fin (n * S.rank σ), B.evalState (qs i) (ts i) = 1
      simp only [Finset.sum_singleton, one_mul]
      exact Finset.prod_eq_one fun i _ ↦ ih i
  have hsome : ∀ (t : Tree S) (q' : Q'), B.evalState (some q') (h.eval t) = A.evalState q' t := by
    intro t
    induction t with
    | node σ ts ih =>
      intro q'
      rw [TreeHom.eval_node]
      have htree : (h.map σ).eval (fun i ↦ h.eval (ts i)) =
          Tree.node (S := Γ) σ (fun idx ↦ h.eval (ts (finProdFinEquiv.symm idx).2)) := by
        simp [h]
      rw [htree, WTA.evalState_node, WATA.evalState_node, MvPolynomial.eval_eq']
      change ∑ qs ∈ (A.delta q' σ).support.image (tupleOf σ),
        (∑ m ∈ (A.delta q' σ).support.filter (fun m ↦ tupleOf σ m = qs),
          (A.delta q' σ).coeff m) *
          ∏ idx : Fin (n * S.rank σ),
            B.evalState (qs idx) (h.eval (ts (finProdFinEquiv.symm idx).2)) = _
      rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ heq ↦ htuple_inj q' σ hm₁ hm₂ heq)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hwt_eq : (∑ m' ∈ (A.delta q' σ).support.filter (fun m' ↦ tupleOf σ m' = tupleOf σ m),
          (A.delta q' σ).coeff m') = (A.delta q' σ).coeff m := by
        rw [Finset.sum_eq_single m]
        · intro m' hm' hne
          simp only [Finset.mem_filter] at hm'
          exact absurd (htuple_inj q' σ hm'.1 hm hm'.2) hne
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨hm, rfl⟩)
      rw [hwt_eq]
      congr 1
      let eP : (Q' × Fin (S.rank σ)) ≃ Fin (n * S.rank σ) :=
        (Equiv.prodCongr eQ.symm (Equiv.refl _)).trans finProdFinEquiv
      have hprod_eq :
          (∏ idx : Fin (n * S.rank σ),
            B.evalState (tupleOf σ m idx) (h.eval (ts (finProdFinEquiv.symm idx).2))) =
          ∏ p : Q' × Fin (S.rank σ), (A.evalState p.1 (ts p.2)) ^ (m p) := by
        symm
        refine Finset.prod_equiv eP (by simp) fun p _ ↦ ?_
        have hsymm : finProdFinEquiv.symm (eP p) = (eQ.symm p.1, p.2) := by
          simp [eP]
          rfl
        have hmp_le : m p ≤ 1 := by
          have h1 : m p ≤ (A.delta q' σ).degreeOf p := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m₀ : Q' × Fin (S.rank σ) →₀ ℕ ↦ m₀ p) hm
          exact le_trans h1 (hdeg q' σ p)
        simp only [tupleOf, hsymm, Equiv.apply_symm_apply]
        by_cases hmp : m p = 0
        · simp only [hmp, ↓reduceIte, pow_zero]
          exact (hnone _).symm
        · have hmp1 : m p = 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hmp), hmp1, pow_one]
          exact (ih p.2 p.1).symm
      rw [hprod_eq]
  refine ⟨Γ, h, B.lang, B.isRec_lang, ?_⟩
  rw [← hlang]
  funext t
  rw [WATA.lang_eq, Function.comp_apply, WTA.lang_eq, hinit, map_sum]
  change ∑ q' ∈ Q₀, MvPolynomial.eval (fun q ↦ A.evalState q t) (MvPolynomial.X q') =
    ∑ q ∈ Q₀.image some, B.evalState q (h.eval t)
  rw [Finset.sum_image (fun _ _ _ _ heq ↦ Option.some.inj heq)]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [MvPolynomial.eval_X, hsome t q']

/-- Proposition 6.1 (`prop:decomp`): `Rec_alt(K) ⊆ HOM ; Rec(K)`. -/
theorem recAlt_subset_invHomImage_rec (K : Type v) [CommSemiring K] :
    RecAlt.{u, v} K ⊆ invHomImage.{u, v} (Rec.{u, v} K) := by
  intro L hL
  rw [mem_recAlt_iff] at hL
  rcases recAlt_decomp hL with ⟨Γ, h, L', hrec, hwt⟩
  rw [mem_invHomImage_iff]
  exact ⟨⟨Γ, L'⟩, (mem_rec_iff).mpr hrec, h, hwt⟩

/-- Monotonicity of `invHomImage`. -/
theorem invHomImage_mono {K : Type v}
    {C₁ C₂ : Set (WeightedTreeLang.{u, v} K)} (hsub : C₁ ⊆ C₂) :
    invHomImage.{u, v} C₁ ⊆ invHomImage.{u, v} C₂ := by
  intro L hL
  rw [mem_invHomImage_iff] at hL ⊢
  rcases hL with ⟨L', hL', h, hwt⟩
  exact ⟨L', hsub hL', h, hwt⟩

/-- Theorem 6.2 (`thm:characterization`): `Rec_alt(K) = HOM ; Rec(K)`. -/
theorem recAlt_eq_invHomImage_rec (K : Type v) [CommSemiring K] :
    RecAlt.{u, v} K = invHomImage.{u, v} (Rec.{u, v} K) :=
  Set.Subset.antisymm (recAlt_subset_invHomImage_rec K)
    ((invHomImage_mono (rec_subset_recAlt K)).trans (invHomImage_recAlt_subset K))

/-! ### Borchardt (2006, Lemma 3) and Proposition 6.3 (`prop:semiring-homom`) -/

/-- Pushforward of a WTA along a semiring homomorphism `f : K₁ →+* K₂`. -/
def WTA.mapRingHom {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K₁ : Type v} {K₂ : Type w} [CommSemiring K₁] [CommSemiring K₂]
    (f : K₁ →+* K₂) (A : WTA S Q K₁) : WTA S Q K₂ where
  designated := A.designated
  rules := A.rules
  wt q σ qs := f (A.wt q σ qs)

/-- `WTA.mapRingHom` commutes with state evaluation. -/
theorem WTA.evalState_mapRingHom {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K₁ : Type v} {K₂ : Type w} [CommSemiring K₁] [CommSemiring K₂]
    (f : K₁ →+* K₂) (A : WTA S Q K₁) (q : Q) (t : Tree S) :
    (A.mapRingHom f).evalState q t = f (A.evalState q t) := by
  induction t generalizing q with
  | node σ ts ih =>
    rw [WTA.evalState_node, WTA.evalState_node, map_sum]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    rw [map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ ih i (qs i)

/-- `WTA.mapRingHom` commutes with recognized languages. -/
theorem WTA.lang_mapRingHom {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K₁ : Type v} {K₂ : Type w} [CommSemiring K₁] [CommSemiring K₂]
    (f : K₁ →+* K₂) (A : WTA S Q K₁) :
    (A.mapRingHom f).lang = f ∘ A.lang := by
  funext t
  rw [WTA.lang_eq, Function.comp_apply, WTA.lang_eq, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ A.evalState_mapRingHom f q t

/-- Borchardt (2006, Lemma 3): `Rec(_)` is closed under semiring homomorphisms. -/
theorem rec_closed_ringHom {S : RankedAlphabet.{u}} {K₁ : Type v} {K₂ : Type w}
    [CommSemiring K₁] [CommSemiring K₂] (f : K₁ →+* K₂) {L : Tree S → K₁}
    (hL : IsRec S L) :
    IsRec S (f ∘ L) := by
  rw [isRec_iff] at hL
  rcases hL with ⟨Q, hF, hN, A, rfl⟩
  rw [← A.lang_mapRingHom f]
  exact (A.mapRingHom f).isRec_lang

/-- Proposition 6.3 (`prop:semiring-homom`): `Rec_alt(_)` is closed under semiring
homomorphisms. -/
theorem recAlt_closed_ringHom {S : RankedAlphabet.{u}} {K₁ : Type v} {K₂ : Type w}
    [CommSemiring K₁] [CommSemiring K₂] (f : K₁ →+* K₂) {L : Tree S → K₁}
    (hL : IsRecAlt S L) :
    IsRecAlt S (f ∘ L) := by
  rcases recAlt_decomp hL with ⟨Γ, h, L', hrec, rfl⟩
  have hrec' : IsRec Γ (f ∘ L') := rec_closed_ringHom f hrec
  have hcomp : f ∘ (L' ∘ h.eval) = (f ∘ L') ∘ h.eval := rfl
  rw [hcomp]
  exact recAlt_closed_invHom h (isRecPol_imp_isRecAlt (isRec_imp_isRecPol hrec'))

end Papers.arxiv_2608_24262
