module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu, "The Formalization of two
Computational Models in Dafny", arXiv:2609.34883 (v1), https://arxiv.org/abs/2609.34883 (EPTCS 452,
2026, pp. 82-91, doi:10.4204/EPTCS.452.6). Original paper copyright (c) 2026 Ş. Ciobâcă,
D.E. Gratie, D.I. Rotariu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_34883.ChurchEncoding

/-!
# Parallel Reduction and the Church-Rosser Theorem (`arXiv:2609.34883v1`, Section 4)

Formalization of parallel $\beta$-reduction ($\twoheadrightarrow$), its reflexive-transitive
closure ($\twoheadrightarrow^*$), the 7 main confluence lemmas of the University of Waterloo proof
architecture (`\cite{uwaterloo:cr_thm}`), the mechanized Church-Rosser Theorem up to
$\alpha$-equivalence, and uniqueness of $\beta$-normal forms up to $\alpha$-equivalence from
Section 4 of Ciobâcă, Gratie, and Rotariu (`arXiv:2609.34883v1`).

## Main declarations

* `Papers.arxiv_2609_34883.ParRed`, `Papers.arxiv_2609_34883.ParRedStar`: parallel
  $\beta$-reduction $\twoheadrightarrow$ and its reflexive-transitive closure
  $\twoheadrightarrow^*$ on named `LambdaTerm`s.
* `Papers.arxiv_2609_34883.parRed_refl`, `Papers.arxiv_2609_34883.parRed_of_betaStep`,
  `Papers.arxiv_2609_34883.betaStar_of_parRed`, `Papers.arxiv_2609_34883.parRed_caSubst_alpha`,
  `Papers.arxiv_2609_34883.parRed_diamond_alpha`, `Papers.arxiv_2609_34883.parRed_strip_alpha`,
  `Papers.arxiv_2609_34883.betaStar_iff_parRedStar`: the 7 main parallel-reduction lemmas
  bridging $\to_\beta$, $\twoheadrightarrow$, $\twoheadrightarrow^*$, and $\to_\beta^*$ modulo
  `AlphaEquiv`.
* `Papers.arxiv_2609_34883.parRedStar_diamond_alpha`,
  `Papers.arxiv_2609_34883.church_rosser`,
  `Papers.arxiv_2609_34883.betaNormalForm_unique_alpha`: diamond property of
  $\twoheadrightarrow^*$ and $\to_\beta^*$ up to $\alpha$-equivalence (Church-Rosser Theorem) and
  $\alpha$-uniqueness of $\beta$-normal forms.

## Source correspondence

* `paper.tex`, Section 4 (, lines 392–409).
-/

@[expose] public section

namespace Papers.arxiv_2609_34883

/-- Parallel $\beta$-reduction $t \twoheadrightarrow t'$ on named `LambdaTerm`s (`paper.tex`, line
398), capable of contracting multiple existing $\beta$-redexes simultaneously in a single step. -/
inductive ParRed : LambdaTerm → LambdaTerm → Prop
  /-- Variable reflexivity step $x \twoheadrightarrow x$. -/
  | var (x : ℕ) : ParRed (.var x) (.var x)
  /-- Contextual parallel step under a lambda binder. -/
  | lam (x : ℕ) {t t' : LambdaTerm} :
      ParRed t t' → ParRed (.lam x t) (.lam x t')
  /-- Contextual parallel step in both function and argument of an application. -/
  | app {f f' a a' : LambdaTerm} :
      ParRed f f' → ParRed a a' → ParRed (.app f a) (.app f' a')
  /-- Simultaneous $\beta$-contraction $(\lambda x.\, b)\;a \twoheadrightarrow b'[[x/a']]$ when
  $b \twoheadrightarrow b'$ and $a \twoheadrightarrow a'$. -/
  | beta (x : ℕ) {body body' arg arg' : LambdaTerm} :
      ParRed body body' → ParRed arg arg' →
        ParRed (.app (.lam x body) arg) (caSubst body' x arg')

/-- Reflexive-transitive closure $\twoheadrightarrow^*$ of parallel $\beta$-reduction. -/
abbrev ParRedStar : LambdaTerm → LambdaTerm → Prop :=
  Relation.ReflTransGen ParRed

/-- Reflexivity of `ParRedStar` on every `LambdaTerm`. -/
theorem parRedStar_refl (t : LambdaTerm) : ParRedStar t t :=
  Relation.ReflTransGen.refl

/-- **Waterloo Lemma 1**: Parallel reduction $\twoheadrightarrow$ is reflexive on all
`LambdaTerm`s. -/
theorem parRed_refl (t : LambdaTerm) : ParRed t t := by
  induction t with
  | var x => exact ParRed.var x
  | lam x body ih => exact ParRed.lam x ih
  | app fn arg ihf iha => exact ParRed.app ihf iha

/-- **Waterloo Lemma 2**: Every single-step $\beta$-reduction $t \to_\beta t'$ is a parallel
reduction $t \twoheadrightarrow t'$. -/
theorem parRed_of_betaStep {t t' : LambdaTerm} (h : BetaStep t t') : ParRed t t' := by
  induction h with
  | redex x body arg =>
    exact ParRed.beta x (parRed_refl body) (parRed_refl arg)
  | lam x _ ih =>
    exact ParRed.lam x ih
  | appLeft arg _ ih =>
    exact ParRed.app ih (parRed_refl arg)
  | appRight fn _ ih =>
    exact ParRed.app (parRed_refl fn) ih

private theorem betaStar_lam (x : ℕ) {b b' : LambdaTerm} (h : BetaStar b b') :
    BetaStar (.lam x b) (.lam x b') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hStep ih =>
    exact ih.tail (BetaStep.lam x hStep)

private theorem betaStar_appLeft {f f' : LambdaTerm} (a : LambdaTerm) (h : BetaStar f f') :
    BetaStar (.app f a) (.app f' a) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hStep ih =>
    exact ih.tail (BetaStep.appLeft a hStep)

private theorem betaStar_appRight (f : LambdaTerm) {a a' : LambdaTerm} (h : BetaStar a a') :
    BetaStar (.app f a) (.app f a') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hStep ih =>
    exact ih.tail (BetaStep.appRight f hStep)

/-- **Waterloo Lemma 3**: Every parallel reduction $t \twoheadrightarrow t'$ embeds into multi-step
$\beta$-reduction $t \to_\beta^* t'$. -/
theorem betaStar_of_parRed {t t' : LambdaTerm} (h : ParRed t t') : BetaStar t t' := by
  induction h with
  | var _ =>
    exact Relation.ReflTransGen.refl
  | lam x _ ih =>
    exact betaStar_lam x ih
  | @app f f' a a' _ _ ihf iha =>
    exact (betaStar_appLeft a ihf).trans (betaStar_appRight f' iha)
  | @beta x body body' arg arg' _ _ ihBody ihArg =>
    have h₁ : BetaStar (.app (.lam x body) arg) (.app (.lam x body') arg) :=
      betaStar_appLeft arg (betaStar_lam x ihBody)
    have h₂ : BetaStar (.app (.lam x body') arg) (.app (.lam x body') arg') :=
      betaStar_appRight (.lam x body') ihArg
    exact (h₁.trans h₂).tail (BetaStep.redex x body' arg')

/-- **Waterloo Lemma 7**: Multi-step $\beta$-reduction $\to_\beta^*$ and multi-step parallel
reduction $\twoheadrightarrow^*$ coincide on `LambdaTerm`. -/
theorem betaStar_iff_parRedStar (t t' : LambdaTerm) :
    BetaStar t t' ↔ ParRedStar t t' := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih =>
      exact ih.tail (parRed_of_betaStep hStep)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih =>
      exact ih.trans (betaStar_of_parRed hStep)

/-- Parallel $\beta$-reduction on canonical locally-nameless `DeBruijnTerm`s. -/
inductive DBParRed : DeBruijnTerm → DeBruijnTerm → Prop
  /-- Bound-variable reflexivity. -/
  | bvar (i : ℕ) : DBParRed (.bvar i) (.bvar i)
  /-- Free-variable reflexivity. -/
  | fvar (x : ℕ) : DBParRed (.fvar x) (.fvar x)
  /-- Contextual step under nameless abstraction. -/
  | lam {b b' : DeBruijnTerm} : DBParRed b b' → DBParRed (.lam b) (.lam b')
  /-- Contextual step across application. -/
  | app {f f' a a' : DeBruijnTerm} :
      DBParRed f f' → DBParRed a a' → DBParRed (.app f a) (.app f' a')
  /-- Simultaneous de Bruijn $\beta$-contraction. -/
  | beta {b b' a a' : DeBruijnTerm} :
      DBParRed b b' → DBParRed a a' →
        DBParRed (.app (.lam b) a) (dbSubstBVar 0 a' b')

/-- Reflexivity of parallel reduction on canonical locally-nameless `DeBruijnTerm`s. -/
theorem dbParRed_refl (D : DeBruijnTerm) : DBParRed D D := by
  induction D with
  | bvar i => exact DBParRed.bvar i
  | fvar x => exact DBParRed.fvar x
  | lam b ih => exact DBParRed.lam ih
  | app f a ihf iha => exact DBParRed.app ihf iha

private theorem dbShift_dbSubstBVar_le {k cutoff : ℕ} (hkc : k ≤ cutoff)
    (A B : DeBruijnTerm) :
    dbShift cutoff 1 (dbSubstBVar k A B) =
      dbSubstBVar k (dbShift cutoff 1 A) (dbShift (cutoff + 1) 1 B) := by
  induction B generalizing k cutoff A with
  | bvar i =>
    rcases lt_trichotomy i k with hLt | rfl | hGt
    · have hNotCut : ¬ cutoff ≤ i := by omega
      have hNotCut1 : ¬ cutoff + 1 ≤ i := by omega
      simp [hLt, hNotCut, hNotCut1]
    · have hNotCut1 : ¬ cutoff + 1 ≤ i := by omega
      simp [hNotCut1]
    · by_cases hCut1 : cutoff + 1 ≤ i
      · have hCutSub : cutoff ≤ i - 1 := by omega
        have hNotLt : ¬ i < k := by omega
        have hNe : i ≠ k := by omega
        have hNotLt' : ¬ i + 1 < k := by omega
        have hNe' : i + 1 ≠ k := by omega
        simp only [dbSubstBVar_bvar, dbShift_bvar, hNotLt, hNe, hCutSub, hCut1, hNotLt', hNe',
          ite_true, ite_false]
        congr 1
        omega
      · have hNotCutSub : ¬ cutoff ≤ i - 1 := by omega
        have hNotLt : ¬ i < k := by omega
        have hNe : i ≠ k := by omega
        simp [hNotLt, hNe, hNotCutSub, hCut1]
  | fvar _ => rfl
  | lam body ih =>
    simp only [dbSubstBVar_lam, dbShift_lam]
    congr 1
    rw [ih (Nat.succ_le_succ hkc) (dbShift 0 1 A), dbShift_comm (Nat.zero_le cutoff) A]
  | app fn arg ihf iha =>
    simp [ihf hkc A, iha hkc A]

private theorem dbShift_dbSubstBVar_ge {cutoff k : ℕ} (hck : cutoff ≤ k)
    (P Q : DeBruijnTerm) :
    dbShift cutoff 1 (dbSubstBVar k P Q) =
      dbSubstBVar (k + 1) (dbShift cutoff 1 P) (dbShift cutoff 1 Q) := by
  induction Q generalizing cutoff k P with
  | bvar i =>
    rcases lt_trichotomy i k with hLt | rfl | hGt
    · by_cases hci : cutoff ≤ i
      · have hLt1 : i + 1 < k + 1 := by omega
        simp [hLt, hci, hLt1]
      · have hLt1 : i < k + 1 := by omega
        simp [hLt, hci, hLt1]
    · simp [hck]
    · have hci : cutoff ≤ i := by omega
      have hciSub : cutoff ≤ i - 1 := by omega
      have hNotLt : ¬ i < k := by omega
      have hNe : i ≠ k := by omega
      have hNotLt1 : ¬ i + 1 < k + 1 := by omega
      have hNe1 : i + 1 ≠ k + 1 := by omega
      simp only [dbSubstBVar_bvar, dbShift_bvar, hNotLt, hNe, hciSub, hci, hNotLt1, hNe1,
        ite_true, ite_false]
      congr 1
      omega
  | fvar _ => rfl
  | lam body ih =>
    simp only [dbSubstBVar_lam, dbShift_lam]
    congr 1
    rw [ih (Nat.succ_le_succ hck) (dbShift 0 1 P), dbShift_comm (Nat.zero_le cutoff) P]
  | app fn arg ihf iha =>
    simp [ihf hck P, iha hck P]

private theorem dbSubstBVar_dbSubstBVar {j k : ℕ} (hjk : j ≤ k)
    (P Q B : DeBruijnTerm) :
    dbSubstBVar k P (dbSubstBVar j Q B) =
      dbSubstBVar j (dbSubstBVar k P Q) (dbSubstBVar (k + 1) (dbShift j 1 P) B) := by
  induction B generalizing j k P Q with
  | bvar i =>
    rcases lt_trichotomy i j with hLtJ | rfl | hGtJ
    · have hLtK : i < k := by omega
      have hLtK1 : i < k + 1 := by omega
      simp [hLtJ, hLtK, hLtK1]
    · have hLtK1 : i < k + 1 := by omega
      simp [hLtK1]
    · rcases lt_trichotomy i (k + 1) with hLtK1 | hEqK1 | hGtK1
      · have hNotLtJ : ¬ i < j := by omega
        have hNeJ : i ≠ j := by omega
        have hSubLtK : i - 1 < k := by omega
        simp [hNotLtJ, hNeJ, hSubLtK, hLtK1]
      · subst hEqK1
        have hNotLtJ : ¬ k + 1 < j := by omega
        have hNeJ : k + 1 ≠ j := by omega
        simp [hNotLtJ, hNeJ, dbSubstBVar_dbShift_cancel]
      · have hNotLtJ : ¬ i < j := by omega
        have hNeJ : i ≠ j := by omega
        have hNotSubLtK : ¬ i - 1 < k := by omega
        have hSubNeK : i - 1 ≠ k := by omega
        have hNotLtK1 : ¬ i < k + 1 := by omega
        have hNeK1 : i ≠ k + 1 := by omega
        have hNotSubLtJ : ¬ i - 1 < j := by omega
        have hSubNeJ : i - 1 ≠ j := by omega
        simp [hNotLtJ, hNeJ, hNotSubLtK, hSubNeK, hNotLtK1, hNeK1, hNotSubLtJ, hSubNeJ]
  | fvar _ => rfl
  | lam body ih =>
    simp only [dbSubstBVar_lam]
    congr 1
    rw [ih (Nat.succ_le_succ hjk) (dbShift 0 1 P) (dbShift 0 1 Q)]
    rw [← dbShift_dbSubstBVar_ge (Nat.zero_le k) P Q, ← dbShift_comm (Nat.zero_le j) P]
  | app fn arg ihf iha =>
    simp [ihf hjk P Q, iha hjk P Q]

private theorem dbParRed_shift {M M' : DeBruijnTerm} (h : DBParRed M M') (cutoff : ℕ) :
    DBParRed (dbShift cutoff 1 M) (dbShift cutoff 1 M') := by
  induction h generalizing cutoff with
  | bvar i =>
    simp only [dbShift_bvar]
    split_ifs <;> exact DBParRed.bvar _
  | fvar x =>
    exact DBParRed.fvar x
  | lam _ ih =>
    exact DBParRed.lam (ih (cutoff + 1))
  | app _ _ ihf iha =>
    exact DBParRed.app (ihf cutoff) (iha cutoff)
  | @beta b b' a a' _ _ ihb iha =>
    rw [dbShift_dbSubstBVar_le (Nat.zero_le cutoff) a' b']
    exact DBParRed.beta (ihb (cutoff + 1)) (iha cutoff)

private theorem dbParRed_subst {M M' N N' : DeBruijnTerm}
    (hM : DBParRed M M') (hN : DBParRed N N') (k : ℕ) :
    DBParRed (dbSubstBVar k N M) (dbSubstBVar k N' M') := by
  induction hM generalizing k N N' with
  | bvar i =>
    simp only [dbSubstBVar_bvar]
    split_ifs
    · exact DBParRed.bvar i
    · exact hN
    · exact DBParRed.bvar (i - 1)
  | fvar x =>
    exact DBParRed.fvar x
  | lam _ ih =>
    exact DBParRed.lam (ih (dbParRed_shift hN 0) (k + 1))
  | app _ _ ihf iha =>
    exact DBParRed.app (ihf hN k) (iha hN k)
  | @beta b b' a a' _ _ ihb iha =>
    rw [dbSubstBVar_dbSubstBVar (Nat.zero_le k) N' a' b']
    have hShiftN : DBParRed (dbShift 0 1 N) (dbShift 0 1 N') := dbParRed_shift hN 0
    exact DBParRed.beta (ihb hShiftN (k + 1)) (iha hN k)

/-- Takahashi's complete development on `DeBruijnTerm`, contracting all $\beta$-redexes present in
`D` simultaneously from inside out. -/
def dbCompleteDev : DeBruijnTerm → DeBruijnTerm
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .lam body => .lam (dbCompleteDev body)
  | .app (.lam body) arg => dbSubstBVar 0 (dbCompleteDev arg) (dbCompleteDev body)
  | .app fn arg => .app (dbCompleteDev fn) (dbCompleteDev arg)

private theorem dbParRed_completeDev :
    ∀ (M : DeBruijnTerm) {N : DeBruijnTerm}, DBParRed M N → DBParRed N (dbCompleteDev M)
  | .bvar i, _, h => by
    cases h
    exact DBParRed.bvar i
  | .fvar x, _, h => by
    cases h
    exact DBParRed.fvar x
  | .lam body, _, h => by
    cases h with
    | lam hb =>
      exact DBParRed.lam (dbParRed_completeDev body hb)
  | .app (.bvar i) arg, _, h => by
    cases h with
    | app hf ha =>
      cases hf
      exact DBParRed.app (DBParRed.bvar i) (dbParRed_completeDev arg ha)
  | .app (.fvar x) arg, _, h => by
    cases h with
    | app hf ha =>
      cases hf
      exact DBParRed.app (DBParRed.fvar x) (dbParRed_completeDev arg ha)
  | .app (.app g₁ g₂) arg, _, h => by
    cases h with
    | app hf ha =>
      exact DBParRed.app (dbParRed_completeDev (.app g₁ g₂) hf) (dbParRed_completeDev arg ha)
  | .app (.lam body) arg, _, h => by
    cases h with
    | app hLam ha =>
      cases hLam with
      | lam hb =>
        exact DBParRed.beta (dbParRed_completeDev body hb) (dbParRed_completeDev arg ha)
    | beta hb ha =>
      exact dbParRed_subst (dbParRed_completeDev body hb) (dbParRed_completeDev arg ha) 0

private theorem dbParRed_diamond {M N₁ N₂ : DeBruijnTerm}
    (h₁ : DBParRed M N₁) (h₂ : DBParRed M N₂) :
    ∃ P : DeBruijnTerm, DBParRed N₁ P ∧ DBParRed N₂ P :=
  ⟨dbCompleteDev M, dbParRed_completeDev M h₁, dbParRed_completeDev M h₂⟩

private theorem dbParRed_of_parRed (b : List ℕ) {t t' : LambdaTerm} (h : ParRed t t') :
    DBParRed (toDeBruijnAux b t) (toDeBruijnAux b t') := by
  induction h generalizing b with
  | var x =>
    exact dbParRed_refl _
  | lam x _ ih =>
    exact DBParRed.lam (ih (x :: b))
  | app _ _ ihf iha =>
    exact DBParRed.app (ihf b) (iha b)
  | @beta x body body' arg arg' _ _ ihb iha =>
    rw [caSubst_def, toDeBruijnAux_caSubstWithIds b (defaultSubstIds_valid body' x arg')]
    exact DBParRed.beta (ihb (x :: b)) (iha b)

private theorem exists_parRed_of_dbParRed (b : List ℕ) (t : LambdaTerm) {D' : DeBruijnTerm}
    (h : DBParRed (toDeBruijnAux b t) D') :
    ∃ t' : LambdaTerm, ParRed t t' ∧ toDeBruijnAux b t' = D' := by
  induction t generalizing b D' with
  | var x =>
    refine ⟨.var x, ParRed.var x, ?_⟩
    simp only [toDeBruijnAux_var] at h ⊢
    cases hL : boundLookup x b with
    | none =>
      rw [hL] at h
      cases h
      rfl
    | some k =>
      rw [hL] at h
      cases h
      rfl
  | lam x body ih =>
    simp only [toDeBruijnAux_lam] at h
    cases h with
    | lam hb =>
      rcases ih (x :: b) hb with ⟨body', hPar, hEq⟩
      exact ⟨.lam x body', ParRed.lam x hPar, by simp [hEq]⟩
  | app fn arg ihf iha =>
    cases fn with
    | var z =>
      cases hL : boundLookup z b with
      | none =>
        have h' : DBParRed (.app (.fvar z) (toDeBruijnAux b arg)) D' := by
          simpa [hL] using h
        cases h' with
        | app hf ha =>
          rcases iha b ha with ⟨arg', hParA, hEqA⟩
          exact ⟨.app (.var z) arg', ParRed.app (ParRed.var z) hParA,
            by cases hf; simp [hL, hEqA]⟩
      | some k =>
        have h' : DBParRed (.app (.bvar k) (toDeBruijnAux b arg)) D' := by
          simpa [hL] using h
        cases h' with
        | app hf ha =>
          rcases iha b ha with ⟨arg', hParA, hEqA⟩
          exact ⟨.app (.var z) arg', ParRed.app (ParRed.var z) hParA,
            by cases hf; simp [hL, hEqA]⟩
    | app g₁ g₂ =>
      simp only [toDeBruijnAux_app] at h
      cases h with
      | app hf ha =>
        rcases ihf b hf with ⟨fn', hParF, hEqF⟩
        rcases iha b ha with ⟨arg', hParA, hEqA⟩
        exact ⟨.app fn' arg', ParRed.app hParF hParA, by simp [hEqF, hEqA]⟩
    | lam x body =>
      simp only [toDeBruijnAux_app, toDeBruijnAux_lam] at h
      cases h with
      | app hf ha =>
        rcases ihf b hf with ⟨fn', hParF, hEqF⟩
        rcases iha b ha with ⟨arg', hParA, hEqA⟩
        exact ⟨.app fn' arg', ParRed.app hParF hParA, by simp [hEqF, hEqA]⟩
      | @beta _ B' _ A' hb ha =>
        have hLamPar : DBParRed (toDeBruijnAux b (.lam x body)) (.lam B') :=
          DBParRed.lam hb
        rcases ihf b hLamPar with ⟨lamTerm, hParLam, hEqLam⟩
        cases hParLam with
        | @lam _ _ body' hParBody =>
          simp only [toDeBruijnAux_lam, DeBruijnTerm.lam.injEq] at hEqLam
          rcases iha b ha with ⟨arg', hParArg, hEqArg⟩
          refine ⟨caSubst body' x arg', ParRed.beta x hParBody hParArg, ?_⟩
          rw [caSubst_def, toDeBruijnAux_caSubstWithIds b (defaultSubstIds_valid body' x arg'),
            hEqLam, hEqArg]

private theorem dbShift_dbCloseFVar {c k : ℕ} (hck : c ≤ k) (x : ℕ) (D : DeBruijnTerm) :
    dbShift c 1 (dbCloseFVar k x D) = dbCloseFVar (k + 1) x (dbShift c 1 D) := by
  induction D generalizing c k with
  | bvar i =>
    by_cases hki : k ≤ i
    · have hci : c ≤ i := hck.trans hki
      have hci1 : c ≤ i + 1 := by omega
      have hki1 : k + 1 ≤ i + 1 := by omega
      simp [hki, hci, hci1, hki1]
    · by_cases hci : c ≤ i
      · have hNotKi1 : ¬ k + 1 ≤ i + 1 := by omega
        simp [hki, hci, hNotKi1]
      · have hNotKi1 : ¬ k + 1 ≤ i := by omega
        simp [hki, hci, hNotKi1]
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx
      simp [hck]
    · simp [hzx]
  | lam body ih =>
    simp [ih (Nat.succ_le_succ hck)]
  | app fn arg ihf iha =>
    simp [ihf hck, iha hck]

private theorem dbCloseFVar_dbSubstBVar {j k : ℕ} (hjk : j ≤ k) (x : ℕ)
    (A B : DeBruijnTerm) :
    dbCloseFVar k x (dbSubstBVar j A B) =
      dbSubstBVar j (dbCloseFVar k x A) (dbCloseFVar (k + 1) x B) := by
  induction B generalizing j k A with
  | bvar i =>
    rcases lt_trichotomy i j with hLtJ | rfl | hGtJ
    · have hNotK : ¬ k ≤ i := by omega
      have hNotK1 : ¬ k + 1 ≤ i := by omega
      simp [hLtJ, hNotK, hNotK1]
    · have hNotK1 : ¬ k + 1 ≤ i := by omega
      simp [hNotK1]
    · by_cases hk1 : k + 1 ≤ i
      · have hkSub : k ≤ i - 1 := by omega
        have hNotLtJ : ¬ i < j := by omega
        have hNeJ : i ≠ j := by omega
        have hNotLtJ1 : ¬ i + 1 < j := by omega
        have hNeJ1 : i + 1 ≠ j := by omega
        simp only [dbSubstBVar_bvar, dbCloseFVar_bvar, hNotLtJ, hNeJ, hkSub, hk1, hNotLtJ1,
          hNeJ1, ite_true, ite_false]
        congr 1
        omega
      · have hNotKSub : ¬ k ≤ i - 1 := by omega
        have hNotLtJ : ¬ i < j := by omega
        have hNeJ : i ≠ j := by omega
        simp [hNotLtJ, hNeJ, hNotKSub, hk1]
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx
      have hNotLt : ¬ k + 1 < j := by omega
      have hNe : k + 1 ≠ j := by omega
      simp [hNotLt, hNe]
    · simp [hzx]
  | lam body ih =>
    simp only [dbSubstBVar_lam, dbCloseFVar_lam]
    congr 1
    rw [ih (Nat.succ_le_succ hjk) (dbShift 0 1 A), dbShift_dbCloseFVar (Nat.zero_le k) x A]
  | app fn arg ihf iha =>
    simp [ihf hjk A, iha hjk A]

private theorem dbParRed_closeFVar {D D' : DeBruijnTerm} (h : DBParRed D D') (k x : ℕ) :
    DBParRed (dbCloseFVar k x D) (dbCloseFVar k x D') := by
  induction h generalizing k with
  | bvar i =>
    exact dbParRed_refl _
  | fvar z =>
    exact dbParRed_refl _
  | lam _ ih =>
    exact DBParRed.lam (ih (k + 1))
  | app _ _ ihf iha =>
    exact DBParRed.app (ihf k) (iha k)
  | @beta b b' a a' _ _ ihb iha =>
    rw [dbCloseFVar_dbSubstBVar (Nat.zero_le k) x a' b']
    exact DBParRed.beta (ihb (k + 1)) (iha k)

/-- **Waterloo Lemma 4** (Substitution compatibility of parallel reduction up to
$\alpha$-equivalence): if $t_1 \twoheadrightarrow t_1'$ and $t_2 \twoheadrightarrow t_2'$, then
$t_1[[x/t_2]]$ parallel-reduces to a term $\alpha$-equivalent to $t_1'[[x/t_2']]$. -/
theorem parRed_caSubst_alpha {t₁ t₁' t₂ t₂' : LambdaTerm} (x : ℕ)
    (h₁ : ParRed t₁ t₁') (h₂ : ParRed t₂ t₂') :
    ∃ u : LambdaTerm, ParRed (caSubst t₁ x t₂) u ∧ AlphaEquiv u (caSubst t₁' x t₂') := by
  have hDB₁ : DBParRed (toDeBruijn t₁) (toDeBruijn t₁') := dbParRed_of_parRed [] h₁
  have hDB₂ : DBParRed (toDeBruijn t₂) (toDeBruijn t₂') := dbParRed_of_parRed [] h₂
  have hClosed : DBParRed (dbCloseFVar 0 x (toDeBruijn t₁)) (dbCloseFVar 0 x (toDeBruijn t₁')) :=
    dbParRed_closeFVar hDB₁ 0 x
  have hSubst :
      DBParRed (toDeBruijn (caSubst t₁ x t₂)) (toDeBruijn (caSubst t₁' x t₂')) := by
    rw [toDeBruijn_caSubst, toDeBruijn_caSubst]
    exact dbParRed_subst hClosed hDB₂ 0
  rcases exists_parRed_of_dbParRed [] (caSubst t₁ x t₂) hSubst with ⟨u, hParU, hEqU⟩
  exact ⟨u, hParU, (alphaEquiv_iff_toDeBruijn_eq _ _).mpr hEqU⟩

/-- Parallel reduction is a strong bisimulation up to `AlphaEquiv`: if $t_1 =_\alpha u_1$ and
$t_1 \twoheadrightarrow t_2$, then there exists $u_2$ with $u_1 \twoheadrightarrow u_2$ and
$t_2 =_\alpha u_2$. -/
theorem alphaEquiv_parRed_bisim {t₁ u₁ t₂ : LambdaTerm}
    (hAlpha : AlphaEquiv t₁ u₁) (hPar : ParRed t₁ t₂) :
    ∃ u₂ : LambdaTerm, ParRed u₁ u₂ ∧ AlphaEquiv t₂ u₂ := by
  have hDB : DBParRed (toDeBruijn u₁) (toDeBruijn t₂) := by
    rw [← (alphaEquiv_iff_toDeBruijn_eq t₁ u₁).mp hAlpha]
    exact dbParRed_of_parRed [] hPar
  rcases exists_parRed_of_dbParRed [] u₁ hDB with ⟨u₂, hParU, hEqU⟩
  exact ⟨u₂, hParU, (alphaEquiv_iff_toDeBruijn_eq t₂ u₂).mpr hEqU.symm⟩

/-- **Waterloo Lemma 5** (Single-step diamond property of parallel reduction $\twoheadrightarrow$
up to $\alpha$-equivalence): if $t \twoheadrightarrow t_1$ and $t \twoheadrightarrow t_2$, then
there exist $t_3', t_3''$ with $t_1 \twoheadrightarrow t_3'$, $t_2 \twoheadrightarrow t_3''$, and
$t_3' =_\alpha t_3''$. -/
theorem parRed_diamond_alpha {t t₁ t₂ : LambdaTerm}
    (h₁ : ParRed t t₁) (h₂ : ParRed t t₂) :
    ∃ t₃' t₃'' : LambdaTerm,
      ParRed t₁ t₃' ∧ ParRed t₂ t₃'' ∧ AlphaEquiv t₃' t₃'' := by
  have hDB₁ : DBParRed (toDeBruijn t) (toDeBruijn t₁) := dbParRed_of_parRed [] h₁
  have hDB₂ : DBParRed (toDeBruijn t) (toDeBruijn t₂) := dbParRed_of_parRed [] h₂
  rcases dbParRed_diamond hDB₁ hDB₂ with ⟨P, hP₁, hP₂⟩
  rcases exists_parRed_of_dbParRed [] t₁ hP₁ with ⟨t₃', hPar₁, hEq₁⟩
  rcases exists_parRed_of_dbParRed [] t₂ hP₂ with ⟨t₃'', hPar₂, hEq₂⟩
  refine ⟨t₃', t₃'', hPar₁, hPar₂, ?_⟩
  rw [alphaEquiv_iff_toDeBruijn_eq]
  exact hEq₁.trans hEq₂.symm

/-- **Waterloo Lemma 6** (Strip lemma for $\twoheadrightarrow$ and $\twoheadrightarrow^*$ up to
$\alpha$-equivalence): if $t \twoheadrightarrow t_1$ and $t \twoheadrightarrow^* t_2$, then there
exist $t_3', t_3''$ with $t_1 \twoheadrightarrow^* t_3'$, $t_2 \twoheadrightarrow t_3''$, and
$t_3' =_\alpha t_3''$. -/
theorem parRed_strip_alpha {t t₁ t₂ : LambdaTerm}
    (h₁ : ParRed t t₁) (h₂ : ParRedStar t t₂) :
    ∃ t₃' t₃'' : LambdaTerm,
      ParRedStar t₁ t₃' ∧ ParRed t₂ t₃'' ∧ AlphaEquiv t₃' t₃'' := by
  induction h₂ generalizing t₁ with
  | refl =>
    exact ⟨t₁, t₁, Relation.ReflTransGen.refl, h₁, alphaEquiv_refl t₁⟩
  | @tail mid t₂ _ hMidStep ih =>
    rcases ih h₁ with ⟨u₁, u₂, hStar₁, hParMid, hAlphaU⟩
    rcases parRed_diamond_alpha hParMid hMidStep with ⟨w₁, w₂, hParU₂, hParT₂, hAlphaW⟩
    rcases alphaEquiv_parRed_bisim (alphaEquiv_symm hAlphaU) hParU₂ with ⟨v₁, hParU₁, hAlphaWV⟩
    refine ⟨v₁, w₂, hStar₁.tail hParU₁, hParT₂, ?_⟩
    exact alphaEquiv_trans (alphaEquiv_symm hAlphaWV) hAlphaW

private theorem alphaEquiv_parRedStar_bisim {t₁ u₁ t₂ : LambdaTerm}
    (hAlpha : AlphaEquiv t₁ u₁) (hStar : ParRedStar t₁ t₂) :
    ∃ u₂ : LambdaTerm, ParRedStar u₁ u₂ ∧ AlphaEquiv t₂ u₂ := by
  induction hStar generalizing u₁ with
  | refl =>
    exact ⟨u₁, Relation.ReflTransGen.refl, hAlpha⟩
  | tail _ hStep ih =>
    rcases ih hAlpha with ⟨uMid, hStarU, hAlphaMid⟩
    rcases alphaEquiv_parRed_bisim hAlphaMid hStep with ⟨u₂, hStepU, hAlpha₂⟩
    exact ⟨u₂, hStarU.tail hStepU, hAlpha₂⟩

/-- Diamond property of $\twoheadrightarrow^*$ up to $\alpha$-equivalence (`paper.tex`, line 399):
if $t \twoheadrightarrow^* t_1$ and $t \twoheadrightarrow^* t_2$, then there exist
$t_3, t_3', t_3''$ such that $t_1 \twoheadrightarrow^* t_3'$, $t_2 \twoheadrightarrow^* t_3''$,
$t_3 =_\alpha t_3'$, and $t_3 =_\alpha t_3''$. -/
theorem parRedStar_diamond_alpha {t t₁ t₂ : LambdaTerm}
    (h₁ : ParRedStar t t₁) (h₂ : ParRedStar t t₂) :
    ∃ t₃ t₃' t₃'' : LambdaTerm,
      ParRedStar t₁ t₃' ∧ ParRedStar t₂ t₃'' ∧
        AlphaEquiv t₃ t₃' ∧ AlphaEquiv t₃ t₃'' := by
  induction h₁ generalizing t₂ with
  | refl =>
    exact ⟨t₂, t₂, t₂, h₂, Relation.ReflTransGen.refl, alphaEquiv_refl t₂, alphaEquiv_refl t₂⟩
  | @tail mid t₁ _ hMidStep ih =>
    rcases ih h₂ with ⟨_, u₁, u₂, hStarMid, hStarT₂, hAlpha₁, hAlpha₂⟩
    have hAlphaU : AlphaEquiv u₁ u₂ := alphaEquiv_trans (alphaEquiv_symm hAlpha₁) hAlpha₂
    rcases parRed_strip_alpha hMidStep hStarMid with ⟨w₁, w₂, hStarT₁, hParU₁, hAlphaW⟩
    rcases alphaEquiv_parRed_bisim hAlphaU hParU₁ with ⟨v₂, hParU₂, hAlphaWV⟩
    exact ⟨w₁, w₁, v₂, hStarT₁, hStarT₂.tail hParU₂, alphaEquiv_refl w₁,
      alphaEquiv_trans hAlphaW hAlphaWV⟩

/-- **The Church-Rosser Theorem** (`paper.tex`, lines 393–396): for any $\lambda$-terms $t$, $t_1$,
and $t_2$ with $t \to_\beta^* t_1$ and $t \to_\beta^* t_2$, there exist $\lambda$-terms $t_3$,
$t_3'$, and $t_3''$ such that $t_1 \to_\beta^* t_3'$, $t_2 \to_\beta^* t_3''$, $t_3 =_\alpha t_3'$,
and $t_3 =_\alpha t_3''$. -/
theorem church_rosser {t t₁ t₂ : LambdaTerm}
    (h₁ : BetaStar t t₁) (h₂ : BetaStar t t₂) :
    ∃ t₃ t₃' t₃'' : LambdaTerm,
      BetaStar t₁ t₃' ∧ BetaStar t₂ t₃'' ∧
        AlphaEquiv t₃ t₃' ∧ AlphaEquiv t₃ t₃'' := by
  have hp₁ : ParRedStar t t₁ := (betaStar_iff_parRedStar t t₁).mp h₁
  have hp₂ : ParRedStar t t₂ := (betaStar_iff_parRedStar t t₂).mp h₂
  rcases parRedStar_diamond_alpha hp₁ hp₂ with ⟨t₃, t₃', t₃'', hs₁, hs₂, ha₁, ha₂⟩
  exact ⟨t₃, t₃', t₃'', (betaStar_iff_parRedStar t₁ t₃').mpr hs₁,
    (betaStar_iff_parRedStar t₂ t₃'').mpr hs₂, ha₁, ha₂⟩

/-- Any $\beta$-normal form (`numRedexes n = 0`) has no further `BetaStar` reducts other than
itself. -/
theorem eq_of_betaStar_of_numRedexes_eq_zero {n u : LambdaTerm}
    (hNorm : numRedexes n = 0) (hStar : BetaStar n u) :
    u = n := by
  induction hStar with
  | refl => rfl
  | @tail mid v _ hStep ih =>
    subst ih
    rcases (betaStep_iff_exists_betaReductionStep _ _).mp hStep with ⟨idx, hIdx, _⟩
    rw [hNorm] at hIdx
    exact absurd hIdx (Nat.not_lt_zero idx)

/-- Uniqueness of $\beta$-normal forms up to $\alpha$-equivalence: if $t \to_\beta^* n_1$ and
$t \to_\beta^* n_2$ where both $n_1$ and $n_2$ contain zero $\beta$-redexes, then
$n_1 =_\alpha n_2$. -/
theorem betaNormalForm_unique_alpha {t n₁ n₂ : LambdaTerm}
    (h₁ : BetaStar t n₁) (h₂ : BetaStar t n₂)
    (hNorm₁ : numRedexes n₁ = 0) (hNorm₂ : numRedexes n₂ = 0) :
    AlphaEquiv n₁ n₂ := by
  rcases church_rosser h₁ h₂ with ⟨t₃, t₃', t₃'', hs₁, hs₂, ha₁, ha₂⟩
  have hEq₁ : t₃' = n₁ := eq_of_betaStar_of_numRedexes_eq_zero hNorm₁ hs₁
  have hEq₂ : t₃'' = n₂ := eq_of_betaStar_of_numRedexes_eq_zero hNorm₂ hs₂
  subst hEq₁ hEq₂
  exact alphaEquiv_trans (alphaEquiv_symm ha₁) ha₂

end Papers.arxiv_2609_34883

end
