module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Li, Jialiang Yan, "Logics of Filter
   Bubbles", arXiv:2609.21565 (v1), https://arxiv.org/abs/2609.21565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21565.DynamicHilbert
public import Papers.arxiv_2609_21565.StaticCompleteness

/-!
# Dynamic Reduction, Strong Completeness of $H_D$, and Decidability of $\mathcal{L}_D$

This module formalizes the dynamic reduction lemma, soundness and strong completeness of $H_D$,
and decidability of $\mathcal{L}_D$ from Section 4.4 of Li and Yan's *Logics of Filter Bubbles*
(`arXiv:2609.21565v1`):

- **Dynamic reduction (Lemma 4.3)**: single-update elimination `elimUpdateStep`
  ($R_{\mathcal{F}} : \mathcal{L}_0 \to \mathcal{L}_0$), full update elimination `elimUpdates`
  ($U : \mathcal{L}_D \to \mathcal{L}_0$), threshold elimination `elimThresholds`
  ($T : \mathcal{L}_0 \to \mathcal{L}_@$), composite reduction `dynRed`
  ($\mathrm{red} = T \circ U : \mathcal{L}_D \to \mathcal{L}_@$), comparison-parametrized
  procedure `dynRedWith` and derivation constructor `dynRedDerivWith`, threshold-freeness
  `isThresholdFree_dynRed`, derivation tree `dynRedDeriv`, and provable equivalence
  `hdProvable_dynRed` ($\vdash_{H_D} \varphi \leftrightarrow \mathrm{red}(\varphi)$).
- **Model conversion on $\mathcal{L}_@$**: relation regeneration `StaticModel.toNetworkModel`
  preserving domain, nominal denotations, atomic valuations, and satisfaction of all
  threshold-free formulas (`StaticModel.satisfies_toNetworkModel_iff`), yielding equivalence of
  static and network satisfiability/validity on $\mathcal{L}_@$.
- **Strong completeness of $H_D$ (Theorem 4.4)**: `hdProves_iff_dynamicConsequence`
  ($\Gamma \vdash_{H_D} \varphi \iff \Gamma \models \varphi$ over network models).
- **Decidability of $\mathcal{L}_D$ (Corollary 4.5)**: Boolean decision procedures
  `decideDynamicSatisfiableWith`, `decideDynamicValidWith`, `decideDynamicSatisfiable`, and
  `decideDynamicValid` with soundness/completeness equivalences and `DecidablePred` instances.

## Main declarations

- `Papers.arxiv_2609_21565.elimUpdateStep`, `Papers.arxiv_2609_21565.elimUpdates`,
  `Papers.arxiv_2609_21565.elimThresholds`, `Papers.arxiv_2609_21565.dynRed`,
  `Papers.arxiv_2609_21565.dynRedWith`, `Papers.arxiv_2609_21565.dynRedDeriv`,
  `Papers.arxiv_2609_21565.dynRedDerivWith`, `Papers.arxiv_2609_21565.hdProvable_dynRed`
- `Papers.arxiv_2609_21565.StaticModel.toNetworkModel`,
  `Papers.arxiv_2609_21565.StaticModel.isNetworkModel_toNetworkModel`,
  `Papers.arxiv_2609_21565.StaticModel.satisfies_toNetworkModel_iff`
- `Papers.arxiv_2609_21565.hdProves_iff_dynamicConsequence`
- `Papers.arxiv_2609_21565.decideDynamicSatisfiableWith`,
  `Papers.arxiv_2609_21565.decideDynamicValidWith`,
  `Papers.arxiv_2609_21565.decideDynamicSatisfiable`,
  `Papers.arxiv_2609_21565.decideDynamicValid`

## Source correspondence

- `main.tex`:
  - Section 4.4 (Lemma 4.3 , Theorem 4.4
    , Corollary 4.5 )

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_21565

open scoped ThresholdGrid

universe uP uO uA

/-! ### Dynamic Reduction $\mathrm{red} : \mathcal{L}_D \to \mathcal{L}_@$ (Lemma 4.3) -/

section DynamicReduction

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Single-update elimination $R_{\mathcal{F}} : \mathcal{L}_0 \to \mathcal{L}_0$ replacing
$[\mathcal{F}]\chi$ with an equivalent static formula via the reduction schemes. -/
noncomputable def elimUpdateStep [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) :
    StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p =>
    StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
      (F.1.pre e).imp (F.1.post e p)
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdateStep δ F ψ)
  | .and ψ χ => .and (elimUpdateStep δ F ψ) (elimUpdateStep δ F χ)
  | .at i ψ => .at i (elimUpdateStep δ F ψ)
  | .dia r ψ =>
    StaticFormula.bigOr Finset.univ fun i ↦
      StaticFormula.bigOr Finset.univ fun j ↦
        .and (.nom i)
          (.and (StaticFormula.updatedSimilarity δ F r i j)
            (.at j (elimUpdateStep δ F ψ)))

/-- Definitional expansion of `elimUpdateStep`. -/
lemma elimUpdateStep_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) (χ : StaticFormula P Ω m) :
    elimUpdateStep δ F χ = match χ with
      | .atom p =>
        StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
          (F.1.pre e).imp (F.1.post e p)
      | .nom i => .nom i
      | .neg ψ => .neg (elimUpdateStep δ F ψ)
      | .and ψ ξ => .and (elimUpdateStep δ F ψ) (elimUpdateStep δ F ξ)
      | .at i ψ => .at i (elimUpdateStep δ F ψ)
      | .dia r ψ =>
        StaticFormula.bigOr Finset.univ fun i ↦
          StaticFormula.bigOr Finset.univ fun j ↦
            .and (.nom i)
              (.and (StaticFormula.updatedSimilarity δ F r i j)
                (.at j (elimUpdateStep δ F ψ))) := by
  cases χ <;> rfl

/-- Recursive update elimination $U : \mathcal{L}_D \to \mathcal{L}_0$ mapping dynamic formulas
to static formulas by iterating `elimUpdateStep`. -/
noncomputable def elimUpdates [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ) :
    DynamicFormula P Ω m Feeds → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdates δ ψ)
  | .and ψ χ => .and (elimUpdates δ ψ) (elimUpdates δ χ)
  | .dia r ψ => .dia r (elimUpdates δ ψ)
  | .at i ψ => .at i (elimUpdates δ ψ)
  | .upd F ψ => elimUpdateStep δ F.1 (elimUpdates δ ψ)

/-- Definitional expansion of `elimUpdates`. -/
lemma elimUpdates_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    elimUpdates δ φ = match φ with
      | .atom p => .atom p
      | .nom i => .nom i
      | .neg ψ => .neg (elimUpdates δ ψ)
      | .and ψ χ => .and (elimUpdates δ ψ) (elimUpdates δ χ)
      | .dia r ψ => .dia r (elimUpdates δ ψ)
      | .at i ψ => .at i (elimUpdates δ ψ)
      | .upd F ψ => elimUpdateStep δ F.1 (elimUpdates δ ψ) := by
  cases φ <;> rfl

/-- Threshold elimination $T : \mathcal{L}_0 \to \mathcal{L}_@$ replacing $\langle r \rangle \psi$
via the right-hand side of $(\mathrm{Net}_r)$. -/
noncomputable def elimThresholds [Nonempty P] [Fintype P] [Fintype Ω]
    (δ : Set P → Set P → ℝ) : StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimThresholds δ ψ)
  | .and ψ χ => .and (elimThresholds δ ψ) (elimThresholds δ χ)
  | .at i ψ => .at i (elimThresholds δ ψ)
  | .dia r ψ =>
    StaticFormula.bigOr (similarityPairs δ r) fun st ↦
      .and (StaticFormula.exactProfile st.1)
        (StaticFormula.bigOr Finset.univ fun j ↦
          .at j (.and (StaticFormula.exactProfile st.2) (elimThresholds δ ψ)))

/-- Definitional expansion of `elimThresholds`. -/
lemma elimThresholds_def [Nonempty P] [Fintype P] [Fintype Ω]
    (δ : Set P → Set P → ℝ) (χ : StaticFormula P Ω m) :
    elimThresholds δ χ = match χ with
      | .atom p => .atom p
      | .nom i => .nom i
      | .neg ψ => .neg (elimThresholds δ ψ)
      | .and ψ ξ => .and (elimThresholds δ ψ) (elimThresholds δ ξ)
      | .at i ψ => .at i (elimThresholds δ ψ)
      | .dia r ψ =>
        StaticFormula.bigOr (similarityPairs δ r) fun st ↦
          .and (StaticFormula.exactProfile st.1)
            (StaticFormula.bigOr Finset.univ fun j ↦
              .at j (.and (StaticFormula.exactProfile st.2) (elimThresholds δ ψ))) := by
  cases χ <;> rfl

/-- Composite dynamic reduction $\mathrm{red} := T \circ U : \mathcal{L}_D \to \mathcal{L}_@$. -/
noncomputable def dynRed [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) : StaticFormula P Ω m :=
  elimThresholds δ (elimUpdates δ φ)

/-- Definitional expansion of `dynRed`. -/
lemma dynRed_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    dynRed δ φ = elimThresholds δ (elimUpdates δ φ) :=
  rfl

/-- Every formula produced by `elimThresholds` belongs to the threshold-free fragment
$\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_elimThresholds [Nonempty P] [Fintype P] [Fintype Ω]
    (δ : Set P → Set P → ℝ) (χ : StaticFormula P Ω m) :
    (elimThresholds δ χ).IsThresholdFree := by
  induction χ with
  | atom _ => trivial
  | nom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | «at» _ _ ih => exact ih
  | dia r ψ ih =>
    rw [elimThresholds_def, StaticFormula.isThresholdFree_bigOr]
    intro st _
    rw [StaticFormula.isThresholdFree_and]
    refine ⟨StaticFormula.isThresholdFree_exactProfile st.1, ?_⟩
    rw [StaticFormula.isThresholdFree_bigOr]
    intro j _
    rw [StaticFormula.isThresholdFree_at, StaticFormula.isThresholdFree_and]
    exact ⟨StaticFormula.isThresholdFree_exactProfile st.2, ih⟩

/-- Every reduced formula $\mathrm{red}(\varphi)$ belongs to the threshold-free fragment
$\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_dynRed [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    (dynRed δ φ).IsThresholdFree :=
  isThresholdFree_elimThresholds δ (elimUpdates δ φ)

/-! #### Comparison-Parametrized Dynamic Reduction Procedure -/

/-- Similarity pairs filtered by a Boolean grid-comparison procedure
`cmp : Finset P → Finset P → ThresholdGrid m → Bool`. -/
def similarityPairsWith [Fintype P]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (r : ThresholdGrid m) : Finset (Finset P × Finset P) :=
  let Ppow := (Finset.univ : Finset P).powerset
  (Ppow ×ˢ Ppow).filter fun st ↦ cmp st.1 st.2 r = true

/-- Updated threshold-relation formula $\mathbb{T}_r^{\mathcal{F}}(i, j)$ computed via Boolean
comparison procedure `cmp`. -/
noncomputable def updatedSimilarityWith [Nonempty P] [Fintype P] [NeZero m]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (F : FeedModel P Ω m) (r : ThresholdGrid m) (i j : Ω) : StaticFormula P Ω m :=
  StaticFormula.bigOr (similarityPairsWith cmp r) fun st ↦
    .and (StaticFormula.profileFormula F st.1 i) (StaticFormula.profileFormula F st.2 j)

/-- Single-update elimination $R_{\mathcal{F}}$ parametrized by Boolean comparison procedure
`cmp`. -/
noncomputable def elimUpdateStepWith [Nonempty P] [Fintype P] [Fintype Ω]
    [NeZero m] (cmp : Finset P → Finset P → ThresholdGrid m → Bool) (F : FeedModel P Ω m) :
    StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p =>
    StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
      (F.1.pre e).imp (F.1.post e p)
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdateStepWith cmp F ψ)
  | .and ψ χ => .and (elimUpdateStepWith cmp F ψ) (elimUpdateStepWith cmp F χ)
  | .at i ψ => .at i (elimUpdateStepWith cmp F ψ)
  | .dia r ψ =>
    StaticFormula.bigOr Finset.univ fun i ↦
      StaticFormula.bigOr Finset.univ fun j ↦
        .and (.nom i)
          (.and (updatedSimilarityWith cmp F r i j)
            (.at j (elimUpdateStepWith cmp F ψ)))

/-- Recursive update elimination $U$ parametrized by Boolean comparison procedure `cmp`. -/
noncomputable def elimUpdatesWith [Nonempty P] [Fintype P] [Fintype Ω]
    [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) :
    DynamicFormula P Ω m Feeds → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdatesWith cmp ψ)
  | .and ψ χ => .and (elimUpdatesWith cmp ψ) (elimUpdatesWith cmp χ)
  | .dia r ψ => .dia r (elimUpdatesWith cmp ψ)
  | .at i ψ => .at i (elimUpdatesWith cmp ψ)
  | .upd F ψ => elimUpdateStepWith cmp F.1 (elimUpdatesWith cmp ψ)

/-- Threshold elimination $T$ parametrized by Boolean comparison procedure `cmp`. -/
noncomputable def elimThresholdsWith [Nonempty P] [Fintype P] [Fintype Ω]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) :
    StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimThresholdsWith cmp ψ)
  | .and ψ χ => .and (elimThresholdsWith cmp ψ) (elimThresholdsWith cmp χ)
  | .at i ψ => .at i (elimThresholdsWith cmp ψ)
  | .dia r ψ =>
    StaticFormula.bigOr (similarityPairsWith cmp r) fun st ↦
      .and (StaticFormula.exactProfile st.1)
        (StaticFormula.bigOr Finset.univ fun j ↦
          .at j (.and (StaticFormula.exactProfile st.2) (elimThresholdsWith cmp ψ)))

/-- Dynamic reduction $\mathrm{red}$ parametrized by a Boolean comparison procedure `cmp`
deciding $\lceil \delta(S, T) \rceil_G \le r$. -/
noncomputable def dynRedWith [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) : StaticFormula P Ω m :=
  elimThresholdsWith cmp (elimUpdatesWith cmp φ)

/-- Definitional expansion of `dynRedWith`. -/
lemma dynRedWith_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) :
    dynRedWith cmp φ = elimThresholdsWith cmp (elimUpdatesWith cmp φ) :=
  rfl

/-- When `cmp` decides $\lceil \delta(S, T) \rceil_G \le r$, `similarityPairsWith cmp r` has the
same elements as `similarityPairs δ r` (and is equal as a `Finset` up to `DecidableEq`). -/
theorem mem_similarityPairsWith_iff [Fintype P]
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (r : ThresholdGrid m) (st : Finset P × Finset P) :
    st ∈ similarityPairsWith cmp r ↔ st ∈ similarityPairs δ r := by
  simp [similarityPairsWith, hcmp]

/-! #### Syntactic Equivalence Proofs in $H_D$ (Lemma 4.3) -/

section SyntacticDerivations

variable [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
  {Feeds : Set (FeedModel P Ω m)}

/-- Derivation tree in $H_D$ for $[\mathcal{F}]\chi \leftrightarrow R_{\mathcal{F}}(\chi)$. -/
noncomputable def elimUpdateStepDeriv (δ : Set P → Set P → ℝ) (F : Feeds)
    (χ : StaticFormula P Ω m) :
    HDDerivTree δ Feeds
      ((DynamicFormula.upd F (χ.toDynamic Feeds)).iff
        ((elimUpdateStep δ F.1 χ).toDynamic Feeds)) := by
  induction χ with
  | atom p =>
    rw [StaticFormula.toDynamic_atom, elimUpdateStep_def, StaticFormula.toDynamic_bigAnd]
    simpa only [StaticFormula.toDynamic_imp] using HDDerivTree.axRAAtom F p
  | nom i =>
    exact .axRANom F i
  | neg ψ ih =>
    rw [StaticFormula.toDynamic_neg, elimUpdateStep_def, StaticFormula.toDynamic_neg]
    exact hdTreeIffTrans (.axRANeg F (ψ.toDynamic Feeds)) (hdTreeNegCongr ih)
  | and ψ ξ ih₁ ih₂ =>
    rw [StaticFormula.toDynamic_and, elimUpdateStep_def, StaticFormula.toDynamic_and]
    exact hdTreeIffTrans (.axRAConj F (ψ.toDynamic Feeds) (ξ.toDynamic Feeds))
      (hdTreeAndCongr ih₁ ih₂)
  | «at» i ψ ih =>
    rw [StaticFormula.toDynamic_at, elimUpdateStep_def, StaticFormula.toDynamic_at]
    exact hdTreeIffTrans (.axRAAt F i (ψ.toDynamic Feeds)) (.repl (.at i .hole) ih)
  | dia r ψ ih =>
    rw [StaticFormula.toDynamic_dia, elimUpdateStep_def, StaticFormula.toDynamic_bigOr]
    have hRAT := HDDerivTree.axRAT (δ := δ) F r (ψ.toDynamic Feeds)
    refine hdTreeIffTrans hRAT (hdTreeBigOrCongr Finset.univ fun i _ ↦ ?_)
    rw [StaticFormula.toDynamic_bigOr]
    refine hdTreeBigOrCongr Finset.univ fun j _ ↦ ?_
    rw [StaticFormula.toDynamic_and, StaticFormula.toDynamic_nom, StaticFormula.toDynamic_and,
      StaticFormula.toDynamic_at]
    exact hdTreeAndCongr (hdTreeIffRefl δ _)
      (hdTreeAndCongr (hdTreeIffRefl δ _) (.repl (.at j .hole) ih))

/-- Derivation tree in $H_D$ for $\varphi \leftrightarrow U(\varphi)$. -/
noncomputable def elimUpdatesDeriv (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((elimUpdates δ φ).toDynamic Feeds)) := by
  induction φ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [elimUpdates_def, StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ χ ih₁ ih₂ =>
    rw [elimUpdates_def, StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | dia r ψ ih =>
    rw [elimUpdates_def, StaticFormula.toDynamic_dia]
    exact .repl (.dia r .hole) ih
  | «at» i ψ ih =>
    rw [elimUpdates_def, StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | upd F ψ ih =>
    rw [elimUpdates_def]
    exact hdTreeIffTrans (.repl (.upd F .hole) ih) (elimUpdateStepDeriv δ F (elimUpdates δ ψ))

/-- Derivation tree in $H_D$ for $\chi \leftrightarrow T(\chi)$. -/
noncomputable def elimThresholdsDeriv (δ : Set P → Set P → ℝ)
    (χ : StaticFormula P Ω m) :
    HDDerivTree δ Feeds ((χ.toDynamic Feeds).iff ((elimThresholds δ χ).toDynamic Feeds)) := by
  induction χ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [StaticFormula.toDynamic_neg, elimThresholds_def, StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ ξ ih₁ ih₂ =>
    rw [StaticFormula.toDynamic_and, elimThresholds_def, StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | «at» i ψ ih =>
    rw [StaticFormula.toDynamic_at, elimThresholds_def, StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | dia r ψ ih =>
    rw [StaticFormula.toDynamic_dia, elimThresholds_def, StaticFormula.toDynamic_bigOr]
    have hDia : HDDerivTree δ Feeds
        ((DynamicFormula.dia r (ψ.toDynamic Feeds)).iff
          (.dia r ((elimThresholds δ ψ).toDynamic Feeds))) :=
      .repl (.dia r .hole) ih
    have hNet := HDDerivTree.axNet (δ := δ) r ((elimThresholds δ ψ).toDynamic Feeds)
    refine hdTreeIffTrans hDia (hdTreeIffTrans hNet (hdTreeBigOrCongr (similarityPairs δ r)
      fun st _ ↦ ?_))
    rw [StaticFormula.toDynamic_and, StaticFormula.toDynamic_bigOr]
    refine hdTreeAndCongr (hdTreeIffRefl δ _) (hdTreeBigOrCongr Finset.univ fun j _ ↦ ?_)
    rw [StaticFormula.toDynamic_at, StaticFormula.toDynamic_and]
    exact hdTreeIffRefl δ _

/-- **Lemma 4.3 (`lem:dynamic-reduction`), explicit derivation tree**: constructs a derivation
tree in $H_D$ for $\varphi \leftrightarrow \mathrm{red}(\varphi)$. -/
noncomputable def dynRedDeriv (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((dynRed δ φ).toDynamic Feeds)) :=
  hdTreeIffTrans (elimUpdatesDeriv δ φ) (elimThresholdsDeriv δ (elimUpdates δ φ))

/-- **Lemma 4.3 (`lem:dynamic-reduction`), provability statement**:
$\vdash_{H_D} \varphi \leftrightarrow \mathrm{red}(\varphi)$ for every
$\varphi \in \mathcal{L}_D$. -/
theorem hdProvable_dynRed (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    HDProvable δ (φ.iff ((dynRed δ φ).toDynamic Feeds)) :=
  ⟨dynRedDeriv δ φ⟩

/-- Derivation tree in $H_D$ equating `updatedSimilarity` and `updatedSimilarityWith cmp`. -/
noncomputable def updatedSimilarityWithDeriv
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (F : FeedModel P Ω m) (r : ThresholdGrid m) (i j : Ω) :
    HDDerivTree δ Feeds
      (((StaticFormula.updatedSimilarity δ F r i j).toDynamic Feeds).iff
        ((updatedSimilarityWith cmp F r i j).toDynamic Feeds)) := by
  have h1 : (StaticFormula.updatedSimilarity δ F r i j).toDynamic Feeds =
      DynamicFormula.bigOr (similarityPairs δ r) (fun st ↦
        (.and (StaticFormula.profileFormula F st.1 i)
          (StaticFormula.profileFormula F st.2 j) : StaticFormula P Ω m).toDynamic Feeds) := by
    have hEq : StaticFormula.updatedSimilarity δ F r i j =
        StaticFormula.bigOr (similarityPairs δ r) fun st ↦
          .and (StaticFormula.profileFormula F st.1 i)
            (StaticFormula.profileFormula F st.2 j) := by
      rw [StaticFormula.updatedSimilarity_def, similarityPairs_def]
    rw [hEq, StaticFormula.toDynamic_bigOr]
  have h2 : (updatedSimilarityWith cmp F r i j).toDynamic Feeds =
      DynamicFormula.bigOr (similarityPairsWith cmp r) (fun st ↦
        (.and (StaticFormula.profileFormula F st.1 i)
          (StaticFormula.profileFormula F st.2 j) : StaticFormula P Ω m).toDynamic Feeds) := by
    rw [updatedSimilarityWith, StaticFormula.toDynamic_bigOr]
  rw [h1, h2, DynamicFormula.bigOr_def, DynamicFormula.bigOr_def]
  refine hdTreeDisjListExt δ fun x ↦ ?_
  simp only [List.mem_map, Finset.mem_toList]
  exact exists_congr fun st ↦ and_congr (mem_similarityPairsWith_iff hcmp r st).symm Iff.rfl

/-- Derivation tree in $H_D$ equating `elimUpdateStep` and `elimUpdateStepWith cmp`. -/
noncomputable def elimUpdateStepWithEquiv
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (F : FeedModel P Ω m) (χ : StaticFormula P Ω m) :
    HDDerivTree δ Feeds
      (((elimUpdateStep δ F χ).toDynamic Feeds).iff
        ((elimUpdateStepWith cmp F χ).toDynamic Feeds)) := by
  induction χ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [elimUpdateStep_def, elimUpdateStepWith, StaticFormula.toDynamic_neg,
      StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ ξ ih₁ ih₂ =>
    rw [elimUpdateStep_def, elimUpdateStepWith, StaticFormula.toDynamic_and,
      StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | «at» i ψ ih =>
    rw [elimUpdateStep_def, elimUpdateStepWith, StaticFormula.toDynamic_at,
      StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | dia r ψ ih =>
    rw [elimUpdateStep_def, elimUpdateStepWith, StaticFormula.toDynamic_bigOr,
      StaticFormula.toDynamic_bigOr]
    refine hdTreeBigOrCongr Finset.univ fun i _ ↦ ?_
    rw [StaticFormula.toDynamic_bigOr, StaticFormula.toDynamic_bigOr]
    refine hdTreeBigOrCongr Finset.univ fun j _ ↦ ?_
    rw [StaticFormula.toDynamic_and, StaticFormula.toDynamic_and, StaticFormula.toDynamic_and,
      StaticFormula.toDynamic_and, StaticFormula.toDynamic_at, StaticFormula.toDynamic_at]
    exact hdTreeAndCongr (hdTreeIffRefl δ _)
      (hdTreeAndCongr (updatedSimilarityWithDeriv hcmp F r i j) (.repl (.at j .hole) ih))

/-- Derivation tree in $H_D$ for $\varphi \leftrightarrow U_{\mathrm{cmp}}(\varphi)$. -/
noncomputable def elimUpdatesWithDeriv
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((elimUpdatesWith cmp φ).toDynamic Feeds)) := by
  induction φ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [elimUpdatesWith, StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ χ ih₁ ih₂ =>
    rw [elimUpdatesWith, StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | dia r ψ ih =>
    rw [elimUpdatesWith, StaticFormula.toDynamic_dia]
    exact .repl (.dia r .hole) ih
  | «at» i ψ ih =>
    rw [elimUpdatesWith, StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | upd F ψ ih =>
    rw [elimUpdatesWith]
    exact hdTreeIffTrans (.repl (.upd F .hole) ih)
      (hdTreeIffTrans (elimUpdateStepDeriv δ F (elimUpdatesWith cmp ψ))
        (elimUpdateStepWithEquiv hcmp F.1 (elimUpdatesWith cmp ψ)))

/-- Derivation tree in $H_D$ for $\chi \leftrightarrow T_{\mathrm{cmp}}(\chi)$. -/
noncomputable def elimThresholdsWithDeriv
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (χ : StaticFormula P Ω m) :
    HDDerivTree δ Feeds
      ((χ.toDynamic Feeds).iff ((elimThresholdsWith cmp χ).toDynamic Feeds)) := by
  induction χ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [StaticFormula.toDynamic_neg, elimThresholdsWith, StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ ξ ih₁ ih₂ =>
    rw [StaticFormula.toDynamic_and, elimThresholdsWith, StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | «at» i ψ ih =>
    rw [StaticFormula.toDynamic_at, elimThresholdsWith, StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | dia r ψ ih =>
    rw [StaticFormula.toDynamic_dia, elimThresholdsWith, StaticFormula.toDynamic_bigOr]
    have hDia : HDDerivTree δ Feeds
        ((DynamicFormula.dia r (ψ.toDynamic Feeds)).iff
          (.dia r ((elimThresholdsWith cmp ψ).toDynamic Feeds))) :=
      .repl (.dia r .hole) ih
    have hNet := HDDerivTree.axNet (δ := δ) r ((elimThresholdsWith cmp ψ).toDynamic Feeds)
    have hCong : HDDerivTree δ Feeds
        ((DynamicFormula.bigOr (similarityPairs δ r) fun st ↦
            .and ((StaticFormula.exactProfile st.1).toDynamic Feeds)
              (DynamicFormula.bigOr Finset.univ fun j ↦
                .at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds)
                  ((elimThresholdsWith cmp ψ).toDynamic Feeds)))).iff
          (DynamicFormula.bigOr (similarityPairs δ r) fun st ↦
            ((StaticFormula.and (StaticFormula.exactProfile st.1)
              (StaticFormula.bigOr Finset.univ fun j ↦
                .at j (.and (StaticFormula.exactProfile st.2)
                  (elimThresholdsWith cmp ψ)))).toDynamic Feeds))) := by
      refine hdTreeBigOrCongr (similarityPairs δ r) fun st _ ↦ ?_
      rw [StaticFormula.toDynamic_and, StaticFormula.toDynamic_bigOr]
      refine hdTreeAndCongr (hdTreeIffRefl δ _) (hdTreeBigOrCongr Finset.univ fun j _ ↦ ?_)
      rw [StaticFormula.toDynamic_at, StaticFormula.toDynamic_and]
      exact hdTreeIffRefl δ _
    have hExt : HDDerivTree δ Feeds
        ((DynamicFormula.bigOr (similarityPairs δ r) fun st ↦
            ((StaticFormula.and (StaticFormula.exactProfile st.1)
              (StaticFormula.bigOr Finset.univ fun j ↦
                .at j (.and (StaticFormula.exactProfile st.2)
                  (elimThresholdsWith cmp ψ)))).toDynamic Feeds)).iff
          (DynamicFormula.bigOr (similarityPairsWith cmp r) fun st ↦
            ((StaticFormula.and (StaticFormula.exactProfile st.1)
              (StaticFormula.bigOr Finset.univ fun j ↦
                .at j (.and (StaticFormula.exactProfile st.2)
                  (elimThresholdsWith cmp ψ)))).toDynamic Feeds))) := by
      rw [DynamicFormula.bigOr_def, DynamicFormula.bigOr_def]
      refine hdTreeDisjListExt δ fun x ↦ ?_
      simp only [List.mem_map, Finset.mem_toList]
      exact exists_congr fun st ↦ and_congr (mem_similarityPairsWith_iff hcmp r st).symm Iff.rfl
    exact hdTreeIffTrans hDia (hdTreeIffTrans hNet (hdTreeIffTrans hCong hExt))

/-- **Lemma 4.3 (`lem:dynamic-reduction`), comparison-parametrized derivation**: given a Boolean
procedure `cmp` deciding $\lceil \delta(S, T) \rceil_G \le r$, constructs a derivation tree in
$H_D$ for $\varphi \leftrightarrow \mathrm{dynRedWith}\ \mathrm{cmp}\ \varphi$. -/
noncomputable def dynRedDerivWith
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((dynRedWith cmp φ).toDynamic Feeds)) :=
  hdTreeIffTrans (elimUpdatesWithDeriv hcmp φ)
    (elimThresholdsWithDeriv hcmp (elimUpdatesWith cmp φ))

omit [NeZero m] in
/-- Every formula produced by `elimThresholdsWith cmp` belongs to $\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_elimThresholdsWith
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) (χ : StaticFormula P Ω m) :
    (elimThresholdsWith cmp χ).IsThresholdFree := by
  induction χ with
  | atom _ => trivial
  | nom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | «at» _ _ ih => exact ih
  | dia r ψ ih =>
    rw [elimThresholdsWith, StaticFormula.isThresholdFree_bigOr]
    intro st _
    rw [StaticFormula.isThresholdFree_and]
    refine ⟨StaticFormula.isThresholdFree_exactProfile st.1, ?_⟩
    rw [StaticFormula.isThresholdFree_bigOr]
    intro j _
    rw [StaticFormula.isThresholdFree_at, StaticFormula.isThresholdFree_and]
    exact ⟨StaticFormula.isThresholdFree_exactProfile st.2, ih⟩

/-- Every formula produced by `dynRedWith cmp` belongs to $\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_dynRedWith
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) (φ : DynamicFormula P Ω m Feeds) :
    (dynRedWith cmp φ).IsThresholdFree :=
  isThresholdFree_elimThresholdsWith cmp (elimUpdatesWith cmp φ)

/-- Semantic equivalence of $\varphi$ and $\mathrm{red}(\varphi)$ at every agent of every
network model relative to $\delta$. -/
theorem dynSatisfies_iff_satisfies_dynRed
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (a : M.Agent)
    (φ : DynamicFormula P Ω m Feeds) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ ↔ M.Satisfies a (dynRed δ φ) := by
  let _ := isStaticNetworkModel_of_isNetworkModel δ M
  have hiff := (StaticModel.dynSatisfies_iff M δ a φ ((dynRed δ φ).toDynamic Feeds)).mp
    (hdDerivTree_sound (dynRedDeriv δ φ) M a)
  exact hiff.trans (StaticModel.dynSatisfies_toDynamic M δ a (dynRed δ φ))

/-- Semantic equivalence of $\varphi$ and `dynRedWith cmp φ` at every agent of every network
model when `cmp` decides $\lceil \delta(S, T) \rceil_G \le r$. -/
theorem dynSatisfies_iff_satisfies_dynRedWith
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (a : M.Agent)
    (φ : DynamicFormula P Ω m Feeds) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ ↔ M.Satisfies a (dynRedWith cmp φ) := by
  let _ := isStaticNetworkModel_of_isNetworkModel δ M
  have hiff := (StaticModel.dynSatisfies_iff M δ a φ ((dynRedWith cmp φ).toDynamic Feeds)).mp
    (hdDerivTree_sound (dynRedDerivWith hcmp φ) M a)
  exact hiff.trans (StaticModel.dynSatisfies_toDynamic M δ a (dynRedWith cmp φ))

end SyntacticDerivations

end DynamicReduction

/-! ### Model Conversion on the Threshold-Free Fragment $\mathcal{L}_@$ -/

section ModelConversion

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Regenerate the threshold relations of a static model $M$ from its attitude profiles via
equation $a \sim_r b \iff \lceil \delta(S_M(a), S_M(b)) \rceil_G \le r$, retaining its agent
domain, nominal denotations, and atomic valuations. -/
noncomputable def StaticModel.toNetworkModel (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) : StaticModel.{uP, uO, uA} P Ω m :=
  StaticModel.ofAttitude M.Agent M.denote M.valAtom δ

/-- Definitional expansion of `StaticModel.toNetworkModel`. -/
lemma StaticModel.toNetworkModel_def (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) :
    M.toNetworkModel δ = StaticModel.ofAttitude M.Agent M.denote M.valAtom δ :=
  rfl

/-- Regenerating relations of any static network model $M$ produces a network model relative
to $\delta$. -/
theorem StaticModel.isNetworkModel_toNetworkModel [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) :
    IsNetworkModel δ (M.toNetworkModel δ) :=
  let _ := IsStaticNetworkModel.finiteAgent (M := M)
  let _ := IsStaticNetworkModel.nonemptyAgent (M := M)
  StaticModel.isNetworkModel_ofAttitude M.Agent M.denote M.valAtom δ

/-- Every threshold-free formula $\chi \in \mathcal{L}_@$ has identical satisfaction in $M$ and
in the regenerated network model `M.toNetworkModel δ`. -/
theorem StaticModel.satisfies_toNetworkModel_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) {χ : StaticFormula P Ω m} (hfree : χ.IsThresholdFree)
    (a : M.Agent) :
    (M.toNetworkModel δ).Satisfies a χ ↔ M.Satisfies a χ :=
  (StaticModel.satisfies_eq_of_equiv_of_isThresholdFree (M₁ := M) (M₂ := M.toNetworkModel δ)
    (Equiv.refl M.Agent) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) hfree a).symm

/-- On the threshold-free fragment $\mathcal{L}_@$, satisfiability over static network models
coincides with satisfiability over network models relative to $\delta$. -/
theorem staticSatisfiable_iff_networkSatisfiable_of_isThresholdFree
    [Nonempty P] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {χ : StaticFormula P Ω m} (hfree : χ.IsThresholdFree) :
    StaticFormula.StaticSatisfiable χ ↔
      DynamicFormula.DynamicSatisfiable δ (χ.toDynamic Feeds) := by
  constructor
  · rintro ⟨M, instM, a, ha⟩
    let N := M.toNetworkModel δ
    have instN : IsNetworkModel δ N := M.isNetworkModel_toNetworkModel δ
    let _ := isStaticNetworkModel_of_isNetworkModel δ N
    let a' : N.Agent := a
    refine ⟨N, instN, a', ?_⟩
    change N.DynSatisfies δ a' (χ.toDynamic Feeds)
    rw [StaticModel.dynSatisfies_toDynamic N δ a' χ]
    exact (M.satisfies_toNetworkModel_iff δ hfree a).mpr ha
  · rintro ⟨M, instM, a, ha⟩
    let instS := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_toDynamic M δ a χ] at ha
    exact ⟨M, instS, a, ha⟩

/-- On the threshold-free fragment $\mathcal{L}_@$, validity over static network models
coincides with validity over network models relative to $\delta$. -/
theorem staticValid_iff_networkValid_of_isThresholdFree
    [Nonempty P] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {χ : StaticFormula P Ω m} (hfree : χ.IsThresholdFree) :
    StaticFormula.StaticValid χ ↔ DynamicFormula.DynamicValid δ (χ.toDynamic Feeds) := by
  rw [StaticFormula.staticValid_iff_not_staticSatisfiable_neg,
    DynamicFormula.dynamicValid_iff_not_dynamicSatisfiable_neg,
    ← StaticFormula.toDynamic_neg]
  exact not_congr (staticSatisfiable_iff_networkSatisfiable_of_isThresholdFree δ hfree)

end ModelConversion

/-! ### Strong Completeness of $H_D$ (Theorem 4.4) -/

section DynamicCompleteness

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- **Theorem 4.4 (`thm:dynamic-completeness`): Soundness and strong completeness of $H_D$**:
for every normalized pseudometric $\delta$, collection $\Sigma$ of feed models, and
$\Gamma \cup \{\varphi\} \subseteq \mathcal{L}_D$, $\Gamma \vdash_{H_D} \varphi$ if and only if
$\Gamma \models \varphi$ over network models. -/
theorem hdProves_iff_dynamicConsequence [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {Feeds : Set (FeedModel P Ω m)}
    (Γ : Set (DynamicFormula P Ω m Feeds)) (φ : DynamicFormula P Ω m Feeds) :
    HDProves δ Γ φ ↔ DynamicFormula.DynamicConsequence δ Γ φ := by
  refine ⟨hdProves_sound, fun hsem ↦ ?_⟩
  by_contra hnot
  have hnotH0 : ¬ H0Proves (dynRed δ '' Γ) (dynRed δ φ) := by
    intro hH0
    have hHD0 : HDProves δ (StaticFormula.toDynamic Feeds '' (dynRed δ '' Γ))
        ((dynRed δ φ).toDynamic Feeds) :=
      hH0.toHDProves δ Feeds
    have hHD1 : HDProves δ Γ ((dynRed δ φ).toDynamic Feeds) := by
      refine hHD0.cut_set ?_
      rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact .mp (.thm ⟨hdTreeIffMp (dynRedDeriv δ γ)⟩) (.hyp hγ)
    exact hnot (.mp (.thm ⟨hdTreeIffMpr (dynRedDeriv δ φ)⟩) hHD1)
  have hnotStatic : ¬ StaticFormula.StaticConsequence (dynRed δ '' Γ) (dynRed δ φ) :=
    fun hsc ↦ hnotH0 ((h0Proves_iff_staticConsequence (dynRed δ '' Γ) (dynRed δ φ)).mpr hsc)
  rw [StaticFormula.staticConsequence_iff] at hnotStatic
  push Not at hnotStatic
  rcases hnotStatic with ⟨M, instM, a, hMΓ, hMφ⟩
  let N := M.toNetworkModel δ
  have instN : IsNetworkModel δ N := M.isNetworkModel_toNetworkModel δ
  let _ := isStaticNetworkModel_of_isNetworkModel δ N
  let a' : N.Agent := a
  have hNΓ : ∀ γ ∈ Γ, N.DynSatisfies δ a' γ := by
    intro γ hγ
    have hred : N.DynSatisfies δ a' γ ↔ N.Satisfies a' (dynRed δ γ) :=
      dynSatisfies_iff_satisfies_dynRed δ N a' γ
    rw [hred, M.satisfies_toNetworkModel_iff δ (isThresholdFree_dynRed δ γ) a]
    exact hMΓ (dynRed δ γ) ⟨γ, hγ, rfl⟩
  have hNφ : N.DynSatisfies δ a' φ := @hsem N instN a' hNΓ
  have hredφ : N.DynSatisfies δ a' φ ↔ N.Satisfies a' (dynRed δ φ) :=
    dynSatisfies_iff_satisfies_dynRed δ N a' φ
  rw [hredφ, M.satisfies_toNetworkModel_iff δ (isThresholdFree_dynRed δ φ) a] at hNφ
  exact hMφ hNφ

/-- Weak completeness / theoremhood characterization: $\vdash_{H_D} \varphi \iff \models \varphi$
over network models. -/
theorem hdProvable_iff_dynamicValid [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {Feeds : Set (FeedModel P Ω m)} (φ : DynamicFormula P Ω m Feeds) :
    HDProvable δ φ ↔ DynamicFormula.DynamicValid δ φ := by
  rw [← hdProves_empty_iff_hdProvable, hdProves_iff_dynamicConsequence,
    DynamicFormula.dynamicValid_def]

end DynamicCompleteness

/-! ### Decidability of $\mathcal{L}_D$ (Corollary 4.5) -/

section DynamicDecidability

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Boolean decision procedure for dynamic satisfiability of $\varphi \in \mathcal{L}_D$ over
network models, parametrized by a Boolean grid-comparison procedure `cmp`. -/
noncomputable def decideDynamicSatisfiableWith [Nonempty P] [Fintype P] [DecidableEq P]
    [Fintype Ω] [DecidableEq Ω] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideStaticSatisfiable (dynRedWith cmp φ)

/-- Boolean decision procedure for dynamic validity of $\varphi \in \mathcal{L}_D$ over network
models, parametrized by a Boolean grid-comparison procedure `cmp`. -/
noncomputable def decideDynamicValidWith [Nonempty P] [Fintype P] [DecidableEq P]
    [Fintype Ω] [DecidableEq Ω] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideStaticValid (dynRedWith cmp φ)

/-- Dynamic satisfiability of $\varphi$ over network models coincides with static satisfiability
of `dynRedWith cmp φ` when `cmp` decides $\lceil \delta(S, T) \rceil_G \le r$. -/
theorem dynamicSatisfiable_iff_staticSatisfiable_dynRedWith
    [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula.DynamicSatisfiable δ φ ↔
      StaticFormula.StaticSatisfiable (dynRedWith cmp φ) := by
  rw [staticSatisfiable_iff_networkSatisfiable_of_isThresholdFree (Feeds := Feeds) δ
    (isThresholdFree_dynRedWith cmp φ)]
  constructor
  · rintro ⟨M, instM, a, ha⟩
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    refine ⟨M, instM, a, ?_⟩
    rw [StaticModel.dynSatisfies_toDynamic]
    exact (dynSatisfies_iff_satisfies_dynRedWith hcmp M a φ).mp ha
  · rintro ⟨M, instM, a, ha⟩
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    refine ⟨M, instM, a, ?_⟩
    rw [StaticModel.dynSatisfies_toDynamic] at ha
    exact (dynSatisfies_iff_satisfies_dynRedWith hcmp M a φ).mpr ha

/-- **Corollary 4.5 (`cor:dynamic-decidability`), comparison-parametrized satisfiability**:
`decideDynamicSatisfiableWith cmp φ = true` iff $\varphi$ is satisfiable over network models
relative to $\delta$. -/
theorem decideDynamicSatisfiableWith_eq_true_iff
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicSatisfiableWith cmp φ = true ↔ DynamicFormula.DynamicSatisfiable δ φ := by
  rw [decideDynamicSatisfiableWith, decideStaticSatisfiable_eq_true_iff,
    dynamicSatisfiable_iff_staticSatisfiable_dynRedWith hcmp φ]

/-- **Corollary 4.5 (`cor:dynamic-decidability`), comparison-parametrized validity**:
`decideDynamicValidWith cmp φ = true` iff $\varphi$ is valid over network models relative to
$\delta$. -/
theorem decideDynamicValidWith_eq_true_iff
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicValidWith cmp φ = true ↔ DynamicFormula.DynamicValid δ φ := by
  rw [decideDynamicValidWith, decideStaticValid_eq_true_iff,
    StaticFormula.staticValid_iff_not_staticSatisfiable_neg,
    DynamicFormula.dynamicValid_iff_not_dynamicSatisfiable_neg,
    dynamicSatisfiable_iff_staticSatisfiable_dynRedWith hcmp (.neg φ)]
  rfl

/-- Boolean decision procedure for dynamic satisfiability of $\varphi \in \mathcal{L}_D$ given a
`Decidable` witness `hdec` for grid comparisons $\lceil \delta(S, T) \rceil_G \le r$. -/
noncomputable def decideDynamicSatisfiable [Nonempty P] [Fintype P] [DecidableEq P]
    [Fintype Ω] [DecidableEq Ω] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ)
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideDynamicSatisfiableWith (fun S T r ↦ @decide _ (hdec S T r)) φ

/-- Boolean decision procedure for dynamic validity of $\varphi \in \mathcal{L}_D$ given a
`Decidable` witness `hdec` for grid comparisons $\lceil \delta(S, T) \rceil_G \le r$. -/
noncomputable def decideDynamicValid [Nonempty P] [Fintype P] [DecidableEq P]
    [Fintype Ω] [DecidableEq Ω] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ)
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideDynamicValidWith (fun S T r ↦ @decide _ (hdec S T r)) φ

/-- **Corollary 4.5 (`cor:dynamic-decidability`), satisfiability**:
`decideDynamicSatisfiable δ hdec φ = true` iff $\varphi$ is satisfiable over network models. -/
theorem decideDynamicSatisfiable_eq_true_iff
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicSatisfiable δ hdec φ = true ↔ DynamicFormula.DynamicSatisfiable δ φ :=
  decideDynamicSatisfiableWith_eq_true_iff (fun S T r ↦ @decide_eq_true_iff _ (hdec S T r)) φ

/-- **Corollary 4.5 (`cor:dynamic-decidability`), validity**:
`decideDynamicValid δ hdec φ = true` iff $\varphi$ is valid over network models. -/
theorem decideDynamicValid_eq_true_iff
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicValid δ hdec φ = true ↔ DynamicFormula.DynamicValid δ φ :=
  decideDynamicValidWith_eq_true_iff (fun S T r ↦ @decide_eq_true_iff _ (hdec S T r)) φ

/-- `DecidablePred` constructor for `DynamicFormula.DynamicSatisfiable δ` from decidable grid
comparisons. -/
@[instance_reducible]
noncomputable def decidableDynamicSatisfiableOfDecidableGrid
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)) :
    DecidablePred (DynamicFormula.DynamicSatisfiable (Feeds := Feeds) δ) :=
  fun φ ↦ decidable_of_iff (decideDynamicSatisfiable δ hdec φ = true)
    (decideDynamicSatisfiable_eq_true_iff δ hdec φ)

/-- `DecidablePred` constructor for `DynamicFormula.DynamicValid δ` from decidable grid
comparisons. -/
@[instance_reducible]
noncomputable def decidableDynamicValidOfDecidableGrid
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)) :
    DecidablePred (DynamicFormula.DynamicValid (Feeds := Feeds) δ) :=
  fun φ ↦ decidable_of_iff (decideDynamicValid δ hdec φ = true)
    (decideDynamicValid_eq_true_iff δ hdec φ)

/-- Classical `DecidablePred` instance for `DynamicFormula.DynamicSatisfiable δ`. -/
noncomputable instance decidableDynamicSatisfiable
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] :
    DecidablePred (DynamicFormula.DynamicSatisfiable (Feeds := Feeds) δ) :=
  decidableDynamicSatisfiableOfDecidableGrid δ fun _ _ _ ↦ Classical.propDecidable _

/-- Classical `DecidablePred` instance for `DynamicFormula.DynamicValid δ`. -/
noncomputable instance decidableDynamicValid
    [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω] [DecidableEq Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] :
    DecidablePred (DynamicFormula.DynamicValid (Feeds := Feeds) δ) :=
  decidableDynamicValidOfDecidableGrid δ fun _ _ _ ↦ Classical.propDecidable _

end DynamicDecidability

end Papers.arxiv_2609_21565
