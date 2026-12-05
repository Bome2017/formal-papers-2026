module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Hellmuth, Anna Lindeberg, Vincent
   Moulton, "Encoding Phylogenetic Networks with Least Common Ancestor Constraints",
   arXiv:2606.16963 (v1), https://arxiv.org/abs/2606.16963v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16963.NormalNetworks

/-!
# Triple-Like LCA Encodings, Closure Rules, and Polynomial-Time Reconstruction

This module formalizes Section 7 of Marc Hellmuth, Anna Lindeberg, and
Vincent Moulton, *Encoding Phylogenetic Networks with Least Common Ancestor Constraints*
(`arXiv:2606.16963v1`):

1. **Closure rules R1, R2, R3 and the $+$-closure operator $R^+$**:
   reflexivity `IsReflRel` (`R1`), transitivity `IsTransRel` (`R2`), cross-consistency
   `IsCrossConsistent` (`R3`), $+$-closedness `IsPlusClosed`, inductive closure `PlusClosureInd`
   and `plusClosure`, closure operator laws (extensivity, monotonicity, idempotency, minimality),
   explicit fixed-point saturation `plusClosureStep` / `plusClosureIter`, and $+$-closedness of
   $\trianglelefteq_G$ (`DAG.lcaRel_isPlusClosed`, `DAG.plusClosure_lcaRel`).
2. **Encoding by $\trianglelefteq^3$ under the 2-lca-property**:
   2-lca cluster recovery from $\trianglelefteq_G^3$ (`DAG.mem_cluster_uniqueLCA_iff`),
   determination of $\trianglelefteq_G$ by $\trianglelefteq_G^3$
   (`DAG.lcaRel_eq_of_lcaRel3_eq_of_hasTwoLCAProperty`), and encoding by $\trianglelefteq^3$
   (`isEncodedByRel3_of_isEncodedByRel_of_hasTwoLCAProperty`).
3. **Reconstruction of $\trianglelefteq_G$, $\mathrm{Reg}_2(G)$, and $G$ from
   $\trianglelefteq_G^{3,X}$**:
   `DAG.plusClosure_lcaRel3X_eq_lcaRel`, `DAG.canonicalDAG_plusClosure_lcaRel3X_eq`,
   `DAG.reg₂_leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X`,
   `DAG.iso_canonicalDAG_plusClosure_lcaRel3X_of_isShortcutFree_isTwoLCARelevant`, and
   `DAG.leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X`.
4. **Encoding and polynomial-size reconstruction of all ten network and DAG classes from
   $\trianglelefteq_G^3$**:
   all subclass inclusions (`thm_classes_subclass_inclusions`), $\trianglelefteq^3$-encoding for
   all ten classes (`thm_classes_encodedByRel3`), and explicit polynomial-size reconstruction from
   $(\trianglelefteq_G^{3,X})^+$ (`thm_classes_poly_recover_from_rel3`).

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{sec:triple}`, `\label{thm:classes-poly-recover-from-rel3}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

/-! ### 1. Closure Rules R1, R2, R3 and the $+$-Closure Operator $R^+$ -/

section PlusClosure
variable {V : Type*}

theorem subset_relSupportPlus (X : Finset V) (R : Finset (Finset V × Finset V)) :
    relSupport R ⊆ relSupportPlus X R :=
  fun _ hp ↦ mem_relSupportPlus.mpr (Or.inl hp)

theorem pairSet_self_mem_relSupportPlus {X : Finset V} {R : Finset (Finset V × Finset V)}
    {x : V} (hx : x ∈ X) :
    pairSet x x ∈ relSupportPlus X R :=
  mem_relSupportPlus.mpr (Or.inr ⟨x, hx, rfl⟩)

theorem relSupport_mono {α : Type*} {R₁ R₂ : Finset (α × α)} (h : R₁ ⊆ R₂) :
    relSupport R₁ ⊆ relSupport R₂ := by
  intro p hp
  rcases mem_relSupport.mp hp with ⟨q, hpq | hqp⟩
  · exact mem_relSupport.mpr ⟨q, Or.inl (h hpq)⟩
  · exact mem_relSupport.mpr ⟨q, Or.inr (h hqp)⟩

theorem relSupportPlus_mono {X : Finset V} {R₁ R₂ : Finset (Finset V × Finset V)}
    (h : R₁ ⊆ R₂) :
    relSupportPlus X R₁ ⊆ relSupportPlus X R₂ := by
  intro p hp
  rcases mem_relSupportPlus.mp hp with hsupp | hx
  · exact mem_relSupportPlus.mpr (Or.inl (relSupport_mono h hsupp))
  · exact mem_relSupportPlus.mpr (Or.inr hx)

/-- Rule R1 (Reflexivity): $(p, p) \in R$ for all $p \in \mathrm{supp}_R^+$. -/
def IsReflRel (X : Finset V) (R : Finset (Finset V × Finset V)) : Prop :=
  ∀ p ∈ relSupportPlus X R, (p, p) ∈ R

/-- Definitional unfolding of `IsReflRel`. -/
lemma isReflRel_def (X : Finset V) (R : Finset (Finset V × Finset V)) :
    IsReflRel X R = (∀ p ∈ relSupportPlus X R, (p, p) ∈ R) := rfl

theorem relSupport_eq_relSupportPlus_of_isReflRel {X : Finset V}
    {R : Finset (Finset V × Finset V)} (h : IsReflRel X R) :
    relSupport R = relSupportPlus X R :=
  Subset.antisymm (subset_relSupportPlus X R) fun p hp ↦ fst_mem_relSupport (h p hp)

/-- Rule R2 (Transitivity): if $(p, q) \in R$ and $(q, r) \in R$, then
$(p, r) \in R$. -/
def IsTransRel (R : Finset (Finset V × Finset V)) : Prop :=
  ∀ p q r, (p, q) ∈ R → (q, r) ∈ R → (p, r) ∈ R

/-- Definitional unfolding of `IsTransRel`. -/
lemma isTransRel_def (R : Finset (Finset V × Finset V)) :
    IsTransRel R = (∀ p q r, (p, q) ∈ R → (q, r) ∈ R → (p, r) ∈ R) := rfl

/-- Rule R3 (Cross-Consistency): if $ab \in \mathrm{supp}_R$ and
$(ac, p) \in R$ and $(bd, p) \in R$ for some $c, d \in X$, then $(ab, p) \in R$. -/
def IsCrossConsistent (X : Finset V) (R : Finset (Finset V × Finset V)) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, ∀ p,
    pairSet a b ∈ relSupport R →
    (pairSet a c, p) ∈ R → (pairSet b d, p) ∈ R → (pairSet a b, p) ∈ R

/-- Definitional unfolding of `IsCrossConsistent`. -/
lemma isCrossConsistent_def (X : Finset V) (R : Finset (Finset V × Finset V)) :
    IsCrossConsistent X R =
      (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, ∀ p,
        pairSet a b ∈ relSupport R →
        (pairSet a c, p) ∈ R → (pairSet b d, p) ∈ R → (pairSet a b, p) ∈ R) := rfl

/-- When $R$ satisfies reflexivity R1, cross-consistency with $\mathrm{supp}_R$ is equivalent to
cross-consistency with $\mathrm{supp}_R^+$. -/
theorem isCrossConsistent_iff_relSupportPlus_of_isReflRel {X : Finset V}
    {R : Finset (Finset V × Finset V)} (hRefl : IsReflRel X R) :
    IsCrossConsistent X R ↔
      ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, ∀ p,
        pairSet a b ∈ relSupportPlus X R →
        (pairSet a c, p) ∈ R → (pairSet b d, p) ∈ R → (pairSet a b, p) ∈ R := by
  simp only [isCrossConsistent_def, relSupport_eq_relSupportPlus_of_isReflRel hRefl]

/-- For any relation $R \subseteq \mathcal{P}_2(X) \times \mathcal{P}_2(X)$, `IsCrossConsistent`
agrees with the explicit 6-leaf formulation of Rule R3. -/
theorem isCrossConsistent_iff_pairs2 {X : Finset V} {R : Finset (Finset V × Finset V)}
    (hR : R ⊆ pairs2 X ×ˢ pairs2 X) :
    IsCrossConsistent X R ↔
      ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, ∀ x ∈ X, ∀ y ∈ X,
        pairSet a b ∈ relSupport R →
        (pairSet a c, pairSet x y) ∈ R →
        (pairSet b d, pairSet x y) ∈ R →
        (pairSet a b, pairSet x y) ∈ R := by
  refine ⟨fun h a ha b hb c hc d hd x _ y _ ↦ h a ha b hb c hc d hd (pairSet x y),
    fun h a ha b hb c hc d hd p hp hab hbd ↦ ?_⟩
  rcases mem_pairs2.mp (mem_product.mp (hR hab)).2 with ⟨x, hx, y, hy, rfl⟩
  exact h a ha b hb c hc d hd x hx y hy hp hab hbd

/-- A relation $R$ is $+$-closed with respect to $X$ if it is reflexive on $\mathrm{supp}_R^+$,
transitive, and cross-consistent. -/
def IsPlusClosed (X : Finset V) (R : Finset (Finset V × Finset V)) : Prop :=
  IsReflRel X R ∧ IsTransRel R ∧ IsCrossConsistent X R

/-- Definitional unfolding of `IsPlusClosed`. -/
lemma isPlusClosed_def (X : Finset V) (R : Finset (Finset V × Finset V)) :
    IsPlusClosed X R = (IsReflRel X R ∧ IsTransRel R ∧ IsCrossConsistent X R) := rfl

/-- Inductive derivation of the $+$-closure $R^+$ of $R$ under rules R1, R2, and R3. -/
inductive PlusClosureInd (X : Finset V) (R : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | base {p q : Finset V} (h : (p, q) ∈ R) : PlusClosureInd X R p q
  | refl {p : Finset V} (h : p ∈ relSupportPlus X R) : PlusClosureInd X R p p
  | trans {p q r : Finset V}
      (h1 : PlusClosureInd X R p q) (h2 : PlusClosureInd X R q r) :
      PlusClosureInd X R p r
  | cross {a b c d : V} {p : Finset V}
      (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
      (hab : pairSet a b ∈ relSupportPlus X R)
      (hac : PlusClosureInd X R (pairSet a c) p)
      (hbd : PlusClosureInd X R (pairSet b d) p) :
      PlusClosureInd X R (pairSet a b) p

theorem PlusClosureInd.mem_relSupportPlus {X : Finset V} {R : Finset (Finset V × Finset V)}
    {p q : Finset V} (h : PlusClosureInd X R p q) :
    p ∈ relSupportPlus X R ∧ q ∈ relSupportPlus X R := by
  induction h with
  | base h =>
    exact ⟨subset_relSupportPlus X R (fst_mem_relSupport h),
      subset_relSupportPlus X R (snd_mem_relSupport h)⟩
  | refl h => exact ⟨h, h⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | cross _ _ _ _ hab _ _ ih_ac _ => exact ⟨hab, ih_ac.2⟩

theorem PlusClosureInd.mem_of_isPlusClosed {X : Finset V}
    {R R' : Finset (Finset V × Finset V)} (hR' : R ⊆ R') (hClosed : IsPlusClosed X R')
    {p q : Finset V} (h : PlusClosureInd X R p q) :
    (p, q) ∈ R' := by
  induction h with
  | base h => exact hR' h
  | refl h => exact hClosed.1 _ (relSupportPlus_mono hR' h)
  | trans _ _ ih1 ih2 => exact hClosed.2.1 _ _ _ ih1 ih2
  | @cross a b c d p ha hb hc hd hab _ _ ih_ac ih_bd =>
    have hab' : pairSet a b ∈ relSupport R' :=
      (relSupport_eq_relSupportPlus_of_isReflRel hClosed.1).symm ▸ relSupportPlus_mono hR' hab
    exact hClosed.2.2 a ha b hb c hc d hd p hab' ih_ac ih_bd

/-- The $+$-closure $R^+$ of a finite relation $R$ with respect to leaf set $X$, defined as the
inclusion-minimal relation containing $R$ that is closed under R1, R2, and R3. -/
noncomputable def plusClosure (X : Finset V) (R : Finset (Finset V × Finset V)) :
    Finset (Finset V × Finset V) := by
  classical
  exact (relSupportPlus X R ×ˢ relSupportPlus X R).filter
    (fun pq ↦ PlusClosureInd X R pq.1 pq.2)

@[simp]
theorem mem_plusClosure {X : Finset V} {R : Finset (Finset V × Finset V)}
    {p q : Finset V} :
    (p, q) ∈ plusClosure X R ↔ PlusClosureInd X R p q := by
  change (p, q) ∈ (by
    classical
    exact (relSupportPlus X R ×ˢ relSupportPlus X R).filter
      (fun pq ↦ PlusClosureInd X R pq.1 pq.2)) ↔ _
  classical
  rw [mem_filter, mem_product, and_iff_right_iff_imp]
  exact PlusClosureInd.mem_relSupportPlus

/-- Extensivity of the $+$-closure: $R \subseteq R^+$. -/
theorem subset_plusClosure {X : Finset V} {R : Finset (Finset V × Finset V)} :
    R ⊆ plusClosure X R :=
  fun ⟨_, _⟩ hpq ↦ mem_plusClosure.mpr (PlusClosureInd.base hpq)

/-- The $+$-closure preserves $\mathrm{supp}_R^+$:
$\mathrm{supp}_{R^+}^+ = \mathrm{supp}_R^+$. -/
@[simp]
theorem relSupportPlus_plusClosure_eq {X : Finset V} {R : Finset (Finset V × Finset V)} :
    relSupportPlus X (plusClosure X R) = relSupportPlus X R := by
  refine Subset.antisymm ?_ (relSupportPlus_mono subset_plusClosure)
  intro p hp
  rcases mem_relSupportPlus.mp hp with hsupp | ⟨x, hx, rfl⟩
  · rcases mem_relSupport.mp hsupp with ⟨q, hpq | hqp⟩
    · exact (mem_plusClosure.mp hpq).mem_relSupportPlus.1
    · exact (mem_plusClosure.mp hqp).mem_relSupportPlus.2
  · exact pairSet_self_mem_relSupportPlus hx

/-- For any relation $R$, $R^+$ is $+$-closed. -/
theorem plusClosure_isPlusClosed {X : Finset V} {R : Finset (Finset V × Finset V)} :
    IsPlusClosed X (plusClosure X R) := by
  refine ⟨fun p hp ↦ ?_, fun p q r hpq hqr ↦ ?_,
    fun a ha b hb c hc d hd p hab hac hbd ↦ ?_⟩
  · rw [relSupportPlus_plusClosure_eq] at hp
    exact mem_plusClosure.mpr (PlusClosureInd.refl hp)
  · exact mem_plusClosure.mpr
      (PlusClosureInd.trans (mem_plusClosure.mp hpq) (mem_plusClosure.mp hqr))
  · have hab' : pairSet a b ∈ relSupportPlus X R :=
      relSupportPlus_plusClosure_eq ▸ subset_relSupportPlus X (plusClosure X R) hab
    exact mem_plusClosure.mpr
      (PlusClosureInd.cross ha hb hc hd hab'
        (mem_plusClosure.mp hac) (mem_plusClosure.mp hbd))

/-- Minimality of $R^+$: if $R \subseteq R'$ and $R'$ is $+$-closed, then $R^+ \subseteq R'$. -/
theorem plusClosure_minimal {X : Finset V} {R R' : Finset (Finset V × Finset V)}
    (hR' : R ⊆ R') (hClosed : IsPlusClosed X R') :
    plusClosure X R ⊆ R' :=
  fun ⟨_, _⟩ hpq ↦ (mem_plusClosure.mp hpq).mem_of_isPlusClosed hR' hClosed

/-- Monotonicity of the $+$-closure: $R_1 \subseteq R_2 \implies R_1^+ \subseteq R_2^+$. -/
theorem plusClosure_mono {X : Finset V} {R₁ R₂ : Finset (Finset V × Finset V)}
    (h12 : R₁ ⊆ R₂) :
    plusClosure X R₁ ⊆ plusClosure X R₂ :=
  plusClosure_minimal (h12.trans subset_plusClosure) plusClosure_isPlusClosed

/-- If $R$ is already $+$-closed, then $R^+ = R$. -/
theorem plusClosure_eq_self_of_isPlusClosed {X : Finset V}
    {R : Finset (Finset V × Finset V)} (hClosed : IsPlusClosed X R) :
    plusClosure X R = R :=
  Subset.antisymm (plusClosure_minimal Subset.rfl hClosed) subset_plusClosure

/-- Idempotency of the $+$-closure: $(R^+)^+ = R^+$. -/
@[simp]
theorem plusClosure_idem {X : Finset V} {R : Finset (Finset V × Finset V)} :
    plusClosure X (plusClosure X R) = plusClosure X R :=
  plusClosure_eq_self_of_isPlusClosed plusClosure_isPlusClosed

/-- Single saturation step applying rules R1, R2, and R3 simultaneously to $R$. -/
noncomputable def plusClosureStep (X : Finset V) (R : Finset (Finset V × Finset V)) :
    Finset (Finset V × Finset V) := by
  classical
  exact R ∪
    ((relSupportPlus X R).image (fun p ↦ (p, p)) ∪
      (((R ×ˢ R).filter (fun e ↦ e.1.2 = e.2.1)).image (fun e ↦ (e.1.1, e.2.2)) ∪
        ((((X ×ˢ X) ×ˢ (X ×ˢ X)) ×ˢ (relSupportPlus X R)).filter
          (fun t ↦ pairSet t.1.1.1 t.1.1.2 ∈ relSupport R ∧
            (pairSet t.1.1.1 t.1.2.1, t.2) ∈ R ∧
            (pairSet t.1.1.2 t.1.2.2, t.2) ∈ R)).image
          (fun t ↦ (pairSet t.1.1.1 t.1.1.2, t.2))))

theorem subset_plusClosureStep (X : Finset V) (R : Finset (Finset V × Finset V)) :
    R ⊆ plusClosureStep X R := by
  classical
  exact subset_union_left

theorem plusClosureStep_subset_plusClosure (X : Finset V) (R : Finset (Finset V × Finset V)) :
    plusClosureStep X R ⊆ plusClosure X R := by
  classical
  intro e he
  rcases mem_union.mp he with hR | hRest
  · exact subset_plusClosure hR
  · rcases mem_union.mp hRest with hR1 | hR23
    · rcases mem_image.mp hR1 with ⟨p, hp, rfl⟩
      exact mem_plusClosure.mpr (PlusClosureInd.refl hp)
    · rcases mem_union.mp hR23 with hR2 | hR3
      · rcases mem_image.mp hR2 with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, he12, rfl⟩
        rcases mem_filter.mp he12 with ⟨heProd, hmid⟩
        rcases mem_product.mp heProd with ⟨he₁, he₂⟩
        dsimp only at hmid he₁ he₂
        subst hmid
        exact mem_plusClosure.mpr
          (PlusClosureInd.trans (PlusClosureInd.base he₁) (PlusClosureInd.base he₂))
      · rcases mem_image.mp hR3 with ⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, p⟩, ht, rfl⟩
        rcases mem_filter.mp ht with ⟨htProd, hab, hac, hbd⟩
        rcases mem_product.mp htProd with ⟨htX, _⟩
        rcases mem_product.mp htX with ⟨habX, hcdX⟩
        rcases mem_product.mp habX with ⟨ha, hb⟩
        rcases mem_product.mp hcdX with ⟨hc, hd⟩
        exact mem_plusClosure.mpr
          (PlusClosureInd.cross ha hb hc hd (subset_relSupportPlus X R hab)
            (PlusClosureInd.base hac) (PlusClosureInd.base hbd))

theorem isPlusClosed_of_plusClosureStep_eq {X : Finset V} {R : Finset (Finset V × Finset V)}
    (hFix : plusClosureStep X R = R) : IsPlusClosed X R := by
  classical
  have hSub : ∀ e, e ∈ plusClosureStep X R → e ∈ R := fun e he ↦ hFix ▸ he
  refine ⟨fun p hp ↦ hSub _ ?_, fun p q r hpq hqr ↦ hSub _ ?_,
    fun a ha b hb c hc d hd p hab hac hbd ↦ hSub _ ?_⟩
  · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨((p, q), (q, r)),
        mem_filter.mpr ⟨mem_product.mpr ⟨hpq, hqr⟩, rfl⟩, rfl⟩)))
  · have hpS : p ∈ relSupportPlus X R := subset_relSupportPlus X R (snd_mem_relSupport hac)
    exact mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(((a, b), (c, d)), p),
        mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha, hb⟩, mem_product.mpr ⟨hc, hd⟩⟩, hpS⟩,
          hab, hac, hbd⟩, rfl⟩)))

/-- Fixed-point iteration computing $R^+$ in at most $|\mathrm{supp}_R^+|^2$ steps. -/
noncomputable def plusClosureIter (X : Finset V) (R : Finset (Finset V × Finset V)) :
    Finset (Finset V × Finset V) :=
  (plusClosureStep X)^[(relSupportPlus X R).card ^ 2] R

theorem plusClosureIter_eq_plusClosure (X : Finset V) (R : Finset (Finset V × Finset V)) :
    plusClosureIter X R = plusClosure X R := by
  let f := plusClosureStep X
  have hf_sub : ∀ k, f^[k] R ⊆ plusClosure X R := by
    intro k
    induction k with
    | zero => exact subset_plusClosure
    | succ k ih =>
      rw [Function.iterate_succ_apply' f]
      have hmono : plusClosure X (f^[k] R) ⊆ plusClosure X (plusClosure X R) :=
        plusClosure_mono ih
      rw [plusClosure_idem] at hmono
      exact (plusClosureStep_subset_plusClosure X (f^[k] R)).trans hmono
  have hf_step : ∀ k, f^[k] R ⊆ f^[k + 1] R := fun k ↦ by
    rw [Function.iterate_succ_apply' f]
    exact subset_plusClosureStep X (f^[k] R)
  have hBound : ∀ m k,
      (f^[k] R).card + m ≤ (f^[k + m] R).card ∨ f^[k + m + 1] R = f^[k + m] R := by
    intro m
    induction m with
    | zero => intro k; exact Or.inl (by simp)
    | succ m ih =>
      intro k
      rcases ih k with hcard | heq
      · by_cases hstep : f^[k + m + 1] R = f^[k + m] R
        · exact Or.inr (by
            rw [← Nat.add_assoc, Function.iterate_succ_apply' f (k + m + 1), hstep,
              ← Function.iterate_succ_apply' f (k + m), Nat.succ_eq_add_one]
            exact hstep)
        · left
          have hlt : (f^[k + m] R).card < (f^[k + m + 1] R).card :=
            card_lt_card (ssubset_of_subset_of_ne (hf_step (k + m)) (Ne.symm hstep))
          rw [← Nat.add_assoc, ← Nat.add_assoc]
          omega
      · exact Or.inr (by
          rw [← Nat.add_assoc, Function.iterate_succ_apply' f (k + m + 1), heq,
            ← Function.iterate_succ_apply' f (k + m), Nat.succ_eq_add_one]
          exact heq)
  let N := (relSupportPlus X R).card ^ 2
  have hCardN : (f^[N] R).card ≤ N := by
    have hsub : f^[N] R ⊆ relSupportPlus X R ×ˢ relSupportPlus X R := fun ⟨p, q⟩ hpq ↦
      mem_product.mpr (mem_plusClosure.mp (hf_sub N hpq)).mem_relSupportPlus
    exact (card_le_card hsub).trans (by simp [N, sq])
  have hFix : plusClosureStep X (f^[N] R) = f^[N] R := by
    change f (f^[N] R) = f^[N] R
    rw [← Function.iterate_succ_apply' f N, Nat.succ_eq_add_one]
    rcases hBound N 0 with hcard | heq
    · simp only [Nat.zero_add] at hcard
      have hCardN1 : (f^[N + 1] R).card ≤ N := by
        have hsub : f^[N + 1] R ⊆ relSupportPlus X R ×ˢ relSupportPlus X R := fun ⟨p, q⟩ hpq ↦
          mem_product.mpr (mem_plusClosure.mp (hf_sub (N + 1) hpq)).mem_relSupportPlus
        exact (card_le_card hsub).trans (by simp [N, sq])
      exact (eq_of_subset_of_card_le (hf_step N) (by omega)).symm
    · simpa only [Nat.zero_add] using heq
  exact Subset.antisymm (hf_sub N)
    (plusClosure_minimal (by
      have h0 : R ⊆ f^[N] R := by
        induction N with
        | zero => exact Subset.rfl
        | succ n ih => exact ih.trans (hf_step n)
      exact h0) (isPlusClosed_of_plusClosureStep_eq hFix))

namespace DAG

theorem relSupportPlus_lcaRel_eq (G : DAG V) :
    relSupportPlus G.leaves G.lcaRel = relSupport G.lcaRel := by
  refine Subset.antisymm ?_ (subset_relSupportPlus G.leaves G.lcaRel)
  intro p hp
  rcases mem_relSupportPlus.mp hp with hsupp | ⟨x, hx, rfl⟩
  · exact hsupp
  · exact fst_mem_relSupport (mem_leaves_iff_pairSet_self_mem_lcaRel.mpr hx)

/-- For every DAG $G$, the pairwise LCA relation $\trianglelefteq_G$ is $+$-closed with respect to
$\mathrm{leaves}(G)$. -/
theorem lcaRel_isPlusClosed (G : DAG V) : IsPlusClosed G.leaves G.lcaRel := by
  refine ⟨fun p hp ↦ ?_, fun p q r hpq hqr ↦ ?_,
    fun a ha b hb c hc d hd p hab hac hbd ↦ ?_⟩
  · rw [G.relSupportPlus_lcaRel_eq, mem_relSupport_lcaRel_iff] at hp
    rcases hp with ⟨hp2, u, hu⟩
    exact mem_lcaRel.mpr ⟨hp2, hp2, u, u, hu, hu, G.anc_refl hu.1.1.1⟩
  · rcases mem_lcaRel.mp hpq with ⟨hp, _, u, v, hu, hv, huv⟩
    rcases mem_lcaRel.mp hqr with ⟨_, hr, v', w, hv', hw, hv'w⟩
    have hvv' := G.isSetUniqueLCA_unique hv hv'
    subst hvv'
    exact mem_lcaRel.mpr ⟨hp, hr, u, w, hu, hw, G.anc_trans huv hv'w⟩
  · rw [mem_relSupport_lcaRel_iff] at hab
    rcases hab with ⟨hab2, u, hu⟩
    rcases mem_lcaRel.mp hac with ⟨_, hp2, u_ac, v, hu_ac, hv, hu_ac_v⟩
    rcases mem_lcaRel.mp hbd with ⟨_, _, u_bd, v', hu_bd, hv', hu_bd_v'⟩
    have hvv' := G.isSetUniqueLCA_unique hv hv'
    subst hvv'
    have hav : G.Anc a v := G.anc_trans (hu_ac.1.1.2 a (by simp)) hu_ac_v
    have hbv : G.Anc b v := G.anc_trans (hu_bd.1.1.2 b (by simp)) hu_bd_v'
    have hu' : G.IsUniqueLCA a b u := isSetUniqueLCA_pairSet_iff.mp hu
    have huv : G.Anc u v := (isUniqueLCA_iff_least.mp hu').2 v ⟨hav, hbv⟩
    exact mem_lcaRel.mpr ⟨hab2, hp2, u, v, hu, hv, huv⟩

/-- For every DAG $G$, $(\trianglelefteq_G)^+ = \trianglelefteq_G$. -/
@[simp]
theorem plusClosure_lcaRel (G : DAG V) :
    plusClosure G.leaves G.lcaRel = G.lcaRel :=
  plusClosure_eq_self_of_isPlusClosed G.lcaRel_isPlusClosed

end DAG
end PlusClosure

/-! ### 2. Encoding by $\trianglelefteq^3$ Under the 2-LCA Property -/

section TripleEncodingUnderTwoLCA
variable {V : Type*}

namespace DAG

/-- Under the 2-lca-property, for distinct leaves $a, b \in \mathrm{leaves}(G)$ with
$u = \mathrm{lca}_G(ab)$ and any leaf $x \in \mathrm{leaves}(G) \setminus \{a, b\}$, we have
$x \in \mathtt{C}_G(u) \iff (ax, ab) \in \trianglelefteq_G^3$. -/
theorem mem_cluster_uniqueLCA_iff_mem_lcaRel3 {G : DAG V} (h2 : G.HasTwoLCAProperty)
    {a b x u : V} (ha : a ∈ G.leaves) (hb : b ∈ G.leaves) (hx : x ∈ G.leaves)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hu : G.IsUniqueLCA a b u) :
    x ∈ G.cluster u ↔ (pairSet a x, pairSet a b) ∈ G.lcaRel3 := by
  rw [mem_cluster, and_iff_right hx, mem_lcaRel3]
  constructor
  · intro hxu
    rcases h2 a ha x hx with ⟨w, hw⟩
    have hwu : G.Anc w u := (isUniqueLCA_iff_least.mp hw).2 u ⟨hu.1.1.1, hxu⟩
    have hrel : (pairSet a x, pairSet a b) ∈ G.lcaRel :=
      (pairSet_mem_lcaRel ha hx ha hb).mpr ⟨w, u, hw, hu, hwu⟩
    exact ⟨hrel, a, ha, x, hx, b, hb, Ne.symm hxa, hab, hxb, rfl, rfl⟩
  · rintro ⟨hrel, _⟩
    rcases (pairSet_mem_lcaRel ha hx ha hb).mp hrel with ⟨w, u', hw, hu', hwu'⟩
    rw [← G.isUniqueLCA_unique hu' hu]
    exact G.anc_trans hw.1.1.2 hwu'

/-- For any leaves $a, b \in \mathrm{leaves}(G)$ with $u = \mathrm{lca}_G(ab)$ and any
$x \in \mathrm{leaves}(G)$, $x \in \mathtt{C}_G(u)$ if and only if $x = a$, $x = b$, or
$(ax, ab) \in \trianglelefteq_G^3$. -/
theorem mem_cluster_uniqueLCA_iff {G : DAG V} (h2 : G.HasTwoLCAProperty)
    {a b x u : V} (ha : a ∈ G.leaves) (hb : b ∈ G.leaves) (hx : x ∈ G.leaves)
    (hu : G.IsUniqueLCA a b u) :
    x ∈ G.cluster u ↔ x = a ∨ x = b ∨ (pairSet a x, pairSet a b) ∈ G.lcaRel3 := by
  by_cases hxa : x = a
  · subst hxa
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ mem_cluster.mpr ⟨ha, hu.1.1.1⟩⟩
  · by_cases hxb : x = b
    · subst hxb
      exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ mem_cluster.mpr ⟨hb, hu.1.1.2⟩⟩
    · by_cases hab : a = b
      · subst hab
        have hua : u = a := G.isUniqueLCA_unique hu (G.isUniqueLCA_self (G.leaves_subset_V ha))
        subst hua
        rw [G.cluster_leaf ha, mem_singleton]
        refine ⟨fun h ↦ (hxa h).elim, ?_⟩
        rintro (h | h | h3)
        · exact (hxa h).elim
        · exact (hxa h).elim
        · rcases (mem_lcaRel3.mp h3).2 with ⟨a', _, b', _, c', _, _, ha'c', _, _, hq⟩
          rw [pairSet_self] at hq
          rcases pairSet_eq_singleton_iff.mp hq.symm with ⟨rfl, rfl⟩
          exact (ha'c' rfl).elim
      · rw [G.mem_cluster_uniqueLCA_iff_mem_lcaRel3 h2 ha hb hx hab hxa hxb hu]
        exact ⟨fun h ↦ Or.inr (Or.inr h),
          fun h ↦ h.elim (fun h1 ↦ (hxa h1).elim) (fun h2 ↦ h2.elim (fun h2 ↦ (hxb h2).elim) id)⟩

/-- For any leaves $a, b, c, d \in \mathrm{leaves}(G)$ with $u = \mathrm{lca}_G(ab)$ and
$v = \mathrm{lca}_G(cd)$, we have
$(ab, cd) \in \trianglelefteq_G \iff \mathtt{C}_G(u) \subseteq \mathtt{C}_G(v)$. -/
theorem pairSet_mem_lcaRel_iff_cluster_subset {G : DAG V}
    {a b c d u v : V} (ha : a ∈ G.leaves) (hb : b ∈ G.leaves)
    (hc : c ∈ G.leaves) (hd : d ∈ G.leaves)
    (hu : G.IsUniqueLCA a b u) (hv : G.IsUniqueLCA c d v) :
    (pairSet a b, pairSet c d) ∈ G.lcaRel ↔ G.cluster u ⊆ G.cluster v := by
  rw [pairSet_mem_lcaRel ha hb hc hd]
  constructor
  · rintro ⟨u', v', hu', hv', huv⟩
    rw [← G.isUniqueLCA_unique hu' hu, ← G.isUniqueLCA_unique hv' hv]
    exact G.cluster_mono huv
  · intro hsub
    have hav : G.Anc a v := (mem_cluster.mp (hsub (mem_cluster.mpr ⟨ha, hu.1.1.1⟩))).2
    have hbv : G.Anc b v := (mem_cluster.mp (hsub (mem_cluster.mpr ⟨hb, hu.1.1.2⟩))).2
    exact ⟨u, v, hu, hv, (isUniqueLCA_iff_least.mp hu).2 v ⟨hav, hbv⟩⟩

/-- If $G$ and $H$ are DAGs on the same leaf set $X$ that both satisfy the 2-lca-property, then
$\trianglelefteq_G^3 = \trianglelefteq_H^3 \implies \trianglelefteq_G = \trianglelefteq_H$. -/
theorem lcaRel_eq_of_lcaRel3_eq_of_hasTwoLCAProperty {G H : DAG V}
    (hleaves : G.leaves = H.leaves)
    (h2G : G.HasTwoLCAProperty) (h2H : H.HasTwoLCAProperty)
    (hrel3 : G.lcaRel3 = H.lcaRel3) :
    G.lcaRel = H.lcaRel := by
  have hcluster : ∀ a ∈ G.leaves, ∀ b ∈ G.leaves, ∀ uG uH,
      G.IsUniqueLCA a b uG → H.IsUniqueLCA a b uH → G.cluster uG = H.cluster uH := by
    intro a ha b hb uG uH huG huH
    ext x
    by_cases hx : x ∈ G.leaves
    · rw [G.mem_cluster_uniqueLCA_iff h2G ha hb hx huG,
        H.mem_cluster_uniqueLCA_iff h2H (hleaves ▸ ha) (hleaves ▸ hb) (hleaves ▸ hx) huH, hrel3]
    · have hxH : x ∉ H.leaves := hleaves ▸ hx
      exact ⟨fun h ↦ (hx (G.cluster_subset_leaves uG h)).elim,
        fun h ↦ (hxH (H.cluster_subset_leaves uH h)).elim⟩
  ext ⟨p, q⟩
  by_cases hp : p ∈ pairs2 G.leaves
  · by_cases hq : q ∈ pairs2 G.leaves
    · rcases mem_pairs2.mp hp with ⟨a, ha, b, hb, rfl⟩
      rcases mem_pairs2.mp hq with ⟨c, hc, d, hd, rfl⟩
      rcases h2G a ha b hb with ⟨uG, huG⟩
      rcases h2G c hc d hd with ⟨vG, hvG⟩
      rcases h2H a (hleaves ▸ ha) b (hleaves ▸ hb) with ⟨uH, huH⟩
      rcases h2H c (hleaves ▸ hc) d (hleaves ▸ hd) with ⟨vH, hvH⟩
      rw [G.pairSet_mem_lcaRel_iff_cluster_subset ha hb hc hd huG hvG,
        H.pairSet_mem_lcaRel_iff_cluster_subset (hleaves ▸ ha) (hleaves ▸ hb)
          (hleaves ▸ hc) (hleaves ▸ hd) huH hvH,
        hcluster a ha b hb uG uH huG huH, hcluster c hc d hd vG vH hvG hvH]
    · have hqH : q ∉ pairs2 H.leaves := hleaves ▸ hq
      exact ⟨fun h ↦ (hq (mem_lcaRel.mp h).2.1).elim,
        fun h ↦ (hqH (mem_lcaRel.mp h).2.1).elim⟩
  · have hpH : p ∉ pairs2 H.leaves := hleaves ▸ hp
    exact ⟨fun h ↦ (hp (mem_lcaRel.mp h).1).elim,
      fun h ↦ (hpH (mem_lcaRel.mp h).1).elim⟩

end DAG

/-- Let $\mathcal{C}$ be a class of DAGs on $X$ such that every $G \in \mathcal{C}$ has the
2-lca-property. If $\mathcal{C}$ is encoded by $\trianglelefteq$, then $\mathcal{C}$ is encoded by
$\trianglelefteq^3$. -/
theorem isEncodedByRel3_of_isEncodedByRel_of_hasTwoLCAProperty {C : Set (DAG V)} {X : Finset V}
    (hX : ∀ G ∈ C, G.IsOn X)
    (h2 : ∀ G ∈ C, G.HasTwoLCAProperty)
    (hEnc : IsEncodedByRel C) :
    IsEncodedByRel3 C := by
  intro G hG H hH
  refine ⟨DAG.Iso.lcaRel3_eq, fun hrel3 ↦ ?_⟩
  have hleaves : G.leaves = H.leaves := (hX G hG).trans (hX H hH).symm
  exact (hEnc G hG H hH).mpr
    (DAG.lcaRel_eq_of_lcaRel3_eq_of_hasTwoLCAProperty hleaves (h2 G hG) (h2 H hH) hrel3)

end TripleEncodingUnderTwoLCA

/-! ### 3. Reconstructing $\trianglelefteq_G$, $\mathrm{Reg}_2(G)$, and $G$ from
$\trianglelefteq_G^{3,X}$ -/

section ReconstructionFromRel3
variable {V : Type*}

namespace DAG

theorem lcaRel3_subset_lcaRel (G : DAG V) : G.lcaRel3 ⊆ G.lcaRel :=
  fun ⟨_, _⟩ hpq ↦ (mem_lcaRel3.mp hpq).1

/-- Under the 2-lca-property on leaf set $X$, $\trianglelefteq_G^{3,X} \subseteq
\trianglelefteq_G$. -/
theorem lcaRel3X_subset_lcaRel {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (h2 : G.HasTwoLCAProperty) : G.lcaRel3X X ⊆ G.lcaRel := by
  intro ⟨p, q⟩ hpq
  rcases mem_lcaRel3X.mp hpq with h3 | ⟨x, hxX, y, hyX, rfl, rfl⟩
  · exact G.lcaRel3_subset_lcaRel h3
  · have hx : x ∈ G.leaves := hG.symm ▸ hxX
    have hy : y ∈ G.leaves := hG.symm ▸ hyX
    rcases h2 x hx y hy with ⟨v, hv⟩
    exact (pairSet_mem_lcaRel hx hx hx hy).mpr
      ⟨x, v, G.isUniqueLCA_self (G.leaves_subset_V hx), hv, hv.1.1.1⟩

/-- For any DAG $G$ and leaf set $X$, $\mathrm{supp}_{\trianglelefteq_G^{3,X}}^+ \supseteq
\mathcal{P}_2(X)$. -/
theorem pairs2_subset_relSupportPlus_lcaRel3X (G : DAG V) (X : Finset V) :
    pairs2 X ⊆ relSupportPlus X (G.lcaRel3X X) := fun _ hp ↦
  let ⟨a, ha, b, hb, hEq⟩ := mem_pairs2.mp hp
  hEq ▸ subset_relSupportPlus X (G.lcaRel3X X)
    (snd_mem_relSupport (mem_lcaRel3X.mpr (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)))

/-- Let $G$ be a DAG on $X$ with the 2-lca-property. Then
$(\trianglelefteq_G^{3,X})^+ = \trianglelefteq_G$. -/
theorem plusClosure_lcaRel3X_eq_lcaRel {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (h2 : G.HasTwoLCAProperty) :
    plusClosure X (G.lcaRel3X X) = G.lcaRel := by
  refine Subset.antisymm
    (plusClosure_minimal (G.lcaRel3X_subset_lcaRel hG h2) (hG ▸ G.lcaRel_isPlusClosed)) ?_
  have hLeafToPair : ∀ z ∈ X, ∀ x ∈ X, ∀ y ∈ X, ∀ v,
      G.IsUniqueLCA x y v → G.Anc z v →
      PlusClosureInd X (G.lcaRel3X X) (pairSet z z) (pairSet x y) := by
    intro z hzX x hxX y hyX v hv hzv
    by_cases hzx : z = x
    · subst hzx; exact PlusClosureInd.base (mem_lcaRel3X.mpr (Or.inr ⟨z, hzX, y, hyX, rfl, rfl⟩))
    · by_cases hzy : z = y
      · subst hzy; rw [pairSet_comm x z]
        exact PlusClosureInd.base (mem_lcaRel3X.mpr (Or.inr ⟨z, hzX, x, hxX, rfl, rfl⟩))
      · have hxL : x ∈ G.leaves := hG.symm ▸ hxX
        have hyL : y ∈ G.leaves := hG.symm ▸ hyX
        have hzL : z ∈ G.leaves := hG.symm ▸ hzX
        have hxy : x ≠ y := by
          rintro rfl
          have hvx : v = x := G.isUniqueLCA_unique hv (G.isUniqueLCA_self (G.leaves_subset_V hxL))
          subst hvx; exact hzx (G.anc_leaf_eq hxL hzv)
        rcases h2 x hxL z hzL with ⟨w, hw⟩
        have hwv : G.Anc w v := (isUniqueLCA_iff_least.mp hw).2 v ⟨hv.1.1.1, hzv⟩
        have hrel : (pairSet x z, pairSet x y) ∈ G.lcaRel :=
          (pairSet_mem_lcaRel hxL hzL hxL hyL).mpr ⟨w, v, hw, hv, hwv⟩
        have hrel3 : (pairSet x z, pairSet x y) ∈ G.lcaRel3 :=
          mem_lcaRel3.mpr ⟨hrel, x, hxL, z, hzL, y, hyL, Ne.symm hzx, hxy, hzy, rfl, rfl⟩
        have h1 : PlusClosureInd X (G.lcaRel3X X) (pairSet z z) (pairSet x z) := by
          rw [pairSet_comm x z]
          exact PlusClosureInd.base (mem_lcaRel3X.mpr (Or.inr ⟨z, hzX, x, hxX, rfl, rfl⟩))
        exact PlusClosureInd.trans h1 (PlusClosureInd.base (mem_lcaRel3X.mpr (Or.inl hrel3)))
  intro ⟨p, q⟩ hpq
  rcases mem_lcaRel.mp hpq with ⟨hp, hq, u, v, hu, hv, huv⟩
  rw [hG] at hp hq
  rcases mem_pairs2.mp hp with ⟨a, haX, b, hbX, rfl⟩
  rcases mem_pairs2.mp hq with ⟨x, hxX, y, hyX, rfl⟩
  have hu' : G.IsUniqueLCA a b u := isSetUniqueLCA_pairSet_iff.mp hu
  have hv' : G.IsUniqueLCA x y v := isSetUniqueLCA_pairSet_iff.mp hv
  exact mem_plusClosure.mpr
    (PlusClosureInd.cross haX hbX haX hbX
      (G.pairs2_subset_relSupportPlus_lcaRel3X X (pairSet_mem_pairs2 haX hbX))
      (hLeafToPair a haX x hxX y hyX v hv' (G.anc_trans hu'.1.1.1 huv))
      (hLeafToPair b hbX x hxX y hyX v hv' (G.anc_trans hu'.1.1.2 huv)))

/-- For all DAGs $G$ on $X$ with the 2-lca-property,
$\mathscr{G}_{(\trianglelefteq_G^{3,X})^+} = \mathscr{G}_{\trianglelefteq_G}$. -/
theorem canonicalDAG_plusClosure_lcaRel3X_eq [Infinite V] {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (h2 : G.HasTwoLCAProperty) :
    canonicalDAG (plusClosure X (G.lcaRel3X X)) = canonicalDAG G.lcaRel := by
  rw [G.plusClosure_lcaRel3X_eq_lcaRel hG h2]

/-- Full statement of `\label{prop:rel3-recovers-reg}`: for every DAG $G$ on $X$ with the
2-lca-property, $\mathrm{Reg}_2(G) \simeq \mathscr{G}_{\trianglelefteq_G} =
\mathscr{G}_{(\trianglelefteq_G^{3,X})^+}$. -/
theorem reg₂_iso_canonicalDAG_plusClosure_lcaRel3X [Infinite V] {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (h2 : G.HasTwoLCAProperty) :
    G.reg₂.Iso (canonicalDAG G.lcaRel) ∧
      canonicalDAG G.lcaRel = canonicalDAG (plusClosure X (G.lcaRel3X X)) ∧
      G.reg₂.Iso (canonicalDAG (plusClosure X (G.lcaRel3X X))) := by
  have hcan := (G.canonicalDAG_plusClosure_lcaRel3X_eq hG h2).symm
  refine ⟨G.reg₂_iso_canonicalDAG_lcaRel, hcan, ?_⟩
  rw [← hcan]
  exact G.reg₂_iso_canonicalDAG_lcaRel

/-- Without `[Infinite V]`, for every DAG $G$ on $X$ with the 2-lca-property, $\mathrm{Reg}_2(G)$
is leaf-map isomorphic to `sumCanonicalDAG (plusClosure X (G.lcaRel3X X))` with
$|V| \le |\mathcal{P}_2(X)| \le |X|^2$ and $|E| \le |X|^4$. -/
theorem reg₂_leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (h2 : G.HasTwoLCAProperty) :
    ∃ hne : (relQuotient (plusClosure X (G.lcaRel3X X))).Nonempty,
      G.reg₂.LeafMapIso (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne) Sum.inl ∧
      (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne).V.card ≤ (pairs2 X).card ∧
      (pairs2 X).card ≤ X.card ^ 2 ∧
      (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne).E.card ≤ X.card ^ 4 := by
  have hEq : plusClosure X (G.lcaRel3X X) = G.lcaRel := G.plusClosure_lcaRel3X_eq_lcaRel hG h2
  have hne : (relQuotient (plusClosure X (G.lcaRel3X X))).Nonempty := by
    rw [hEq]; exact G.relQuotient_lcaRel_nonempty
  refine ⟨hne, ?_⟩
  have hSum : sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne =
      sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty := by
    simp only [hEq]
  rw [hSum, ← hG]
  exact ⟨G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel, G.sumCanonicalDAG_lcaRel_card_bounds⟩

/-- For every shortcut-free, 2-lca-relevant DAG $G$ on $X$ with the 2-lca-property,
$\mathrm{Reg}_2(G) = G$ and $\mathscr{G}_{(\trianglelefteq_G^{3,X})^+} =
\mathscr{G}_{\trianglelefteq_G}$. -/
theorem iso_canonicalDAG_plusClosure_lcaRel3X_of_isShortcutFree_isTwoLCARelevant
    [Infinite V] {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (hSF : G.IsShortcutFree)
    (h2rel : G.IsTwoLCARelevant) (h2 : G.HasTwoLCAProperty) :
    G.reg₂ = G ∧
      canonicalDAG (plusClosure X (G.lcaRel3X X)) = canonicalDAG G.lcaRel ∧
      G.Iso (canonicalDAG (plusClosure X (G.lcaRel3X X))) := by
  have hreg : G.reg₂ = G :=
    ((G.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2rel, hSF⟩).symm
  have hcan := G.canonicalDAG_plusClosure_lcaRel3X_eq hG h2
  have hiso := G.reg₂_iso_canonicalDAG_lcaRel
  rw [hreg] at hiso
  rw [hcan]
  exact ⟨hreg, rfl, hiso⟩

/-- Without `[Infinite V]`, every shortcut-free, 2-lca-relevant DAG $G$ on $X$ with the
2-lca-property is leaf-map isomorphic to `sumCanonicalDAG (plusClosure X (G.lcaRel3X X))` with
$|V| \le |\mathcal{P}_2(X)| \le |X|^2$ and $|E| \le |X|^4$. -/
theorem leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) (hSF : G.IsShortcutFree)
    (h2rel : G.IsTwoLCARelevant) (h2 : G.HasTwoLCAProperty) :
    ∃ hne : (relQuotient (plusClosure X (G.lcaRel3X X))).Nonempty,
      G.LeafMapIso (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne) Sum.inl ∧
      (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne).V.card ≤ (pairs2 X).card ∧
      (pairs2 X).card ≤ X.card ^ 2 ∧
      (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne).E.card ≤ X.card ^ 4 := by
  have hreg : G.reg₂ = G :=
    ((G.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2rel, hSF⟩).symm
  obtain ⟨hne, hLMI, hBounds⟩ := G.reg₂_leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X hG h2
  rw [hreg] at hLMI
  exact ⟨hne, hLMI, hBounds⟩

end DAG
end ReconstructionFromRel3

/-! ### 4. Encoding and Polynomial-Size Reconstruction of All Ten Classes from
$\trianglelefteq_G^3$ -/

section ClassesPolyRecoverFromRel3
variable {V : Type*}

/-- Class 1: shortcut-free, 2-lca-relevant DAGs on
$X$ with the 2-lca-property. -/
def ClassSF2LCARel2LCA (X : Finset V) : Set (DAG V) :=
  {G | G.IsOn X ∧ G.IsShortcutFree ∧ G.IsTwoLCARelevant ∧ G.HasTwoLCAProperty}

/-- Class 2: strong-phylogenetic normal networks on
$X$ with the 2-lca-property. -/
def ClassStrongNormal2LCA (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsStrongPhylogenetic ∧ N.IsNormal ∧ N.HasTwoLCAProperty}

/-- Class 3: regular level-1 networks on $X$
(equivalently, strong-phylogenetic and shortcut-free level-1 networks on $X$). -/
def ClassRegularLevelOne [DecidableEq V] (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsRegular ∧ N.IsLevelOne}

/-- Class 4: phylogenetic trees on $X$. -/
def ClassPhyloTree (X : Finset V) : Set (DAG V) :=
  {T | T.IsOn X ∧ T.IsTree ∧ T.IsPhylogenetic}

/-- Class 5: regular networks on $X$ with binary
clustering systems. -/
def ClassRegularBinaryClusters (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsRegular ∧ IsBinaryClusterFamily N.leaves N.clusters}

/-- Class 6: regular networks on $X$ whose
clustering systems are closed weak hierarchies. -/
def ClassRegularClosedWH [DecidableEq V] (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsRegular ∧
    IsClosedClusterFamily N.leaves N.clusters ∧ IsWeakHierarchy N.leaves N.clusters}

/-- Class 7: separated, phylogenetic normal
networks on $X$ with the 2-lca-property. -/
def ClassSepPhyloNormal2LCA (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsSeparated ∧ N.IsPhylogenetic ∧
    N.IsNormal ∧ N.HasTwoLCAProperty}

/-- Class 8: binary normal networks on $X$ with the
2-lca-property. -/
def ClassBinaryNormal2LCA (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsBinary ∧ N.IsNormal ∧ N.HasTwoLCAProperty}

/-- Class 9: separated, phylogenetic, and
shortcut-free level-1 networks on $X$. -/
def ClassSepPhyloSFLevelOne [DecidableEq V] (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsSeparated ∧ N.IsPhylogenetic ∧
    N.IsShortcutFree ∧ N.IsLevelOne}

/-- Class 10: shortcut-free binary level-1
networks on $X$. -/
def ClassSFBinaryLevelOne [DecidableEq V] (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsShortcutFree ∧ N.IsBinary ∧ N.IsLevelOne}

/-- All subclass inclusions among the ten classes in `\label{thm:classes-poly-recover-from-rel3}`
and Figure 2. -/
theorem thm_classes_subclass_inclusions [DecidableEq V] (X : Finset V) :
    ClassStrongNormal2LCA X ⊆ ClassSF2LCARel2LCA X ∧
    ClassRegularLevelOne X ⊆ ClassStrongNormal2LCA X ∧
    ClassRegularLevelOne X ⊆ ClassRegularClosedWH X ∧
    ClassPhyloTree X ⊆ ClassRegularLevelOne X ∧
    ClassRegularBinaryClusters X ⊆ ClassSF2LCARel2LCA X ∧
    ClassRegularClosedWH X ⊆ ClassRegularBinaryClusters X ∧
    ClassBinaryNormal2LCA X ⊆ ClassSepPhyloNormal2LCA X ∧
    ClassSepPhyloSFLevelOne X ⊆ ClassSepPhyloNormal2LCA X ∧
    ClassSFBinaryLevelOne X ⊆ ClassSepPhyloSFLevelOne X ∧
    ClassSFBinaryLevelOne X ⊆ ClassBinaryNormal2LCA X ∧
    ClassPhyloTree X ⊆ ClassSepPhyloSFLevelOne X := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro N ⟨hX, _, hSP, hN, h2⟩
    exact ⟨hX, hN.2, hN.isTwoLCARelevant_of_isStrongPhylogenetic hSP, h2⟩
  · rintro N ⟨hX, hreg, hL1⟩
    obtain ⟨hSP, hSF, _⟩ :=
      DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne.mp ⟨hreg, hL1⟩
    exact ⟨hX, hL1.1, hSP,
      DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne hSP.isPhylogenetic hSF hL1,
      hL1.hasTwoLCAProperty⟩
  · rintro N ⟨hX, hreg, hL1⟩
    have hCl := hL1.isClosedClusterFamily
    exact ⟨hX, hL1.1, hreg, hCl, HasPropertyL.isWeakHierarchy hCl.1 hL1.hasPropertyL⟩
  · rintro T ⟨hX, hT, hP⟩
    have hL1 : T.IsLevelOne := ⟨hT.1, fun _ _ _ _ h₁ _ _ _ hHyb₁ _ ↦ (hT.2 h₁ hHyb₁.1 hHyb₁).elim⟩
    have hTC : T.IsTreeChild := hL1.isTreeChild_of_isPhylogenetic hP
    exact ⟨hX,
      DAG.isRegular_of_isStrongPhylogenetic_isShortcutFree_isTreeChild
        (fun v hv hout1 ↦ hP v hv ⟨hout1, by
          by_contra hgt
          exact hT.2 v hv ⟨hv, by omega⟩⟩)
        hT.isShortcutFree hTC,
      hL1⟩
  · rintro N ⟨hX, _, hreg, hBin⟩
    obtain ⟨h2rel, h2⟩ := hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily hBin
    exact ⟨hX, hreg.isShortcutFree, h2rel, h2⟩
  · rintro N ⟨hX, hNet, hreg, hClosed, hWH⟩
    exact ⟨hX, hNet, hreg,
      isBinaryClusterFamily_of_isClosedClusterFamily_of_isWeakHierarchy hClosed hWH⟩
  · rintro N ⟨hX, hNet, hBin, hN, h2⟩
    exact ⟨hX, hNet, hBin.isSeparated, hBin.isPhylogenetic, hN, h2⟩
  · rintro N ⟨hX, hNet, hSep, hP, hSF, hL1⟩
    exact ⟨hX, hNet, hSep, hP,
      DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne hP hSF hL1,
      hL1.hasTwoLCAProperty⟩
  · rintro N ⟨hX, hNet, hSF, hBin, hL1⟩
    exact ⟨hX, hNet, hBin.isSeparated, hBin.isPhylogenetic, hSF, hL1⟩
  · rintro N ⟨hX, hNet, hSF, hBin, hL1⟩
    exact ⟨hX, hNet, hBin,
      DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne hBin.isPhylogenetic hSF hL1,
      hL1.hasTwoLCAProperty⟩
  · rintro T ⟨hX, hT, hP⟩
    exact ⟨hX, hT.1, fun v hv hHyb ↦ (hT.2 v hv hHyb).elim, hP, hT.isShortcutFree,
      ⟨hT.1, fun _ _ _ _ h₁ _ _ _ hHyb₁ _ ↦ (hT.2 h₁ hHyb₁.1 hHyb₁).elim⟩⟩

/-- Encoding by $\trianglelefteq^3$ for all ten classes in
`\label{thm:classes-poly-recover-from-rel3}`. -/
theorem thm_classes_encodedByRel3 [DecidableEq V] (X : Finset V) :
    IsEncodedByRel3 (ClassSF2LCARel2LCA X) ∧
    IsEncodedByRel3 (ClassStrongNormal2LCA X) ∧
    IsEncodedByRel3 (ClassRegularLevelOne X) ∧
    IsEncodedByRel3 (ClassPhyloTree X) ∧
    IsEncodedByRel3 (ClassRegularBinaryClusters X) ∧
    IsEncodedByRel3 (ClassRegularClosedWH X) ∧
    IsEncodedByRel3 (ClassSepPhyloNormal2LCA X) ∧
    IsEncodedByRel3 (ClassBinaryNormal2LCA X) ∧
    IsEncodedByRel3 (ClassSepPhyloSFLevelOne X) ∧
    IsEncodedByRel3 (ClassSFBinaryLevelOne X) := by
  obtain ⟨h2_1, h3_2, _, h4_3, h5_1, h6_5, h8_7, h9_7, h10_9, _, _⟩ :=
    thm_classes_subclass_inclusions X
  have hEnc1 : IsEncodedByRel3 (ClassSF2LCARel2LCA X) :=
    isEncodedByRel3_of_isEncodedByRel_of_hasTwoLCAProperty
      (fun _ h ↦ h.1) (fun _ h ↦ h.2.2.2)
      (fun G hG H hH ↦
        isEncodedByRel_shortcutFree_twoLCARelevant G ⟨hG.2.1, hG.2.2.1⟩ H ⟨hH.2.1, hH.2.2.1⟩)
  have hEnc2 : IsEncodedByRel3 (ClassStrongNormal2LCA X) := hEnc1.mono h2_1
  have hEnc3 : IsEncodedByRel3 (ClassRegularLevelOne X) := hEnc2.mono h3_2
  have hEnc4 : IsEncodedByRel3 (ClassPhyloTree X) := hEnc3.mono h4_3
  have hEnc5 : IsEncodedByRel3 (ClassRegularBinaryClusters X) := hEnc1.mono h5_1
  have hEnc6 : IsEncodedByRel3 (ClassRegularClosedWH X) := hEnc5.mono h6_5
  have hEnc7 : IsEncodedByRel3 (ClassSepPhyloNormal2LCA X) :=
    isEncodedByRel3_of_isEncodedByRel_of_hasTwoLCAProperty
      (fun _ h ↦ h.1) (fun _ h ↦ h.2.2.2.2.2)
      (fun G hG H hH ↦
        isEncodedByRel_separated_phylogenetic_normal
          G ⟨hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1⟩
          H ⟨hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1⟩)
  have hEnc8 : IsEncodedByRel3 (ClassBinaryNormal2LCA X) := hEnc7.mono h8_7
  have hEnc9 : IsEncodedByRel3 (ClassSepPhyloSFLevelOne X) := hEnc7.mono h9_7
  have hEnc10 : IsEncodedByRel3 (ClassSFBinaryLevelOne X) := hEnc9.mono h10_9
  exact ⟨hEnc1, hEnc2, hEnc3, hEnc4, hEnc5, hEnc6, hEnc7, hEnc8, hEnc9, hEnc10⟩

/-- Polynomial-size unique reconstruction from $\trianglelefteq_G^3$ via
$R^+ = (\trianglelefteq_G^{3,X})^+$ for all ten network and DAG classes in
`\label{thm:classes-poly-recover-from-rel3}`:
1. Every member of the six classes where $G = \mathrm{Reg}_2(G)$ is leaf-map isomorphic to
   `sumCanonicalDAG (plusClosure X (G.lcaRel3X X))` with $|V| \le |\mathcal{P}_2(X)| \le |X|^2$
   and $|E| \le |X|^4$.
2. Every member of the four separated phylogenetic normal classes is leaf-map isomorphic to
   `DAG.reinsertSeparatedHybrids (sumCanonicalDAG (plusClosure X (N.lcaRel3X X)))` with
   $|V| \le 2|\mathcal{P}_2(X)| \le 2|X|^2$ and $|E| \le |X|^4 + |\mathcal{P}_2(X)|$. -/
theorem thm_classes_poly_recover_from_rel3 [DecidableEq V] (X : Finset V) :
    (∀ G ∈ ClassSF2LCARel2LCA X ∪ ClassStrongNormal2LCA X ∪ ClassRegularLevelOne X ∪
        ClassPhyloTree X ∪ ClassRegularBinaryClusters X ∪ ClassRegularClosedWH X,
      ∃ hne : (relQuotient (plusClosure X (G.lcaRel3X X))).Nonempty,
        G.LeafMapIso (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne) Sum.inl ∧
        (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne).V.card ≤ (pairs2 X).card ∧
        (pairs2 X).card ≤ X.card ^ 2 ∧
        (sumCanonicalDAG (plusClosure X (G.lcaRel3X X)) hne).E.card ≤ X.card ^ 4) ∧
    (∀ N ∈ ClassSepPhyloNormal2LCA X ∪ ClassBinaryNormal2LCA X ∪
        ClassSepPhyloSFLevelOne X ∪ ClassSFBinaryLevelOne X,
      ∃ hne : (relQuotient (plusClosure X (N.lcaRel3X X))).Nonempty,
        N.LeafMapIso
          (DAG.reinsertSeparatedHybrids (sumCanonicalDAG (plusClosure X (N.lcaRel3X X)) hne))
          (fun x ↦ Sum.inl (Sum.inl x)) ∧
        (DAG.reinsertSeparatedHybrids
          (sumCanonicalDAG (plusClosure X (N.lcaRel3X X)) hne)).V.card ≤
            2 * (pairs2 X).card ∧
        (pairs2 X).card ≤ X.card ^ 2 ∧
        (DAG.reinsertSeparatedHybrids
          (sumCanonicalDAG (plusClosure X (N.lcaRel3X X)) hne)).E.card ≤
            X.card ^ 4 + (pairs2 X).card) := by
  obtain ⟨h2_1, h3_2, _, h4_3, h5_1, h6_5, h8_7, h9_7, h10_9, _, _⟩ :=
    thm_classes_subclass_inclusions X
  refine ⟨fun G hG ↦ ?_, fun N hN ↦ ?_⟩
  · have hG1 : G ∈ ClassSF2LCARel2LCA X := by
      rcases hG with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · exact h1
      · exact h2_1 h2
      · exact h2_1 (h3_2 h3)
      · exact h2_1 (h3_2 (h4_3 h4))
      · exact h5_1 h5
      · exact h5_1 (h6_5 h6)
    exact G.leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X hG1.1 hG1.2.1 hG1.2.2.1 hG1.2.2.2
  · have hN7 : N ∈ ClassSepPhyloNormal2LCA X := by
      rcases hN with (((h7 | h8) | h9) | h10)
      · exact h7
      · exact h8_7 h8
      · exact h9_7 h9
      · exact h9_7 (h10_9 h10)
    rcases hN7 with ⟨hX, _, hSep, hP, hNorm, h2⟩
    have hEq : plusClosure X (N.lcaRel3X X) = N.lcaRel := N.plusClosure_lcaRel3X_eq_lcaRel hX h2
    have hne : (relQuotient (plusClosure X (N.lcaRel3X X))).Nonempty := by
      rw [hEq]; exact N.relQuotient_lcaRel_nonempty
    refine ⟨hne, ?_⟩
    have hSum : sumCanonicalDAG (plusClosure X (N.lcaRel3X X)) hne =
        sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty := by
      simp only [hEq]
    rw [hSum, ← hX]
    exact hNorm.leafMapIso_reinsertSeparatedHybrids_sumCanonicalDAG hP hSep

end ClassesPolyRecoverFromRel3

end Papers.arxiv_2606_16963
