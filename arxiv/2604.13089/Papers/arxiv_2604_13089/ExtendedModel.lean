module

public import Papers.arxiv_2604_13089.SpectralRealization
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension

/-!
# Transfinite Ultrapower / Saturated Extension and Isometric Embedding of `F_M` (Theorem 4.2)

This module formalizes Section 4.5 and Theorem 4.2 of Alexander Shnirelman's paper *On the
Structure of Asymptotic Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:577–600`):
- **Elementary extension $M \hookrightarrow_e M'$ (`ExtendedModel`, `extendedModelEmb`)**:
  realizing $M'$ via `nonstandardRealLanguage.KappaSaturatedExtension (Order.succ #K) K`,
  transferring `LinearOrder`, `Field`, `IsOrderedRing`, and `NonstandardRealExt` onto
  `ExtendedModel K`, and transporting `(Order.succ #K)`-saturation onto
  `nonstandardRealStructure (ExtendedModel K)`.
- **Order- and height-preserving Archimedean class embedding (`extendedArchClassEmb`)**:
  embedding $\Lambda_M \hookrightarrow \Lambda_{M'}$ (`main.tex:577, 583`) while preserving
  $\lambda_0$ and the height function $g(\lambda)$ (`(4.4)`).
- **Transfinite series realization and Theorem 4.2 (`functionDataToExtendedGalaxy`,
  `treeToExtendedHyperbolicSpace`, `theorem_4_2_isometry`)**: realizing every element of
  $\mathcal{F}_M$ in ${}^*\mathcal{H}_{\varepsilon, M'}$ and proving that $\mathcal{F}_M$ embeds
  isometrically into $\mathcal{H}_{0, M'}$ (`main.tex:593`).

## Main declarations

- `Papers.«arxiv-2604.13089».ExtendedModel`, `Papers.«arxiv-2604.13089».extendedModelEmb`:
  $(|{}^*\mathbb{R}_M|)^+$-saturated elementary extension $M'$ of $M$ (`main.tex:577–588`).
- `Papers.«arxiv-2604.13089».extendedArchClassEmb`: canonical order- and height-preserving
  embedding $\Lambda_M \hookrightarrow \Lambda_{M'}$.
- `Papers.«arxiv-2604.13089».treeToExtendedHyperbolicSpace`,
  `Papers.«arxiv-2604.13089».theorem_4_2_isometry`: **Theorem 4.2** (`main.tex:593`),
  isometric embedding $\mathcal{F}_M \hookrightarrow \mathcal{H}_{0, M'}$.

## Source correspondence

- `main.tex`, Section 4.5 (`main.tex:577–600`):
  Theorem 4.2 (`main.tex:593`).
-/

@[expose] public section

open ArchimedeanClass Ordinal Cardinal FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

/-! ### Saturated Elementary Extension $M \hookrightarrow_e M'$ (`main.tex:577–588`) -/

section ExtendedModelStructure

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Transfinite $(|{}^*\mathbb{R}_M|)^+$-saturated elementary extension $M'$ of a nonstandard
model $M$ (`main.tex:577–588`). -/
structure ExtendedModel : Type u where
  /-- Underlying point in the $(|{}^*\mathbb{R}_M|)^+$-saturated elementary extension. -/
  val : @KappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
    (nonstandardRealStructure K)

/-- Raw $\mathcal{L}$-structure transported from `KappaSaturatedExtension` onto
`ExtendedModel K`. -/
@[instance_reducible]
noncomputable def instStructureExtendedModelRaw :
    nonstandardRealLanguage.Structure (ExtendedModel K) where
  funMap f x := ExtendedModel.mk
    ((@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K)).funMap f (fun i ↦ (x i).val))
  RelMap r x :=
    (@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K)).RelMap r (fun i ↦ (x i).val)

/-- Raw $\mathcal{L}$-isomorphism identifying `KappaSaturatedExtension` with
`(ExtendedModel K, instStructureExtendedModelRaw K)`. -/
def extendedModelRawEquiv :
    @Language.Equiv nonstandardRealLanguage
      (@KappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K))
      (ExtendedModel K)
      (@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K))
      (instStructureExtendedModelRaw K) :=
  @Language.Equiv.mk nonstandardRealLanguage
    (@KappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K))
    (ExtendedModel K)
    (@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K))
    (instStructureExtendedModelRaw K)
    { toFun := ExtendedModel.mk
      invFun := ExtendedModel.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ Iff.rfl)

/-- Canonical elementary embedding $M \hookrightarrow_e M'$ (`main.tex:577`). -/
noncomputable def extendedModelEmb :
    @ElementaryEmbedding nonstandardRealLanguage K (ExtendedModel K)
      (nonstandardRealStructure K) (instStructureExtendedModelRaw K) :=
  @ElementaryEmbedding.comp nonstandardRealLanguage K
    (@KappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K))
    (ExtendedModel K)
    (nonstandardRealStructure K)
    (@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K))
    (instStructureExtendedModelRaw K)
    (@Language.Equiv.toElementaryEmbedding nonstandardRealLanguage
      (@KappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K))
      (ExtendedModel K)
      (@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K))
      (instStructureExtendedModelRaw K)
      (extendedModelRawEquiv K))
    (@kappaSaturatedEmbedding nonstandardRealLanguage (Order.succ #K) K
      (nonstandardRealStructure K))

/-- Bundled transferred ordered field and `NonstandardRealExt` data on `ExtendedModel K`. -/
noncomputable def extendedModelData :
    Σ' (_ : LinearOrder (ExtendedModel K)) (_ : Field (ExtendedModel K))
      (_ : IsOrderedRing (ExtendedModel K)), NonstandardRealExt (ExtendedModel K) :=
  @nonstandardRealExtDataOfElementaryEmbedding K (ExtendedModel K) _ _ _ _
    (instStructureExtendedModelRaw K) (extendedModelEmb K)

/-- Transferred `LinearOrder` on `ExtendedModel K`. -/
noncomputable instance instLinearOrderExtendedModel : LinearOrder (ExtendedModel K) :=
  (extendedModelData K).1

/-- Transferred `Field` on `ExtendedModel K`. -/
noncomputable instance instFieldExtendedModel : Field (ExtendedModel K) :=
  (extendedModelData K).2.1

/-- Transferred `IsOrderedRing` on `ExtendedModel K`. -/
noncomputable instance instIsOrderedRingExtendedModel : IsOrderedRing (ExtendedModel K) :=
  (extendedModelData K).2.2.1

/-- Transferred `NonstandardRealExt` on `ExtendedModel K`. -/
noncomputable instance instNonstandardRealExtExtendedModel :
    NonstandardRealExt (ExtendedModel K) :=
  (extendedModelData K).2.2.2

private noncomputable def extendedModelOrderedFieldData :=
  @transferOrderedField K _ _ _ _ (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelEmb K)

private lemma extendedModel_neg_eq (x : ExtendedModel K) :
    -x = (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.neg ![x] :=
  @TransferredOrderedFieldData.neg_eq (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelOrderedFieldData K) x

private lemma extendedModel_inv_eq (x : ExtendedModel K) :
    x⁻¹ = (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.inv ![x] :=
  @TransferredOrderedFieldData.inv_eq (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelOrderedFieldData K) x

private lemma extendedModel_add_eq (x y : ExtendedModel K) :
    x + y = (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.add ![x, y] :=
  @TransferredOrderedFieldData.add_eq (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelOrderedFieldData K) x y

private lemma extendedModel_mul_eq (x y : ExtendedModel K) :
    x * y = (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.mul ![x, y] :=
  @TransferredOrderedFieldData.mul_eq (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelOrderedFieldData K) x y

private lemma extendedModel_le_iff (x y : ExtendedModel K) :
    (instStructureExtendedModelRaw K).RelMap NonstandardRealRel.le ![x, y] ↔ x ≤ y :=
  @TransferredOrderedFieldData.le_iff (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelOrderedFieldData K) x y

private lemma extendedModel_lt_iff (x y : ExtendedModel K) :
    (instStructureExtendedModelRaw K).RelMap NonstandardRealRel.lt ![x, y] ↔ x < y :=
  @TransferredOrderedFieldData.lt_iff (ExtendedModel K)
    (instStructureExtendedModelRaw K) (extendedModelOrderedFieldData K) x y

attribute [local instance] nonstandardRealStructure

/-- Language isomorphism identifying `instStructureExtendedModelRaw K` with
`nonstandardRealStructure (ExtendedModel K)`. -/
def extendedModelStructureEquiv :
    @Language.Equiv nonstandardRealLanguage (ExtendedModel K) (ExtendedModel K)
      (instStructureExtendedModelRaw K)
      (nonstandardRealStructure (ExtendedModel K)) :=
  @Language.Equiv.mk nonstandardRealLanguage (ExtendedModel K) (ExtendedModel K)
    (instStructureExtendedModelRaw K)
    (nonstandardRealStructure (ExtendedModel K))
    (_root_.Equiv.refl (ExtendedModel K))
    (fun {n} f x ↦ by
      cases n with
      | zero =>
        have hx : (Fin.elim0 : Fin 0 → ExtendedModel K) = x := Subsingleton.elim _ _
        cases f with
        | realConst r =>
          change (instStructureExtendedModelRaw K).funMap (NonstandardRealConst.realConst r) x =
            (instNonstandardRealExtExtendedModel K).toReal r
          rw [← hx]
          rfl
      | succ m =>
        cases m with
        | zero =>
          have hx : ![x 0] = x := by ext i; fin_cases i; rfl
          cases f with
          | neg =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.neg x = -(x 0)
            rw [← hx]
            exact (extendedModel_neg_eq K (x 0)).symm
          | inv =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.inv x = (x 0)⁻¹
            rw [← hx]
            exact (extendedModel_inv_eq K (x 0)).symm
          | starExp =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.starExp x =
              NonstandardRealExt.starExp (x 0)
            rw [← hx]; rfl
          | starLog =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.starLog x =
              NonstandardRealExt.starLog (x 0)
            rw [← hx]; rfl
          | starCos =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.starCos x =
              NonstandardRealExt.starCos (x 0)
            rw [← hx]; rfl
          | starCosh =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.starCosh x =
              NonstandardRealExt.starCosh (x 0)
            rw [← hx]; rfl
          | starSinh =>
            change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.starSinh x =
              NonstandardRealExt.starSinh (x 0)
            rw [← hx]; rfl
        | succ k =>
          cases k with
          | zero =>
            have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
            cases f with
            | add =>
              change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.add x =
                x 0 + x 1
              rw [← hx]
              exact (extendedModel_add_eq K (x 0) (x 1)).symm
            | mul =>
              change (instStructureExtendedModelRaw K).funMap NonstandardRealFunc.mul x =
                x 0 * x 1
              rw [← hx]
              exact (extendedModel_mul_eq K (x 0) (x 1)).symm
          | succ _ =>
            cases f)
    (fun {n} r x ↦ by
      cases n with
      | zero => cases r
      | succ m =>
        cases m with
        | zero => cases r
        | succ k =>
          cases k with
          | zero =>
            have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
            cases r with
            | le =>
              change x 0 ≤ x 1 ↔
                (instStructureExtendedModelRaw K).RelMap NonstandardRealRel.le x
              rw [← hx]
              exact (extendedModel_le_iff K (x 0) (x 1)).symm
            | lt =>
              change x 0 < x 1 ↔
                (instStructureExtendedModelRaw K).RelMap NonstandardRealRel.lt x
              rw [← hx]
              exact (extendedModel_lt_iff K (x 0) (x 1)).symm
          | succ _ => cases r)

/-- Elementary embedding $M \hookrightarrow_e M'$ viewed against `nonstandardRealStructure` on
both source and target. -/
noncomputable def extendedModelEmbStd :
    K ↪ₑ[nonstandardRealLanguage] ExtendedModel K :=
  @ElementaryEmbedding.comp nonstandardRealLanguage K (ExtendedModel K) (ExtendedModel K)
    (nonstandardRealStructure K)
    (instStructureExtendedModelRaw K)
    (nonstandardRealStructure (ExtendedModel K))
    (@Language.Equiv.toElementaryEmbedding nonstandardRealLanguage
      (ExtendedModel K) (ExtendedModel K)
      (instStructureExtendedModelRaw K)
      (nonstandardRealStructure (ExtendedModel K))
      (extendedModelStructureEquiv K))
    (extendedModelEmb K)

/-- `ExtendedModel K` equipped with `nonstandardRealStructure` is `(Order.succ #K)`-saturated. -/
theorem isLambdaSaturated_extendedModel :
    nonstandardRealLanguage.IsLambdaSaturated (ExtendedModel K) (Order.succ #K) :=
  (@Language.Equiv.isLambdaSaturated_iff nonstandardRealLanguage
    (ExtendedModel K) (instStructureExtendedModelRaw K)
    (ExtendedModel K) (nonstandardRealStructure (ExtendedModel K))
    (extendedModelStructureEquiv K)).mp
    ((@Language.Equiv.isLambdaSaturated_iff nonstandardRealLanguage
      (@KappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K))
      (@instStructureKappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K))
      (ExtendedModel K) (instStructureExtendedModelRaw K)
      (extendedModelRawEquiv K)).mp
      (@isLambdaSaturated_kappaSaturatedExtension nonstandardRealLanguage (Order.succ #K) K
        (nonstandardRealStructure K)))

/-- `extendedModelEmbStd` preserves positivity of $\varepsilon$. -/
lemma extendedModelEmbStd_pos {ε : K} (hε_pos : 0 < ε) :
    0 < extendedModelEmbStd K ε := by
  rw [← elementaryEmbedding_map_zero (extendedModelEmbStd K)]
  exact (elementaryEmbedding_map_lt (extendedModelEmbStd K)).mpr hε_pos

/-- `extendedModelEmbStd` preserves infinitesimality of $\varepsilon$. -/
lemma extendedModelEmbStd_inf {ε : K} (hε_inf : 0 < ArchimedeanClass.mk ε) :
    0 < ArchimedeanClass.mk (extendedModelEmbStd K ε) := by
  rw [← not_le]
  change ¬ ArchimedeanClass.mk (extendedModelEmbStd K ε) ≤
    ArchimedeanClass.mk (1 : ExtendedModel K)
  rw [ArchimedeanClass.mk_le_mk]
  rintro ⟨n, hn⟩
  have hnot : ¬ ArchimedeanClass.mk ε ≤ ArchimedeanClass.mk (1 : K) := not_le.mpr hε_inf
  rw [ArchimedeanClass.mk_le_mk] at hnot
  push Not at hnot
  have h1 : (1 : ExtendedModel K) = extendedModelEmbStd K 1 :=
    (elementaryEmbedding_map_one (extendedModelEmbStd K)).symm
  have hnat : (n : ExtendedModel K) = extendedModelEmbStd K (n : K) := by
    have hk1 : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
    have hk2 : (n : ExtendedModel K) = NonstandardRealExt.toReal (n : ℝ) := by simp
    rw [hk1, hk2, elementaryEmbedding_map_toReal (extendedModelEmbStd K)]
  rw [_root_.nsmul_eq_mul, hnat, abs_one, h1,
    ← elementaryEmbedding_map_abs (extendedModelEmbStd K),
    ← elementaryEmbedding_map_mul (extendedModelEmbStd K)] at hn
  have hlt := (elementaryEmbedding_map_lt (extendedModelEmbStd K)).mpr (hnot n)
  rw [_root_.nsmul_eq_mul, abs_one] at hlt
  exact hlt.not_ge hn

/-! ### Archimedean Class & Height Embedding $\Lambda_M \hookrightarrow \Lambda_{M'}$ -/

/-- Canonical embedding of Archimedean classes $\Lambda_M \hookrightarrow \Lambda_{M'}$
(`main.tex:577, 583`). -/
noncomputable def extendedArchClassEmb (l : ArchClassGroup K) :
    ArchClassGroup (ExtendedModel K) :=
  if l = ⊥ then ⊥ else archClassOf (extendedModelEmbStd K (archRep K l))

theorem extendedArchClassEmb_bot :
    extendedArchClassEmb K ⊥ = ⊥ :=
  ite_eq_left rfl

theorem extendedArchClassEmb_of_ne_bot {l : ArchClassGroup K} (hl : l ≠ ⊥) :
    extendedArchClassEmb K l = archClassOf (extendedModelEmbStd K (archRep K l)) :=
  ite_eq_right hl

theorem extendedArchClassEmb_archClassOf (x : K) :
    extendedArchClassEmb K (archClassOf x) = archClassOf (extendedModelEmbStd K x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [archClassOf_eq_bot_iff.mpr rfl, extendedArchClassEmb_bot,
      elementaryEmbedding_map_zero (extendedModelEmbStd K), archClassOf_eq_bot_iff.mpr rfl]
  · have hl : archClassOf x ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hx
    rw [extendedArchClassEmb_of_ne_bot K hl]
    have hq0 : ArchimedeanClass.mk (x / archRep K (archClassOf x)) = 0 :=
      mk_div_archRep_eq_zero hx
    have hrep0 : archRep K (archClassOf x) ≠ 0 := archRep_ne_zero_of_ne_bot hl
    have hx_eq : x = (x / archRep K (archClassOf x)) * archRep K (archClassOf x) :=
      (div_mul_cancel₀ _ hrep0).symm
    have hmul := congrArg (extendedModelEmbStd K) hx_eq
    rw [elementaryEmbedding_map_mul (extendedModelEmbStd K)] at hmul
    apply OrderDual.ofDual.injective
    change ArchimedeanClass.mk (extendedModelEmbStd K (archRep K (archClassOf x))) =
      ArchimedeanClass.mk (extendedModelEmbStd K x)
    rw [hmul]
    have heq_q0 :
        ArchimedeanClass.mk (extendedModelEmbStd K (x / archRep K (archClassOf x))) = 0 := by
      apply le_antisymm
      · obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hq0.le
        refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
        rw [abs_one, _root_.nsmul_eq_mul] at hn
        rw [abs_one, _root_.nsmul_eq_mul,
          ← elementaryEmbedding_map_abs (extendedModelEmbStd K),
          ← elementaryEmbedding_map_one (extendedModelEmbStd K)]
        have hnat : (n : ExtendedModel K) =
            extendedModelEmbStd K (n : K) := by
          have hk1 : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
          have hk2 : (n : ExtendedModel K) = NonstandardRealExt.toReal (n : ℝ) := by simp
          rw [hk1, hk2, elementaryEmbedding_map_toReal (extendedModelEmbStd K)]
        rw [hnat, ← elementaryEmbedding_map_mul (extendedModelEmbStd K)]
        exact (elementaryEmbedding_map_le (extendedModelEmbStd K)).mpr hn
      · exact elementaryEmbedding_archimedeanClassMk_nonneg (extendedModelEmbStd K) hq0.ge
    apply le_antisymm
    · obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp
        ((ArchimedeanClass.mk_one (R := ExtendedModel K)).le.trans heq_q0.ge)
      rw [abs_one, _root_.nsmul_eq_mul, mul_one] at hn
      refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
      rw [abs_mul, _root_.nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
    · obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp
        (heq_q0.le.trans (ArchimedeanClass.mk_one (R := ExtendedModel K)).symm.le)
      rw [abs_one, _root_.nsmul_eq_mul] at hn
      refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
      rw [abs_mul, _root_.nsmul_eq_mul, ← mul_assoc]
      calc
        |extendedModelEmbStd K (archRep K (archClassOf x))|
          = 1 * |extendedModelEmbStd K (archRep K (archClassOf x))| := (one_mul _).symm
        _ ≤ ((n : ExtendedModel K) *
              |extendedModelEmbStd K (x / archRep K (archClassOf x))|) *
              |extendedModelEmbStd K (archRep K (archClassOf x))| :=
            mul_le_mul_of_nonneg_right hn (abs_nonneg _)

theorem extendedArchClassEmb_one :
    extendedArchClassEmb K (archClassOne K) = archClassOne (ExtendedModel K) := by
  have h1 : archClassOne K = archClassOf (1 : K) := by
    rw [archClassOne_def, archClassOf_def, ArchimedeanClass.mk_one]
  rw [h1, extendedArchClassEmb_archClassOf, elementaryEmbedding_map_one (extendedModelEmbStd K),
    archClassOne_def, archClassOf_def, ArchimedeanClass.mk_one]

theorem extendedArchClassEmb_strictMono :
    StrictMono (extendedArchClassEmb K) := by
  intro l₁ l₂ hlt
  rcases eq_bot_or_bot_lt l₁ with rfl | hl₁
  · rw [extendedArchClassEmb_bot]
    have hl₂ : l₂ ≠ ⊥ := hlt.ne'
    rw [extendedArchClassEmb_of_ne_bot K hl₂]
    exact bot_lt_iff_ne_bot.mpr
      (mt archClassOf_eq_bot_iff.mp fun h0 ↦ archRep_ne_zero_of_ne_bot hl₂
        ((extendedModelEmbStd K).injective
          (h0.trans (elementaryEmbedding_map_zero (extendedModelEmbStd K)).symm)))
  · have hl₂ : l₂ ≠ ⊥ := (hl₁.trans hlt).ne'
    rw [extendedArchClassEmb_of_ne_bot K hl₁.ne', extendedArchClassEmb_of_ne_bot K hl₂]
    have hcl₁ : archClassOf (archRep K l₁) = l₁ := archClassOf_archRep_of_ne_bot hl₁.ne'
    have hcl₂ : archClassOf (archRep K l₂) = l₂ := archClassOf_archRep_of_ne_bot hl₂
    have hlt_rep : archClassOf (archRep K l₁) < archClassOf (archRep K l₂) := by
      rw [hcl₁, hcl₂]; exact hlt
    rw [archClassOf_lt_iff, lt_iff_not_ge, ArchimedeanClass.mk_le_mk] at hlt_rep ⊢
    rintro ⟨n, hn⟩
    apply hlt_rep
    refine ⟨n, ?_⟩
    rw [_root_.nsmul_eq_mul, ← elementaryEmbedding_map_abs (extendedModelEmbStd K),
      ← elementaryEmbedding_map_abs (extendedModelEmbStd K)] at hn
    have hnat : (n : ExtendedModel K) = extendedModelEmbStd K (n : K) := by
      have hk1 : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
      have hk2 : (n : ExtendedModel K) = NonstandardRealExt.toReal (n : ℝ) := by simp
      rw [hk1, hk2, elementaryEmbedding_map_toReal (extendedModelEmbStd K)]
    rw [hnat, ← elementaryEmbedding_map_mul (extendedModelEmbStd K)] at hn
    rw [_root_.nsmul_eq_mul]
    exact (elementaryEmbedding_map_le (extendedModelEmbStd K)).mp hn

theorem heightOfClass_extendedArchClassEmb {ε : K} (hε_inf : 0 < ArchimedeanClass.mk ε)
    {l : ArchClassGroup K} (hl : l ≠ ⊥)
    (hfin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|)) :
    0 ≤ ArchimedeanClass.mk
      (-(extendedModelEmbStd K ε) *
        NonstandardRealExt.starLog |archRep (ExtendedModel K) (extendedArchClassEmb K l)|) ∧
      heightOfClass (ExtendedModel K) (extendedModelEmbStd K ε) (extendedArchClassEmb K l) =
        heightOfClass K ε l := by
  have heps_inf' := extendedModelEmbStd_inf K hε_inf
  have hrep0 : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl
  have herep0 : extendedModelEmbStd K (archRep K l) ≠ 0 :=
    fun h0 ↦ hrep0 ((extendedModelEmbStd K).injective
      (h0.trans (elementaryEmbedding_map_zero (extendedModelEmbStd K)).symm))
  have hmap_expr :
      extendedModelEmbStd K (-ε * NonstandardRealExt.starLog |archRep K l|) =
        -(extendedModelEmbStd K ε) *
          NonstandardRealExt.starLog |extendedModelEmbStd K (archRep K l)| := by
    rw [elementaryEmbedding_map_mul (extendedModelEmbStd K),
      elementaryEmbedding_map_neg (extendedModelEmbStd K),
      elementaryEmbedding_map_starLog (extendedModelEmbStd K),
      elementaryEmbedding_map_abs (extendedModelEmbStd K)]
  have he_fin : 0 ≤ ArchimedeanClass.mk
      (-(extendedModelEmbStd K ε) *
        NonstandardRealExt.starLog |extendedModelEmbStd K (archRep K l)|) := by
    rw [← hmap_expr]
    exact elementaryEmbedding_archimedeanClassMk_nonneg (extendedModelEmbStd K) hfin
  rw [extendedArchClassEmb_of_ne_bot K hl]
  obtain ⟨hrep_fin', hht'⟩ :=
    heightOfClass_archClassOf_eq (ExtendedModel K) heps_inf' herep0 he_fin
  refine ⟨hrep_fin', ?_⟩
  rw [hht', ← hmap_expr, elementaryEmbedding_stdPart (extendedModelEmbStd K) hfin]
  rfl

/-! ### Realization of $\mathcal{F}_M$ in ${}^*\mathcal{H}_{\varepsilon, M'}$ and Theorem 4.2 -/

/-- Transfinite realization in `ExtendedModel K` of the spectral coefficients of `f`. -/
noncomputable def realizeFunctionCoeff {ε : K}
    (f : AsymptoticFunctionData K ε) : ExtendedModel K := by
  classical
  let Supp := {l : ArchClassGroup K // f.coeff l ≠ 0}
  let r : Supp → Supp → Prop := fun a b ↦ b.1 < a.1
  have : WellFounded r := f.support_wellFounded
  let hwo : IsWellOrder Supp r :=
    { trichotomous := fun a b hba hab ↦
        Subtype.ext (le_antisymm ((@not_lt _ _ b.1 a.1).mp hba)
          ((@not_lt _ _ a.1 b.1).mp hab)) }
  let α : Ordinal.{u} := @Ordinal.type Supp r hwo
  let enum : (· < · : Set.Iio α → Set.Iio α → Prop) ≃r r := @Ordinal.enum Supp r hwo
  have hcard_iio : #(Set.Iio α) = Cardinal.lift.{u + 1, u} #Supp := by
    rw [Ordinal.cardinalMk_Iio, @Ordinal.card_type Supp r hwo]
  have hcard_lt : #(Set.Iio α) < Cardinal.lift.{u + 1, u} #K := by
    rw [hcard_iio]
    exact Cardinal.lift_lt.mpr f.card_support_lt
  have hcard_succ :
      Order.succ #(Set.Iio α) ≤ Cardinal.lift.{u + 1, u} (Order.succ #K) := by
    rw [Cardinal.lift_succ]
    exact (Order.succ_le_of_lt hcard_lt).trans (Order.le_succ _)
  let lseq : Set.Iio α → ArchClassGroup (ExtendedModel K) := fun i ↦
    extendedArchClassEmb K (enum i).1
  have hlseq_pos : ∀ i : Set.Iio α,
      (⊥ : ArchClassGroup (ExtendedModel K)) < lseq i := fun i ↦ by
    have hmem := (enum i).2
    have hbot : (⊥ : ArchClassGroup K) < (enum i).1 := by
      refine bot_lt_iff_ne_bot.mpr fun h0 ↦ hmem ?_
      rw [h0]
      exact f.coeff_eq_zero_of_lt ⊥ f.bot_lt_lowerClass
    rw [← extendedArchClassEmb_bot K]
    exact extendedArchClassEmb_strictMono K hbot
  have hlseq_anti : StrictAnti lseq := fun i j hij ↦
    extendedArchClassEmb_strictMono K (enum.map_rel_iff.mpr hij)
  let cseq : Set.Iio α → ℝ := fun i ↦ f.coeff (enum i).1
  have hcseq_ne : ∀ i : Set.Iio α, cseq i ≠ 0 := fun i ↦ (enum i).2
  exact Classical.choose
    (exists_realize_spectral_series (ExtendedModel K) (isLambdaSaturated_extendedModel K)
      hcard_succ lseq hlseq_pos hlseq_anti cseq hcseq_ne)

/-- Spectral coefficient characterization and infinitesimality of `realizeFunctionCoeff K f`. -/
theorem realizeFunctionCoeff_spec {ε : K} (f : AsymptoticFunctionData K ε) :
    (∀ l : ArchClassGroup K,
      spectralCoeff (ExtendedModel K) (realizeFunctionCoeff K f)
        (extendedArchClassEmb K l) = f.coeff l) ∧
    (∀ l' : ArchClassGroup (ExtendedModel K),
      l' ∉ Set.range (extendedArchClassEmb K) →
      spectralCoeff (ExtendedModel K) (realizeFunctionCoeff K f) l' = 0) ∧
    0 < ArchimedeanClass.mk (realizeFunctionCoeff K f) := by
  classical
  let Supp := {l : ArchClassGroup K // f.coeff l ≠ 0}
  let r : Supp → Supp → Prop := fun a b ↦ b.1 < a.1
  have : WellFounded r := f.support_wellFounded
  let hwo : IsWellOrder Supp r :=
    { trichotomous := fun a b hba hab ↦
        Subtype.ext (le_antisymm ((@not_lt _ _ b.1 a.1).mp hba)
          ((@not_lt _ _ a.1 b.1).mp hab)) }
  let α : Ordinal.{u} := @Ordinal.type Supp r hwo
  let enum : (· < · : Set.Iio α → Set.Iio α → Prop) ≃r r := @Ordinal.enum Supp r hwo
  have hcard_iio : #(Set.Iio α) = Cardinal.lift.{u + 1, u} #Supp := by
    rw [Ordinal.cardinalMk_Iio, @Ordinal.card_type Supp r hwo]
  have hcard_lt : #(Set.Iio α) < Cardinal.lift.{u + 1, u} #K := by
    rw [hcard_iio]
    exact Cardinal.lift_lt.mpr f.card_support_lt
  have hcard_succ :
      Order.succ #(Set.Iio α) ≤ Cardinal.lift.{u + 1, u} (Order.succ #K) := by
    rw [Cardinal.lift_succ]
    exact (Order.succ_le_of_lt hcard_lt).trans (Order.le_succ _)
  let lseq : Set.Iio α → ArchClassGroup (ExtendedModel K) := fun i ↦
    extendedArchClassEmb K (enum i).1
  have hlseq_pos : ∀ i : Set.Iio α,
      (⊥ : ArchClassGroup (ExtendedModel K)) < lseq i := fun i ↦ by
    have hmem := (enum i).2
    have hbot : (⊥ : ArchClassGroup K) < (enum i).1 := by
      refine bot_lt_iff_ne_bot.mpr fun h0 ↦ hmem ?_
      rw [h0]
      exact f.coeff_eq_zero_of_lt ⊥ f.bot_lt_lowerClass
    rw [← extendedArchClassEmb_bot K]
    exact extendedArchClassEmb_strictMono K hbot
  have hlseq_anti : StrictAnti lseq := fun i j hij ↦
    extendedArchClassEmb_strictMono K (enum.map_rel_iff.mpr hij)
  let cseq : Set.Iio α → ℝ := fun i ↦ f.coeff (enum i).1
  have hcseq_ne : ∀ i : Set.Iio α, cseq i ≠ 0 := fun i ↦ (enum i).2
  have hspec := Classical.choose_spec
    (exists_realize_spectral_series (ExtendedModel K) (isLambdaSaturated_extendedModel K)
      hcard_succ lseq hlseq_pos hlseq_anti cseq hcseq_ne)
  change decompositionLength (ExtendedModel K) (realizeFunctionCoeff K f) = α ∧
    (∀ (β : Ordinal.{u}) (hβ : β < α),
      classSeq (ExtendedModel K) β (realizeFunctionCoeff K f) = lseq ⟨β, hβ⟩ ∧
      coeffSeq (ExtendedModel K) β (realizeFunctionCoeff K f) = cseq ⟨β, hβ⟩) ∧
    (∀ l' : ArchClassGroup (ExtendedModel K),
      spectralCoeff (ExtendedModel K) (realizeFunctionCoeff K f) l' =
        @dite ℝ (∃ i : Set.Iio α, lseq i = l') (Classical.propDecidable _)
          (fun h ↦ cseq (Classical.choose h)) (fun _ ↦ 0)) at hspec
  refine ⟨fun l ↦ ?_, fun l' hnot_mem ↦ ?_, ?_⟩
  · rw [hspec.2.2 (extendedArchClassEmb K l)]
    by_cases hcf : f.coeff l = 0
    · have hnex : ¬ ∃ i : Set.Iio α, lseq i = extendedArchClassEmb K l := by
        rintro ⟨i, hi⟩
        have hl_eq : (enum i).1 = l :=
          (extendedArchClassEmb_strictMono K).injective hi
        exact (enum i).2 (hl_eq ▸ hcf)
      rw [dite_eq_right hnex, hcf]
    · let suppEl : Supp := ⟨l, hcf⟩
      let i₀ : Set.Iio α := enum.symm suppEl
      have hi₀ : lseq i₀ = extendedArchClassEmb K l := by
        dsimp [lseq, i₀]
        rw [enum.apply_symm_apply]
      have hex : ∃ i : Set.Iio α, lseq i = extendedArchClassEmb K l := ⟨i₀, hi₀⟩
      rw [dite_eq_left hex]
      have hidx_eq : Classical.choose hex = i₀ :=
        hlseq_anti.injective ((Classical.choose_spec hex).trans hi₀.symm)
      rw [hidx_eq]
      dsimp [cseq, i₀]
      rw [enum.apply_symm_apply]
  · rw [hspec.2.2 l']
    have hnex : ¬ ∃ i : Set.Iio α, lseq i = l' := by
      rintro ⟨i, rfl⟩
      exact hnot_mem ⟨(enum i).1, rfl⟩
    rw [dite_eq_right hnex]
  · rcases eq_or_ne (realizeFunctionCoeff K f) 0 with h0 | hne
    · rw [h0, ArchimedeanClass.mk_zero]
      exact lt_top_iff_ne_top.mpr (by simp)
    · have hlen_pos : (0 : Ordinal.{u}) < decompositionLength (ExtendedModel K)
          (realizeFunctionCoeff K f) := by
        by_contra hle0
        have h0_eq : decompositionLength (ExtendedModel K) (realizeFunctionCoeff K f) = 0 :=
          nonpos_iff_eq_zero.mp (not_lt.mp hle0)
        have hrem0 := remSeq_decompositionLength (ExtendedModel K) (realizeFunctionCoeff K f)
        rw [h0_eq, remSeq_zero] at hrem0
        exact hne hrem0
      have hα_pos : (0 : Ordinal.{u}) < α := hspec.1 ▸ hlen_pos
      have hcl0 : archClassOf (realizeFunctionCoeff K f) = lseq ⟨0, hα_pos⟩ := by
        have h0 := (hspec.2.1 0 hα_pos).1
        rw [classSeq_def, remSeq_zero] at h0
        exact h0
      have hlt_one : lseq ⟨0, hα_pos⟩ < archClassOne (ExtendedModel K) := by
        rw [← extendedArchClassEmb_one K]
        refine extendedArchClassEmb_strictMono K ?_
        by_contra hge
        push Not at hge
        exact (enum ⟨0, hα_pos⟩).2 (f.coeff_eq_zero_of_ge _ hge)
      change 0 < OrderDual.ofDual (archClassOf (realizeFunctionCoeff K f))
      rw [hcl0]
      exact OrderDual.toDual_lt_toDual.mp hlt_one

/-- Representative of an angle in `AddCircle (2 * Real.pi)` lying in `[0, 2π)`. -/
noncomputable def angleLiftIco (a : AddCircle (2 * Real.pi)) : ℝ :=
  Classical.choose (AddCircle.eq_coe_Ico (hp := ⟨Real.two_pi_pos⟩) a)

/-- `angleLiftIco a` belongs to `[0, 2π)`. -/
theorem angleLiftIco_mem (a : AddCircle (2 * Real.pi)) :
    angleLiftIco a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
  (Classical.choose_spec (AddCircle.eq_coe_Ico (hp := ⟨Real.two_pi_pos⟩) a)).1

/-- `angleLiftIco a` projects back to `a` in `AddCircle (2 * Real.pi)`. -/
theorem angleLiftIco_coe (a : AddCircle (2 * Real.pi)) :
    (angleLiftIco a : AddCircle (2 * Real.pi)) = a :=
  (Classical.choose_spec (AddCircle.eq_coe_Ico (hp := ⟨Real.two_pi_pos⟩) a)).2

/-- Realizes any `f : AsymptoticFunctionData K ε` as a point
$(\rho', \varphi') \in Y_{M'}$ in `HyperbolicFiniteGalaxy (ExtendedModel K) ε'`. -/
noncomputable def functionDataToExtendedGalaxy {ε : K} (f : AsymptoticFunctionData K ε) :
    HyperbolicFiniteGalaxy (ExtendedModel K) (extendedModelEmbStd K ε) := by
  let ε' : ExtendedModel K := extendedModelEmbStd K ε
  let ρ : K := -NonstandardRealExt.starLog |archRep K f.lowerClass|
  have hρ_nonneg : 0 ≤ ρ := by
    have hrep0 : archRep K f.lowerClass ≠ 0 :=
      archRep_ne_zero_of_ne_bot f.bot_lt_lowerClass.ne'
    have hle1 : |archRep K f.lowerClass| ≤ 1 := by
      have hlt : f.lowerClass ≤ archClassOne K := f.lowerClass_le_one
      rcases eq_or_lt_of_le hlt with heq | hlt'
      · rw [heq, archRep_one, abs_one]
      · have hlt_abs := abs_lt_of_archClassOf_lt
          ((archClassOf_archRep_of_ne_bot f.bot_lt_lowerClass.ne').symm ▸ hlt')
        rw [abs_one] at hlt_abs
        exact hlt_abs.le
    have hlog_le : NonstandardRealExt.starLog |archRep K f.lowerClass| ≤ 0 := by
      rw [← NonstandardRealExt.starLog_one]
      exact NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep0) hle1
    dsimp [ρ]; linarith
  let ρ' : ExtendedModel K := extendedModelEmbStd K ρ
  have hρ'_nonneg : 0 ≤ ρ' := by
    rw [← elementaryEmbedding_map_zero (extendedModelEmbStd K)]
    exact (elementaryEmbedding_map_le (extendedModelEmbStd K)).mpr hρ_nonneg
  have hρ'_gal : 0 ≤ ArchimedeanClass.mk (ε' * ρ') := by
    have hprod : ε' * ρ' = extendedModelEmbStd K (-ε * NonstandardRealExt.starLog
        |archRep K f.lowerClass|) := by
      dsimp [ε', ρ', ρ]
      rw [elementaryEmbedding_map_mul (extendedModelEmbStd K),
        elementaryEmbedding_map_neg (extendedModelEmbStd K),
        elementaryEmbedding_map_neg (extendedModelEmbStd K)]
      ring
    rw [hprod]
    exact elementaryEmbedding_archimedeanClassMk_nonneg (extendedModelEmbStd K) f.finite_height
  let δ' : ExtendedModel K := realizeFunctionCoeff K f
  have hδ'_inf : 0 < ArchimedeanClass.mk δ' := (realizeFunctionCoeff_spec K f).2.2
  let r₀ : ℝ := angleLiftIco f.leadingAngle
  have hr₀_mem : r₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := angleLiftIco_mem f.leadingAngle
  have hδ'_abs_lt : |δ'| < NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi) := by
    have hlt : archClassOf δ' <
        archClassOf (NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi)) := by
      rw [archClassOf_lt_iff,
        NonstandardRealExt.archimedeanClassMk_toReal (K := ExtendedModel K) Real.two_pi_pos.ne']
      exact hδ'_inf
    have habs := abs_lt_of_archClassOf_lt hlt
    rw [abs_of_pos (two_pi_toReal_pos (ExtendedModel K))] at habs
    exact habs
  have hδ'_bounds :
      -(NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi)) < δ' ∧
      δ' < NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi) :=
    abs_lt.mp hδ'_abs_lt
  let x' : ExtendedModel K :=
    if NonstandardRealExt.toReal (K := ExtendedModel K) r₀ + δ' < 0 then
      NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi) + δ'
    else
      NonstandardRealExt.toReal (K := ExtendedModel K) r₀ + δ'
  have hx'_mem : x' ∈ Set.Ico (0 : ExtendedModel K)
      (NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi)) := by
    dsimp [x']
    split_ifs with hneg
    · refine ⟨by linarith [hδ'_bounds.1], ?_⟩
      have hr₀_nonneg : (0 : ExtendedModel K) ≤
          NonstandardRealExt.toReal (K := ExtendedModel K) r₀ := by
        rw [← map_zero NonstandardRealExt.toReal]
        exact NonstandardRealExt.toReal.monotone' hr₀_mem.1
      have hδ'_neg : δ' < 0 := by linarith
      linarith
    · push Not at hneg
      refine ⟨hneg, ?_⟩
      have hδ'_lt_diff : δ' < NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi) -
          NonstandardRealExt.toReal (K := ExtendedModel K) r₀ := by
        have hlt : archClassOf δ' <
            archClassOf (NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi - r₀)) := by
          rw [archClassOf_lt_iff,
            NonstandardRealExt.archimedeanClassMk_toReal (K := ExtendedModel K)
              (by linarith [hr₀_mem.2])]
          exact hδ'_inf
        have habs := abs_lt_of_archClassOf_lt hlt
        have hpos_diff : (0 : ExtendedModel K) <
            NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi - r₀) := by
          rw [← map_zero NonstandardRealExt.toReal]
          exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
            NonstandardRealExt.toReal.injective (by linarith [hr₀_mem.2])
        rw [abs_of_pos hpos_diff, map_sub] at habs
        exact (abs_lt.mp habs).2
      linarith
  exact ⟨⟨⟨ρ', ⟨x', hx'_mem⟩⟩, hρ'_nonneg⟩, hρ'_gal⟩

/-- `toAsymptoticFunctionData` recovers `f`'s lower class, height, leading angle, and
spectral coefficients on `functionDataToExtendedGalaxy K f`. -/
theorem toAsymptoticFunctionData_functionDataToExtendedGalaxy {ε : K}
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε) :
    let g := toAsymptoticFunctionData (ExtendedModel K)
      (extendedModelEmbStd_inf K hε_inf)
      (functionDataToExtendedGalaxy K f)
    g.lowerClass = extendedArchClassEmb K f.lowerClass ∧
    heightOfClass (ExtendedModel K) (extendedModelEmbStd K ε) g.lowerClass =
      heightOfClass K ε f.lowerClass ∧
    g.leadingAngle = f.leadingAngle ∧
    (∀ l : ArchClassGroup K, g.coeff (extendedArchClassEmb K l) = f.coeff l) ∧
    (∀ l' : ArchClassGroup (ExtendedModel K),
      l' ∉ Set.range (extendedArchClassEmb K) → g.coeff l' = 0) := by
  intro g
  have hlow_eq : g.lowerClass = extendedArchClassEmb K f.lowerClass := by
    have hrep0 : archRep K f.lowerClass ≠ 0 :=
      archRep_ne_zero_of_ne_bot f.bot_lt_lowerClass.ne'
    have hexp_eq :
        NonstandardRealExt.starExp
          (-(extendedModelEmbStd K (-NonstandardRealExt.starLog |archRep K f.lowerClass|))) =
        |extendedModelEmbStd K (archRep K f.lowerClass)| := by
      rw [elementaryEmbedding_map_neg (extendedModelEmbStd K), neg_neg,
        elementaryEmbedding_map_starLog (extendedModelEmbStd K),
        elementaryEmbedding_map_abs (extendedModelEmbStd K)]
      have hpos' : 0 < |extendedModelEmbStd K (archRep K f.lowerClass)| :=
        abs_pos.mpr fun h0 ↦ hrep0 ((extendedModelEmbStd K).injective
          (h0.trans (elementaryEmbedding_map_zero (extendedModelEmbStd K)).symm))
      exact NonstandardRealExt.starExp_starLog hpos'
    have hcl_abs :
        archClassOf |extendedModelEmbStd K (archRep K f.lowerClass)| =
        archClassOf (extendedModelEmbStd K (archRep K f.lowerClass)) := by
      apply OrderDual.ofDual.injective
      exact mk_abs _
    change archClassOf (NonstandardRealExt.starExp
      (-(extendedModelEmbStd K (-NonstandardRealExt.starLog |archRep K f.lowerClass|)))) =
      extendedArchClassEmb K f.lowerClass
    rw [hexp_eq, hcl_abs, extendedArchClassEmb_of_ne_bot K f.bot_lt_lowerClass.ne']
  have hht_eq :
      heightOfClass (ExtendedModel K) (extendedModelEmbStd K ε) g.lowerClass =
        heightOfClass K ε f.lowerClass := by
    rw [hlow_eq]
    exact (heightOfClass_extendedArchClassEmb K hε_inf f.bot_lt_lowerClass.ne' f.finite_height).2
  let r₀ : ℝ := angleLiftIco f.leadingAngle
  let δ' : ExtendedModel K := realizeFunctionCoeff K f
  have hδ'_inf : 0 < ArchimedeanClass.mk δ' := (realizeFunctionCoeff_spec K f).2.2
  have hδ'_std : stdPart δ' = 0 := stdPart_eq_zero.mpr hδ'_inf.ne'
  have hlift_eq :
      circleLift (ExtendedModel K) (functionDataToExtendedGalaxy K f).1.1.2 =
      if NonstandardRealExt.toReal (K := ExtendedModel K) r₀ + δ' < 0 then
        NonstandardRealExt.toReal (K := ExtendedModel K) (2 * Real.pi) + δ'
      else
        NonstandardRealExt.toReal (K := ExtendedModel K) r₀ + δ' := rfl
  have hang_eq : g.leadingAngle = f.leadingAngle := by
    change ((stdPart (circleLift (ExtendedModel K)
      (functionDataToExtendedGalaxy K f).1.1.2) : ℝ) : AddCircle (2 * Real.pi)) =
      f.leadingAngle
    rw [hlift_eq]
    split_ifs with hneg
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ'_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ'_std, add_zero]
      have hst_r₀ : r₀ = 0 := by
        have hlt_0 : stdPart (NonstandardRealExt.toReal (K := ExtendedModel K) r₀ + δ') ≤ 0 :=
          stdPart_nonpos hneg.le
        rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ'_inf.le,
          NonstandardRealExt.stdPart_toReal, hδ'_std, add_zero] at hlt_0
        linarith [(angleLiftIco_mem f.leadingAngle).1]
      rw [← angleLiftIco_coe f.leadingAngle]
      change ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (r₀ : AddCircle (2 * Real.pi))
      rw [hst_r₀, QuotientAddGroup.mk_zero]
      exact AddCircle.coe_period (2 * Real.pi)
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ'_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ'_std, add_zero]
      exact angleLiftIco_coe f.leadingAngle
  have hinf_eq :
      circleInfinitesimalPart (ExtendedModel K)
        (functionDataToExtendedGalaxy K f).1.1.2 = δ' := by
    rw [circleInfinitesimalPart_def, hlift_eq]
    split_ifs with hneg
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ'_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ'_std, add_zero]
      ring
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ'_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ'_std, add_zero]
      ring
  refine ⟨hlow_eq, hht_eq, hang_eq, fun l ↦ ?_, fun l' hnot_mem ↦ ?_⟩
  · change (if g.lowerClass ≤ extendedArchClassEmb K l then
        circleSpectralCoeff (ExtendedModel K)
          (functionDataToExtendedGalaxy K f).1.1.2
          (extendedArchClassEmb K l) else 0) = f.coeff l
    rw [hlow_eq, circleSpectralCoeff_def, hinf_eq]
    by_cases hle : extendedArchClassEmb K f.lowerClass ≤ extendedArchClassEmb K l
    · rw [ite_eq_left hle]
      have hl_ge : f.lowerClass ≤ l := (extendedArchClassEmb_strictMono K).le_iff_le.mp hle
      by_cases hl1 : l < archClassOne K
      · have hl1' : extendedArchClassEmb K l < archClassOne (ExtendedModel K) := by
          rw [← extendedArchClassEmb_one K]
          exact extendedArchClassEmb_strictMono K hl1
        rw [ite_eq_left hl1']
        exact (realizeFunctionCoeff_spec K f).1 l
      · have hl1' : ¬ extendedArchClassEmb K l < archClassOne (ExtendedModel K) := by
          rw [← extendedArchClassEmb_one K]
          exact fun h ↦ hl1 ((extendedArchClassEmb_strictMono K).lt_iff_lt.mp h)
        rw [ite_eq_right hl1']
        exact (f.coeff_eq_zero_of_ge l (not_lt.mp hl1)).symm
    · rw [ite_eq_right hle]
      have hl_lt : l < f.lowerClass :=
        not_le.mp fun h ↦ hle ((extendedArchClassEmb_strictMono K).monotone h)
      exact (f.coeff_eq_zero_of_lt l hl_lt).symm
  · change (if g.lowerClass ≤ l' then
        circleSpectralCoeff (ExtendedModel K)
          (functionDataToExtendedGalaxy K f).1.1.2 l' else 0) = 0
    rw [circleSpectralCoeff_def, hinf_eq]
    split_ifs
    · exact (realizeFunctionCoeff_spec K f).2.1 l' hnot_mem
    · rfl
    · rfl

/-- Any class `l` between `f.lowerClass` and `archClassOne K` has finite height. -/
theorem finite_height_of_ge {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f : AsymptoticFunctionData K ε) {l : ArchClassGroup K} (hl_ne : l ≠ ⊥)
    (hlow_le : f.lowerClass ≤ l) (hl_le : l ≤ archClassOne K) :
    0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|) := by
  have hrep_l : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl_ne
  have hrep_low : archRep K f.lowerClass ≠ 0 :=
    archRep_ne_zero_of_ne_bot f.bot_lt_lowerClass.ne'
  have hmk_le : ArchimedeanClass.mk (archRep K l) ≤
      ArchimedeanClass.mk (archRep K f.lowerClass) := by
    have hcl_le : archClassOf (archRep K f.lowerClass) ≤ archClassOf (archRep K l) := by
      rw [archClassOf_archRep_of_ne_bot f.bot_lt_lowerClass.ne',
        archClassOf_archRep_of_ne_bot hl_ne]
      exact hlow_le
    exact OrderDual.toDual_le_toDual.mp hcl_le
  obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hmk_le
  rw [_root_.nsmul_eq_mul] at hn
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hn
      exact absurd hn hrep_low
    · exact hp
  have hnat_eq : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
  rw [hnat_eq] at hn
  have hlog_le : NonstandardRealExt.starLog |archRep K f.lowerClass| ≤
      NonstandardRealExt.toReal (Real.log n) +
        NonstandardRealExt.starLog |archRep K l| := by
    calc
      NonstandardRealExt.starLog |archRep K f.lowerClass|
        ≤ NonstandardRealExt.starLog (NonstandardRealExt.toReal (n : ℝ) *
            |archRep K l|) :=
          NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep_low) hn
      _ = NonstandardRealExt.toReal (Real.log n) +
            NonstandardRealExt.starLog |archRep K l| := by
          rw [NonstandardRealExt.starLog_mul (by
            rw [← map_zero NonstandardRealExt.toReal]
            exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
              NonstandardRealExt.toReal.injective (Nat.cast_pos.mpr hn_pos))
            (abs_pos.mpr hrep_l),
            NonstandardRealExt.starLog_toReal]
  have herr_fin :
      0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log n)) := by
    rw [mk_mul]
    exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
  have hmul_le : -ε * NonstandardRealExt.starLog |archRep K l| ≤
      -ε * NonstandardRealExt.starLog |archRep K f.lowerClass| +
        ε * NonstandardRealExt.toReal (Real.log n) := by
    have := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr hε_pos.le)
    linarith
  have hrep_l_le1 : |archRep K l| ≤ 1 := by
    rcases eq_or_lt_of_le hl_le with rfl | hlt1
    · rw [archRep_one, abs_one]
    · have habs := abs_lt_of_archClassOf_lt
        ((archClassOf_archRep_of_ne_bot hl_ne).symm ▸ hlt1)
      rw [abs_one] at habs
      exact habs.le
  have hlog_l_le0 : NonstandardRealExt.starLog |archRep K l| ≤ 0 := by
    rw [← NonstandardRealExt.starLog_one]
    exact NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep_l) hrep_l_le1
  have hpos_lhs : 0 ≤ -ε * NonstandardRealExt.starLog |archRep K l| := by
    nlinarith
  have hpos_err : 0 ≤ ε * NonstandardRealExt.toReal (Real.log n) := by
    have hln_nn : (0 : K) ≤ NonstandardRealExt.toReal (Real.log n) := by
      rw [← map_zero NonstandardRealExt.toReal]
      exact NonstandardRealExt.toReal.monotone' (Real.log_nonneg (by exact_mod_cast hn_pos))
    exact mul_nonneg hε_pos.le hln_nn
  have hfin_rhs : 0 ≤ ArchimedeanClass.mk
      (-ε * NonstandardRealExt.starLog |archRep K f.lowerClass| +
        ε * NonstandardRealExt.toReal (Real.log n)) :=
    le_trans (le_min f.finite_height herr_fin) (min_le_mk_add _ _)
  exact hfin_rhs.trans (mk_antitoneOn hpos_lhs (hpos_lhs.trans hmul_le) hmul_le)

/-- Distance preservation for `functionDataToExtendedGalaxy`: for all $f_1, f_2 \in \mathcal{F}_M$,
$\mathrm{st}\,d_{\varepsilon'}(\iota(f_1), \iota(f_2)) = \delta(f_1, f_2)$ (`main.tex:596`). -/
theorem theorem_4_2_dist_eq {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f₁ f₂ : AsymptoticFunctionData K ε) :
    hyperbolicAsympDist (ExtendedModel K) (extendedModelEmbStd K ε)
      (functionDataToExtendedGalaxy K f₁).1
      (functionDataToExtendedGalaxy K f₂).1 =
    treePseudoDist K ε f₁ f₂ := by
  have heps_pos' := extendedModelEmbStd_pos K hε_pos
  have heps_inf' := extendedModelEmbStd_inf K hε_inf
  rw [theorem_4_1_dist_eq (ExtendedModel K) heps_pos' heps_inf']
  set g₁ := toAsymptoticFunctionData (ExtendedModel K) heps_inf'
    (functionDataToExtendedGalaxy K f₁)
  set g₂ := toAsymptoticFunctionData (ExtendedModel K) heps_inf'
    (functionDataToExtendedGalaxy K f₂)
  have hg₁ := toAsymptoticFunctionData_functionDataToExtendedGalaxy K hε_inf f₁
  have hg₂ := toAsymptoticFunctionData_functionDataToExtendedGalaxy K hε_inf f₂
  change treePseudoDist (ExtendedModel K) (extendedModelEmbStd K ε) g₁ g₂ =
    treePseudoDist K ε f₁ f₂
  have hbr_eq : treeBranchHeight (ExtendedModel K) (extendedModelEmbStd K ε) g₁ g₂ =
      treeBranchHeight K ε f₁ f₂ := by
    refine le_antisymm ?_ ?_
    · by_cases hc : g₁.leadingAngle ≠ g₂.leadingAngle
      · rw [treeBranchHeight_def, ite_eq_left hc]
        exact treeBranchHeight_nonneg K f₁ f₂
      · have hcf : f₁.leadingAngle = f₂.leadingAngle := by
          rw [← hg₁.2.2.1, ← hg₂.2.2.1]; exact not_not.mp hc
        rw [treeBranchHeight_def, ite_eq_right hc, treeBranchHeight_def,
          ite_eq_right (not_not.mpr hcf)]
        refine csSup_le ?_ ?_
        · refine ⟨0, le_rfl, le_min
            (heightOfClass_nonneg (ExtendedModel K) heps_pos' heps_inf'
              g₁.bot_lt_lowerClass g₁.lowerClass_le_one)
            (heightOfClass_nonneg (ExtendedModel K) heps_pos' heps_inf'
              g₂.bot_lt_lowerClass g₂.lowerClass_le_one), fun l' hl' _ hlt ↦ ?_⟩
          rcases eq_bot_or_bot_lt l' with rfl | hb
          · rw [g₁.coeff_eq_zero_of_lt ⊥ g₁.bot_lt_lowerClass,
              g₂.coeff_eq_zero_of_lt ⊥ g₂.bot_lt_lowerClass]
          · exact absurd hlt (not_lt_of_ge
              (heightOfClass_nonneg (ExtendedModel K) heps_pos' heps_inf' hb hl'))
        · rintro h ⟨hh0, hh_le, hagree⟩
          refine le_csSup ⟨min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass),
            fun _ h' ↦ h'.2.1⟩ ?_
          rw [hg₁.2.1, hg₂.2.1] at hh_le
          refine ⟨hh0, hh_le, fun l hl hfin hlt ↦ ?_⟩
          rcases eq_or_ne l ⊥ with rfl | hl_ne
          · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
              f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
          · obtain ⟨hfin', hht'⟩ := heightOfClass_extendedArchClassEmb K hε_inf hl_ne hfin
            have hl'_le : extendedArchClassEmb K l ≤ archClassOne (ExtendedModel K) := by
              rw [← extendedArchClassEmb_one K]
              exact (extendedArchClassEmb_strictMono K).monotone hl
            have hlt' : heightOfClass (ExtendedModel K) (extendedModelEmbStd K ε)
                (extendedArchClassEmb K l) < h := by rwa [hht']
            have heq' := hagree (extendedArchClassEmb K l) hl'_le hfin' hlt'
            rwa [hg₁.2.2.2.1 l, hg₂.2.2.2.1 l] at heq'
    · by_cases hc : f₁.leadingAngle ≠ f₂.leadingAngle
      · rw [treeBranchHeight_def, ite_eq_left hc]
        exact treeBranchHeight_nonneg (ExtendedModel K) g₁ g₂
      · have hcg : g₁.leadingAngle = g₂.leadingAngle := by
          rw [hg₁.2.2.1, hg₂.2.2.1]; exact not_not.mp hc
        rw [treeBranchHeight_def, ite_eq_right hc, treeBranchHeight_def,
          ite_eq_right (not_not.mpr hcg)]
        refine csSup_le ?_ ?_
        · refine ⟨0, le_rfl, le_min
            (heightOfClass_nonneg K hε_pos hε_inf f₁.bot_lt_lowerClass f₁.lowerClass_le_one)
            (heightOfClass_nonneg K hε_pos hε_inf f₂.bot_lt_lowerClass f₂.lowerClass_le_one),
            fun l hl _ hlt ↦ ?_⟩
          rcases eq_bot_or_bot_lt l with rfl | hb
          · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
              f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
          · exact absurd hlt (not_lt_of_ge (heightOfClass_nonneg K hε_pos hε_inf hb hl))
        · rintro h ⟨hh0, hh_le, hagree⟩
          refine le_csSup ⟨min
            (heightOfClass (ExtendedModel K) (extendedModelEmbStd K ε) g₁.lowerClass)
            (heightOfClass (ExtendedModel K) (extendedModelEmbStd K ε) g₂.lowerClass),
            fun _ h' ↦ h'.2.1⟩ ?_
          rw [← hg₁.2.1, ← hg₂.2.1] at hh_le
          refine ⟨hh0, hh_le, fun l' hl' hfin' hlt' ↦ ?_⟩
          by_cases hmem : l' ∈ Set.range (extendedArchClassEmb K)
          · obtain ⟨l, rfl⟩ := hmem
            rw [hg₁.2.2.2.1 l, hg₂.2.2.2.1 l]
            rcases eq_or_ne l ⊥ with rfl | hl_ne
            · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
                f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
            · have hl_le : l ≤ archClassOne K := by
                rw [← extendedArchClassEmb_one K] at hl'
                exact (extendedArchClassEmb_strictMono K).le_iff_le.mp hl'
              by_cases hlt_low₁ : l < f₁.lowerClass
              · by_cases hlt_low₂ : l < f₂.lowerClass
                · rw [f₁.coeff_eq_zero_of_lt l hlt_low₁, f₂.coeff_eq_zero_of_lt l hlt_low₂]
                · push Not at hlt_low₂
                  have hfin_l := finite_height_of_ge K hε_pos hε_inf f₂ hl_ne hlt_low₂ hl_le
                  obtain ⟨_, hht'⟩ := heightOfClass_extendedArchClassEmb K hε_inf hl_ne hfin_l
                  rw [hht'] at hlt'
                  exact hagree l hl_le hfin_l hlt'
              · push Not at hlt_low₁
                have hfin_l := finite_height_of_ge K hε_pos hε_inf f₁ hl_ne hlt_low₁ hl_le
                obtain ⟨_, hht'⟩ := heightOfClass_extendedArchClassEmb K hε_inf hl_ne hfin_l
                rw [hht'] at hlt'
                exact hagree l hl_le hfin_l hlt'
          · rw [hg₁.2.2.2.2 l' hmem, hg₂.2.2.2.2 l' hmem]
  rw [treePseudoDist_def, treePseudoDist_def, hg₁.2.1, hg₂.2.1, hbr_eq]

/-- Canonical map $\mathcal{F}_M \to \mathcal{H}_{0, M'}$ induced by realizing every element of
`AsymptoticFunctionData K ε` in `ExtendedModel K` (`main.tex:593–596`). -/
noncomputable def treeToExtendedHyperbolicSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    AsymptoticTreeSpace K hε_pos hε_inf →
      HyperbolicAsympSpace (ExtendedModel K)
        (extendedModelEmbStd_pos K hε_pos) (extendedModelEmbStd_inf K hε_inf) :=
  @SeparationQuotient.lift (AsymptoticFunctionData K ε)
    (HyperbolicAsympSpace (ExtendedModel K)
      (extendedModelEmbStd_pos K hε_pos) (extendedModelEmbStd_inf K hε_inf))
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace
    (fun f ↦ HyperbolicAsympSpace.mk (ExtendedModel K)
      (extendedModelEmbStd_pos K hε_pos) (extendedModelEmbStd_inf K hε_inf)
      (functionDataToExtendedGalaxy K f))
    (fun f₁ f₂ h ↦ by
      rw [← dist_eq_zero, HyperbolicAsympSpace.dist_mk,
        theorem_4_2_dist_eq K hε_pos hε_inf f₁ f₂]
      change @dist (AsymptoticFunctionData K ε)
        (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toDist f₁ f₂ = 0
      rw [← @SeparationQuotient.dist_mk (AsymptoticFunctionData K ε)
          (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf),
        (@SeparationQuotient.mk_eq_mk (AsymptoticFunctionData K ε)
          (pseudoMetricSpaceAsymptoticFunctionData K
            hε_pos hε_inf).toUniformSpace.toTopologicalSpace
          f₁ f₂).mpr h,
        dist_self])

/-- **Theorem 4.2** (`main.tex:593`): for any nonstandard model $M$ and positive infinitesimal
$\varepsilon$, there exists an $(|M|)^+$-saturated elementary extension $M'$ of $M$ such that the
tree space $\mathcal{F}_M$ embeds isometrically into the asymptotic space $\mathcal{H}_{0, M'}$. -/
theorem theorem_4_2_isometry {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Isometry (treeToExtendedHyperbolicSpace K hε_pos hε_inf) := by
  rw [isometry_iff_dist_eq]
  intro f₁ f₂
  obtain ⟨a₁, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace f₁
  obtain ⟨a₂, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf).toUniformSpace.toTopologicalSpace f₂
  change dist (HyperbolicAsympSpace.mk (ExtendedModel K) _ _
      (functionDataToExtendedGalaxy K a₁))
    (HyperbolicAsympSpace.mk (ExtendedModel K) _ _
      (functionDataToExtendedGalaxy K a₂)) =
    dist (AsymptoticTreeSpace.mk K hε_pos hε_inf a₁)
      (AsymptoticTreeSpace.mk K hε_pos hε_inf a₂)
  rw [HyperbolicAsympSpace.dist_mk, AsymptoticTreeSpace.dist_mk,
    theorem_4_2_dist_eq K hε_pos hε_inf a₁ a₂]

end ExtendedModelStructure

end Papers.arxiv_2604_13089
