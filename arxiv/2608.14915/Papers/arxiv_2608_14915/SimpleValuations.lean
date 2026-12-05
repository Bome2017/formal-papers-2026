module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14915.AbelianNorms
public import Papers.arxiv_2608_14915.Contours
public import Papers.arxiv_2608_14915.TameFunctors

/-!
# Simple Valuations, Induced Contours, and Valuations from Contours

Sections 5.4–5.6 and 7.1–7.5 of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`) under standard
Lean axioms: simple valuations/norms, induced contours `*_\omega`, contour lifts `c_f`, the
valuation `ω_*` and object weight `N_*`, step-function recovery, and explicit `t`-shifts `X[t]`.
* Source (`arxiv.tex`, `arXiv:2608.14915v1`): `\label{dfhdfgjghkj}`, `\label{sdgdghhdj}`.
  Errata: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2608_14915.Persistence
open scoped NNReal ENNReal
open CategoryTheory CategoryTheory.Limits ZeroObject
universe u
section SimpleDefs
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- A valuation `ω` on `TameFunctor K ℓ` is simple if it satisfies regularity condition (0),
biproduct max-boundedness on monomorphisms, existence of all `t`-shifts, and the generator bound
`totalBetti0 (X[t]) ≤ totalBetti0 X`. -/
structure IsSimpleValuation (ω : Valuation (TameFunctor K ℓ)) : Prop where
  /-- Push-out non-expansiveness of `ω`. -/ pushout_non_exp : ω.IsPushoutNonExpansive
  /-- Pull-back non-expansiveness of `ω`. -/ pullback_non_exp : ω.IsPullbackNonExpansive
  /-- Composition sub-additivity of `ω`. -/ comp_subadd : ω.IsCompSubadditive
  /-- Monotonicity of `ω` along epimorphisms and monomorphisms. -/ monotone : ω.IsMonotone
  /-- Biproduct max-boundedness on monomorphisms. -/ biprod_mono_le_max : ω.IsBiprodMonoLeMax
  /-- Existence of `t`-minimal monomorphisms. -/
  exists_tMinimal :
    ∀ (t : ℝ≥0) (X : TameFunctor K ℓ), ∃ (A : TameFunctor K ℓ) (f : A ⟶ X), ω.IsTMinimal t f
  /-- Shifts do not increase `totalBetti0`. -/
  totalBetti0_tShift_le : ∀ (t : ℝ≥0) (X : TameFunctor K ℓ),
    totalBetti0 (ω.tShiftObj ⟨pullback_non_exp, biprod_mono_le_max, exists_tMinimal⟩ X t) ≤
      totalBetti0 X
/-- Every simple valuation is an ultra valuation. -/
theorem IsSimpleValuation.isUltra {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω) :
    ω.IsUltra := ⟨hω.pullback_non_exp, hω.biprod_mono_le_max, hω.exists_tMinimal⟩
/-- Generator bound `totalBetti0 (X[t]) ≤ totalBetti0 X` for a simple valuation `ω`. -/
theorem IsSimpleValuation.totalBetti0_tShiftObj_le {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) (t : ℝ≥0) (X : TameFunctor K ℓ) :
    totalBetti0 (ω.tShiftObj hω.isUltra X t) ≤ totalBetti0 X := hω.totalBetti0_tShift_le t X
/-- A norm `N` on `TameFunctor K ℓ` is simple if `N.toValuation` is simple. -/
def IsSimpleNorm (N : AbelianNorm (TameFunctor K ℓ)) : Prop := IsSimpleValuation N.toValuation
lemma isSimpleNorm_def (N : AbelianNorm (TameFunctor K ℓ)) :
    IsSimpleNorm N ↔ IsSimpleValuation N.toValuation := Iff.rfl
/-- Every simple norm is an ultra norm. -/
theorem IsSimpleNorm.isUltra {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N) :
    N.IsUltra := IsSimpleValuation.isUltra hN
/-- Characterization of simple norms via `N (X ⊞ Y) = max (N X) (N Y)`, `N.IsUltra`, and shifts. -/
theorem isSimpleNorm_iff (N : AbelianNorm (TameFunctor K ℓ)) :
    IsSimpleNorm N ↔ (∀ X Y : TameFunctor K ℓ, N (X ⊞ Y) = max (N X) (N Y)) ∧
      ∃ hUltra : N.IsUltra, ∀ (t : ℝ≥0) (X : TameFunctor K ℓ),
        totalBetti0 (N.toValuation.tShiftObj hUltra X t) ≤ totalBetti0 X := by
  refine ⟨fun hN ↦ ⟨(N.biprod_mono_le_max_iff_map_biprod_eq_max).mp hN.biprod_mono_le_max,
    IsSimpleNorm.isUltra hN, hN.totalBetti0_tShiftObj_le⟩, fun ⟨hbip, hU, hb⟩ ↦ ?_⟩
  exact ⟨N.toValuation_isPushoutNonExpansive, N.toValuation_isPullbackNonExpansive,
    N.toValuation_isCompSubadditive, N.toValuation_isMonotone,
    (N.biprod_mono_le_max_iff_map_biprod_eq_max).mpr hbip, hU.exists_tMinimal, hb⟩
/-- Isomorphic tame functors have equal `totalBetti0`. -/
theorem totalBetti0_eq_of_iso {X Y : TameFunctor K ℓ} (e : X ≅ Y) :
    totalBetti0 X = totalBetti0 Y := by
  classical
  have hle : ∀ {A B : TameFunctor K ℓ}, (A ≅ B) → totalBetti0 B ≤ totalBetti0 A := fun {A _} i ↦ by
    obtain ⟨_, _, hp, _, _, ⟨eA⟩⟩ := exists_minimal_cone_cokernel A
    exact (betti_bounds_of_cokernel_cone hp (eA ≪≫ i)).2.2.1
  exact le_antisymm (hle e.symm) (hle e)
/-- Under condition (0), `ω` is simple if and only if `normOfValuation ω` is simple. -/
theorem isSimpleValuation_iff_isSimpleNorm_normOfValuation (ω : Valuation (TameFunctor K ℓ))
    (hpo : ω.IsPushoutNonExpansive) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (hmon : ω.IsMonotone) :
    IsSimpleValuation ω ↔ IsSimpleNorm (normOfValuation ω hpo hpb hcs) := by
  let N := normOfValuation ω hpo hpb hcs; refine ⟨fun hω ↦ ?_, fun hN ↦ ?_⟩
  · have hNU : N.IsUltra := (ω.isUltra_iff_normOfValuation_isUltra hpo hpb hcs).mp hω.isUltra
    refine ⟨N.toValuation_isPushoutNonExpansive, N.toValuation_isPullbackNonExpansive,
      N.toValuation_isCompSubadditive, N.toValuation_isMonotone, hNU.biprod_mono_le_max,
      hNU.exists_tMinimal, fun t X ↦ ?_⟩
    rw [← totalBetti0_eq_of_iso (ω.tShiftObjIsoNormOfValuation hpo hpb hcs hω.isUltra X t)]
    exact hω.totalBetti0_tShiftObj_le t X
  · have hωU : ω.IsUltra :=
      (ω.isUltra_iff_normOfValuation_isUltra hpo hpb hcs).mpr (IsSimpleNorm.isUltra hN)
    refine ⟨hpo, hpb, hcs, hmon, hωU.biprod_mono_le_max, hωU.exists_tMinimal, fun t X ↦ ?_⟩
    rw [totalBetti0_eq_of_iso (ω.tShiftObjIsoNormOfValuation hpo hpb hcs hωU X t)]
    exact hN.totalBetti0_tShiftObj_le t X
end SimpleDefs
section InducedContour
variable {K : Type u} [Field K] {ℓ : ℕ}
lemma isZero_tameFreeOne_top : IsZero (tameFreeOne K ℓ ⊤) :=
  (TameFunctor.isZero_iff _).mpr ((Rep.isZero_iff _).mp (isZero_freeOne_top K ℓ))
lemma totalBetti0_tameFreeOne_le_one (v : ExtParamPoset ℓ) :
    totalBetti0 (tameFreeOne K ℓ v) ≤ 1 := by
  induction v using WithTop.recTopCoe with
  | top => rw [(totalBetti0_eq_zero_iff_isZero _).mpr isZero_tameFreeOne_top]; exact Nat.zero_le 1
  | coe v₀ => rw [totalBetti0_tameFreeOne_coe]
private lemma le_of_mono_tameFreeOne {u w : ExtParamPoset ℓ}
    (m : tameFreeOne K ℓ u ⟶ tameFreeOne K ℓ w) [Mono m] : w ≤ u := by
  induction u using WithTop.recTopCoe with
  | top => exact le_top
  | coe u₀ =>
    have hm_ne : m ≠ 0 := fun hm0 ↦ one_ne_zero (α := ℕ) <| by
      have hZ : IsZero (tameFreeOne K ℓ ↑u₀) :=
        (IsZero.iff_id_eq_zero _).mpr ((cancel_mono m).mp (by simp [hm0]))
      simpa using (totalBetti0_eq_zero_iff_isZero _).mpr hZ
    induction w using WithTop.recTopCoe with
    | top => exact False.elim (hm_ne (isZero_tameFreeOne_top.eq_of_tgt _ _))
    | coe w₀ =>
      rw [WithTop.coe_le_coe]; exact by_contra fun hnot ↦
        hm_ne (InducedCategory.hom_ext (freeOne_hom_eq_zero_of_not_le K ℓ hnot m.hom))
/-- The action `*_\omega : [0, ∞)^ℓ_∞ → [0, ∞) → [0, ∞)^ℓ_∞` induced by a simple valuation `ω`. -/
def inducedAction {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) : ExtParamPoset ℓ :=
  (existsUnique_iso_tameFreeOne_of_mono K ℓ (ω.tShiftHom hω.isUltra (tameFreeOne K ℓ v) t)
    ((hω.totalBetti0_tShiftObj_le t _).trans (totalBetti0_tameFreeOne_le_one v))).choose
/-- Uniqueness characterization of `inducedAction`. -/
theorem inducedAction_eq_iff_nonempty_iso {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) (v w : ExtParamPoset ℓ) (t : ℝ≥0) : inducedAction hω v t = w ↔
      Nonempty (ω.tShiftObj hω.isUltra (tameFreeOne K ℓ v) t ≅ tameFreeOne K ℓ w) := by
  have huniq := existsUnique_iso_tameFreeOne_of_mono K ℓ
    (ω.tShiftHom hω.isUltra (tameFreeOne K ℓ v) t)
    ((hω.totalBetti0_tShiftObj_le t _).trans (totalBetti0_tameFreeOne_le_one v))
  exact ⟨fun h ↦ h ▸ huniq.choose_spec.1, fun hne ↦ (huniq.choose_spec.2 w hne).symm⟩
lemma inducedAction_factor_spec {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) : ∃ (hvw : v ≤ inducedAction hω v t)
      (e : ω.tShiftObj hω.isUltra (tameFreeOne K ℓ v) t ≅ tameFreeOne K ℓ (inducedAction hω v t)),
      e.hom ≫ tameFreeOneIncl K ℓ hvw = ω.tShiftHom hω.isUltra (tameFreeOne K ℓ v) t := by
  obtain ⟨w, hvw, e, he⟩ := exists_iso_tameFreeOne_comp_incl_of_mono K ℓ
    (ω.tShiftHom hω.isUltra (tameFreeOne K ℓ v) t)
    ((hω.totalBetti0_tShiftObj_le t _).trans (totalBetti0_tameFreeOne_le_one v))
  obtain rfl : inducedAction hω v t = w := (inducedAction_eq_iff_nonempty_iso hω v w t).mpr ⟨e⟩
  exact ⟨hvw, e, he⟩
/-- Inflation `v ≤ v *_\omega t` for `inducedAction`. -/
theorem le_inducedAction {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) : v ≤ inducedAction hω v t :=
  (inducedAction_factor_spec hω v t).choose
/-- Canonical isomorphism `K(v, -)[t] ≅ K(v *_\omega t, -)` commuting with the inclusion. -/
def tShiftTameFreeOneIso {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    ω.tShiftObj hω.isUltra (tameFreeOne K ℓ v) t ≅ tameFreeOne K ℓ (inducedAction hω v t) :=
  (inducedAction_factor_spec hω v t).choose_spec.choose
@[reassoc (attr := simp)] theorem tShiftTameFreeOneIso_hom_comp_incl
    {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    (tShiftTameFreeOneIso hω v t).hom ≫ tameFreeOneIncl K ℓ (le_inducedAction hω v t) =
      ω.tShiftHom hω.isUltra (tameFreeOne K ℓ v) t :=
  (inducedAction_factor_spec hω v t).choose_spec.choose_spec
@[simp] theorem inducedAction_top {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (t : ℝ≥0) : inducedAction hω ⊤ t = ⊤ := top_le_iff.mp (le_inducedAction hω ⊤ t)
/-- `v *_\omega t = ⊤` if and only if `ω (0 : 0 ⟶ K(v, -)) ≤ t`. -/
theorem inducedAction_eq_top_iff {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    inducedAction hω v t = ⊤ ↔ ω (0 : (0 : TameFunctor K ℓ) ⟶ tameFreeOne K ℓ v) ≤ t := by
  refine ⟨fun htop ↦ ?_, fun hval ↦ ?_⟩
  · have hZ := isZero_tameFreeOne_top.of_iso (htop ▸ tShiftTameFreeOneIso hω v t)
    let e0 : (0 : TameFunctor K ℓ) ≅ _ := (isZero_zero _).iso hZ
    rw [← (isZero_zero _).eq_of_src (e0.hom ≫ ω.tShiftHom hω.isUltra (tameFreeOne K ℓ v) t) 0,
      ω.map_eq_of_comp_iso_left e0 _ hω.comp_subadd]
    exact ω.tShiftHom_val_le hω.isUltra (tameFreeOne K ℓ v) t
  · obtain ⟨h, ⟨_, _⟩, _⟩ := ω.tShiftObj_unique_iso hω.isUltra
      ((ω.isTMinimal_zero_iff t _).mpr hval)
    exact (inducedAction_eq_iff_nonempty_iso hω v ⊤ t).mpr
      ⟨(asIso h).symm ≪≫ (isZero_zero _).iso isZero_tameFreeOne_top⟩
/-- The induced action `*_\omega` coincides with that of `normOfValuation ω`. -/
theorem inducedAction_eq_normOfValuation {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) : inducedAction hω =
      inducedAction ((isSimpleValuation_iff_isSimpleNorm_normOfValuation ω hω.pushout_non_exp
        hω.pullback_non_exp hω.comp_subadd hω.monotone).mp hω) := by
  ext v t; let hN := (isSimpleValuation_iff_isSimpleNorm_normOfValuation ω hω.pushout_non_exp
    hω.pullback_non_exp hω.comp_subadd hω.monotone).mp hω
  exact (inducedAction_eq_iff_nonempty_iso hω v (inducedAction hN v t) t).mpr
    ⟨ω.tShiftObjIsoNormOfValuation hω.pushout_non_exp hω.pullback_non_exp hω.comp_subadd
      hω.isUltra (tameFreeOne K ℓ v) t ≪≫ tShiftTameFreeOneIso hN v t⟩
/-- Joint monotonicity of `inducedAction`. -/
theorem inducedAction_mono {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    {v w : ExtParamPoset ℓ} (hvw : v ≤ w) {s t : ℝ≥0} (hst : s ≤ t) :
    inducedAction hω v s ≤ inducedAction hω w t := by
  obtain ⟨u, ⟨huMono, _⟩, _⟩ :=
    ω.existsUnique_tShiftTransition_of_le hω.isUltra hst (tameFreeOne K ℓ v)
  have := huMono
  exact le_of_mono_tameFreeOne ((tShiftTameFreeOneIso hω w t).inv ≫
    ω.tShiftMap hω.isUltra (tameFreeOneIncl K ℓ hvw) t ≫ u ≫ (tShiftTameFreeOneIso hω v s).hom)
/-- Lax associativity of `inducedAction`. -/
theorem inducedAction_act_le {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v : ExtParamPoset ℓ) (s t : ℝ≥0) :
    inducedAction hω (inducedAction hω v s) t ≤ inducedAction hω v (s + t) := by
  obtain ⟨u, ⟨huMono, _⟩, _⟩ :=
    ω.existsUnique_tShiftAddTransition hω.isUltra hω.comp_subadd s t (tameFreeOne K ℓ v)
  have := huMono
  let eShift : ω.tShiftObj hω.isUltra (ω.tShiftObj hω.isUltra (tameFreeOne K ℓ v) s) t ≅
      ω.tShiftObj hω.isUltra (tameFreeOne K ℓ (inducedAction hω v s)) t :=
    (ω.tShiftFunctor hω.isUltra t).mapIso (tShiftTameFreeOneIso hω v s)
  exact le_of_mono_tameFreeOne ((tShiftTameFreeOneIso hω v (s + t)).inv ≫ u ≫ eShift.hom ≫
    (tShiftTameFreeOneIso hω (inducedAction hω v s) t).hom)
/-- Threshold characterization: `w ≤ v *_\omega t ↔ ω(K(v ⊔ w, -) ↪ K(v, -)) ≤ t`. -/
theorem le_inducedAction_iff {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v w : ExtParamPoset ℓ) (t : ℝ≥0) :
    w ≤ inducedAction hω v t ↔
      ω (tameFreeOneIncl K ℓ (le_sup_left : v ≤ v ⊔ w)) ≤ (t : ℝ≥0∞) := by
  rw [ω.val_le_iff_exists_mono_factor_tShiftHom hω.isUltra hω.monotone
    (tameFreeOneIncl K ℓ (le_sup_left : v ≤ v ⊔ w)) t]
  refine ⟨fun hw ↦ ⟨(tShiftTameFreeOneIso hω v t).hom ≫
      tameFreeOneIncl K ℓ (sup_le (le_inducedAction hω v t) hw), inferInstance, ?_⟩,
    fun ⟨h, hhMono, _⟩ ↦ ?_⟩
  · rw [Category.assoc, tameFreeOneIncl_comp, tShiftTameFreeOneIso_hom_comp_incl]
  · have := hhMono
    exact le_sup_right.trans (le_of_mono_tameFreeOne ((tShiftTameFreeOneIso hω v t).inv ≫ h))
/-- Closed-ray threshold property for `inducedAction`. -/
theorem hasClosedRayThresholds_inducedAction {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) : HasClosedRayThresholds (inducedAction hω) := by
  intro v w; set δ := ω (tameFreeOneIncl K ℓ (le_sup_left : v ≤ v ⊔ w))
  have hset : {t : ℝ≥0 | w ≤ inducedAction hω v t} = {t : ℝ≥0 | δ ≤ (t : ℝ≥0∞)} := by
    ext t; exact le_inducedAction_iff hω v w t
  rw [hset]; rcases eq_top_or_lt_top δ with htop | hlt
  · exact Or.inl (by ext t; simp [htop])
  · refine Or.inr ⟨δ.toNNReal, ?_⟩
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]
/-- Contour `*_\omega` in dimension `ℓ` induced by a simple valuation `ω`. -/
def inducedContour {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω) : Contour ℓ where
  act := inducedAction hω
  le_act := le_inducedAction hω
  mono _ _ hvw _ _ hst := inducedAction_mono hω hvw hst
  act_act_le := inducedAction_act_le hω
  closed_ray := hasClosedRayThresholds_inducedAction hω
@[simp, grind =] lemma inducedContour_apply {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    inducedContour hω v t = inducedAction hω v t := rfl
/-- Step function of `inducedContour hω`: `δ(v, w) = ω(K(v ⊔ w, -) ↪ K(v, -))`. -/
theorem stepFunction_inducedContour {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω)
    (v w : ExtParamPoset ℓ) : (inducedContour hω).stepFunction v w =
      ω (tameFreeOneIncl K ℓ (le_sup_left : v ≤ v ⊔ w)) :=
  ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ by
    rw [Contour.stepFunction_le_coe_iff, inducedContour_apply, le_inducedAction_iff]
/-- `inducedContour hω` coincides with the contour induced by `normOfValuation ω`. -/
theorem inducedContour_eq_normOfValuation {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) : inducedContour hω =
      inducedContour ((isSimpleValuation_iff_isSimpleNorm_normOfValuation ω hω.pushout_non_exp
        hω.pullback_non_exp hω.comp_subadd hω.monotone).mp hω) := by
  ext v t; exact congr_fun (congr_fun (inducedAction_eq_normOfValuation hω) v) t
end InducedContour

section ContourValuation
section Lifts
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- Parameterwise contour lifts for `f : X ⟶ Y` at scale `t`: whenever `c ↑v t = ↑w`, there exists
`l : Y(v) →ₗ[K] X(w)` satisfying `l ∘ f_v = X(v ≤ w)` and `f_w ∘ l = Y(v ≤ w)`. -/
def HasContourLift (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y) (t : ℝ≥0) : Prop :=
  ∀ (v w : ParamPoset ℓ) (hw : c (v : ExtParamPoset ℓ) t = (w : ExtParamPoset ℓ)),
    let hvw : v ≤ w :=
      WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
    ∃ l : Y.obj.obj v →ₗ[K] X.obj.obj w,
      l.comp (Rep.appMap f.hom v) = Rep.evalMap X.obj hvw ∧
        (Rep.appMap f.hom w).comp l = Rep.evalMap Y.obj hvw
lemma hasContourLift_def (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y) (t : ℝ≥0) :
    HasContourLift c f t ↔
      ∀ (v w : ParamPoset ℓ) (hw : c (v : ExtParamPoset ℓ) t = (w : ExtParamPoset ℓ)),
        let hvw : v ≤ w :=
          WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
        ∃ l : Y.obj.obj v →ₗ[K] X.obj.obj w,
          l.comp (Rep.appMap f.hom v) = Rep.evalMap X.obj hvw ∧
            (Rep.appMap f.hom w).comp l = Rep.evalMap Y.obj hvw := Iff.rfl
/-- Set `c_f = {t ∈ [0, ∞) | HasContourLift c f t}` of lift scales for `f : X ⟶ Y`. -/
def contourLiftSet (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y) : Set ℝ≥0 :=
  {t : ℝ≥0 | HasContourLift c f t}
@[simp, grind =] lemma mem_contourLiftSet_iff (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y)
    (t : ℝ≥0) : t ∈ contourLiftSet c f ↔ HasContourLift c f t := Iff.rfl
/-- `contourLiftSet c f` is upward closed (`IsUpperSet`). -/
theorem isUpperSet_contourLiftSet (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y) :
    IsUpperSet (contourLiftSet c f) := by
  intro s t hst hs v w hw
  have hlt : c (v : ExtParamPoset ℓ) s < ⊤ :=
    lt_of_le_of_lt (c.mono_right (v : ExtParamPoset ℓ) hst) (hw ▸ WithTop.coe_lt_top w)
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  have huw : u ≤ w := WithTop.coe_le_coe.mp (hu ▸ hw ▸ c.mono_right (v : ExtParamPoset ℓ) hst)
  obtain ⟨ls, hls₁, hls₂⟩ := hs v u hu.symm
  exact ⟨(Rep.evalMap X.obj huw).comp ls,
    by rw [LinearMap.comp_assoc, hls₁, ← Rep.evalMap_trans],
    by rw [← LinearMap.comp_assoc, Rep.appMap_comp_evalMap, LinearMap.comp_assoc, hls₂,
      ← Rep.evalMap_trans]⟩
/-- When `contourLiftSet c f` is nonempty, it contains `sInf (contourLiftSet c f)`. -/
theorem sInf_mem_contourLiftSet (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y)
    (hne : (contourLiftSet c f).Nonempty) : sInf (contourLiftSet c f) ∈ contourLiftSet c f := by
  classical
  set T := contourLiftSet c f; intro v w hw
  have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply _ (sInf T)).trans_eq hw)
  have hinf : sInf ((c (v : ExtParamPoset ℓ)) '' T) = (w : ExtParamPoset ℓ) :=
    (c.apply_sInf (v : ExtParamPoset ℓ) hne).symm.trans hw
  obtain ⟨ε₁, hε₁, hisoX⟩ := exists_coordLT_isIso_of_isTame K ℓ X.property w
  obtain ⟨ε₂, hε₂, hisoY⟩ := exists_coordLT_isIso_of_isTame K ℓ Y.property w
  let ε : ℝ≥0 := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
  have hex_fin : ∃ t ∈ T, c (v : ExtParamPoset ℓ) t < ⊤ := by
    by_contra! hall
    exact WithTop.not_top_le_coe w (hinf ▸ ExtParamPoset.le_sInf_of_forall fun _ ⟨t, ht, htx⟩ ↦
      htx ▸ top_le_iff.mpr (not_ne_iff.mp (WithTop.lt_top_iff_ne_top.not.mp (hall t ht))))
  obtain ⟨t_top, ht_top, hlt_top⟩ := hex_fin
  obtain ⟨u_top, hu_top⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
  have hex_coord : ∀ i : Fin ℓ,
      ∃ t ∈ T, ∃ u : ParamPoset ℓ, c (v : ExtParamPoset ℓ) t = ↑u ∧ u i < w i + ε := fun i ↦ by
    by_contra! hge; let w' : ParamPoset ℓ := Function.update w i (w i + ε)
    have hw'_le : (w' : ExtParamPoset ℓ) ≤ (w : ExtParamPoset ℓ) := hinf ▸
      ExtParamPoset.le_sInf_of_forall fun _ ⟨t, ht, htx⟩ ↦ by
        subst htx; rcases eq_or_ne (c (v : ExtParamPoset ℓ) t) ⊤ with htop | hnt
        · exact htop ▸ le_top
        · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hnt
          rw [← hu, WithTop.coe_le_coe]; intro j; by_cases hji : j = i
          · subst hji; simpa [w'] using hge t ht u hu.symm
          · simpa [w', hji] using WithTop.coe_le_coe.mp
              (hu ▸ hinf ▸ ExtParamPoset.sInf_le_of_mem ⟨t, ht, rfl⟩ : (w : ExtParamPoset ℓ) ≤ ↑u) j
    exact not_lt_of_ge (by simpa [w'] using WithTop.coe_le_coe.mp hw'_le i)
      (lt_add_of_pos_right (w i) hε)
  choose t_of ht_of u_of hu_of hlt_of using hex_coord
  obtain ⟨t_s, ht_s, u_s, hu_s, hcoord⟩ : ∃ t ∈ T, ∃ u : ParamPoset ℓ,
      c (v : ExtParamPoset ℓ) t = ↑u ∧ ParamPoset.CoordLT u (w + ParamPoset.diag ℓ ε) := by
    rcases isEmpty_or_nonempty (Fin ℓ) with hemp | _
    · exact ⟨t_top, ht_top, u_top, hu_top.symm, fun i ↦ hemp.elim i⟩
    · let t_s := Finset.univ.inf' Finset.univ_nonempty t_of
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t_of
      have ht_mem : t_s ∈ T := (show t_s = t_of i₀ from hi₀) ▸ ht_of i₀
      obtain ⟨u_s, hu_s⟩ := WithTop.ne_top_iff_exists.mp
        (lt_of_le_of_lt (c.mono_right _ (Finset.inf'_le t_of (Finset.mem_univ i₀)))
          (hu_of i₀ ▸ WithTop.coe_lt_top _)).ne
      refine ⟨t_s, ht_mem, u_s, hu_s.symm, fun i ↦ ?_⟩
      have hle_i : (u_s : ExtParamPoset ℓ) ≤ ↑(u_of i) :=
        hu_s ▸ hu_of i ▸ c.mono_right _ (Finset.inf'_le t_of (Finset.mem_univ i))
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mp hle_i i) (hlt_of i)
  have hwu_s : w ≤ u_s := WithTop.coe_le_coe.mp
    (hw ▸ hu_s ▸ c.mono_right _ (csInf_le (OrderBot.bddBelow T) ht_s))
  have _ := hisoX u_s hwu_s (hcoord.trans_le fun i ↦ add_le_add_right (min_le_left ε₁ ε₂) (w i))
  have _ := hisoY u_s hwu_s (hcoord.trans_le fun i ↦ add_le_add_right (min_le_right ε₁ ε₂) (w i))
  let eX := FGModuleCat.isoToLinearEquiv (asIso (X.obj.map (ParamPoset.homOfLE hwu_s)))
  let eY := FGModuleCat.isoToLinearEquiv (asIso (Y.obj.map (ParamPoset.homOfLE hwu_s)))
  obtain ⟨ls, hls₁, hls₂⟩ := ht_s v u_s hu_s
  refine ⟨eX.symm.toLinearMap.comp ls, ?_, ?_⟩
  · ext y; apply eX.injective
    calc eX (eX.symm (ls (Rep.appMap f.hom v y))) = ls (Rep.appMap f.hom v y) := by simp
      _ = Rep.evalMap X.obj (hvw.trans hwu_s) y := LinearMap.congr_fun hls₁ y
      _ = eX (Rep.evalMap X.obj hvw y) := (Rep.evalMap_comp_apply X.obj hvw hwu_s y).symm
  · ext y; apply eY.injective
    calc eY (Rep.appMap f.hom w (eX.symm (ls y)))
          = Rep.appMap f.hom u_s (eX (eX.symm (ls y))) := (Rep.appMap_evalMap f.hom hwu_s _).symm
      _ = Rep.appMap f.hom u_s (ls y) := by simp
      _ = Rep.evalMap Y.obj (hvw.trans hwu_s) y := LinearMap.congr_fun hls₂ y
      _ = eY (Rep.evalMap Y.obj hvw y) := (Rep.evalMap_comp_apply Y.obj hvw hwu_s y).symm
/-- Closed-ray structure of `contourLiftSet c f`: when nonempty, `c_f = [sInf c_f, ∞)`. -/
theorem contourLiftSet_eq_Ici_sInf_of_nonempty (c : Contour ℓ) {X Y : TameFunctor K ℓ}
    (f : X ⟶ Y) (hne : (contourLiftSet c f).Nonempty) :
    contourLiftSet c f = Set.Ici (sInf (contourLiftSet c f)) :=
  Set.Subset.antisymm (fun _ ht ↦ csInf_le (OrderBot.bddBelow _) ht) fun _ ht ↦
    isUpperSet_contourLiftSet c f ht (sInf_mem_contourLiftSet c f hne)
private lemma contourLiftSet_zero_sub (c : Contour ℓ) (A B : TameFunctor K ℓ) :
    contourLiftSet c (0 : A ⟶ B) ⊆ contourLiftSet c (0 : B ⟶ A) := fun _ ht v w hw ↦ by
  obtain ⟨l, hl₁, hl₂⟩ := ht v w hw
  have h0v : Rep.appMap (0 : A ⟶ B).hom v = 0 := rfl
  have h0w : Rep.appMap (0 : A ⟶ B).hom w = 0 := rfl
  rw [h0v, LinearMap.comp_zero] at hl₁; rw [h0w, LinearMap.zero_comp] at hl₂
  exact ⟨0, by rw [← hl₂, LinearMap.zero_comp], by rw [← hl₁, LinearMap.comp_zero]⟩
end Lifts
/-- Valuation `ω_*` on `TameFunctor K ℓ` induced by a contour `c`, sending `f ↦ inf(c_f)`. -/
def contourValuation (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) :
    Valuation (TameFunctor K ℓ) where
  toFun f := sInf ((ENNReal.ofNNReal) '' contourLiftSet c f)
  map_iso {X Y} f hf := by
    have := hf
    have h0 : (0 : ℝ≥0) ∈ contourLiftSet c f := fun v w hw ↦ by
      have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply _ 0).trans_eq hw)
      refine ⟨(Rep.evalMap X.obj hvw).comp (Rep.appMap (inv f).hom v), ?_, ?_⟩
      · have hhom : f.hom ≫ (inv f).hom = 𝟙 X.obj :=
          congrArg InducedCategory.Hom.hom (IsIso.hom_inv_id f)
        rw [LinearMap.comp_assoc, ← Rep.appMap_comp, hhom, Rep.appMap_id, LinearMap.comp_id]
      · have hinv : (inv f).hom ≫ f.hom = 𝟙 Y.obj :=
          congrArg InducedCategory.Hom.hom (IsIso.inv_hom_id f)
        rw [← LinearMap.comp_assoc, Rep.appMap_comp_evalMap, LinearMap.comp_assoc,
          ← Rep.appMap_comp, hinv, Rep.appMap_id, LinearMap.comp_id]
    exact le_antisymm (sInf_le ⟨0, h0, ENNReal.coe_zero⟩) bot_le
  map_zero_symm X Y := by
    rw [Set.Subset.antisymm (contourLiftSet_zero_sub c X Y) (contourLiftSet_zero_sub c Y X)]
lemma contourValuation_def (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ)
    {X Y : TameFunctor K ℓ} (f : X ⟶ Y) :
    contourValuation K c f = sInf ((ENNReal.ofNNReal) '' contourLiftSet c f) := rfl
section ContourValuationProps
variable {K : Type u} [Field K] {ℓ : ℕ}
@[simp, grind =] theorem contourValuation_le_coe_iff (c : Contour ℓ) {X Y : TameFunctor K ℓ}
    (f : X ⟶ Y) (t : ℝ≥0) : contourValuation K c f ≤ (t : ℝ≥0∞) ↔ t ∈ contourLiftSet c f := by
  refine ⟨fun hle ↦ ?_, fun ht ↦ sInf_le ⟨t, ht, rfl⟩⟩
  have hne : (contourLiftSet c f).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [contourValuation_def, hemp] at hle
  have ht₀ : sInf (contourLiftSet c f) ≤ t := ENNReal.coe_le_coe.mp <|
    (le_sInf fun _ hmem ↦ by
      rcases hmem with ⟨s, hs, rfl⟩
      exact ENNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow _) hs)).trans hle
  exact isUpperSet_contourLiftSet c f ht₀ (sInf_mem_contourLiftSet c f hne)
/-- `contourLiftSet c f` is empty if and only if `contourValuation K c f = ⊤`. -/
theorem contourLiftSet_eq_empty_iff (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y) :
    contourLiftSet c f = ∅ ↔ contourValuation K c f = ⊤ := by
  refine ⟨fun h ↦ by simp [contourValuation_def, h], fun htop ↦ ?_⟩
  ext t; simp only [Set.mem_empty_iff_false, iff_false]
  rw [← contourValuation_le_coe_iff (K := K), htop]; exact ENNReal.not_top_le_coe
/-- When `contourLiftSet c f` is nonempty, `c_f = [ω_*(f), ∞)`. -/
theorem contourLiftSet_eq_Ici_of_nonempty (c : Contour ℓ) {X Y : TameFunctor K ℓ} (f : X ⟶ Y)
    (hne : (contourLiftSet c f).Nonempty) :
    contourLiftSet c f = Set.Ici (contourValuation K c f).toNNReal := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hlt : contourValuation K c f < ⊤ :=
    lt_of_le_of_lt ((contourValuation_le_coe_iff c f t₀).mpr ht₀) ENNReal.coe_lt_top
  ext t; simp only [Set.mem_Ici, ← contourValuation_le_coe_iff (K := K)]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]
end ContourValuationProps
end ContourValuation

section ZeroSetsAndMonoEpi
section ZeroSets
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- Set `c_X = {t ∈ [0, ∞) | ∀ v w, c ↑v t = ↑w → X(v ≤ w) = 0}` of scales killing `X`. -/
def contourZeroSet (c : Contour ℓ) (X : TameFunctor K ℓ) : Set ℝ≥0 :=
  {t : ℝ≥0 | ∀ (v w : ParamPoset ℓ) (hw : c (v : ExtParamPoset ℓ) t = (w : ExtParamPoset ℓ)),
    Rep.evalMap X.obj
      (WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)) = 0}
@[simp, grind =] lemma mem_contourZeroSet_iff (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) :
    t ∈ contourZeroSet c X ↔
      ∀ (v w : ParamPoset ℓ) (hw : c (v : ExtParamPoset ℓ) t = (w : ExtParamPoset ℓ)),
        Rep.evalMap X.obj
          (WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)) = 0 :=
  Iff.rfl
@[simp] theorem contourLiftSet_zero_right (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourLiftSet c (0 : X ⟶ (0 : TameFunctor K ℓ)) = contourZeroSet c X := by
  have hsub := (TameFunctor.isZero_iff (0 : TameFunctor K ℓ)).mp (isZero_zero _)
  ext t; refine ⟨fun ht v w hw ↦ ?_, fun ht v w hw ↦ ?_⟩
  · obtain ⟨l, hl₁, _⟩ := ht v w hw
    have h0 : Rep.appMap (0 : X ⟶ (0 : TameFunctor K ℓ)).hom v = 0 := rfl
    rw [h0, LinearMap.comp_zero] at hl₁; exact hl₁.symm
  · have := hsub w
    exact ⟨0, by rw [ht v w hw, LinearMap.zero_comp], LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
@[simp] theorem contourLiftSet_zero_left (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourLiftSet c (0 : (0 : TameFunctor K ℓ) ⟶ X) = contourZeroSet c X := by
  have hsub := (TameFunctor.isZero_iff (0 : TameFunctor K ℓ)).mp (isZero_zero _)
  ext t; refine ⟨fun ht v w hw ↦ ?_, fun ht v w hw ↦ ?_⟩
  · obtain ⟨l, _, hl₂⟩ := ht v w hw
    have h0 : Rep.appMap (0 : (0 : TameFunctor K ℓ) ⟶ X).hom w = 0 := rfl
    rw [h0, LinearMap.zero_comp] at hl₂; exact hl₂.symm
  · have := hsub w
    exact ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _, by rw [ht v w hw, LinearMap.comp_zero]⟩
end ZeroSets
/-- Object weight `N_*(X) = inf(c_X)` associated with a contour `c`. -/
def contourNormVal (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) : ℝ≥0∞ :=
  sInf ((ENNReal.ofNNReal) '' contourZeroSet c X)
lemma contourNormVal_def (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourNormVal K c X = sInf ((ENNReal.ofNNReal) '' contourZeroSet c X) := rfl
section ZeroSetProps
variable {K : Type u} [Field K] {ℓ : ℕ}
theorem contourNormVal_eq_val_zero_right (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourNormVal K c X = contourValuation K c (0 : X ⟶ (0 : TameFunctor K ℓ)) := by
  rw [contourNormVal_def, contourValuation_def, contourLiftSet_zero_right]
theorem contourNormVal_eq_val_zero_left (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourNormVal K c X = contourValuation K c (0 : (0 : TameFunctor K ℓ) ⟶ X) := by
  rw [contourNormVal_def, contourValuation_def, contourLiftSet_zero_left]
@[simp, grind =] theorem contourNormVal_le_coe_iff (c : Contour ℓ) (X : TameFunctor K ℓ)
    (t : ℝ≥0) : contourNormVal K c X ≤ (t : ℝ≥0∞) ↔ t ∈ contourZeroSet c X := by
  rw [contourNormVal_eq_val_zero_left, contourValuation_le_coe_iff, contourLiftSet_zero_left]
theorem contourZeroSet_eq_empty_iff (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourZeroSet c X = ∅ ↔ contourNormVal K c X = ⊤ := by
  rw [← contourLiftSet_zero_left, contourNormVal_eq_val_zero_left, contourLiftSet_eq_empty_iff]
theorem contourZeroSet_eq_Ici_of_nonempty (c : Contour ℓ) (X : TameFunctor K ℓ)
    (hne : (contourZeroSet c X).Nonempty) :
    contourZeroSet c X = Set.Ici (contourNormVal K c X).toNNReal := by
  rw [← contourLiftSet_zero_left] at hne ⊢
  rw [contourNormVal_eq_val_zero_left]; exact contourLiftSet_eq_Ici_of_nonempty c _ hne
private lemma app_comp_eq {A B C : TameFunctor K ℓ} {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ C}
    (h : p ≫ q = r) (u : ParamPoset ℓ) (x : A.obj.obj u) :
    Rep.appMap q.hom u (Rep.appMap p.hom u x) = Rep.appMap r.hom u x :=
  congrArg (fun k ↦ Rep.appMap k.hom u x) h
private lemma app_comp_eq₂ {A B C D : TameFunctor K ℓ} {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ D}
    {s : D ⟶ C} (h : p ≫ q = r ≫ s) (u : ParamPoset ℓ) (x : A.obj.obj u) :
    Rep.appMap q.hom u (Rep.appMap p.hom u x) = Rep.appMap s.hom u (Rep.appMap r.hom u x) :=
  congrArg (fun k ↦ Rep.appMap k.hom u x) h
private lemma comp_apply_eq {V W U : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [AddCommGroup U] [Module K U] {a : W →ₗ[K] U} {b : V →ₗ[K] W} {d : V →ₗ[K] U}
    (h : a.comp b = d) (x : V) : a (b x) = d x := LinearMap.congr_fun h x
private lemma app_biprod_inl_fst {A B : TameFunctor K ℓ} (u : ParamPoset ℓ) (x : A.obj.obj u) :
    Rep.appMap (biprod.fst : A ⊞ B ⟶ A).hom u
      (Rep.appMap (biprod.inl : A ⟶ A ⊞ B).hom u x) = x := by
  have h := congrArg (fun k : A ⟶ A ↦ Rep.appMap k.hom u x) (biprod.inl_fst (X := A) (Y := B))
  change Rep.appMap ((biprod.inl : A ⟶ A ⊞ B).hom ≫ (biprod.fst : A ⊞ B ⟶ A).hom) u x =
    Rep.appMap (𝟙 A.obj) u x at h
  simpa only [Rep.appMap_comp_apply, Rep.appMap_id, LinearMap.id_apply] using h
private lemma app_biprod_inr_snd {A B : TameFunctor K ℓ} (u : ParamPoset ℓ) (x : B.obj.obj u) :
    Rep.appMap (biprod.snd : A ⊞ B ⟶ B).hom u
      (Rep.appMap (biprod.inr : B ⟶ A ⊞ B).hom u x) = x := by
  have h := congrArg (fun k : B ⟶ B ↦ Rep.appMap k.hom u x) (biprod.inr_snd (X := A) (Y := B))
  change Rep.appMap ((biprod.inr : B ⟶ A ⊞ B).hom ≫ (biprod.snd : A ⊞ B ⟶ B).hom) u x =
    Rep.appMap (𝟙 B.obj) u x at h
  simpa only [Rep.appMap_comp_apply, Rep.appMap_id, LinearMap.id_apply] using h
private lemma app_biprod_total {A B : TameFunctor K ℓ} (u : ParamPoset ℓ)
    (x : (A ⊞ B).obj.obj u) :
    Rep.appMap (biprod.inl : A ⟶ A ⊞ B).hom u (Rep.appMap (biprod.fst : A ⊞ B ⟶ A).hom u x) +
      Rep.appMap (biprod.inr : B ⟶ A ⊞ B).hom u (Rep.appMap (biprod.snd : A ⊞ B ⟶ B).hom u x) =
      x := by
  have h := congrArg (fun k : A ⊞ B ⟶ A ⊞ B ↦ Rep.appMap k.hom u x)
    (biprod.total (X := A) (Y := B))
  change Rep.appMap ((biprod.fst : A ⊞ B ⟶ A).hom ≫ (biprod.inl : A ⟶ A ⊞ B).hom +
    (biprod.snd : A ⊞ B ⟶ B).hom ≫ (biprod.inr : B ⟶ A ⊞ B).hom) u x =
    Rep.appMap (𝟙 (A ⊞ B).obj) u x at h
  simpa only [Rep.appMap_add, LinearMap.add_apply, Rep.appMap_comp_apply, Rep.appMap_id,
    LinearMap.id_apply] using h
/-- Lift set of a direct sum `f ⊕ g` equals `c_f ∩ c_g`. -/
@[simp] theorem contourLiftSet_biprod_map (c : Contour ℓ) {X₀ X₁ Y₀ Y₁ : TameFunctor K ℓ}
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    contourLiftSet c (biprod.map f g) = contourLiftSet c f ∩ contourLiftSet c g := by
  ext t; constructor
  · intro ht; refine ⟨fun v w hw ↦ ?_, fun v w hw ↦ ?_⟩
    · obtain ⟨l, hl₁, hl₂⟩ := ht v w hw
      refine ⟨(Rep.appMap (biprod.fst : X₀ ⊞ Y₀ ⟶ X₀).hom w).comp
        (l.comp (Rep.appMap (biprod.inl : X₁ ⟶ X₁ ⊞ Y₁).hom v)), ?_, ?_⟩ <;> ext x <;>
        simp only [LinearMap.comp_apply]
      · rw [app_comp_eq₂ (biprod.inl_map f g).symm, comp_apply_eq hl₁, Rep.appMap_evalMap,
          app_biprod_inl_fst]
      · rw [app_comp_eq₂ (biprod.map_fst f g).symm, comp_apply_eq hl₂, Rep.appMap_evalMap,
          app_biprod_inl_fst]
    · obtain ⟨l, hl₁, hl₂⟩ := ht v w hw
      refine ⟨(Rep.appMap (biprod.snd : X₀ ⊞ Y₀ ⟶ Y₀).hom w).comp
        (l.comp (Rep.appMap (biprod.inr : Y₁ ⟶ X₁ ⊞ Y₁).hom v)), ?_, ?_⟩ <;> ext x <;>
        simp only [LinearMap.comp_apply]
      · rw [app_comp_eq₂ (biprod.inr_map f g).symm, comp_apply_eq hl₁, Rep.appMap_evalMap,
          app_biprod_inr_snd]
      · rw [app_comp_eq₂ (biprod.map_snd f g).symm, comp_apply_eq hl₂, Rep.appMap_evalMap,
          app_biprod_inr_snd]
  · rintro ⟨htf, htg⟩ v w hw
    obtain ⟨lf, hlf₁, hlf₂⟩ := htf v w hw; obtain ⟨lg, hlg₁, hlg₂⟩ := htg v w hw
    refine ⟨(Rep.appMap (biprod.inl : X₀ ⟶ X₀ ⊞ Y₀).hom w).comp
        (lf.comp (Rep.appMap (biprod.fst : X₁ ⊞ Y₁ ⟶ X₁).hom v)) +
      (Rep.appMap (biprod.inr : Y₀ ⟶ X₀ ⊞ Y₀).hom w).comp
        (lg.comp (Rep.appMap (biprod.snd : X₁ ⊞ Y₁ ⟶ Y₁).hom v)), ?_, ?_⟩
    · ext x; simp only [LinearMap.add_apply, LinearMap.comp_apply]
      rw [app_comp_eq₂ (biprod.map_fst f g), comp_apply_eq hlf₁, ← Rep.appMap_evalMap,
        app_comp_eq₂ (biprod.map_snd f g), comp_apply_eq hlg₁, ← Rep.appMap_evalMap,
        app_biprod_total]
    · ext x; simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [app_comp_eq₂ (biprod.inl_map f g), comp_apply_eq hlf₂, ← Rep.appMap_evalMap,
        app_comp_eq₂ (biprod.inr_map f g), comp_apply_eq hlg₂, ← Rep.appMap_evalMap,
        app_biprod_total]
/-- `c_{X ⊞ Y} = c_X ∩ c_Y` for all tame functors `X` and `Y`. -/
@[simp] theorem contourZeroSet_biprod (c : Contour ℓ) (X Y : TameFunctor K ℓ) :
    contourZeroSet c (X ⊞ Y) = contourZeroSet c X ∩ contourZeroSet c Y := by
  ext t; refine ⟨fun ht ↦ ⟨fun v w hw ↦ ?_, fun v w hw ↦ ?_⟩, fun ⟨htX, htY⟩ v w hw ↦ ?_⟩
  · have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
    ext x; rw [LinearMap.zero_apply, ← app_biprod_inl_fst (B := Y) w (Rep.evalMap X.obj hvw x),
      Rep.appMap_evalMap, ht v w hw, LinearMap.zero_apply, map_zero]
  · have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
    ext x; rw [LinearMap.zero_apply, ← app_biprod_inr_snd (A := X) w (Rep.evalMap Y.obj hvw x),
      Rep.appMap_evalMap, ht v w hw, LinearMap.zero_apply, map_zero]
  · have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
    ext x; rw [LinearMap.zero_apply, ← app_biprod_total w (Rep.evalMap (X ⊞ Y).obj hvw x),
      Rep.appMap_evalMap (biprod.fst : X ⊞ Y ⟶ X).hom,
      Rep.appMap_evalMap (biprod.snd : X ⊞ Y ⟶ Y).hom, htX v w hw, htY v w hw,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, add_zero]
/-- `N_*(X ⊞ Y) = max (N_* X) (N_* Y)` for all tame functors `X` and `Y`. -/
@[simp] theorem contourNormVal_biprod (c : Contour ℓ) (X Y : TameFunctor K ℓ) :
    contourNormVal K c (X ⊞ Y) = max (contourNormVal K c X) (contourNormVal K c Y) :=
  ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ by
    rw [contourNormVal_le_coe_iff, contourZeroSet_biprod, Set.mem_inter_iff, max_le_iff,
      contourNormVal_le_coe_iff, contourNormVal_le_coe_iff]
/-- Pointwise evaluation functor `TameFunctor K ℓ ⥤ FGModuleCat.{u} K` at `v`. -/
def tameEval (v : ParamPoset ℓ) : TameFunctor K ℓ ⥤ FGModuleCat.{u} K :=
  (isTame K ℓ).ι ⋙ (evaluation (ParamPoset ℓ) (FGModuleCat.{u} K)).obj v
instance instPreservesFiniteLimitsTameEval (v : ParamPoset ℓ) :
    PreservesFiniteLimits (tameEval (K := K) v) := comp_preservesFiniteLimits _ _
instance instPreservesFiniteColimitsTameEval (v : ParamPoset ℓ) :
    PreservesFiniteColimits (tameEval (K := K) v) := comp_preservesFiniteColimits _ _
/-- For a monomorphism `f : X ⟶ Y`, `c_f = c_{cokernel f}`. -/
theorem contourLiftSet_eq_contourZeroSet_cokernel_of_mono (c : Contour ℓ) {X Y : TameFunctor K ℓ}
    (f : X ⟶ Y) [Mono f] : contourLiftSet c f = contourZeroSet c (cokernel f) := by
  let π : Y ⟶ cokernel f := cokernel.π f
  have hkT := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f)
  ext t; refine ⟨fun ht v w hw ↦ ?_, fun ht v w hw ↦ ?_⟩
  · obtain ⟨l, _, hl₂⟩ := ht v w hw
    ext z; obtain ⟨y, rfl⟩ := (TameFunctor.epi_iff π).mp inferInstance v z
    rw [LinearMap.zero_apply, ← Rep.appMap_evalMap, ← comp_apply_eq hl₂ y,
      app_comp_eq (cokernel.condition f)]; rfl
  · have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
    let E_w := tameEval (K := K) w; have hk_w := isLimitForkMapOfIsLimit' E_w _ hkT
    let yvw : Y.obj.obj v ⟶ Y.obj.obj w := Y.obj.map (ParamPoset.homOfLE hvw)
    have hzero : yvw ≫ π.hom.app w = 0 := FGModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
      change Rep.appMap π.hom w (Rep.evalMap Y.obj hvw y) = 0
      rw [Rep.appMap_evalMap, ht v w hw, LinearMap.zero_apply]
    let L : Y.obj.obj v ⟶ X.obj.obj w := hk_w.lift (KernelFork.ofι yvw hzero)
    have hL₂ : L ≫ f.hom.app w = yvw := hk_w.fac (KernelFork.ofι yvw hzero) .zero
    have hL₁ : f.hom.app v ≫ L = X.obj.map (ParamPoset.homOfLE hvw) := by
      have : Mono (f.hom.app w) := inferInstanceAs (Mono (E_w.map f))
      refine (cancel_mono (f.hom.app w)).mp ?_
      rw [Category.assoc, hL₂]; exact (f.hom.naturality (ParamPoset.homOfLE hvw)).symm
    exact ⟨L.hom.hom, congrArg (·.hom.hom) hL₁, congrArg (·.hom.hom) hL₂⟩
/-- For a monomorphism `f : X ⟶ Y`, `ω_*(f) = N_*(cokernel f)`. -/
theorem contourValuation_eq_contourNormVal_cokernel_of_mono (c : Contour ℓ) {X Y : TameFunctor K ℓ}
    (f : X ⟶ Y) [Mono f] : contourValuation K c f = contourNormVal K c (cokernel f) := by
  rw [contourValuation_def, contourNormVal_def, contourLiftSet_eq_contourZeroSet_cokernel_of_mono]
/-- For an epimorphism `f : X ⟶ Y`, `c_f = c_{kernel f}`. -/
theorem contourLiftSet_eq_contourZeroSet_kernel_of_epi (c : Contour ℓ) {X Y : TameFunctor K ℓ}
    (f : X ⟶ Y) [Epi f] : contourLiftSet c f = contourZeroSet c (kernel f) := by
  let ι : kernel f ⟶ X := kernel.ι f
  have hcT := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f)
  ext t; refine ⟨fun ht v w hw ↦ ?_, fun ht v w hw ↦ ?_⟩
  · obtain ⟨l, hl₁, _⟩ := ht v w hw; ext z; apply (TameFunctor.mono_iff ι).mp inferInstance w
    rw [LinearMap.zero_apply, map_zero, Rep.appMap_evalMap, ← comp_apply_eq hl₁,
      app_comp_eq (kernel.condition f)]; exact map_zero l
  · have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
    let E_v := tameEval (K := K) v; have hc_v := isColimitCoforkMapOfIsColimit' E_v _ hcT
    let xvw : X.obj.obj v ⟶ X.obj.obj w := X.obj.map (ParamPoset.homOfLE hvw)
    have hzero : ι.hom.app v ≫ xvw = 0 := FGModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      change Rep.evalMap X.obj hvw (Rep.appMap ι.hom v z) = 0
      rw [← Rep.appMap_evalMap, ht v w hw, LinearMap.zero_apply, map_zero]
    let L : Y.obj.obj v ⟶ X.obj.obj w := hc_v.desc (CokernelCofork.ofπ xvw hzero)
    have hL₁ : f.hom.app v ≫ L = xvw := hc_v.fac (CokernelCofork.ofπ xvw hzero) .one
    have : Epi (f.hom.app v) := inferInstanceAs (Epi (E_v.map f))
    have hL₂ : L ≫ f.hom.app w = Y.obj.map (ParamPoset.homOfLE hvw) := (cancel_epi _).mp
      ((Category.assoc _ _ _).symm.trans (by rw [hL₁]; exact f.hom.naturality _))
    exact ⟨L.hom.hom, congrArg (·.hom.hom) hL₁, congrArg (·.hom.hom) hL₂⟩
/-- For an epimorphism `f : X ⟶ Y`, `ω_*(f) = N_*(kernel f)`. -/
theorem contourValuation_eq_contourNormVal_kernel_of_epi (c : Contour ℓ)
    {X Y : TameFunctor K ℓ} (f : X ⟶ Y) [Epi f] :
    contourValuation K c f = contourNormVal K c (kernel f) := by
  rw [contourValuation_def, contourNormVal_def, contourLiftSet_eq_contourZeroSet_kernel_of_epi]
/-- `ω_*(f ⊕ g) = max (ω_* f) (ω_* g)`. -/
theorem contourValuation_biprod_map (c : Contour ℓ) {X₀ X₁ Y₀ Y₁ : TameFunctor K ℓ}
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) : contourValuation K c (biprod.map f g) =
      max (contourValuation K c f) (contourValuation K c g) :=
  ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ by
    rw [contourValuation_le_coe_iff, contourLiftSet_biprod_map, Set.mem_inter_iff, max_le_iff,
      contourValuation_le_coe_iff, contourValuation_le_coe_iff]
theorem isBiprodMonoLeMax_contourValuation (c : Contour ℓ) :
    (contourValuation K c).IsBiprodMonoLeMax :=
  fun f g _ _ ↦ (contourValuation_biprod_map c f g).le
end ZeroSetProps
end ZeroSetsAndMonoEpi

section Prop73
variable {K : Type u} [Field K] {ℓ : ℕ}
private lemma cokernel_tameFreeOneIncl_evalMap_eq_zero_iff {a b : ExtParamPoset ℓ} (hab : a ≤ b)
    {v v' : ParamPoset ℓ} (hvv' : v ≤ v') :
    Rep.evalMap (cokernel (tameFreeOneIncl K ℓ hab)).obj hvv' = 0 ↔
      ¬ a ≤ (v : ExtParamPoset ℓ) ∨ b ≤ (v' : ExtParamPoset ℓ) := by
  let inc := tameFreeOneIncl K ℓ hab; let π := cokernel.π inc
  have hsurj := (TameFunctor.epi_iff π).mp inferInstance v
  have hk_v' := isLimitForkMapOfIsLimit' (tameEval (K := K) v') _
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel inc))
  constructor
  · intro h0; by_cases hav : a ≤ (v : ExtParamPoset ℓ)
    · right; by_contra hbv'
      have hcomp0 : (tameFreeOne K ℓ a).obj.map (ParamPoset.homOfLE hvv') ≫ π.hom.app v' = 0 :=
        FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
          change Rep.appMap π.hom v' (Rep.evalMap (tameFreeOne K ℓ a).obj hvv' x) = 0
          rw [Rep.appMap_evalMap, h0, LinearMap.zero_apply]
      let L : (tameFreeOne K ℓ a).obj.obj v ⟶ (tameFreeOne K ℓ b).obj.obj v' :=
        hk_v'.lift (KernelFork.ofι _ hcomp0)
      have hL : L ≫ inc.hom.app v' = (tameFreeOne K ℓ a).obj.map (ParamPoset.homOfLE hvv') :=
        hk_v'.fac (KernelFork.ofι _ hcomp0) .zero
      have : Subsingleton ((tameFreeOne K ℓ b).obj.obj v') :=
        subsingleton_freeOne_obj_of_not_le K ℓ (v := b) (x := v') hbv'
      have hL0 : L = 0 := FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _
      rw [hL0, zero_comp] at hL
      let x₀ : (freeOne K ℓ a).obj v := (freeOneObjLinearEquiv K ℓ hav).symm (1 : K)
      have hx₂ : Rep.evalMap (freeOne K ℓ a) hvv' x₀ = 0 :=
        congrArg (fun g : (freeOne K ℓ a).obj v ⟶ (freeOne K ℓ a).obj v' ↦ g.hom.hom x₀) hL.symm
      have heq := LinearMap.congr_fun (freeOne_evalMap_of_le K ℓ hvv' hav) x₀
      rw [LinearMap.comp_apply, hx₂, map_zero] at heq
      exact one_ne_zero (by simpa [x₀] using heq.symm : (1 : K) = 0)
    · exact Or.inl hav
  · rintro (hav | hbv')
    · have : Subsingleton ((tameFreeOne K ℓ a).obj.obj v) :=
        subsingleton_freeOne_obj_of_not_le K ℓ (v := a) (x := v) hav
      ext z; obtain ⟨y, rfl⟩ := hsurj z
      rw [Subsingleton.elim y 0, map_zero, map_zero, LinearMap.zero_apply]
    · ext z; obtain ⟨y, rfl⟩ := hsurj z; rw [← Rep.appMap_evalMap, LinearMap.zero_apply]
      let hav' : a ≤ (v' : ExtParamPoset ℓ) := hab.trans hbv'
      let y' : (freeOne K ℓ a).obj v := y
      let c₀ : K := freeOneObjLinearEquiv K ℓ hav' (Rep.evalMap (freeOne K ℓ a) hvv' y')
      let z₀ : (tameFreeOne K ℓ b).obj.obj v' := (freeOneObjLinearEquiv K ℓ hbv').symm c₀
      have hy' : Rep.evalMap (tameFreeOne K ℓ a).obj hvv' y = Rep.appMap inc.hom v' z₀ := by
        change Rep.evalMap (freeOne K ℓ a) hvv' y' =
          Rep.appMap (freeOneIncl K ℓ hab) v' ((freeOneObjLinearEquiv K ℓ hbv').symm c₀)
        rw [freeOneIncl_app_symm]; exact ((freeOneObjLinearEquiv K ℓ hav').symm_apply_apply _).symm
      rw [hy', app_comp_eq (cokernel.condition inc)]; rfl
/-- For `a ≤ b` in `[0, ∞)^ℓ_∞`, `c_{cokernel(K(b, -) ↪ K(a, -))} = {t | b ≤ c a t}`. -/
theorem contourZeroSet_cokernel_tameFreeOneIncl (c : Contour ℓ) {a b : ExtParamPoset ℓ}
    (hab : a ≤ b) :
    contourZeroSet c (cokernel (tameFreeOneIncl K ℓ hab)) = {t : ℝ≥0 | b ≤ c a t} := by
  ext t; simp only [Set.mem_ofPred_eq]; constructor
  · intro ht; rcases eq_or_ne (c a t) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · have ha_lt : a < ⊤ := lt_of_le_of_lt (c.le_act_apply a t) (WithTop.lt_top_iff_ne_top.mpr hne)
      obtain ⟨a₀, rfl⟩ := WithTop.ne_top_iff_exists.mp ha_lt.ne
      obtain ⟨v', hv'⟩ := WithTop.ne_top_iff_exists.mp hne
      rcases (cokernel_tameFreeOneIncl_evalMap_eq_zero_iff hab
        (WithTop.coe_le_coe.mp ((c.le_act_apply (a₀ : ExtParamPoset ℓ) t).trans_eq hv'.symm))).mp
        (ht a₀ v' hv'.symm) with hnot | hle
      · exact False.elim (hnot le_rfl)
      · rwa [← hv']
  · intro hbt v v' hv'; rw [cokernel_tameFreeOneIncl_evalMap_eq_zero_iff]
    exact if hav : a ≤ (v : ExtParamPoset ℓ) then
      Or.inr (hv' ▸ hbt.trans (c.mono_left hav t))
    else Or.inl hav
/-- `N_*(cokernel(K(b, -) ↪ K(a, -))) = δ(a, b)` for `a ≤ b` in `[0, ∞)^ℓ_∞`. -/
theorem contourNormVal_cokernel_tameFreeOneIncl (c : Contour ℓ) {a b : ExtParamPoset ℓ}
    (hab : a ≤ b) :
    contourNormVal K c (cokernel (tameFreeOneIncl K ℓ hab)) = c.stepFunction a b :=
  ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ by
    rw [contourNormVal_le_coe_iff, contourZeroSet_cokernel_tameFreeOneIncl,
      Contour.stepFunction_le_coe_iff]; rfl
/-- Step function recovery: `δ(u, w) = ω_*(K(u ⊔ w, -) ↪ K(u, -))` for all `u, w ∈ [0, ∞)^ℓ_∞`. -/
theorem stepFunction_eq_contourValuation_incl (c : Contour ℓ) (u w : ExtParamPoset ℓ) :
    c.stepFunction u w =
      contourValuation K c (tameFreeOneIncl K ℓ (le_sup_left : u ≤ u ⊔ w)) := by
  rw [contourValuation_eq_contourNormVal_cokernel_of_mono, contourNormVal_cokernel_tameFreeOneIncl]
  exact Contour.stepFunction_eq_of_threshold_eq fun t ↦
    ⟨fun hw ↦ sup_le (c.le_act_apply u t) hw, fun hsup ↦ le_sup_right.trans hsup⟩
/-- For every `u ∈ [0, ∞)^ℓ_∞`, `c_{K(u, -)} = {t ∈ [0, ∞) | c u t = ⊤}`. -/
@[simp] theorem contourZeroSet_tameFreeOne (c : Contour ℓ) (u : ExtParamPoset ℓ) :
    contourZeroSet c (tameFreeOne K ℓ u) = {t : ℝ≥0 | c u t = ⊤} := by
  ext t; constructor
  · intro ht; by_contra hne
    have hu_lt : u < ⊤ := lt_of_le_of_lt (c.le_act_apply u t) (WithTop.lt_top_iff_ne_top.mpr hne)
    obtain ⟨u₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hu_lt.ne
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hne
    have h0 : Rep.evalMap (freeOne K ℓ ↑u₀)
        (WithTop.coe_le_coe.mp ((c.le_act_apply (u₀ : ExtParamPoset ℓ) t).trans_eq hw.symm))
        (freeOneGen K ℓ u₀) = 0 := LinearMap.congr_fun (ht u₀ w hw.symm) (freeOneGen K ℓ u₀)
    have h10 := congrArg (freeOneObjLinearEquiv K ℓ
      (WithTop.coe_le_coe.mpr
        (WithTop.coe_le_coe.mp ((c.le_act_apply (u₀ : ExtParamPoset ℓ) t).trans_eq hw.symm)))) h0
    exact one_ne_zero (α := K) (by simpa using h10.symm)
  · intro (htop : c u t = ⊤) v w hw
    have hnot : ¬ u ≤ (v : ExtParamPoset ℓ) := fun huv ↦
      WithTop.not_top_le_coe w (htop ▸ hw ▸ c.mono_left huv t)
    have : Subsingleton ((tameFreeOne K ℓ u).obj.obj v) :=
      subsingleton_freeOne_obj_of_not_le K ℓ (v := u) (x := v) hnot
    ext x; rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
end Prop73

section ContourShift
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- Pushed parameter-element pair `(w, X(v_i ≤ w)(x_i))` at scale `t` (`(0, 0)` when `= ⊤`). -/
def pushedPair {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) (v : ParamTuple ℓ n)
    (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) (i : Fin n) : Σ u : ParamPoset ℓ, X.obj.obj u :=
  by classical exact
    if h : (c (v i : ExtParamPoset ℓ) t = ⊤) then ⟨0, 0⟩
    else
      let w := (WithTop.ne_top_iff_exists.mp h).choose
      have hw : c (v i : ExtParamPoset ℓ) t = ↑w :=
        (WithTop.ne_top_iff_exists.mp h).choose_spec.symm
      ⟨w, Rep.evalMap X.obj
        (WithTop.coe_le_coe.mp ((c.le_act_apply (v i : ExtParamPoset ℓ) t).trans_eq hw)) (x i)⟩
/-- Pushed parameter tuple `i ↦ (pushedPair c X v x t i).1`. -/
def pushedParam {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) (v : ParamTuple ℓ n)
    (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) : ParamTuple ℓ n := fun i ↦ (pushedPair c X v x t i).1
/-- Pushed generator family `i ↦ (pushedPair c X v x t i).2`. -/
def pushedElem {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) (v : ParamTuple ℓ n)
    (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) (i : Fin n) : X.obj.obj (pushedParam c X v x t i) :=
  (pushedPair c X v x t i).2
private lemma pushedPair_of_top {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ)
    (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) (i : Fin n)
    (htop : c (v i : ExtParamPoset ℓ) t = ⊤) : pushedPair c X v x t i = ⟨0, 0⟩ := by
  simp only [pushedPair, htop, ↓reduceDIte]
private lemma pushedPair_of_coe {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ)
    (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) (i : Fin n) (w : ParamPoset ℓ)
    (hw : c (v i : ExtParamPoset ℓ) t = (w : ExtParamPoset ℓ)) :
    pushedPair c X v x t i = ⟨w, Rep.evalMap X.obj
      (WithTop.coe_le_coe.mp ((c.le_act_apply (v i : ExtParamPoset ℓ) t).trans_eq hw)) (x i)⟩ := by
  have hne : c (v i : ExtParamPoset ℓ) t ≠ ⊤ := hw ▸ WithTop.coe_ne_top
  simp only [pushedPair, hne, ↓reduceDIte]
  obtain rfl : (WithTop.ne_top_iff_exists.mp hne).choose = w :=
    WithTop.coe_inj.mp ((WithTop.ne_top_iff_exists.mp hne).choose_spec.trans hw)
  rfl
/-- Subfunctor of `X` generated by `{X(v_i ≤ v_i * t)(x_i) | c ↑(v_i) t < ⊤}`. -/
abbrev contourShiftOfGen {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) (v : ParamTuple ℓ n)
    (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) : TameFunctor K ℓ :=
  TameFunctor.subfunctorOfGenerators X (pushedParam c X v x t) (pushedElem c X v x t)
/-- Canonical monomorphism `contourShiftOfGen c X v x t ⟶ X`. -/
abbrev contourShiftOfGenIncl {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ) (v : ParamTuple ℓ n)
    (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) : contourShiftOfGen c X v x t ⟶ X :=
  TameFunctor.subfunctorOfGeneratorsι X (pushedParam c X v x t) (pushedElem c X v x t)
lemma contourShiftOfGenIncl_factors {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ)
    (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0) {B : TameFunctor K ℓ}
    (g : B ⟶ X) [Mono g] (hg : contourValuation K c g ≤ (t : ℝ≥0∞)) :
    ∃ f : contourShiftOfGen c X v x t ⟶ B, f ≫ g = contourShiftOfGenIncl c X v x t := by
  rw [TameFunctor.subfunctorOfGenerators_factors_iff]
  have hlift := (contourValuation_le_coe_iff c g t).mp hg; intro i
  change (fun p : Σ u, X.obj.obj u ↦ p.2 ∈ LinearMap.range (Rep.appMap g.hom p.1))
    (pushedPair c X v x t i)
  rcases eq_or_ne (c (v i : ExtParamPoset ℓ) t) ⊤ with htop | hne
  · rw [pushedPair_of_top c X v x t i htop]; exact Submodule.zero_mem _
  · obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [pushedPair_of_coe c X v x t i w hw.symm]
    obtain ⟨l, _, hl₂⟩ := hlift (v i) w hw.symm; exact ⟨l (x i), LinearMap.congr_fun hl₂ (x i)⟩
/-- For any generating sequence `(x_i ∈ X(v_i))_{i < n}` of `X`, `contourShiftOfGenIncl` is
`t`-minimal with respect to `contourValuation K c`. -/
theorem isTMinimal_contourShiftOfGenIncl {n : ℕ} (c : Contour ℓ) (X : TameFunctor K ℓ)
    (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)) (hgen : Generates X.obj v x) (t : ℝ≥0) :
    (contourValuation K c).IsTMinimal t (contourShiftOfGenIncl c X v x t) := by
  have hmono_ι : Mono (contourShiftOfGenIncl c X v x t) :=
    inferInstanceAs (Mono (Abelian.image.ι _))
  have hval : contourValuation K c (contourShiftOfGenIncl c X v x t) ≤ (t : ℝ≥0∞) := by
    rw [contourValuation_eq_contourNormVal_cokernel_of_mono, contourNormVal_le_coe_iff]
    intro u u' hu'
    have huu' : u ≤ u' :=
      WithTop.coe_le_coe.mp ((c.le_act_apply (u : ExtParamPoset ℓ) t).trans_eq hu')
    let π := cokernel.π (contourShiftOfGenIncl c X v x t)
    ext q; obtain ⟨z, rfl⟩ := (TameFunctor.epi_iff π).mp inferInstance u q
    rw [← Rep.appMap_evalMap, LinearMap.zero_apply]
    refine Submodule.span_induction
      (p := fun y _ ↦ Rep.appMap π.hom u' (Rep.evalMap X.obj huu' y) = 0) ?_
      (by rw [map_zero, map_zero])
      (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, map_smul, ha, smul_zero])
      ((generates_iff_forall_mem_span X.obj v x).mp hgen u Submodule.mem_top)
    rintro _ ⟨i, hvi, rfl⟩
    have hlt : c (v i : ExtParamPoset ℓ) t < ⊤ :=
      lt_of_le_of_lt (c.mono_left (WithTop.coe_le_coe.mpr hvi) t) (hu' ▸ WithTop.coe_lt_top u')
    obtain ⟨wi, hwi⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    have hwi_le : wi ≤ u' :=
      WithTop.coe_le_coe.mp (hwi ▸ hu' ▸ c.mono_left (WithTop.coe_le_coe.mpr hvi) t)
    obtain ⟨hpu', heval_eq⟩ : (fun p : Σ w, X.obj.obj w ↦ ∃ h : p.1 ≤ u',
        Rep.evalMap X.obj h p.2 = Rep.evalMap X.obj huu' (Rep.evalMap X.obj hvi (x i)))
        (pushedPair c X v x t i) := by
      rw [pushedPair_of_coe c X v x t i wi hwi.symm]; exact ⟨hwi_le, by simp⟩
    obtain ⟨s, hs⟩ : Rep.evalMap X.obj huu' (Rep.evalMap X.obj hvi (x i)) ∈
        LinearMap.range (Rep.appMap (contourShiftOfGenIncl c X v x t).hom u') := by
      rw [← heval_eq, TameFunctor.range_subfunctorOfGeneratorsι]
      exact Submodule.subset_span ⟨i, hpu', rfl⟩
    rw [← hs, app_comp_eq (cokernel.condition _)]; rfl
  refine ⟨hmono_ι, hval, fun {B} g h hgMono hgVal hfac ↦ ?_⟩
  have := hgMono; obtain ⟨f, hf⟩ := contourShiftOfGenIncl_factors c X v x t g hgVal
  exact ⟨f, (cancel_mono g).mp (by rw [Category.assoc, hf, hfac, Category.id_comp]),
    (cancel_mono (contourShiftOfGenIncl c X v x t)).mp
      (by rw [Category.assoc, hfac, hf, Category.id_comp])⟩
lemma exists_minGen (X : TameFunctor K ℓ) :
    ∃ (v : ParamTuple ℓ (totalBetti0 X)) (x : ∀ i, X.obj.obj (v i)), Generates X.obj v x := by
  obtain ⟨_, p, hp, _, _, ⟨eX⟩⟩ := exists_minimal_cone_cokernel X
  let q : tameFreeTuple K ℓ p.2 ⟶ X := cokernel.π (tameFreeTupleHomOfCone K ℓ hp) ≫ eX.hom
  have hq : Epi (q.hom : freeTuple K ℓ p.2 ⟶ X.obj) :=
    (Rep.epi_iff _).mpr ((TameFunctor.epi_iff q).mp (epi_comp _ _))
  let x : ∀ i, X.obj.obj (p.2 i) := fun i ↦ yonedaLinearEquiv K ℓ (p.2 i) X.obj
    (biproduct.ι (fun j : Fin (totalBetti0 X) ↦ freeOne K ℓ ↑(p.2 j)) i ≫ q.hom)
  have hdesc : generatorDesc X.obj p.2 x = q.hom := biproduct.hom_ext' _ _ fun i ↦
    (biproduct.ι_desc _ i).trans ((yonedaLinearEquiv K ℓ (p.2 i) X.obj).symm_apply_apply _)
  exact ⟨p.2, x, (generates_def X.obj p.2 x).mpr (hdesc ▸ hq)⟩
/-- Minimal generator parameter tuple of length `totalBetti0 X` for `X`. -/
def minGenParam (X : TameFunctor K ℓ) : ParamTuple ℓ (totalBetti0 X) := (exists_minGen X).choose
/-- Chosen minimal generating elements of `X` at `minGenParam X`. -/
def minGenElem (X : TameFunctor K ℓ) : ∀ i, X.obj.obj (minGenParam X i) :=
  (exists_minGen X).choose_spec.choose
lemma generates_minGen (X : TameFunctor K ℓ) : Generates X.obj (minGenParam X) (minGenElem X) :=
  (exists_minGen X).choose_spec.choose_spec
/-- Canonical `t`-shift subfunctor `X[t]` of `X` with respect to `contourValuation K c`. -/
def contourShift (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) : TameFunctor K ℓ :=
  contourShiftOfGen c X (minGenParam X) (minGenElem X) t
/-- Canonical `t`-minimal monomorphism `contourShift c X t ⟶ X`. -/
def contourShiftIncl (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) : contourShift c X t ⟶ X :=
  contourShiftOfGenIncl c X (minGenParam X) (minGenElem X) t
instance instMonoContourShiftIncl (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) :
    Mono (contourShiftIncl c X t) := inferInstanceAs (Mono (Abelian.image.ι _))
/-- `contourShiftIncl c X t` is `t`-minimal with respect to `contourValuation K c`. -/
theorem isTMinimal_contourShiftIncl (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) :
    (contourValuation K c).IsTMinimal t (contourShiftIncl c X t) :=
  isTMinimal_contourShiftOfGenIncl c X (minGenParam X) (minGenElem X) (generates_minGen X) t
/-- `contourShift c X t` has at most `totalBetti0 X` minimal generators. -/
theorem totalBetti0_contourShift_le (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) :
    totalBetti0 (contourShift c X t) ≤ totalBetti0 X :=
  TameFunctor.totalBetti0_subfunctorOfGenerators_le X _ _
private lemma tameFreeOneIncl_factors_aux (c : Contour ℓ) (w z : ExtParamPoset ℓ) (t : ℝ≥0)
    (hz : c w t = z) (hwz : w ≤ z) {B : TameFunctor K ℓ} (g : B ⟶ tameFreeOne K ℓ w) [Mono g]
    (hg : contourValuation K c g ≤ (t : ℝ≥0∞)) :
    ∃ f : tameFreeOne K ℓ z ⟶ B, f ≫ g = tameFreeOneIncl K ℓ hwz := by
  induction z using WithTop.recTopCoe with
  | top => exact ⟨0, isZero_tameFreeOne_top.eq_of_src _ _⟩
  | coe u =>
    obtain ⟨w₀, rfl⟩ := WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt hwz (WithTop.coe_lt_top u)).ne
    have hwu : w₀ ≤ u := WithTop.coe_le_coe.mp hwz
    obtain ⟨l, _, hl₂⟩ := (contourValuation_le_coe_iff c g t).mp hg w₀ u hz
    refine ⟨ObjectProperty.homMk (yonedaHom K ℓ u B.obj (l (freeOneGen K ℓ w₀))),
      InducedCategory.hom_ext ?_⟩
    change yonedaHom K ℓ u B.obj (l (freeOneGen K ℓ w₀)) ≫ g.hom =
      freeOneIncl K ℓ (WithTop.coe_le_coe.mpr hwu)
    rw [yonedaHom_comp]
    have hl_gen : Rep.appMap g.hom u (l (freeOneGen K ℓ w₀)) =
        Rep.evalMap (freeOne K ℓ ↑w₀) hwu (freeOneGen K ℓ w₀) :=
      LinearMap.congr_fun hl₂ (freeOneGen K ℓ w₀)
    have hid : yonedaHom K ℓ w₀ (freeOne K ℓ ↑w₀) (freeOneGen K ℓ w₀) = 𝟙 _ :=
      (yonedaLinearEquiv K ℓ w₀ (freeOne K ℓ ↑w₀)).injective (by simp)
    change yonedaHom K ℓ u (freeOne K ℓ ↑w₀) (Rep.appMap g.hom u (l (freeOneGen K ℓ w₀))) = _
    rw [hl_gen, ← freeOneIncl_comp_yonedaHom, hid, Category.comp_id]
lemma tameFreeOneIncl_factors (c : Contour ℓ) (w : ExtParamPoset ℓ) (t : ℝ≥0)
    {B : TameFunctor K ℓ} (g : B ⟶ tameFreeOne K ℓ w) [Mono g]
    (hg : contourValuation K c g ≤ (t : ℝ≥0∞)) :
    ∃ f : tameFreeOne K ℓ (c w t) ⟶ B, f ≫ g = tameFreeOneIncl K ℓ (c.le_act_apply w t) :=
  tameFreeOneIncl_factors_aux c w (c w t) t rfl (c.le_act_apply w t) g hg
/-- `K(c w t, -) ↪ K(w, -)` is `t`-minimal with respect to `contourValuation K c`. -/
theorem isTMinimal_tameFreeOneIncl (c : Contour ℓ) (w : ExtParamPoset ℓ) (t : ℝ≥0) :
    (contourValuation K c).IsTMinimal t (tameFreeOneIncl K ℓ (c.le_act_apply w t)) := by
  let inc := tameFreeOneIncl K ℓ (c.le_act_apply w t)
  have hval : contourValuation K c inc ≤ (t : ℝ≥0∞) := by
    rw [contourValuation_eq_contourNormVal_cokernel_of_mono,
      contourNormVal_cokernel_tameFreeOneIncl, Contour.stepFunction_le_coe_iff]
  refine ⟨inferInstance, hval, fun {B} g h hgMono hgVal hfac ↦ ?_⟩
  have := hgMono; obtain ⟨f, hf⟩ := tameFreeOneIncl_factors c w t g hgVal
  exact ⟨f, (cancel_mono g).mp (by rw [Category.assoc, hf, hfac, Category.id_comp]),
    (cancel_mono inc).mp (by rw [Category.assoc, hfac, hf, Category.id_comp])⟩
/-- Canonical isomorphism `contourShift c (tameFreeOne K ℓ w) t ≅ tameFreeOne K ℓ (c w t)`. -/
def contourShiftTameFreeOneIso (c : Contour ℓ) (w : ExtParamPoset ℓ) (t : ℝ≥0) :
    contourShift c (tameFreeOne K ℓ w) t ≅ tameFreeOne K ℓ (c w t) :=
  let h₁ := isTMinimal_contourShiftIncl (K := K) c (tameFreeOne K ℓ w) t
  let h₂ := isTMinimal_tameFreeOneIncl (K := K) c w t
  let u := tameFreeOneIncl_factors c w t (contourShiftIncl c (tameFreeOne K ℓ w) t) h₁.val_le
  let v : ∃ f : contourShift c (tameFreeOne K ℓ w) t ⟶ tameFreeOne K ℓ (c w t),
      f ≫ tameFreeOneIncl K ℓ (c.le_act_apply w t) = contourShiftIncl c (tameFreeOne K ℓ w) t :=
    contourShiftOfGenIncl_factors c (tameFreeOne K ℓ w) (minGenParam _) (minGenElem _) t
      (tameFreeOneIncl K ℓ (c.le_act_apply w t)) h₂.val_le
  { hom := v.choose, inv := u.choose
    hom_inv_id := (cancel_mono (contourShiftIncl c (tameFreeOne K ℓ w) t)).mp
      (by rw [Category.assoc, u.choose_spec, v.choose_spec, Category.id_comp])
    inv_hom_id := (cancel_mono (tameFreeOneIncl K ℓ (c.le_act_apply w t))).mp
      (by rw [Category.assoc, v.choose_spec, u.choose_spec, Category.id_comp]) }
@[reassoc (attr := simp)]
theorem contourShiftTameFreeOneIso_hom_comp_incl (c : Contour ℓ) (w : ExtParamPoset ℓ) (t : ℝ≥0) :
    (contourShiftTameFreeOneIso (K := K) c w t).hom ≫ tameFreeOneIncl K ℓ (c.le_act_apply w t) =
      contourShiftIncl c (tameFreeOne K ℓ w) t :=
  (contourShiftOfGenIncl_factors c (tameFreeOne K ℓ w) (minGenParam _) (minGenElem _) t
    (tameFreeOneIncl K ℓ (c.le_act_apply w t))
    (isTMinimal_tameFreeOneIncl c w t).val_le).choose_spec
/-- Four-way equivalence characterizing `N_*(X) ≤ t`. -/
theorem contourNormVal_le_tfae (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) :
    List.TFAE
      [ contourNormVal K c X ≤ (t : ℝ≥0∞), IsZero (contourShift c X t),
        ∃ (n : ℕ) (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)), Generates X.obj v x ∧
          ∀ (i : Fin n) (w : ParamPoset ℓ) (hw : c (v i : ExtParamPoset ℓ) t = ↑w),
            Rep.evalMap X.obj (WithTop.coe_le_coe.mp ((c.le_act_apply _ t).trans_eq hw)) (x i) = 0,
        ∀ (n : ℕ) (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)), Generates X.obj v x →
          ∀ (i : Fin n) (w : ParamPoset ℓ) (hw : c (v i : ExtParamPoset ℓ) t = ↑w),
            Rep.evalMap X.obj (WithTop.coe_le_coe.mp ((c.le_act_apply _ t).trans_eq hw))
              (x i) = 0 ] := by
  tfae_have 1 → 4 := fun hle _ v x _ i w hw ↦
    LinearMap.congr_fun ((contourNormVal_le_coe_iff c X t).mp hle (v i) w hw) (x i)
  tfae_have 4 → 3 := fun hall ↦
    ⟨_, minGenParam X, minGenElem X, generates_minGen X, hall _ _ _ (generates_minGen X)⟩
  tfae_have 3 → 2 := by
    rintro ⟨n, v, x, hgen, hkill⟩
    have hy0 : ∀ i, pushedElem c X v x t i = 0 := fun i ↦ by
      change (fun p : Σ u, X.obj.obj u ↦ p.2 = 0) (pushedPair c X v x t i)
      rcases eq_or_ne (c (v i : ExtParamPoset ℓ) t) ⊤ with htop | hne
      · rw [pushedPair_of_top c X v x t i htop]
      · obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [pushedPair_of_coe c X v x t i w hw.symm]; exact hkill i w hw.symm
    have hmono_ι : Mono (contourShiftOfGenIncl c X v x t) :=
      inferInstanceAs (Mono (Abelian.image.ι _))
    have hZ_gen : IsZero (contourShiftOfGen c X v x t) := by
      rw [TameFunctor.isZero_iff]; intro u
      have hinj := (TameFunctor.mono_iff (contourShiftOfGenIncl c X v x t)).mp hmono_ι u
      have hr0 : LinearMap.range (Rep.appMap (contourShiftOfGenIncl c X v x t).hom u) ≤ ⊥ := by
        rw [TameFunctor.range_subfunctorOfGeneratorsι, Submodule.span_le]
        rintro _ ⟨i, _, rfl⟩; rw [hy0 i, map_zero]; exact Submodule.zero_mem ⊥
      exact ⟨fun a b ↦ hinj <|
        (show Rep.appMap (contourShiftOfGenIncl c X v x t).hom u a = 0 from hr0 ⟨a, rfl⟩).trans
          (show Rep.appMap (contourShiftOfGenIncl c X v x t).hom u b = 0 from hr0 ⟨b, rfl⟩).symm⟩
    obtain ⟨f, hf⟩ := contourShiftOfGenIncl_factors c X (minGenParam X) (minGenElem X) t
      (contourShiftOfGenIncl c X v x t)
      (isTMinimal_contourShiftOfGenIncl c X v x hgen t).val_le
    refine (IsZero.iff_id_eq_zero _).mpr ((cancel_mono (contourShiftIncl c X t)).mp ?_)
    change 𝟙 _ ≫ contourShiftOfGenIncl c X _ _ t = 0 ≫ contourShiftOfGenIncl c X _ _ t
    rw [Category.id_comp, zero_comp, ← hf, hZ_gen.eq_of_tgt f 0, zero_comp]
  tfae_have 2 → 1 := by
    intro hZ; rw [contourNormVal_le_coe_iff]
    have h0 : contourShiftIncl c X t = 0 := hZ.eq_of_src _ _
    have hlift := (contourValuation_le_coe_iff c (contourShiftIncl c X t) t).mp
      (isTMinimal_contourShiftIncl c X t).val_le
    intro u u' hu'; obtain ⟨l, _, hl₂⟩ := hlift u u' hu'
    have happ0 : Rep.appMap (contourShiftIncl c X t).hom u' = 0 := by rw [h0]; rfl
    rw [happ0, LinearMap.zero_comp] at hl₂; exact hl₂.symm
  tfae_finish
end ContourShift

end Papers.arxiv_2608_14915.Persistence
end
