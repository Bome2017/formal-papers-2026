module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2607_16890.EvasiveSubspaces
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Quotient Desarguesian Spreads, Quotient Evasiveness, and Uniform Fiber Pushforward

Formalizes the quotient-spread construction, quotient evasiveness equivalence, and uniform fiber
pushforward from Section 6 (`ProbabiltyAnalysis.tex:58-175`) and Subsection 4.2
(`Decoding.tex:699-704`) of Ermes Franch, Chunlei Li, and Angelica Piccirillo,
*"Decoding Desarguesian spread codes beyond half minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* `quotientMap`, `quotientMapEquivOfDisjoint`, `finrank_quotient_scaledSubspace_toSubmodule`,
  `puncturedDesarguesianSpread`, `quotientDesarguesianSpread`,
  `isPartialSpread_puncturedDesarguesianSpread`, `isPartialSpread_quotientDesarguesianSpread`,
  `isSpread_quotientDesarguesianSpread`, `quotientModSpanEquiv`,
  `mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one`,
  `IsEvasive.mul_finrank_le_quotientDesarguesianSpread`,
  `IsEvasive.finrank_le_div_quotientDesarguesianSpread`, `finrank_map_quotientMap_inf_eq`,
  `isEvasive_puncturedDesarguesianSpread_sup_iff`,
  `finrank_inf_le_of_isEvasive_quotientDesarguesianSpread`,
  `isUniqueNearestNeighbourDecoded_of_isEvasive_quotientDesarguesianSpread`,
  `natCard_disjoint_preimage_quotientMap_eq`, `ncard_disjoint_preimage_quotientMap_eq`,
  `natCard_finrank_eq_and_disjoint_scaledSubspace`, `natCard_disjoint_and_map_quotientMap_div_eq`.

## Source correspondence

* `ProbabiltyAnalysis.tex`: Proposition 4 (`\label{prop: pi is also
  a spread}`, lines 58–82), Proposition 5 (`\label{prop: evasivness still relies pi calB}`,
  lines 84–140), Corollary 3 (`\label{cor: consequences on evasivness of the received space}`,
  lines 141–152), Lemma 3 (`\label{lemma: B random also piB random}`, lines 154–175).
* `Decoding.tex`: Subsection 4.2 (`\label{subsec:filtered ERE}`,
  lines 699–704).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### Quotient Desarguesian spread, quotient evasiveness, and fiber uniformity -/

section QuotientSpread

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The canonical $F$-linear quotient map $\pi_a : E \to E / a K$. -/
def quotientMap (K : IntermediateField F E) (a : E) :
    E →ₗ[F] E ⧸ scaledSubspace F a K.toSubmodule := (scaledSubspace F a K.toSubmodule).mkQ
/-- Definitional expansion of `quotientMap`. -/
lemma quotientMap_def (K : IntermediateField F E) (a : E) :
    quotientMap K a = (scaledSubspace F a K.toSubmodule).mkQ := by rfl
@[simp, grind =] lemma ker_quotientMap (K : IntermediateField F E) (a : E) :
    LinearMap.ker (quotientMap K a) = scaledSubspace F a K.toSubmodule := Submodule.ker_mkQ _
@[simp, grind =] lemma range_quotientMap (K : IntermediateField F E) (a : E) :
    LinearMap.range (quotientMap K a) = ⊤ := Submodule.range_mkQ _
/-- The canonical quotient map $\pi_a : E \to E / a K$ is surjective. -/
lemma quotientMap_surjective (K : IntermediateField F E) (a : E) :
    Function.Surjective (quotientMap K a) := Submodule.mkQ_surjective _
/-- Equality of images under $\pi_a$ holds iff $b' - b \in a K$. -/
lemma quotientMap_eq_iff_sub_mem {K : IntermediateField F E} {a b b' : E} :
    quotientMap K a b = quotientMap K a b' ↔ b' - b ∈ scaledSubspace F a K.toSubmodule := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_quotientMap, ← neg_sub b' b,
    Submodule.neg_mem_iff]

/-- Restriction of $\pi_a$ to $B \le E$ disjoint from $a K$ as an equivalence $B \simeq_F
\pi_a(B)$. -/
noncomputable def quotientMapEquivOfDisjoint {K : IntermediateField F E} {a : E}
    {B : Submodule F E} (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) :
    B ≃ₗ[F] B.map (quotientMap K a) :=
  LinearEquiv.ofInjective ((quotientMap K a).domRestrict B)
    (by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hxB⟩ hxker
      ext; exact Submodule.disjoint_def.mp hdisj x (by simpa [quotientMap_def] using hxker) hxB)
    ≪≫ₗ LinearEquiv.ofEq _ _ (by ext y; simp [LinearMap.domRestrict])
@[simp, grind =] lemma quotientMapEquivOfDisjoint_apply {K : IntermediateField F E} {a : E}
    {B : Submodule F E} (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (b : B) :
    (quotientMapEquivOfDisjoint hdisj b : E ⧸ scaledSubspace F a K.toSubmodule) =
      quotientMap K a b := by rfl
/-- When $a K \cap B = \{0\}$, $\pi_a$ preserves the $F$-dimension of $B$. -/
lemma finrank_map_quotientMap_of_disjoint {K : IntermediateField F E} {a : E}
    {B : Submodule F E} (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) :
    Module.finrank F ↥(B.map (quotientMap K a)) = Module.finrank F B :=
  (quotientMapEquivOfDisjoint hdisj).symm.finrank_eq
/-- For $a \neq 0$, $\dim_F(E / a K) = \dim_F E - \dim_F K$. -/
lemma finrank_quotient_scaledSubspace_toSubmodule [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) :
    Module.finrank F (E ⧸ scaledSubspace F a K.toSubmodule) =
      Module.finrank F E - Module.finrank F K := by
  rw [Submodule.finrank_quotient, finrank_scaledSubspace_toSubmodule ha]

/-- The punctured partial spread $\boldsymbol{\mathcal{D}}_a = \{b K \mid b \in E^\times,
b K \neq a K\}$. -/
def puncturedDesarguesianSpread (K : IntermediateField F E) (a : E) : Set (Submodule F E) :=
  {W | ∃ b : E, b ≠ 0 ∧ scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule ∧
    W = scaledSubspace F b K.toSubmodule}
/-- Definitional expansion of `puncturedDesarguesianSpread`. -/
lemma puncturedDesarguesianSpread_def (K : IntermediateField F E) (a : E) :
    puncturedDesarguesianSpread K a =
      {W | ∃ b : E, b ≠ 0 ∧ scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule ∧
        W = scaledSubspace F b K.toSubmodule} := by rfl
@[simp, grind =] lemma mem_puncturedDesarguesianSpread_iff {K : IntermediateField F E} {a : E}
    {W : Submodule F E} :
    W ∈ puncturedDesarguesianSpread K a ↔
      ∃ b : E, b ≠ 0 ∧ scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule ∧
        W = scaledSubspace F b K.toSubmodule := by rfl
/-- $\boldsymbol{\mathcal{D}}_a$ is a partial spread of dimension $\dim_F K$. -/
theorem isPartialSpread_puncturedDesarguesianSpread (K : IntermediateField F E) (a : E) :
    Projectivization.IsPartialSpread (Module.finrank F K) (puncturedDesarguesianSpread K a) :=
  (isPartialSpread_desarguesianSpread K).mono fun _ ⟨b, hb, _, hW⟩ ↦
    mem_desarguesianSpread_iff.mpr ⟨b, hb, hW⟩

/-- The quotient Desarguesian spread $\pi_a(\boldsymbol{\mathcal{D}}) = \{\pi_a(b K) \mid b \in
E^\times, b K \neq a K\}$ in $E / a K$. -/
def quotientDesarguesianSpread (K : IntermediateField F E) (a : E) :
    Set (Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)) :=
  (Submodule.map (quotientMap K a)) '' puncturedDesarguesianSpread K a
/-- Definitional expansion of `quotientDesarguesianSpread`. -/
lemma quotientDesarguesianSpread_def (K : IntermediateField F E) (a : E) :
    quotientDesarguesianSpread K a =
      (Submodule.map (quotientMap K a)) '' puncturedDesarguesianSpread K a := by rfl
@[simp, grind =] lemma mem_quotientDesarguesianSpread_iff {K : IntermediateField F E} {a : E}
    {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)} :
    W ∈ quotientDesarguesianSpread K a ↔
      ∃ b : E, b ≠ 0 ∧ scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule ∧
        W = (scaledSubspace F b K.toSubmodule).map (quotientMap K a) := by
  rw [quotientDesarguesianSpread_def, Set.mem_image]
  exact ⟨fun ⟨_, ⟨b, hb, hne, hS⟩, hW⟩ ↦ ⟨b, hb, hne, hW.symm.trans (congrArg _ hS)⟩,
    fun ⟨b, hb, hne, hW⟩ ↦ ⟨scaledSubspace F b K.toSubmodule, ⟨b, hb, hne, rfl⟩, hW.symm⟩⟩
/-- Disjointness characterization of membership in `quotientDesarguesianSpread` for $a \neq 0$. -/
lemma mem_quotientDesarguesianSpread_iff_disjoint {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)} :
    W ∈ quotientDesarguesianSpread K a ↔ ∃ b : E, b ≠ 0 ∧
      Disjoint (scaledSubspace F b K.toSubmodule) (scaledSubspace F a K.toSubmodule) ∧
      W = (scaledSubspace F b K.toSubmodule).map (quotientMap K a) := by
  rw [mem_quotientDesarguesianSpread_iff]
  exact ⟨fun ⟨b, hb, hne, hW⟩ ↦
      ⟨b, hb, (disjoint_scaledSubspace_toSubmodule_iff hb ha).mpr hne, hW⟩,
    fun ⟨b, hb, hd, hW⟩ ↦ ⟨b, hb, (disjoint_scaledSubspace_toSubmodule_iff hb ha).mp hd, hW⟩⟩

private lemma map_quotientMap_scaledSubspace_le_of_eq {K : IntermediateField F E} {a b c x y : E}
    (hxK : x ∈ K) (hyK : y ∈ K) (hx0 : x ≠ 0)
    (hxy : quotientMap K a (b * x) = quotientMap K a (c * y)) :
    (scaledSubspace F b K.toSubmodule).map (quotientMap K a) ≤
      (scaledSubspace F c K.toSubmodule).map (quotientMap K a) := by
  rcases mem_scaledSubspace_iff.mp (quotientMap_eq_iff_sub_mem.mp hxy) with ⟨z, hzK, haz⟩
  rintro _ ⟨w, hw, rfl⟩; rcases mem_scaledSubspace_iff.mp hw with ⟨t, htK, rfl⟩
  refine ⟨c * (y * x⁻¹ * t), mem_scaledSubspace_iff.mpr
    ⟨y * x⁻¹ * t, K.mul_mem (K.mul_mem hyK (K.inv_mem hxK)) htK, rfl⟩, ?_⟩
  rw [quotientMap_eq_iff_sub_mem]
  refine mem_scaledSubspace_iff.mpr
    ⟨-(z * x⁻¹ * t), K.neg_mem (K.mul_mem (K.mul_mem hzK (K.inv_mem hxK)) htK), ?_⟩
  calc a * -(z * x⁻¹ * t) = -(c * y - b * x) * (x⁻¹ * t) := by rw [← haz]; ring
    _ = b * (x * x⁻¹) * t - c * (y * x⁻¹ * t) := by ring
    _ = b * t - c * (y * x⁻¹ * t) := by rw [mul_inv_cancel₀ hx0, mul_one]

private lemma map_quotientMap_scaledSubspace_eq_or_disjoint (K : IntermediateField F E)
    (a b c : E) :
    (scaledSubspace F b K.toSubmodule).map (quotientMap K a) =
        (scaledSubspace F c K.toSubmodule).map (quotientMap K a) ∨
      Disjoint ((scaledSubspace F b K.toSubmodule).map (quotientMap K a))
        ((scaledSubspace F c K.toSubmodule).map (quotientMap K a)) := by
  by_cases hdisj : Disjoint ((scaledSubspace F b K.toSubmodule).map (quotientMap K a))
      ((scaledSubspace F c K.toSubmodule).map (quotientMap K a))
  · exact Or.inr hdisj
  · refine Or.inl ?_; rw [Submodule.disjoint_def] at hdisj; push Not at hdisj
    rcases hdisj with ⟨v, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hvu₂⟩, hv0⟩
    rcases mem_scaledSubspace_iff.mp hu₁ with ⟨x, hxK, rfl⟩
    rcases mem_scaledSubspace_iff.mp hu₂ with ⟨y, hyK, rfl⟩
    exact le_antisymm
      (map_quotientMap_scaledSubspace_le_of_eq hxK hyK (fun h0 ↦ hv0 (by simp [h0])) hvu₂.symm)
      (map_quotientMap_scaledSubspace_le_of_eq hyK hxK
        (fun h0 ↦ hv0 (by rw [← hvu₂, h0, mul_zero, map_zero])) hvu₂)

/-- For $a \neq 0$, $\pi_a(\boldsymbol{\mathcal{D}})$ is a partial spread of dimension $\dim_F K$
in $E / a K$. -/
theorem isPartialSpread_quotientDesarguesianSpread {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) :
    Projectivization.IsPartialSpread (Module.finrank F K) (quotientDesarguesianSpread K a) := by
  refine ⟨fun W hW ↦ ?_, fun W₁ hW₁ W₂ hW₂ hne ↦ ?_⟩
  · rcases mem_quotientDesarguesianSpread_iff.mp hW with ⟨b, hb, hne, rfl⟩
    rw [finrank_map_quotientMap_of_disjoint
      ((disjoint_scaledSubspace_toSubmodule_iff ha hb).mpr hne.symm),
      finrank_scaledSubspace_toSubmodule hb]
  · rcases mem_quotientDesarguesianSpread_iff.mp hW₁ with ⟨b, _, _, rfl⟩
    rcases mem_quotientDesarguesianSpread_iff.mp hW₂ with ⟨c, _, _, rfl⟩
    exact (map_quotientMap_scaledSubspace_eq_or_disjoint K a b c).resolve_left hne

/-- For $a \in E^\times$, $\pi_a(\boldsymbol{\mathcal{D}})$ is a projective spread of dimension
$k = \dim_F K$ of $E / a K$. -/
theorem isSpread_quotientDesarguesianSpread {K : IntermediateField F E} {a : E} (ha : a ≠ 0) :
    Projectivization.IsSpread (Module.finrank F K) (quotientDesarguesianSpread K a) := by
  refine ⟨isPartialSpread_quotientDesarguesianSpread ha, fun v _ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := quotientMap_surjective K a v
  have hba : b ∉ scaledSubspace F a K.toSubmodule := by
    rwa [← ker_quotientMap K a, LinearMap.mem_ker]
  have hb0 : b ≠ 0 := fun h0 ↦ hba (h0 ▸ Submodule.zero_mem _)
  exact ⟨(scaledSubspace F b K.toSubmodule).map (quotientMap K a),
    mem_quotientDesarguesianSpread_iff.mpr
      ⟨b, hb0, fun heq ↦ hba ((scaledSubspace_toSubmodule_eq_iff_mem hb0 ha).mp heq), rfl⟩,
    ⟨b, self_mem_scaledSubspace_toSubmodule K b, rfl⟩⟩

/-- Canonical $F$-linear equivalence between $E / (K \cdot a)$ and $E / a K$. -/
noncomputable def quotientModSpanEquiv (K : IntermediateField F E) (a : E) :
    (E ⧸ Submodule.span K ({a} : Set E)) ≃ₗ[F] E ⧸ scaledSubspace F a K.toSubmodule :=
  (Submodule.Quotient.restrictScalarsEquiv F (Submodule.span K ({a} : Set E))).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (LinearEquiv.refl F E)
      (by simp [scaledSubspace_toSubmodule_eq_span])
/-- Definitional expansion of `quotientModSpanEquiv`. -/
lemma quotientModSpanEquiv_def (K : IntermediateField F E) (a : E) :
    quotientModSpanEquiv K a =
      (Submodule.Quotient.restrictScalarsEquiv F (Submodule.span K ({a} : Set E))).symm ≪≫ₗ
        Submodule.Quotient.equiv _ _ (LinearEquiv.refl F E)
          (by simp [scaledSubspace_toSubmodule_eq_span]) := by rfl
@[simp, grind =] lemma quotientModSpanEquiv_mk (K : IntermediateField F E) (a x : E) :
    quotientModSpanEquiv K a (Submodule.Quotient.mk x) = quotientMap K a x := by rfl

private lemma map_quotientModSpanEquiv_span_mk (K : IntermediateField F E) (a b : E) :
    (Submodule.restrictScalars F
      (Submodule.span K ({Submodule.Quotient.mk b} :
        Set (E ⧸ Submodule.span K ({a} : Set E))))).map (quotientModSpanEquiv K a).toLinearMap =
      (scaledSubspace F b K.toSubmodule).map (quotientMap K a) := by
  ext y; simp only [Submodule.mem_map, mem_scaledSubspace_iff]; constructor
  · rintro ⟨q, hq, rfl⟩; rcases Submodule.mem_span_singleton.mp hq with ⟨k, rfl⟩
    refine ⟨b * (k : E), ⟨(k : E), k.2, rfl⟩, ?_⟩
    change quotientMap K a (b * (k : E)) =
      quotientModSpanEquiv K a (Submodule.Quotient.mk ((k : E) * b))
    rw [mul_comm (k : E) b, quotientModSpanEquiv_mk]
  · rintro ⟨_, ⟨k, hkK, rfl⟩, rfl⟩
    refine ⟨(⟨k, hkK⟩ : K) • Submodule.Quotient.mk b,
      Submodule.mem_span_singleton.mpr ⟨⟨k, hkK⟩, rfl⟩, ?_⟩
    change quotientModSpanEquiv K a (Submodule.Quotient.mk (k * b)) = quotientMap K a (b * k)
    rw [mul_comm k b, quotientModSpanEquiv_mk]

/-- Elements of `quotientDesarguesianSpread K a` are the images under `quotientModSpanEquiv K a`
of the $1$-dimensional $K$-subspaces of $E / (K \cdot a)$. -/
theorem mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one {K : IntermediateField F E}
    {a : E} {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)} :
    W ∈ quotientDesarguesianSpread K a ↔
      ∃ L : Submodule K (E ⧸ Submodule.span K ({a} : Set E)),
        Module.finrank K L = 1 ∧
          W = (L.restrictScalars F).map (quotientModSpanEquiv K a).toLinearMap := by
  rw [mem_quotientDesarguesianSpread_iff]; constructor
  · rintro ⟨b, hb, hne, rfl⟩
    have hv0 : (Submodule.Quotient.mk b : E ⧸ Submodule.span K ({a} : Set E)) ≠ 0 := fun h0 ↦ by
      have hb_aK : b ∈ scaledSubspace F a K.toSubmodule :=
        (scaledSubspace_toSubmodule_eq_span K a).symm ▸ (Submodule.Quotient.mk_eq_zero _).mp h0
      by_cases ha0 : a = 0
      · rw [ha0, scaledSubspace_zero, Submodule.mem_bot] at hb_aK; exact hb hb_aK
      · exact hne ((scaledSubspace_toSubmodule_eq_iff_mem hb ha0).mpr hb_aK)
    exact ⟨Submodule.span K ({Submodule.Quotient.mk b} : Set _), finrank_span_singleton hv0,
      (map_quotientModSpanEquiv_span_mk K a b).symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨v, hv0, hv_span⟩ := finrank_eq_one_iff'.mp hL
    obtain ⟨b, hvb⟩ := Submodule.Quotient.mk_surjective _ (v : E ⧸ Submodule.span K ({a} : Set E))
    have hL_eq : L = Submodule.span K ({Submodule.Quotient.mk b} : Set _) :=
      hvb ▸ le_antisymm (fun q hq ↦ let ⟨k, hk⟩ := hv_span ⟨q, hq⟩
        Submodule.mem_span_singleton.mpr ⟨k, congrArg Subtype.val hk⟩)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
    have hb_not : b ∉ scaledSubspace F a K.toSubmodule := fun hb_aK ↦ hv0 <| Subtype.ext <| by
      rw [scaledSubspace_toSubmodule_eq_span, Submodule.restrictScalars_mem] at hb_aK
      exact hvb.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hb_aK)
    refine ⟨b, fun h0 ↦ hb_not (h0 ▸ Submodule.zero_mem _),
      fun heq ↦ hb_not (heq ▸ self_mem_scaledSubspace_toSubmodule K b), ?_⟩
    rw [hL_eq, map_quotientModSpanEquiv_span_mk]

/-- Multiplicative dimension bound for $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive subspaces
of $E / a K$ when $\eta < \dim_F K$. -/
theorem IsEvasive.mul_finrank_le_quotientDesarguesianSpread [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} {η : ℕ}
    {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)}
    (hev : IsEvasive (quotientDesarguesianSpread K a) η W) (hη : η < Module.finrank F K) :
    (η + 1) * Module.finrank F W ≤
      η * Module.finrank F (E ⧸ scaledSubspace F a K.toSubmodule) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  let e := quotientModSpanEquiv K a
  have : FiniteDimensional F (E ⧸ Submodule.span K ({a} : Set E)) := Module.Finite.equiv e.symm
  let W₀ : Submodule F (E ⧸ Submodule.span K ({a} : Set E)) := W.map e.symm.toLinearMap
  rw [← (W.equivMapOfInjective _ e.symm.injective).symm.finrank_eq, ← e.finrank_eq]
  refine mul_finrank_le_of_forall_finrank_inf_span_le (K := K) hη fun m hm0 ↦ ?_
  let L : Submodule K (E ⧸ Submodule.span K ({a} : Set E)) := Submodule.span K ({m} : Set _)
  have hmap_inf : (W₀ ⊓ L.restrictScalars F).map e.toLinearMap =
      W ⊓ (L.restrictScalars F).map e.toLinearMap := by
    rw [Submodule.map_inf e.toLinearMap e.injective]; congr 1; ext y; simp [W₀]
  rw [((W₀ ⊓ L.restrictScalars F).equivMapOfInjective _ e.injective).finrank_eq, hmap_inf]
  exact isEvasive_iff.mp hev _ (mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one.mpr
    ⟨L, finrank_span_singleton hm0, rfl⟩)

/-- Floor-division bound for $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive subspaces of
$E / a K$ when $a \neq 0$ and $\eta < \dim_F K$. -/
theorem IsEvasive.finrank_le_div_quotientDesarguesianSpread [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {η : ℕ}
    {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)}
    (hev : IsEvasive (quotientDesarguesianSpread K a) η W) (hη : η < Module.finrank F K) :
    Module.finrank F W ≤ (η * (Module.finrank F E - Module.finrank F K)) / (η + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos η), mul_comm,
    ← finrank_quotient_scaledSubspace_toSubmodule ha]
  exact hev.mul_finrank_le_quotientDesarguesianSpread hη

private lemma map_quotientMap_inf_eq (K : IntermediateField F E) (a b : E) (B : Submodule F E) :
    B.map (quotientMap K a) ⊓ (scaledSubspace F b K.toSubmodule).map (quotientMap K a) =
      ((B ⊔ scaledSubspace F a K.toSubmodule) ⊓
        scaledSubspace F b K.toSubmodule).map (quotientMap K a) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨u, huB, rfl⟩, ⟨x, hxb, hux⟩⟩
    refine ⟨x, ⟨?_, hxb⟩, hux⟩; rw [← sub_sub_cancel u x, sub_eq_add_neg]
    exact Submodule.add_mem_sup huB (Submodule.neg_mem _ (quotientMap_eq_iff_sub_mem.mp hux))
  · rintro _ ⟨x, ⟨hx_sup, hxb⟩, rfl⟩
    rcases Submodule.mem_sup.mp hx_sup with ⟨u, huB, w, hwa, rfl⟩
    have hmap : quotientMap K a (u + w) = quotientMap K a u := by
      rw [map_add, (LinearMap.mem_ker.mp (by rwa [ker_quotientMap]) : quotientMap K a w = 0),
        add_zero]
    exact ⟨hmap ▸ ⟨u, huB, rfl⟩, ⟨u + w, hxb, rfl⟩⟩

/-- For $a K \cap b K = \{0\}$, $\dim_F(\pi_a(B) \cap \pi_a(b K)) = \dim_F((B \sqcup a K) \cap
b K)$. -/
theorem finrank_map_quotientMap_inf_eq {K : IntermediateField F E} {a b : E} (B : Submodule F E)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F b K.toSubmodule)) :
    Module.finrank F
        ↥(B.map (quotientMap K a) ⊓ (scaledSubspace F b K.toSubmodule).map (quotientMap K a)) =
      Module.finrank F
        ↥((B ⊔ scaledSubspace F a K.toSubmodule) ⊓ scaledSubspace F b K.toSubmodule) := by
  rw [map_quotientMap_inf_eq]
  exact finrank_map_quotientMap_of_disjoint (hdisj.mono_right inf_le_right)

/-- For $a \in E^\times$, $B \sqcup a K$ is $(\boldsymbol{\mathcal{D}}_a, \eta)$-evasive iff
$\pi_a(B)$ is $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive. -/
theorem isEvasive_puncturedDesarguesianSpread_sup_iff {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) (B : Submodule F E) (η : ℕ) :
    IsEvasive (puncturedDesarguesianSpread K a) η (B ⊔ scaledSubspace F a K.toSubmodule) ↔
      IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a)) := by
  rw [isEvasive_iff, isEvasive_iff]; refine ⟨fun h W hW ↦ ?_, fun h W hW ↦ ?_⟩
  · rcases mem_quotientDesarguesianSpread_iff.mp hW with ⟨b, hb, hne, rfl⟩
    rw [finrank_map_quotientMap_inf_eq B
      ((disjoint_scaledSubspace_toSubmodule_iff ha hb).mpr hne.symm)]
    exact h (scaledSubspace F b K.toSubmodule) ⟨b, hb, hne, rfl⟩
  · rcases mem_puncturedDesarguesianSpread_iff.mp hW with ⟨b, hb, hne, rfl⟩
    rw [← finrank_map_quotientMap_inf_eq B
      ((disjoint_scaledSubspace_toSubmodule_iff ha hb).mpr hne.symm)]
    exact h _ (mem_quotientDesarguesianSpread_iff.mpr ⟨b, hb, hne, rfl⟩)

/-- If $\mathcal{U} \le a K$ ($a \neq 0$) and $\pi_a(\mathcal{B})$ is
$(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive, then $\dim_F((\mathcal{U} \sqcup \mathcal{B})
\cap b K) \le \eta$ for all $b \in E^\times$ with $b K \neq a K$. -/
theorem finrank_inf_le_of_isEvasive_quotientDesarguesianSpread [FiniteDimensional F E]
    {K : IntermediateField F E} {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule)
    {U B : Submodule F E} {η : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hev : IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))) :
    Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) ≤ η :=
  (Submodule.finrank_mono (inf_le_inf_right _ (sup_comm U B ▸ sup_le_sup_left hU B))).trans
    (isEvasive_iff.mp ((isEvasive_puncturedDesarguesianSpread_sup_iff ha B η).mpr hev)
      (scaledSubspace F b K.toSubmodule) ⟨b, hb, hne, rfl⟩)

/-- Unique nearest neighbour decoding of $\mathcal{U} \sqcup \mathcal{B}$ when $\pi_a(\mathcal{B})$
is $(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive with $\eta < k - d$. -/
theorem isUniqueNearestNeighbourDecoded_of_isEvasive_quotientDesarguesianSpread
    [FiniteDimensional F E] {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U B : Submodule F E} {d t η : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d) (hdimB : Module.finrank F B = t)
    (hη : η < Module.finrank F K - d)
    (hev : IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))) :
    IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule) :=
  isUniqueNearestNeighbourDecoded_sup_of_finrank_inf_le ha hU hdisj hd hdimU hdimB hη
    fun _ hb hne ↦ finrank_inf_le_of_isEvasive_quotientDesarguesianSpread ha hb hne hU hev

private lemma finrank_eq_and_disjoint_and_map_quotientMap_eq_iff [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} {t : ℕ}
    {Wbar : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)}
    (hWbar : Module.finrank F Wbar = t) (B : Submodule F E) :
    (Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B ∧
        B.map (quotientMap K a) = Wbar) ↔
      (B ≤ Wbar.comap (quotientMap K a) ∧ Module.finrank F B = t ∧
        B ⊓ scaledSubspace F a K.toSubmodule = ⊥) := by
  refine ⟨fun ⟨hdimB, hdisj, rfl⟩ ↦ ⟨Submodule.le_comap_map (quotientMap K a) B, hdimB,
    (inf_comm B _).trans hdisj.eq_bot⟩, fun ⟨hle, hdimB, hbot⟩ ↦ ?_⟩
  have hdisj := disjoint_iff.mpr ((inf_comm _ B).trans hbot)
  refine ⟨hdimB, hdisj, Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hle)
    (by rw [finrank_map_quotientMap_of_disjoint hdisj, hdimB, hWbar])⟩

/-- Every $t$-dimensional subspace $\bar{W} \le E / a K$ ($a \neq 0$) has exactly
$|F|^{(\dim_F K) t}$ $t$-dimensional preimages $B \le E$ disjoint from $a K$. -/
theorem natCard_disjoint_preimage_quotientMap_eq [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {t : ℕ}
    {Wbar : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)}
    (hWbar : Module.finrank F Wbar = t) :
    Nat.card {B : Submodule F E // Module.finrank F B = t ∧
        Disjoint (scaledSubspace F a K.toSubmodule) B ∧ B.map (quotientMap K a) = Wbar} =
      Nat.card F ^ (Module.finrank F K * t) := by
  let A := scaledSubspace F a K.toSubmodule; let M := Wbar.comap (quotientMap K a)
  let AM : Submodule F M := A.comap M.subtype
  have hAM_le : A ≤ M := fun x hx ↦ by
    change quotientMap K a x ∈ Wbar
    rw [(by rwa [← LinearMap.mem_ker, ker_quotientMap] : quotientMap K a x = 0)]
    exact Wbar.zero_mem
  have hdimAM : Module.finrank F AM = Module.finrank F K :=
    (Submodule.comapSubtypeEquivOfLe hAM_le).finrank_eq.trans
      (finrank_scaledSubspace_toSubmodule ha)
  let f : M →ₗ[F] Wbar := (quotientMap K a).restrict fun _ hx ↦ hx
  have hdimM : Module.finrank F M = t + Module.finrank F K := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := quotientMap_surjective K a y; exact ⟨⟨x, hy⟩, rfl⟩
    have hf_ker : LinearMap.ker f = AM := by
      ext ⟨x, hx⟩; change (⟨quotientMap K a x, hx⟩ : Wbar) = 0 ↔ x ∈ A
      rw [Subtype.ext_iff, ZeroMemClass.coe_zero, ← LinearMap.mem_ker, ker_quotientMap]
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hWbar, hf_ker, hdimAM] at h; exact h.symm
  let e : {B : Submodule F E //
      Module.finrank F B = t ∧ Disjoint A B ∧ B.map (quotientMap K a) = Wbar} ≃
      {U : Submodule F M //
        Module.finrank F U = Module.finrank F (⊥ : Submodule F M) + t ∧ U ⊓ AM = ⊥} :=
    { toFun := fun ⟨B, hB⟩ ↦
        have hB' := (finrank_eq_and_disjoint_and_map_quotientMap_eq_iff hWbar B).mp hB
        ⟨B.comap M.subtype, ⟨by rw [finrank_bot, zero_add,
          (Submodule.comapSubtypeEquivOfLe hB'.1).finrank_eq, hB'.2.1], by
          ext ⟨x, hx⟩; change x ∈ B ∧ x ∈ A ↔ (⟨x, hx⟩ : M) = 0
          rw [← Submodule.mem_inf, hB'.2.2, Submodule.mem_bot, Subtype.ext_iff,
            ZeroMemClass.coe_zero]⟩⟩
      invFun := fun ⟨U, hU⟩ ↦
        ⟨U.map M.subtype, (finrank_eq_and_disjoint_and_map_quotientMap_eq_iff hWbar _).mpr
          ⟨Submodule.map_subtype_le M U,
            (Submodule.equivMapOfInjective M.subtype M.injective_subtype U).symm.finrank_eq.trans
              (by simpa using hU.1), by
              rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨⟨x, hxM⟩, hxU, rfl⟩, hxA⟩
              have hx0 : (⟨x, hxM⟩ : M) ∈ U ⊓ AM := ⟨hxU, hxA⟩
              rw [hU.2, Submodule.mem_bot] at hx0; exact congrArg Subtype.val hx0⟩⟩
      left_inv := fun ⟨B, hB⟩ ↦ by
        ext1; dsimp only; rw [Submodule.map_comap_subtype, inf_eq_right.mpr
          ((finrank_eq_and_disjoint_and_map_quotientMap_eq_iff hWbar B).mp hB).1]
      right_inv := fun ⟨U, _⟩ ↦
        Subtype.ext (Submodule.comap_map_eq_of_injective M.injective_subtype U) }
  rw [Nat.card_congr e, Submodule.natCard_finrank_eq_add_and_inf_eq AM ⊥ bot_le t,
    hdimM, hdimAM, finrank_bot, Nat.sub_zero, Nat.add_sub_cancel_right, qBinom_self, one_mul]

/-- Set cardinality (`Set.ncard`) formulation of `natCard_disjoint_preimage_quotientMap_eq`. -/
theorem ncard_disjoint_preimage_quotientMap_eq [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {t : ℕ}
    {Wbar : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule)}
    (hWbar : Module.finrank F Wbar = t) :
    {B : Submodule F E | Module.finrank F B = t ∧
      Disjoint (scaledSubspace F a K.toSubmodule) B ∧ B.map (quotientMap K a) = Wbar}.ncard =
      Nat.card F ^ (Module.finrank F K * t) :=
  (Set.ncard_def _).trans (natCard_disjoint_preimage_quotientMap_eq ha hWbar)

private lemma natCard_disjoint_and_map_quotientMap_pred_eq [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) (t : ℕ)
    (P : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) → Prop) :
    Nat.card {B : Submodule F E // Module.finrank F B = t ∧
        Disjoint (scaledSubspace F a K.toSubmodule) B ∧ P (B.map (quotientMap K a))} =
      Nat.card F ^ (Module.finrank F K * t) *
        Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
          Module.finrank F W = t ∧ P W} := by
  let f : {B : Submodule F E // Module.finrank F B = t ∧
      Disjoint (scaledSubspace F a K.toSubmodule) B ∧ P (B.map (quotientMap K a))} →
      {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) // Module.finrank F W = t ∧ P W} :=
    fun ⟨B, hdim, hdisj, hP⟩ ↦
      ⟨B.map (quotientMap K a), (finrank_map_quotientMap_of_disjoint hdisj).trans hdim, hP⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f)]
  refine Nat.card_sigma_of_forall_card_eq fun ⟨W, hWdim, hWP⟩ ↦ ?_
  let efib : {x // f x = ⟨W, hWdim, hWP⟩} ≃ {B : Submodule F E // Module.finrank F B = t ∧
      Disjoint (scaledSubspace F a K.toSubmodule) B ∧ B.map (quotientMap K a) = W} :=
    { toFun := fun ⟨⟨B, hdim, hdisj, _⟩, hfeq⟩ ↦ ⟨B, hdim, hdisj, congrArg Subtype.val hfeq⟩
      invFun := fun ⟨B, hdim, hdisj, hmap⟩ ↦ ⟨⟨B, hdim, hdisj, hmap.symm ▸ hWP⟩, Subtype.ext hmap⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  rw [Nat.card_congr efib, natCard_disjoint_preimage_quotientMap_eq ha hWdim]

/-- For $a \in E^\times$, the number of $t$-dimensional subspaces $B \le E$ disjoint from $a K$
equals $|F|^{(\dim_F K) t} \cdot \mathrm{qBinom}\,|F|\,(\dim_F E - \dim_F K)\,t$. -/
theorem natCard_finrank_eq_and_disjoint_scaledSubspace [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) (t : ℕ) :
    Nat.card {B : Submodule F E //
        Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} =
      Nat.card F ^ (Module.finrank F K * t) *
        qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t := by
  have heq := natCard_disjoint_and_map_quotientMap_pred_eq (K := K) ha t fun _ ↦ True
  simp only [and_true] at heq
  rw [heq, Submodule.natCard_finrank_eq, finrank_quotient_scaledSubspace_toSubmodule ha]

/-- **Uniform probability pushforward under $\pi_a$**: for $a \in E^\times$, $t \le \dim_F E -
\dim_F K$, and any predicate $P$ on subspaces of $E / a K$, a uniformly random $t$-dimensional
subspace $B \le E$ disjoint from $a K$ pushes forward under $\pi_a$ to the uniform distribution on
$t$-dimensional subspaces of $E / a K$. -/
theorem natCard_disjoint_and_map_quotientMap_div_eq [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {t : ℕ}
    (ht : t ≤ Module.finrank F E - Module.finrank F K)
    (P : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) → Prop) :
    (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
        Disjoint (scaledSubspace F a K.toSubmodule) B ∧ P (B.map (quotientMap K a))} : ℚ) /
      (Nat.card {B : Submodule F E //
        Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℚ) =
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
        Module.finrank F W = t ∧ P W} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℚ) := by
  have hpow_pos : 0 < Nat.card F ^ (Module.finrank F K * t) := pow_pos Nat.card_pos _
  have hqB_pos : 0 < qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t :=
    Nat.qBinom_pos (Nat.card F) ht
  have hqB_cast : ((qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℕ) : ℚ) =
      qBinom (Nat.card F : ℚ) (Module.finrank F E - Module.finrank F K) t :=
    RingHom.map_qBinom (Nat.castRingHom ℚ) _ _ _
  rw [natCard_disjoint_and_map_quotientMap_pred_eq ha t P,
    natCard_finrank_eq_and_disjoint_scaledSubspace ha t, ← hqB_cast]
  have hden1 : (↑(Nat.card F ^ (Module.finrank F K * t) *
      qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t) : ℚ) ≠ 0 := by
    exact_mod_cast (mul_pos hpow_pos hqB_pos).ne'
  have hden2 : ((qBinom (Nat.card F) (Module.finrank F E - Module.finrank F K) t : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hqB_pos.ne'
  rw [div_eq_div_iff hden1 hden2]; push_cast; ring

end QuotientSpread

end Papers.arxiv_2607_16890
