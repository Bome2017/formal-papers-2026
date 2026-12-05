module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.ClassicalMoments
public import Papers.arxiv_2603_28853.Defs

import Mathlib.MeasureTheory.Measure.Real

/-!
# Isotropy Subgroup Classification of Classical Measures (Types 0–3)

This module formalizes the Klein four-group $\mathbf{V}_4$ isotropy subgroup hierarchy on
$\mathcal{D} = [0, \sqrt{2}]^2$ (Table 1 of Section 3.2.2 in Poland and Rogelberg,
`arXiv:2603.28853v1`, under standard Lean axioms): fixed-point loci $\mathcal{D}^H$, orbit
cardinalities ($1, 2, 4$), the exhaustive disjoint partition into Purely Type $0, 1, 2, 3$
classical measures, and concrete non-trivial witnesses (`nuZero`, `nuPlus`, `nuMinus`, and
`nuFourOrbit`).

## Main declarations

- `fixedSetKleinFour`, `fixedSetKleinFour_top`, `fixedSetKleinFour_zpowers_chiral`,
  `fixedSetKleinFour_zpowers_refl`, `fixedSetKleinFour_bot`: fixed-point loci for each isotropy
  subgroup of $\mathbf{V}_4$.
- `kleinFourOrbitFinset`, `card_kleinFourOrbitFinset_of_top`,
  `card_kleinFourOrbitFinset_of_chiral`, `card_kleinFourOrbitFinset_of_refl`,
  `card_kleinFourOrbitFinset_of_generic`: orbit size classification ($1, 2, 2, 4$).
- `ClassicalMeasureType`, `IsClassicalMeasureOfType`, `IsPurelyClassicalMeasureOfType`,
  `isPurelyClassicalMeasureOfType_pairwise_disjoint`, `existsUnique_isPurelyClassicalMeasureOfType`:
  Table 1 isotropy classification and unique pure type theorem.
- `isPurelyClassicalMeasureOfType_nuZero`, `isPurelyClassicalMeasureOfType_nuPlus`,
  `isPurelyClassicalMeasureOfType_nuMinus`, `nuFourOrbit`,
  `isPurelyClassicalMeasureOfType_nuFourOrbit`: concrete Type 0–3 classical measure witnesses.

## Source correspondence

- `\label{tab:orbits}` (Sec. 3.2.2): `fixedSetKleinFour`, `kleinFourOrbitFinset`,
  `ClassicalMeasureType`, `IsClassicalMeasureOfType`, `IsPurelyClassicalMeasureOfType`,
  `existsUnique_isPurelyClassicalMeasureOfType`, `nuFourOrbit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Fixed-point loci and orbit sizes under `KleinFour` -/

/-- Fixed-point locus $\mathcal{D}^H = \{\boldsymbol{\eta} \in \mathcal{D} \mid \forall g \in H,\;
g \cdot \boldsymbol{\eta} = \boldsymbol{\eta}\}$ of a subgroup $H \le \mathbf{V}_4$. -/
def fixedSetKleinFour (H : Subgroup KleinFour) : Set R2 :=
  {p ∈ ClassicalSquare | ∀ g ∈ H, g • p = p}

theorem fixedSetKleinFour_def (H : Subgroup KleinFour) :
    fixedSetKleinFour H = {p ∈ ClassicalSquare | ∀ g ∈ H, g • p = p} := by rfl

@[simp, grind =] theorem mem_fixedSetKleinFour_iff {H : Subgroup KleinFour} {p : R2} :
    p ∈ fixedSetKleinFour H ↔ p ∈ ClassicalSquare ∧ ∀ g ∈ H, g • p = p := by rfl

theorem isClosed_fixedSetKleinFour (H : Subgroup KleinFour) : IsClosed (fixedSetKleinFour H) := by
  rw [fixedSetKleinFour_def, show {p ∈ ClassicalSquare | ∀ g ∈ H, g • p = p} =
      ClassicalSquare ∩ ⋂ g ∈ H, {p : R2 | g • p = p} by ext p; simp]
  exact isClosed_classicalSquare.inter
    (isClosed_biInter fun g _ ↦ isClosed_eq (continuous_kleinFour_smul g) continuous_id)

theorem fixedSetKleinFour_antitone : Antitone fixedSetKleinFour :=
  fun _ _ hH _ hp ↦ ⟨hp.1, fun g hg ↦ hp.2 g (hH hg)⟩

private lemma mem_zpowers_kleinFour_iff {a g : KleinFour} :
    g ∈ Subgroup.zpowers a ↔ g = 1 ∨ g = a := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, zpow_mul, zpow_ofNat, kleinFour_sq, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, kleinFour_sq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- Table 1 Type 0 fixed-point locus: $\mathcal{D}^G = \{(\sqrt{2}/2, \sqrt{2}/2)\}$. -/
theorem fixedSetKleinFour_top :
    fixedSetKleinFour ⊤ = {vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)} := by
  ext p
  rw [mem_fixedSetKleinFour_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h⟩
    have hch := congrArg (fun q : R2 ↦ q 0) (h .chiral trivial)
    have hrc := congrArg (fun q : R2 ↦ q 0) (h .reflChiral trivial)
    have hrc1 := congrArg (fun q : R2 ↦ q 1) (h .reflChiral trivial)
    simp only [kleinFour_chiral_smul, chiralSwap_zero_coord, kleinFour_reflChiral_smul,
      reflChiral_zero_coord, reflChiral_one_coord] at hch hrc hrc1
    rw [r2_ext_iff, vec2_zero, vec2_one]; exact ⟨by linarith, by linarith⟩
  · rintro rfl
    refine ⟨?_, fun g _ ↦ ?_⟩
    · rw [mem_classicalSquare_iff, vec2_zero, vec2_one]
      exact ⟨⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩,
        ⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩⟩
    · cases g with
      | id => simp
      | chiral => simp
      | refl =>
        rw [kleinFour_refl_smul, reflR_vec2, r2_ext_iff]
        simp only [vec2_zero, vec2_one]; constructor <;> ring
      | reflChiral =>
        rw [kleinFour_reflChiral_smul, reflChiral_vec2, r2_ext_iff]
        simp only [vec2_zero, vec2_one]; constructor <;> ring

/-- Table 1 Type 1 fixed-point locus: $\mathcal{D}^{\langle \mathcal{C} \rangle} =
\{(\eta, \bar{\eta}) \in \mathcal{D} \mid \eta = \bar{\eta}\}$. -/
theorem fixedSetKleinFour_zpowers_chiral :
    fixedSetKleinFour (Subgroup.zpowers KleinFour.chiral) =
      {p ∈ ClassicalSquare | p 0 = p 1} := by
  ext p; rw [mem_fixedSetKleinFour_iff]
  constructor
  · rintro ⟨hp, h⟩
    have h0 := congrArg (fun q : R2 ↦ q 0) (h .chiral (Subgroup.mem_zpowers _))
    simp only [kleinFour_chiral_smul, chiralSwap_zero_coord] at h0
    exact ⟨hp, h0.symm⟩
  · rintro ⟨hp, heq⟩
    refine ⟨hp, fun g hg ↦ ?_⟩
    rcases mem_zpowers_kleinFour_iff.mp hg with rfl | rfl
    · exact one_smul _ _
    · rw [kleinFour_chiral_smul, r2_ext_iff]; simp [heq]

/-- Table 1 Type 2 fixed-point locus: $\mathcal{D}^{\langle \mathcal{R} \rangle} =
\{(\eta, \bar{\eta}) \in \mathcal{D} \mid \eta + \bar{\eta} = \sqrt{2}\}$. -/
theorem fixedSetKleinFour_zpowers_refl :
    fixedSetKleinFour (Subgroup.zpowers KleinFour.refl) =
      {p ∈ ClassicalSquare | p 0 + p 1 = Real.sqrt 2} := by
  ext p; rw [mem_fixedSetKleinFour_iff]
  constructor
  · rintro ⟨hp, h⟩
    have hrf := congrArg (fun q : R2 ↦ q 0) (h .refl (Subgroup.mem_zpowers _))
    simp only [kleinFour_refl_smul, reflR_zero_coord] at hrf
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hsum⟩
    refine ⟨hp, fun g hg ↦ ?_⟩
    rcases mem_zpowers_kleinFour_iff.mp hg with rfl | rfl
    · exact one_smul _ _
    · rw [kleinFour_refl_smul, r2_ext_iff]; simp; constructor <;> linarith

theorem fixedSetKleinFour_zpowers_reflChiral :
    fixedSetKleinFour (Subgroup.zpowers KleinFour.reflChiral) = fixedSetKleinFour ⊤ := by
  rw [fixedSetKleinFour_top]; ext p
  rw [mem_fixedSetKleinFour_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h⟩
    have h0 := congrArg (fun q : R2 ↦ q 0) (h .reflChiral (Subgroup.mem_zpowers _))
    have h1 := congrArg (fun q : R2 ↦ q 1) (h .reflChiral (Subgroup.mem_zpowers _))
    simp only [kleinFour_reflChiral_smul, reflChiral_zero_coord, reflChiral_one_coord] at h0 h1
    rw [r2_ext_iff, vec2_zero, vec2_one]; exact ⟨by linarith, by linarith⟩
  · rintro rfl
    have hmem : vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ∈ fixedSetKleinFour ⊤ := by
      rw [fixedSetKleinFour_top]; rfl
    exact ⟨(mem_fixedSetKleinFour_iff.mp hmem).1, fun g _ ↦
      (mem_fixedSetKleinFour_iff.mp hmem).2 g trivial⟩

/-- Table 1 Type 3 fixed-point locus: $\mathcal{D}^{\langle 1 \rangle} = \mathcal{D}$. -/
theorem fixedSetKleinFour_bot : fixedSetKleinFour ⊥ = ClassicalSquare := by
  ext p; simp [mem_fixedSetKleinFour_iff]

theorem fixedSetKleinFour_zpowers_chiral_inter_refl :
    fixedSetKleinFour (Subgroup.zpowers KleinFour.chiral) ∩
      fixedSetKleinFour (Subgroup.zpowers KleinFour.refl) = fixedSetKleinFour ⊤ := by
  rw [fixedSetKleinFour_zpowers_chiral, fixedSetKleinFour_zpowers_refl, fixedSetKleinFour_top]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, r2_ext_iff, vec2_zero,
    vec2_one]
  refine ⟨fun ⟨⟨_, heq⟩, ⟨_, hsum⟩⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  have hmem : vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ∈ ClassicalSquare := by
    rw [mem_classicalSquare_iff, vec2_zero, vec2_one]
    exact ⟨⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩,
      ⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩⟩
  have hpeq : p = vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) :=
    r2_ext_iff.mpr ⟨by simp [h0], by simp [h1]⟩
  have hp : p ∈ ClassicalSquare := by rw [hpeq]; exact hmem
  exact ⟨⟨hp, by linarith⟩, ⟨hp, by linarith⟩⟩

/-- Finite $\mathbf{V}_4$-orbit of a point $p \in \mathbb{R}^2$. -/
noncomputable def kleinFourOrbitFinset (p : R2) : Finset R2 :=
  Finset.univ.image (fun g : KleinFour ↦ g • p)

theorem kleinFourOrbitFinset_def (p : R2) :
    kleinFourOrbitFinset p = Finset.univ.image (fun g : KleinFour ↦ g • p) := by rfl

@[simp] theorem mem_kleinFourOrbitFinset_iff {p q : R2} :
    q ∈ kleinFourOrbitFinset p ↔ ∃ g : KleinFour, g • p = q := by
  simp [kleinFourOrbitFinset_def]

theorem card_kleinFourOrbitFinset_of_top {p : R2} (hp : p ∈ fixedSetKleinFour ⊤) :
    (kleinFourOrbitFinset p).card = 1 := by
  rw [fixedSetKleinFour_top, Set.mem_singleton_iff] at hp; subst hp
  have heq : kleinFourOrbitFinset (vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)) =
      {vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)} := by
    ext q; rw [mem_kleinFourOrbitFinset_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨.id, by simp⟩⟩
    rintro ⟨g, rfl⟩
    exact (mem_fixedSetKleinFour_iff.mp (by rw [fixedSetKleinFour_top]; rfl)).2 g trivial
  rw [heq, Finset.card_singleton]

theorem card_kleinFourOrbitFinset_of_chiral {p : R2}
    (hp : p ∈ fixedSetKleinFour (Subgroup.zpowers KleinFour.chiral))
    (hnot : p ∉ fixedSetKleinFour ⊤) : (kleinFourOrbitFinset p).card = 2 := by
  rw [fixedSetKleinFour_zpowers_chiral] at hp
  rw [fixedSetKleinFour_top, Set.mem_singleton_iff] at hnot
  have heq : p 0 = p 1 := hp.2
  have hne : p ≠ reflR p := fun h ↦ hnot <| by
    have h0 := congrArg (fun q : R2 ↦ q 0) h; simp only [reflR_zero_coord] at h0
    rw [r2_ext_iff, vec2_zero, vec2_one]; exact ⟨by linarith, by linarith⟩
  have horb : kleinFourOrbitFinset p = {p, reflR p} := by
    ext q; rw [mem_kleinFourOrbitFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨g, rfl⟩; cases g <;> simp [r2_ext_iff, heq]
    · rintro (rfl | rfl)
      · exact ⟨.id, by simp⟩
      · exact ⟨.refl, by simp⟩
  rw [horb, Finset.card_pair hne]

theorem card_kleinFourOrbitFinset_of_refl {p : R2}
    (hp : p ∈ fixedSetKleinFour (Subgroup.zpowers KleinFour.refl))
    (hnot : p ∉ fixedSetKleinFour ⊤) : (kleinFourOrbitFinset p).card = 2 := by
  rw [fixedSetKleinFour_zpowers_refl] at hp
  rw [fixedSetKleinFour_top, Set.mem_singleton_iff] at hnot
  have hsum : p 0 + p 1 = Real.sqrt 2 := hp.2
  have hne : p ≠ chiralSwap p := fun h ↦ hnot <| by
    have h0 := congrArg (fun q : R2 ↦ q 0) h; simp only [chiralSwap_zero_coord] at h0
    rw [r2_ext_iff, vec2_zero, vec2_one]; exact ⟨by linarith, by linarith⟩
  have horb : kleinFourOrbitFinset p = {p, chiralSwap p} := by
    ext q; rw [mem_kleinFourOrbitFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨g, rfl⟩
      cases g with
      | id => left; simp
      | chiral => right; rw [kleinFour_chiral_smul]
      | refl =>
        left; rw [kleinFour_refl_smul, r2_ext_iff]
        simp only [reflR_zero_coord, reflR_one_coord]; exact ⟨by linarith, by linarith⟩
      | reflChiral =>
        right; rw [kleinFour_reflChiral_smul, r2_ext_iff]
        simp only [reflChiral_zero_coord, reflChiral_one_coord, chiralSwap_zero_coord,
          chiralSwap_one_coord]
        exact ⟨by linarith, by linarith⟩
    · rintro (rfl | rfl)
      · exact ⟨.id, by simp⟩
      · exact ⟨.chiral, by simp⟩
  rw [horb, Finset.card_pair hne]

theorem card_kleinFourOrbitFinset_of_generic {p : R2} (hp : p ∈ ClassicalSquare)
    (h1 : p ∉ fixedSetKleinFour (Subgroup.zpowers KleinFour.chiral))
    (h2 : p ∉ fixedSetKleinFour (Subgroup.zpowers KleinFour.refl)) :
    (kleinFourOrbitFinset p).card = 4 := by
  rw [fixedSetKleinFour_zpowers_chiral] at h1; rw [fixedSetKleinFour_zpowers_refl] at h2
  have hne_ch : p 0 ≠ p 1 := fun h ↦ h1 ⟨hp, h⟩
  have hne_sum : p 0 + p 1 ≠ Real.sqrt 2 := fun h ↦ h2 ⟨hp, h⟩
  have hinj : Function.Injective (fun g : KleinFour ↦ g • p) := by
    intro g₁ g₂ heq
    have h0 := congrArg (fun q : R2 ↦ q 0) heq
    have h1' := congrArg (fun q : R2 ↦ q 1) heq
    cases g₁ <;> cases g₂ <;> dsimp only at h0 h1'
    · rfl
    · simp only [kleinFour_id_smul, kleinFour_chiral_smul, chiralSwap_zero_coord] at h0
      exact absurd h0 hne_ch
    · simp only [kleinFour_id_smul, kleinFour_refl_smul, reflR_zero_coord] at h0
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_id_smul, kleinFour_reflChiral_smul, reflChiral_zero_coord,
        reflChiral_one_coord] at h0 h1'
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_chiral_smul, kleinFour_id_smul, chiralSwap_zero_coord] at h0
      exact absurd h0.symm hne_ch
    · rfl
    · simp only [kleinFour_chiral_smul, kleinFour_refl_smul, chiralSwap_zero_coord,
        chiralSwap_one_coord, reflR_zero_coord, reflR_one_coord] at h0 h1'
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_chiral_smul, kleinFour_reflChiral_smul, chiralSwap_zero_coord,
        reflChiral_zero_coord] at h0
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_refl_smul, kleinFour_id_smul, reflR_zero_coord] at h0
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_refl_smul, kleinFour_chiral_smul, reflR_zero_coord, reflR_one_coord,
        chiralSwap_zero_coord, chiralSwap_one_coord] at h0 h1'
      exact absurd (by linarith) hne_sum
    · rfl
    · simp only [kleinFour_refl_smul, kleinFour_reflChiral_smul, reflR_zero_coord,
        reflChiral_zero_coord] at h0
      exact absurd (by linarith) hne_ch
    · simp only [kleinFour_reflChiral_smul, kleinFour_id_smul, reflChiral_zero_coord,
        reflChiral_one_coord] at h0 h1'
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_reflChiral_smul, kleinFour_chiral_smul, reflChiral_zero_coord,
        chiralSwap_zero_coord] at h0
      exact absurd (by linarith) hne_sum
    · simp only [kleinFour_reflChiral_smul, kleinFour_refl_smul, reflChiral_zero_coord,
        reflR_zero_coord] at h0
      exact absurd (by linarith) hne_ch
    · rfl
  rw [kleinFourOrbitFinset_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    card_kleinFour]

/-! ### 2. Isotropy types (Types 0–3) and concrete witnesses -/

/-- Isotropy type (0, 1, 2, or 3) classifying classical measures in Table 1
(`\label{tab:orbits}`). -/
inductive ClassicalMeasureType : Type
  /-- Type 0: isotropy $G = \mathbf{V}_4$ (singleton support at $(\sqrt{2}/2, \sqrt{2}/2)$). -/
  | type0 : ClassicalMeasureType
  /-- Type 1: isotropy $\langle \mathcal{C} \rangle$ (diagonal $\{\eta = \bar{\eta}\}$). -/
  | type1 : ClassicalMeasureType
  /-- Type 2: isotropy $\langle \mathcal{R} \rangle$ (anti-diagonal $\{\eta + \bar{\eta} =
  \sqrt{2}\}$). -/
  | type2 : ClassicalMeasureType
  /-- Type 3: trivial isotropy $\langle 1 \rangle$ (full square $\mathcal{D}$). -/
  | type3 : ClassicalMeasureType
  deriving DecidableEq, Repr

/-- Isotropy subgroup $H_t \le \mathbf{V}_4$ associated to `t : ClassicalMeasureType`. -/
def ClassicalMeasureType.subgroup : ClassicalMeasureType → Subgroup KleinFour
  | .type0 => ⊤
  | .type1 => Subgroup.zpowers KleinFour.chiral
  | .type2 => Subgroup.zpowers KleinFour.refl
  | .type3 => ⊥

@[simp] theorem ClassicalMeasureType.subgroup_type0 :
    ClassicalMeasureType.type0.subgroup = ⊤ := by unfold ClassicalMeasureType.subgroup; rfl
@[simp] theorem ClassicalMeasureType.subgroup_type1 :
    ClassicalMeasureType.type1.subgroup = Subgroup.zpowers KleinFour.chiral := by
  unfold ClassicalMeasureType.subgroup; rfl
@[simp] theorem ClassicalMeasureType.subgroup_type2 :
    ClassicalMeasureType.type2.subgroup = Subgroup.zpowers KleinFour.refl := by
  unfold ClassicalMeasureType.subgroup; rfl
@[simp] theorem ClassicalMeasureType.subgroup_type3 :
    ClassicalMeasureType.type3.subgroup = ⊥ := by unfold ClassicalMeasureType.subgroup; rfl

/-- A classical measure $\nu$ is of Type $t$ if $\nu$ is supported on $\mathcal{D}^{H_t}$. -/
def IsClassicalMeasureOfType (ν : ProbabilityMeasure R2) (t : ClassicalMeasureType) : Prop :=
  IsClassicalMeasure ν ∧ (ν : Measure R2) (fixedSetKleinFour t.subgroup)ᶜ = 0

theorem isClassicalMeasureOfType_def (ν : ProbabilityMeasure R2) (t : ClassicalMeasureType) :
    IsClassicalMeasureOfType ν t =
      (IsClassicalMeasure ν ∧ (ν : Measure R2) (fixedSetKleinFour t.subgroup)ᶜ = 0) := by rfl

@[simp, grind =] theorem isClassicalMeasureOfType_iff {ν : ProbabilityMeasure R2}
    {t : ClassicalMeasureType} :
    IsClassicalMeasureOfType ν t ↔
      IsClassicalMeasure ν ∧ (ν : Measure R2) (fixedSetKleinFour t.subgroup)ᶜ = 0 := by rfl

/-- A classical measure $\nu$ is *purely* of Type $t$ if it is of Type $t$ and not of Type $s$
for any strictly larger isotropy subgroup $H_t < H_s$. -/
def IsPurelyClassicalMeasureOfType (ν : ProbabilityMeasure R2) (t : ClassicalMeasureType) :
    Prop :=
  IsClassicalMeasureOfType ν t ∧
    ∀ s : ClassicalMeasureType, t.subgroup < s.subgroup → ¬ IsClassicalMeasureOfType ν s

theorem isPurelyClassicalMeasureOfType_def (ν : ProbabilityMeasure R2) (t : ClassicalMeasureType) :
    IsPurelyClassicalMeasureOfType ν t = (IsClassicalMeasureOfType ν t ∧
      ∀ s : ClassicalMeasureType, t.subgroup < s.subgroup → ¬ IsClassicalMeasureOfType ν s) := by
  rfl

@[simp, grind =] theorem isPurelyClassicalMeasureOfType_iff {ν : ProbabilityMeasure R2}
    {t : ClassicalMeasureType} :
    IsPurelyClassicalMeasureOfType ν t ↔ IsClassicalMeasureOfType ν t ∧
      ∀ s : ClassicalMeasureType, t.subgroup < s.subgroup → ¬ IsClassicalMeasureOfType ν s := by
  rfl

theorem isClassicalMeasureOfType_type1_of_type0 {ν : ProbabilityMeasure R2}
    (h : IsClassicalMeasureOfType ν .type0) : IsClassicalMeasureOfType ν .type1 :=
  ⟨h.1, measure_mono_null (Set.compl_subset_compl.mpr (fixedSetKleinFour_antitone le_top)) h.2⟩

theorem isClassicalMeasureOfType_type2_of_type0 {ν : ProbabilityMeasure R2}
    (h : IsClassicalMeasureOfType ν .type0) : IsClassicalMeasureOfType ν .type2 :=
  ⟨h.1, measure_mono_null (Set.compl_subset_compl.mpr (fixedSetKleinFour_antitone le_top)) h.2⟩

theorem isClassicalMeasureOfType_type3_of_type1 {ν : ProbabilityMeasure R2}
    (h : IsClassicalMeasureOfType ν .type1) : IsClassicalMeasureOfType ν .type3 :=
  ⟨h.1, by simp [fixedSetKleinFour_bot, (isClassicalMeasure_iff.mp h.1).1]⟩

theorem isClassicalMeasureOfType_type3_of_type2 {ν : ProbabilityMeasure R2}
    (h : IsClassicalMeasureOfType ν .type2) : IsClassicalMeasureOfType ν .type3 :=
  ⟨h.1, by simp [fixedSetKleinFour_bot, (isClassicalMeasure_iff.mp h.1).1]⟩

theorem isClassicalMeasureOfType_type3_iff {ν : ProbabilityMeasure R2} :
    IsClassicalMeasureOfType ν .type3 ↔ IsClassicalMeasure ν := by
  rw [isClassicalMeasureOfType_iff, ClassicalMeasureType.subgroup_type3, fixedSetKleinFour_bot]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (isClassicalMeasure_iff.mp h).1⟩⟩

theorem isClassicalMeasureOfType_type0_iff_type1_and_type2 {ν : ProbabilityMeasure R2} :
    IsClassicalMeasureOfType ν .type0 ↔
      IsClassicalMeasureOfType ν .type1 ∧ IsClassicalMeasureOfType ν .type2 := by
  refine ⟨fun h ↦ ⟨isClassicalMeasureOfType_type1_of_type0 h,
      isClassicalMeasureOfType_type2_of_type0 h⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, ?_⟩⟩
  rw [ClassicalMeasureType.subgroup_type0, ← fixedSetKleinFour_zpowers_chiral_inter_refl,
    Set.compl_inter]
  exact measure_union_null h1.2 h2.2

private lemma not_zpowers_chiral_le_refl :
    ¬ Subgroup.zpowers KleinFour.chiral ≤ Subgroup.zpowers KleinFour.refl := by
  intro hle
  rcases mem_zpowers_kleinFour_iff.mp (hle (Subgroup.mem_zpowers _)) with h | h <;> cases h

private lemma not_zpowers_refl_le_chiral :
    ¬ Subgroup.zpowers KleinFour.refl ≤ Subgroup.zpowers KleinFour.chiral := by
  intro hle
  rcases mem_zpowers_kleinFour_iff.mp (hle (Subgroup.mem_zpowers _)) with h | h <;> cases h

private lemma lt_top_zpowers_chiral : Subgroup.zpowers KleinFour.chiral < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ not_zpowers_refl_le_chiral (h ▸ le_top)

private lemma lt_top_zpowers_refl : Subgroup.zpowers KleinFour.refl < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ not_zpowers_chiral_le_refl (h ▸ le_top)

private lemma bot_lt_zpowers_chiral :
    (⊥ : Subgroup KleinFour) < Subgroup.zpowers KleinFour.chiral :=
  bot_lt_iff_ne_bot.mpr fun h ↦ by
    have : KleinFour.chiral = 1 := by
      rw [← Subgroup.mem_bot (G := KleinFour), ← h]; exact Subgroup.mem_zpowers _
    cases this

private lemma bot_lt_zpowers_refl :
    (⊥ : Subgroup KleinFour) < Subgroup.zpowers KleinFour.refl :=
  bot_lt_iff_ne_bot.mpr fun h ↦ by
    have : KleinFour.refl = 1 := by
      rw [← Subgroup.mem_bot (G := KleinFour), ← h]; exact Subgroup.mem_zpowers _
    cases this

theorem isPurelyClassicalMeasureOfType_pairwise_disjoint {ν : ProbabilityMeasure R2}
    {t₁ t₂ : ClassicalMeasureType} (h₁ : IsPurelyClassicalMeasureOfType ν t₁)
    (h₂ : IsPurelyClassicalMeasureOfType ν t₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂
  · rfl
  · exact absurd h₁.1 (h₂.2 .type0 lt_top_zpowers_chiral)
  · exact absurd h₁.1 (h₂.2 .type0 lt_top_zpowers_refl)
  · exact absurd h₁.1 (h₂.2 .type0 (bot_lt_zpowers_chiral.trans lt_top_zpowers_chiral))
  · exact absurd h₂.1 (h₁.2 .type0 lt_top_zpowers_chiral)
  · rfl
  · exact absurd (isClassicalMeasureOfType_type0_iff_type1_and_type2.mpr ⟨h₁.1, h₂.1⟩)
      (h₁.2 .type0 lt_top_zpowers_chiral)
  · exact absurd h₁.1 (h₂.2 .type1 bot_lt_zpowers_chiral)
  · exact absurd h₂.1 (h₁.2 .type0 lt_top_zpowers_refl)
  · exact absurd (isClassicalMeasureOfType_type0_iff_type1_and_type2.mpr ⟨h₂.1, h₁.1⟩)
      (h₁.2 .type0 lt_top_zpowers_refl)
  · rfl
  · exact absurd h₁.1 (h₂.2 .type2 bot_lt_zpowers_refl)
  · exact absurd h₂.1 (h₁.2 .type0 (bot_lt_zpowers_chiral.trans lt_top_zpowers_chiral))
  · exact absurd h₂.1 (h₁.2 .type1 bot_lt_zpowers_chiral)
  · exact absurd h₂.1 (h₁.2 .type2 bot_lt_zpowers_refl)
  · rfl

/-- Every classical measure is purely of a unique isotropy type $t \in \{0, 1, 2, 3\}$. -/
theorem existsUnique_isPurelyClassicalMeasureOfType {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) :
    ∃! t : ClassicalMeasureType, IsPurelyClassicalMeasureOfType ν t := by
  by_cases h0 : IsClassicalMeasureOfType ν .type0
  · have hp0 : IsPurelyClassicalMeasureOfType ν .type0 :=
      ⟨h0, fun s hs ↦ absurd hs (not_lt_of_ge le_top)⟩
    exact ⟨.type0, hp0, fun t ht ↦ isPurelyClassicalMeasureOfType_pairwise_disjoint ht hp0⟩
  · by_cases h1 : IsClassicalMeasureOfType ν .type1
    · have hp1 : IsPurelyClassicalMeasureOfType ν .type1 := ⟨h1, fun s hs ↦ by
        cases s
        · exact h0
        · exact absurd hs (lt_irrefl _)
        · exact absurd hs.le not_zpowers_chiral_le_refl
        · exact absurd hs (not_lt_of_ge bot_le)⟩
      exact ⟨.type1, hp1, fun t ht ↦ isPurelyClassicalMeasureOfType_pairwise_disjoint ht hp1⟩
    · by_cases h2 : IsClassicalMeasureOfType ν .type2
      · have hp2 : IsPurelyClassicalMeasureOfType ν .type2 := ⟨h2, fun s hs ↦ by
          cases s
          · exact h0
          · exact absurd hs.le not_zpowers_refl_le_chiral
          · exact absurd hs (lt_irrefl _)
          · exact absurd hs (not_lt_of_ge bot_le)⟩
        exact ⟨.type2, hp2, fun t ht ↦ isPurelyClassicalMeasureOfType_pairwise_disjoint ht hp2⟩
      · have hp3 : IsPurelyClassicalMeasureOfType ν .type3 :=
          ⟨isClassicalMeasureOfType_type3_iff.mpr hν, fun s hs ↦ by
            cases s
            · exact h0
            · exact h1
            · exact h2
            · exact absurd hs (lt_irrefl _)⟩
        exact ⟨.type3, hp3, fun t ht ↦ isPurelyClassicalMeasureOfType_pairwise_disjoint ht hp3⟩

/-- `nuZero` is a Purely Type 0 classical measure witness. -/
theorem isPurelyClassicalMeasureOfType_nuZero :
    IsPurelyClassicalMeasureOfType nuZero .type0 := by
  refine ⟨⟨isClassicalMeasure_nuZero, ?_⟩, fun s hs ↦ absurd hs (not_lt_of_ge le_top)⟩
  rw [ClassicalMeasureType.subgroup_type0, fixedSetKleinFour_top, nuZero_def,
    diracProba_toMeasure_apply' _
      (measurableSet_singleton (vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2))).compl]
  have hhalf : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero]
    nlinarith [Real.sq_sqrt two_pos.le]
  simp [hhalf]

/-- `nuPlus` is a Purely Type 1 classical measure witness. -/
theorem isPurelyClassicalMeasureOfType_nuPlus :
    IsPurelyClassicalMeasureOfType nuPlus .type1 := by
  refine ⟨⟨isClassicalMeasure_nuPlus, ?_⟩, fun s hs hst ↦ ?_⟩
  · rw [ClassicalMeasureType.subgroup_type1, nuPlus_toMeasure, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (isClosed_fixedSetKleinFour _).measurableSet.compl,
      Measure.dirac_apply' _ (isClosed_fixedSetKleinFour _).measurableSet.compl,
      fixedSetKleinFour_zpowers_chiral]
    simp [Real.sqrt_nonneg]
  · cases s
    · have hmem : vec2 0 0 ∈ (fixedSetKleinFour ⊤)ᶜ := by
        rw [Set.mem_compl_iff, fixedSetKleinFour_top, Set.mem_singleton_iff]
        intro h; have h0 := congrArg (fun p : R2 ↦ p 0) h
        simp only [vec2_zero] at h0; linarith [Real.sqrt_pos.mpr two_pos]
      have hpos : 0 < (nuPlus : Measure R2) (fixedSetKleinFour ⊤)ᶜ := by
        rw [nuPlus_toMeasure, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (isClosed_fixedSetKleinFour ⊤).measurableSet.compl,
          Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by norm_num)) le_self_add
      exact hpos.ne' hst.2
    · exact absurd hs (lt_irrefl _)
    · exact not_zpowers_chiral_le_refl hs.le
    · exact absurd hs (not_lt_of_ge bot_le)

/-- `nuMinus` is a Purely Type 2 classical measure witness. -/
theorem isPurelyClassicalMeasureOfType_nuMinus :
    IsPurelyClassicalMeasureOfType nuMinus .type2 := by
  refine ⟨⟨isClassicalMeasure_nuMinus, ?_⟩, fun s hs hst ↦ ?_⟩
  · rw [ClassicalMeasureType.subgroup_type2, nuMinus_toMeasure, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (isClosed_fixedSetKleinFour _).measurableSet.compl,
      Measure.dirac_apply' _ (isClosed_fixedSetKleinFour _).measurableSet.compl,
      fixedSetKleinFour_zpowers_refl]
    simp [Real.sqrt_nonneg]
  · cases s
    · have hmem : vec2 0 (Real.sqrt 2) ∈ (fixedSetKleinFour ⊤)ᶜ := by
        rw [Set.mem_compl_iff, fixedSetKleinFour_top, Set.mem_singleton_iff]
        intro h; have h0 := congrArg (fun p : R2 ↦ p 0) h
        simp only [vec2_zero] at h0; linarith [Real.sqrt_pos.mpr two_pos]
      have hpos : 0 < (nuMinus : Measure R2) (fixedSetKleinFour ⊤)ᶜ := by
        rw [nuMinus_toMeasure, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (isClosed_fixedSetKleinFour ⊤).measurableSet.compl,
          Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by norm_num)) le_self_add
      exact hpos.ne' hst.2
    · exact not_zpowers_refl_le_chiral hs.le
    · exact absurd hs (lt_irrefl _)
    · exact absurd hs (not_lt_of_ge bot_le)

/-- Generic four-orbit classical measure $\frac{1}{4}\sum_{g \in \mathbf{V}_4}
\delta_{g \cdot (0, \sqrt{2}/2)}$ witnessing Purely Type 3. -/
noncomputable def nuFourOrbit : ProbabilityMeasure R2 :=
  symmetrizeDirac (vec2 0 (Real.sqrt 2 / 2))

theorem nuFourOrbit_def : nuFourOrbit = symmetrizeDirac (vec2 0 (Real.sqrt 2 / 2)) := by rfl

theorem isPurelyClassicalMeasureOfType_nuFourOrbit :
    IsPurelyClassicalMeasureOfType nuFourOrbit .type3 := by
  have hcl : IsClassicalMeasure nuFourOrbit := by
    rw [nuFourOrbit_def]
    refine isClassicalMeasure_symmetrizeDirac ?_
    rw [mem_classicalSquare_iff, vec2_zero, vec2_one]
    exact ⟨⟨le_rfl, Real.sqrt_nonneg 2⟩, ⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩⟩
  have hmeas_pos {S : Set R2} (hS : MeasurableSet S) (hmem : vec2 0 (Real.sqrt 2 / 2) ∈ S) :
      (nuFourOrbit : Measure R2) S ≠ 0 := by
    intro h0
    rw [nuFourOrbit_def, symmetrizeDirac_def, symmetrizeClassical_toMeasure, smul_apply,
      smul_eq_mul, sum_kleinFour_measure_apply] at h0
    have hsum : (∑ g : KleinFour, ((diracProba (vec2 0 (Real.sqrt 2 / 2)) : Measure R2).map
        (fun p ↦ g • p)) S) = 0 := by
      rcases mul_eq_zero.mp h0 with hinv | hsum
      · simp at hinv
      · exact hsum
    have hid_le : ((diracProba (vec2 0 (Real.sqrt 2 / 2)) : Measure R2).map
          (fun p ↦ KleinFour.id • p)) S ≤
        ∑ g : KleinFour, ((diracProba (vec2 0 (Real.sqrt 2 / 2)) : Measure R2).map
          (fun p ↦ g • p)) S :=
      Finset.single_le_sum
        (f := fun g : KleinFour ↦
          ((diracProba (vec2 0 (Real.sqrt 2 / 2)) : Measure R2).map (fun p ↦ g • p)) S)
        (fun _ _ ↦ zero_le) (Finset.mem_univ KleinFour.id)
    rw [hsum, nonpos_iff_eq_zero, Measure.map_apply (measurable_kleinFour_smul .id) hS,
      diracProba_toMeasure_apply' _ (hS.preimage (measurable_kleinFour_smul .id))] at hid_le
    simp [hmem] at hid_le
  refine ⟨isClassicalMeasureOfType_type3_iff.mpr hcl, fun s hs hst ↦ ?_⟩
  cases s
  · exact hmeas_pos (isClosed_fixedSetKleinFour ⊤).measurableSet.compl
      (by rw [Set.mem_compl_iff, fixedSetKleinFour_top, Set.mem_singleton_iff]
          intro h; have h0 := congrArg (fun p : R2 ↦ p 0) h
          simp only [vec2_zero] at h0; linarith [Real.sqrt_pos.mpr two_pos]) hst.2
  · exact hmeas_pos (isClosed_fixedSetKleinFour _).measurableSet.compl
      (by rw [Set.mem_compl_iff, ClassicalMeasureType.subgroup_type1,
            fixedSetKleinFour_zpowers_chiral, Set.mem_ofPred_eq]
          rintro ⟨_, heq⟩; simp only [vec2_zero, vec2_one] at heq
          linarith [Real.sqrt_pos.mpr two_pos]) hst.2
  · exact hmeas_pos (isClosed_fixedSetKleinFour _).measurableSet.compl
      (by rw [Set.mem_compl_iff, ClassicalMeasureType.subgroup_type2,
            fixedSetKleinFour_zpowers_refl, Set.mem_ofPred_eq]
          rintro ⟨_, hsum⟩; simp only [vec2_zero, vec2_one, zero_add] at hsum
          linarith [Real.sqrt_pos.mpr two_pos]) hst.2
  · exact lt_irrefl _ hs

end Papers.arxiv_2603_28853
