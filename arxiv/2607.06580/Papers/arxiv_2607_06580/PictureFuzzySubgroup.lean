module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiwo O. Sangodapo, "Picture Fuzzy
   Multigroups", arXiv:2607.06580 (v1), https://arxiv.org/abs/2607.06580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.PictureFuzzy.Basic
public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.FuzzySubgroup

/-!
# Picture Fuzzy Subgroups, Cosets, Normal Subgroups, and `(r, s, t)`-Cuts

This module formalizes Section 2 (Definitions 2.6–2.10, Remark 2.1, Theorems 2.1 and 2.2) of
Taiwo O. Sangodapo, *Picture Fuzzy Multigroups* (`PFMG.tex`, `arXiv:2607.06580v1`), on canonical
`PictureFuzzy.PFS` and `Subgroup` carriers:

- **Picture fuzzy subgroups** (`IsPictureFuzzySubgroup`, `PictureFuzzySubgroup`): Dogra–Pal
  picture fuzzy subgroups `Q : PictureFuzzy.PFS G` closed under multiplication
  (`min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b)`, `min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b)`,
  `Q.neg (a * b) ≤ max (Q.neg a) (Q.neg b)`) and inversion (`Q.pos a ≤ Q.pos a⁻¹`,
  `Q.neu a ≤ Q.neu a⁻¹`, `Q.neg a⁻¹ ≤ Q.neg a`), together with inversion invariance (`pos_inv`,
  `neu_inv`, `neg_inv`), identity extremality (`pos_le_one`, `neu_le_one`, `one_le_neg`), and
  the single-inequality `a * b⁻¹` characterization (`isPictureFuzzySubgroup_iff_mul_inv`).
- **Picture fuzzy cosets and normality** (`leftCoset`, `rightCoset`,
  `IsNormalPictureFuzzySubgroup`, `NormalPictureFuzzySubgroup`): left and right picture fuzzy
  cosets `aQ` and `Qa`, equality of left and right cosets, and equivalence with conjugation
  invariance `Q.pos (u⁻¹ * a * u) = Q.pos a`, `Q.neu (u⁻¹ * a * u) = Q.neu a`, and
  `Q.neg (u⁻¹ * a * u) = Q.neg a` (`isNormalPictureFuzzySubgroup_iff_conj`).
- **`(r, s, t)`-cut subgroups and cut-set properties** (`PictureFuzzySubgroup.cutSubgroup`,
  `isPictureFuzzySubgroup_iff_cutSet_subgroup`, `pfs_cutSet_summary`): subgroup structure on
  nonempty `(r, s, t)`-cut sets and the seven cut-set properties of `PictureFuzzy.PFS`.
- **Non-abelian witnesses on `Equiv.Perm (Fin 3)`** (`NormalPictureFuzzySubgroup.permFinThreeAlt`,
  `PictureFuzzySubgroup.permFinThreeSwap`): genuine picture fuzzy subgroups on $S_3$ with
  strictly positive positive, neutral, negative, and refusal membership grades separating normal
  from non-normal picture fuzzy subgroups.

## Main declarations

- `IsPictureFuzzySubgroup`, `isPictureFuzzySubgroup_iff`, `isPictureFuzzySubgroup_iff_mul_inv`.
- `PictureFuzzySubgroup`, `PictureFuzzySubgroup.instPartialOrder`,
  `PictureFuzzySubgroup.cutSubgroup`, `PictureFuzzySubgroup.ofSubgroup`.
- `leftCoset`, `rightCoset`, `IsNormalPictureFuzzySubgroup`, `NormalPictureFuzzySubgroup`,
  `isNormalPictureFuzzySubgroup_iff_conj`, `NormalPictureFuzzySubgroup.ofNormal`.
- `isPictureFuzzySubgroup_iff_cutSet_subgroup`, `pfs_cutSet_summary`.
- `NormalPictureFuzzySubgroup.permFinThreeAlt`, `PictureFuzzySubgroup.permFinThreeSwap`,
  `PictureFuzzySubgroup.not_isNormalPictureFuzzySubgroup_permFinThreeSwap`.

## Source correspondence

All references correspond to `PFMG.tex` (`arXiv:2607.06580v1`):

- Definition 2.6 (`PFMG.tex:122-124`): `IsPictureFuzzySubgroup`, `PictureFuzzySubgroup`,
  `IsPictureFuzzySubgroup.pos_inv`, `IsPictureFuzzySubgroup.neu_inv`,
  `IsPictureFuzzySubgroup.neg_inv`, `IsPictureFuzzySubgroup.pos_le_one`,
  `IsPictureFuzzySubgroup.neu_le_one`, `IsPictureFuzzySubgroup.one_le_neg`,
  `IsPictureFuzzySubgroup.min_le_pos_mul_inv`, `IsPictureFuzzySubgroup.min_le_neu_mul_inv`,
  `IsPictureFuzzySubgroup.neg_mul_inv_le_max`, `isPictureFuzzySubgroup_iff_mul_inv`.
- Definition 2.7 (`PFMG.tex:126-128`): `leftCoset`.
- Definition 2.8 (`PFMG.tex:130-132`): `rightCoset`.
- Definition 2.9 (`PFMG.tex:134-136`): `IsNormalPictureFuzzySubgroup`,
  `NormalPictureFuzzySubgroup`.
- Remark 2.1 (`PFMG.tex:137-139`): `isNormalPictureFuzzySubgroup_iff_conj`.
- Definition 2.10 (`PFMG.tex:143-145`): `PictureFuzzy.PFS.cutSet`.
- Theorem 2.1 (`PFMG.tex:147-149`): `PictureFuzzySubgroup.cutSubgroup`,
  `isPictureFuzzySubgroup_iff_cutSet_subgroup`.
- Theorem 2.2 (`PFMG.tex:151-161`): `pfs_cutSet_summary`.
-/

@[expose] public section

namespace Papers.arxiv_2607_06580

section PictureFuzzySubgroupPred

variable {G : Type*} [Group G]

/-- A picture fuzzy set `Q : PictureFuzzy.PFS G` is a picture fuzzy subgroup of `G`
(Definition 2.6 of `PFMG.tex`) if for all `a, b : G`:
1. `min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b)`, `min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b)`, and
   `Q.neg (a * b) ≤ max (Q.neg a) (Q.neg b)`;
2. `Q.pos a ≤ Q.pos a⁻¹`, `Q.neu a ≤ Q.neu a⁻¹`, and `Q.neg a⁻¹ ≤ Q.neg a`. -/
def IsPictureFuzzySubgroup (Q : PictureFuzzy.PFS G) : Prop :=
  (∀ a b : G, min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b) ∧
    min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b) ∧
    Q.neg (a * b) ≤ max (Q.neg a) (Q.neg b)) ∧
  (∀ a : G, Q.pos a ≤ Q.pos a⁻¹ ∧ Q.neu a ≤ Q.neu a⁻¹ ∧ Q.neg a⁻¹ ≤ Q.neg a)

/-- Simp characterization of `IsPictureFuzzySubgroup`. -/
@[simp, grind =] lemma isPictureFuzzySubgroup_iff {Q : PictureFuzzy.PFS G} :
    IsPictureFuzzySubgroup Q ↔
      (∀ a b : G, min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b) ∧
        min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b) ∧
        Q.neg (a * b) ≤ max (Q.neg a) (Q.neg b)) ∧
      (∀ a : G, Q.pos a ≤ Q.pos a⁻¹ ∧ Q.neu a ≤ Q.neu a⁻¹ ∧ Q.neg a⁻¹ ≤ Q.neg a) :=
  Iff.rfl

/-- Positive membership grade of a picture fuzzy subgroup is invariant under inversion. -/
theorem IsPictureFuzzySubgroup.pos_inv {Q : PictureFuzzy.PFS G} (hQ : IsPictureFuzzySubgroup Q)
    (a : G) : Q.pos a⁻¹ = Q.pos a :=
  le_antisymm (by simpa using (hQ.2 a⁻¹).1) (hQ.2 a).1

/-- Neutral membership grade of a picture fuzzy subgroup is invariant under inversion. -/
theorem IsPictureFuzzySubgroup.neu_inv {Q : PictureFuzzy.PFS G} (hQ : IsPictureFuzzySubgroup Q)
    (a : G) : Q.neu a⁻¹ = Q.neu a :=
  le_antisymm (by simpa using (hQ.2 a⁻¹).2.1) (hQ.2 a).2.1

/-- Negative membership grade of a picture fuzzy subgroup is invariant under inversion. -/
theorem IsPictureFuzzySubgroup.neg_inv {Q : PictureFuzzy.PFS G} (hQ : IsPictureFuzzySubgroup Q)
    (a : G) : Q.neg a⁻¹ = Q.neg a :=
  le_antisymm (hQ.2 a).2.2 (by simpa using (hQ.2 a⁻¹).2.2)

/-- Positive membership grade of a picture fuzzy subgroup attains its maximum at `1 : G`. -/
theorem IsPictureFuzzySubgroup.pos_le_one {Q : PictureFuzzy.PFS G} (hQ : IsPictureFuzzySubgroup Q)
    (a : G) : Q.pos a ≤ Q.pos 1 := by
  have h := (hQ.1 a a⁻¹).1
  rw [mul_inv_cancel, hQ.pos_inv a, min_self] at h
  exact h

/-- Neutral membership grade of a picture fuzzy subgroup attains its maximum at `1 : G`. -/
theorem IsPictureFuzzySubgroup.neu_le_one {Q : PictureFuzzy.PFS G} (hQ : IsPictureFuzzySubgroup Q)
    (a : G) : Q.neu a ≤ Q.neu 1 := by
  have h := (hQ.1 a a⁻¹).2.1
  rw [mul_inv_cancel, hQ.neu_inv a, min_self] at h
  exact h

/-- Negative membership grade of a picture fuzzy subgroup attains its minimum at `1 : G`. -/
theorem IsPictureFuzzySubgroup.one_le_neg {Q : PictureFuzzy.PFS G} (hQ : IsPictureFuzzySubgroup Q)
    (a : G) : Q.neg 1 ≤ Q.neg a := by
  have h := (hQ.1 a a⁻¹).2.2
  rw [mul_inv_cancel, hQ.neg_inv a, max_self] at h
  exact h

/-- Quotient inequality for the positive grade of a picture fuzzy subgroup. -/
theorem IsPictureFuzzySubgroup.min_le_pos_mul_inv {Q : PictureFuzzy.PFS G}
    (hQ : IsPictureFuzzySubgroup Q) (a b : G) : min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b⁻¹) := by
  simpa [hQ.pos_inv b] using (hQ.1 a b⁻¹).1

/-- Quotient inequality for the neutral grade of a picture fuzzy subgroup. -/
theorem IsPictureFuzzySubgroup.min_le_neu_mul_inv {Q : PictureFuzzy.PFS G}
    (hQ : IsPictureFuzzySubgroup Q) (a b : G) : min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b⁻¹) := by
  simpa [hQ.neu_inv b] using (hQ.1 a b⁻¹).2.1

/-- Quotient inequality for the negative grade of a picture fuzzy subgroup. -/
theorem IsPictureFuzzySubgroup.neg_mul_inv_le_max {Q : PictureFuzzy.PFS G}
    (hQ : IsPictureFuzzySubgroup Q) (a b : G) : Q.neg (a * b⁻¹) ≤ max (Q.neg a) (Q.neg b) := by
  simpa [hQ.neg_inv b] using (hQ.1 a b⁻¹).2.2

/-- Single-condition `a * b⁻¹` characterization of picture fuzzy subgroups
(Definition 2.6 of `PFMG.tex`). -/
theorem isPictureFuzzySubgroup_iff_mul_inv (Q : PictureFuzzy.PFS G) :
    IsPictureFuzzySubgroup Q ↔
      ∀ a b : G, min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b⁻¹) ∧
        min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b⁻¹) ∧
        Q.neg (a * b⁻¹) ≤ max (Q.neg a) (Q.neg b) := by
  refine ⟨fun hQ a b ↦ ⟨hQ.min_le_pos_mul_inv a b, hQ.min_le_neu_mul_inv a b,
    hQ.neg_mul_inv_le_max a b⟩, fun h ↦ ?_⟩
  have hone : ∀ a : G, Q.pos a ≤ Q.pos 1 ∧ Q.neu a ≤ Q.neu 1 ∧ Q.neg 1 ≤ Q.neg a := by
    intro a
    have haa := h a a
    rw [mul_inv_cancel, min_self, min_self, max_self] at haa
    exact haa
  have hinv : ∀ a : G, Q.pos a ≤ Q.pos a⁻¹ ∧ Q.neu a ≤ Q.neu a⁻¹ ∧ Q.neg a⁻¹ ≤ Q.neg a := by
    intro a
    have h1a := h 1 a
    rw [one_mul, min_eq_right (hone a).1, min_eq_right (hone a).2.1,
      max_eq_right (hone a).2.2] at h1a
    exact h1a
  refine ⟨fun a b ↦ ?_, hinv⟩
  have hab := h a b⁻¹
  rw [inv_inv] at hab
  have hp : Q.pos b⁻¹ = Q.pos b :=
    le_antisymm (by simpa using (hinv b⁻¹).1) (hinv b).1
  have hn : Q.neu b⁻¹ = Q.neu b :=
    le_antisymm (by simpa using (hinv b⁻¹).2.1) (hinv b).2.1
  have hg : Q.neg b⁻¹ = Q.neg b :=
    le_antisymm (hinv b).2.2 (by simpa using (hinv b⁻¹).2.2)
  simpa [hp, hn, hg] using hab

end PictureFuzzySubgroupPred

/-- A bundled picture fuzzy subgroup of a group `G` (Definition 2.6 of `PFMG.tex`). -/
@[ext]
structure PictureFuzzySubgroup (G : Type*) [Group G] extends PictureFuzzy.PFS G where
  /-- The underlying picture fuzzy set satisfies the picture fuzzy subgroup axioms. -/
  isPictureFuzzySubgroup' : IsPictureFuzzySubgroup toPFS

namespace PictureFuzzySubgroup

variable {G : Type*} [Group G]

/-- Pointwise inclusion partial order on `PictureFuzzySubgroup G` inherited from
`PictureFuzzy.PFS G`. -/
instance instPartialOrder : PartialOrder (PictureFuzzySubgroup G) where
  le Q R := Q.toPFS ≤ R.toPFS
  le_refl _ := le_rfl
  le_trans _ _ _ hQR hRS := hQR.trans hRS
  le_antisymm Q R hQR hRQ := by
    have h : Q.toPFS = R.toPFS := le_antisymm hQR hRQ
    cases Q; cases R; cases h; rfl

/-- Order characterization on `PictureFuzzySubgroup G`. -/
@[simp, grind =] lemma le_iff {Q R : PictureFuzzySubgroup G} :
    Q ≤ R ↔ Q.toPFS ≤ R.toPFS := Iff.rfl

/-- Positive grade of a constructed `PictureFuzzySubgroup.mk`. -/
@[simp] lemma pos_mk (Q : PictureFuzzy.PFS G) (hQ : IsPictureFuzzySubgroup Q) (a : G) :
    (PictureFuzzySubgroup.mk Q hQ).pos a = Q.pos a := rfl

/-- Neutral grade of a constructed `PictureFuzzySubgroup.mk`. -/
@[simp] lemma neu_mk (Q : PictureFuzzy.PFS G) (hQ : IsPictureFuzzySubgroup Q) (a : G) :
    (PictureFuzzySubgroup.mk Q hQ).neu a = Q.neu a := rfl

/-- Negative grade of a constructed `PictureFuzzySubgroup.mk`. -/
@[simp] lemma neg_mk (Q : PictureFuzzy.PFS G) (hQ : IsPictureFuzzySubgroup Q) (a : G) :
    (PictureFuzzySubgroup.mk Q hQ).neg a = Q.neg a := rfl

/-- Every `PictureFuzzySubgroup G` satisfies `IsPictureFuzzySubgroup`. -/
lemma isPictureFuzzySubgroup (Q : PictureFuzzySubgroup G) : IsPictureFuzzySubgroup Q.toPFS :=
  Q.isPictureFuzzySubgroup'

/-- Multiplication lower bound on positive grades of a `PictureFuzzySubgroup`. -/
lemma min_le_pos_mul (Q : PictureFuzzySubgroup G) (a b : G) :
    min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b) :=
  (Q.isPictureFuzzySubgroup'.1 a b).1

/-- Multiplication lower bound on neutral grades of a `PictureFuzzySubgroup`. -/
lemma min_le_neu_mul (Q : PictureFuzzySubgroup G) (a b : G) :
    min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b) :=
  (Q.isPictureFuzzySubgroup'.1 a b).2.1

/-- Multiplication upper bound on negative grades of a `PictureFuzzySubgroup`. -/
lemma neg_mul_le_max (Q : PictureFuzzySubgroup G) (a b : G) :
    Q.neg (a * b) ≤ max (Q.neg a) (Q.neg b) :=
  (Q.isPictureFuzzySubgroup'.1 a b).2.2

/-- Inversion invariance of positive grades of a `PictureFuzzySubgroup`. -/
@[simp, grind =] lemma pos_inv (Q : PictureFuzzySubgroup G) (a : G) : Q.pos a⁻¹ = Q.pos a :=
  Q.isPictureFuzzySubgroup'.pos_inv a

/-- Inversion invariance of neutral grades of a `PictureFuzzySubgroup`. -/
@[simp, grind =] lemma neu_inv (Q : PictureFuzzySubgroup G) (a : G) : Q.neu a⁻¹ = Q.neu a :=
  Q.isPictureFuzzySubgroup'.neu_inv a

/-- Inversion invariance of negative grades of a `PictureFuzzySubgroup`. -/
@[simp, grind =] lemma neg_inv (Q : PictureFuzzySubgroup G) (a : G) : Q.neg a⁻¹ = Q.neg a :=
  Q.isPictureFuzzySubgroup'.neg_inv a

/-- Identity maximum bound on positive grades of a `PictureFuzzySubgroup`. -/
lemma pos_le_one (Q : PictureFuzzySubgroup G) (a : G) : Q.pos a ≤ Q.pos 1 :=
  Q.isPictureFuzzySubgroup'.pos_le_one a

/-- Identity maximum bound on neutral grades of a `PictureFuzzySubgroup`. -/
lemma neu_le_one (Q : PictureFuzzySubgroup G) (a : G) : Q.neu a ≤ Q.neu 1 :=
  Q.isPictureFuzzySubgroup'.neu_le_one a

/-- Identity minimum bound on negative grades of a `PictureFuzzySubgroup`. -/
lemma one_le_neg (Q : PictureFuzzySubgroup G) (a : G) : Q.neg 1 ≤ Q.neg a :=
  Q.isPictureFuzzySubgroup'.one_le_neg a

/-- Quotient lower bound on positive grades of a `PictureFuzzySubgroup`. -/
lemma min_le_pos_mul_inv (Q : PictureFuzzySubgroup G) (a b : G) :
    min (Q.pos a) (Q.pos b) ≤ Q.pos (a * b⁻¹) :=
  Q.isPictureFuzzySubgroup'.min_le_pos_mul_inv a b

/-- Quotient lower bound on neutral grades of a `PictureFuzzySubgroup`. -/
lemma min_le_neu_mul_inv (Q : PictureFuzzySubgroup G) (a b : G) :
    min (Q.neu a) (Q.neu b) ≤ Q.neu (a * b⁻¹) :=
  Q.isPictureFuzzySubgroup'.min_le_neu_mul_inv a b

/-- Quotient upper bound on negative grades of a `PictureFuzzySubgroup`. -/
lemma neg_mul_inv_le_max (Q : PictureFuzzySubgroup G) (a b : G) :
    Q.neg (a * b⁻¹) ≤ max (Q.neg a) (Q.neg b) :=
  Q.isPictureFuzzySubgroup'.neg_mul_inv_le_max a b

/-- Two-valued picture fuzzy subgroup induced by a crisp subgroup `H ≤ G` with grades
`(p₁, n₁, g₁)` on `H` and `(p₀, n₀, g₀)` off `H` satisfying `p₀ ≤ p₁`, `n₀ ≤ n₁`, `g₁ ≤ g₀`. -/
noncomputable def ofSubgroup (H : Subgroup G) (p₁ n₁ g₁ p₀ n₀ g₀ : ℝ)
    (hp₁ : 0 ≤ p₁) (hn₁ : 0 ≤ n₁) (hg₁ : 0 ≤ g₁) (hsum₁ : p₁ + n₁ + g₁ ≤ 1)
    (hp₀ : 0 ≤ p₀) (hn₀ : 0 ≤ n₀) (hg₀ : 0 ≤ g₀) (hsum₀ : p₀ + n₀ + g₀ ≤ 1)
    (hp : p₀ ≤ p₁) (hn : n₀ ≤ n₁) (hg : g₁ ≤ g₀) : PictureFuzzySubgroup G where
  pos x := by classical exact if x ∈ H then p₁ else p₀
  neu x := by classical exact if x ∈ H then n₁ else n₀
  neg x := by classical exact if x ∈ H then g₁ else g₀
  pos_nonneg x := by classical split_ifs <;> assumption
  neu_nonneg x := by classical split_ifs <;> assumption
  neg_nonneg x := by classical split_ifs <;> assumption
  pos_add_neu_add_neg_le_one x := by classical split_ifs <;> assumption
  isPictureFuzzySubgroup' := by
    classical
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
      · simp [ha, hb, H.mul_mem ha hb]
      · by_cases hab : a * b ∈ H <;> simp [ha, hb, hab, hp, hn, hg]
      · by_cases hab : a * b ∈ H <;> simp [ha, hb, hab, hp, hn, hg]
      · by_cases hab : a * b ∈ H <;> simp [ha, hb, hab, hp, hn, hg]
    · by_cases ha : a ∈ H
      · simp [ha, H.inv_mem ha]
      · have hai : a⁻¹ ∉ H := fun h ↦ ha (inv_inv a ▸ H.inv_mem h)
        simp [ha, hai]

/-- Positive grade of `PictureFuzzySubgroup.ofSubgroup` at `x ∈ H`. -/
@[simp] lemma ofSubgroup_pos_of_mem {H : Subgroup G} {p₁ n₁ g₁ p₀ n₀ g₀ : ℝ}
    {hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg} {x : G} (hx : x ∈ H) :
    (ofSubgroup H p₁ n₁ g₁ p₀ n₀ g₀ hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg).pos x = p₁ := by
  classical simp [ofSubgroup, hx]

/-- Neutral grade of `PictureFuzzySubgroup.ofSubgroup` at `x ∈ H`. -/
@[simp] lemma ofSubgroup_neu_of_mem {H : Subgroup G} {p₁ n₁ g₁ p₀ n₀ g₀ : ℝ}
    {hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg} {x : G} (hx : x ∈ H) :
    (ofSubgroup H p₁ n₁ g₁ p₀ n₀ g₀ hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg).neu x = n₁ := by
  classical simp [ofSubgroup, hx]

/-- Negative grade of `PictureFuzzySubgroup.ofSubgroup` at `x ∈ H`. -/
@[simp] lemma ofSubgroup_neg_of_mem {H : Subgroup G} {p₁ n₁ g₁ p₀ n₀ g₀ : ℝ}
    {hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg} {x : G} (hx : x ∈ H) :
    (ofSubgroup H p₁ n₁ g₁ p₀ n₀ g₀ hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg).neg x = g₁ := by
  classical simp [ofSubgroup, hx]

/-- Positive grade of `PictureFuzzySubgroup.ofSubgroup` at `x ∉ H`. -/
@[simp] lemma ofSubgroup_pos_of_notMem {H : Subgroup G} {p₁ n₁ g₁ p₀ n₀ g₀ : ℝ}
    {hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg} {x : G} (hx : x ∉ H) :
    (ofSubgroup H p₁ n₁ g₁ p₀ n₀ g₀ hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg).pos x = p₀ := by
  classical simp [ofSubgroup, hx]

/-- Neutral grade of `PictureFuzzySubgroup.ofSubgroup` at `x ∉ H`. -/
@[simp] lemma ofSubgroup_neu_of_notMem {H : Subgroup G} {p₁ n₁ g₁ p₀ n₀ g₀ : ℝ}
    {hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg} {x : G} (hx : x ∉ H) :
    (ofSubgroup H p₁ n₁ g₁ p₀ n₀ g₀ hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg).neu x = n₀ := by
  classical simp [ofSubgroup, hx]

/-- Negative grade of `PictureFuzzySubgroup.ofSubgroup` at `x ∉ H`. -/
@[simp] lemma ofSubgroup_neg_of_notMem {H : Subgroup G} {p₁ n₁ g₁ p₀ n₀ g₀ : ℝ}
    {hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg} {x : G} (hx : x ∉ H) :
    (ofSubgroup H p₁ n₁ g₁ p₀ n₀ g₀ hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg).neg x = g₀ := by
  classical simp [ofSubgroup, hx]

end PictureFuzzySubgroup

section CosetsAndNormality

variable {G : Type*} [Group G]

/-- The picture fuzzy left coset `aQ` of `Q : PictureFuzzy.PFS G` by `a : G`, defined by
`(aQ)(u) = Q(a⁻¹ * u)` (Definition 2.7 of `PFMG.tex`). -/
def leftCoset (a : G) (Q : PictureFuzzy.PFS G) : PictureFuzzy.PFS G where
  pos u := Q.pos (a⁻¹ * u)
  neu u := Q.neu (a⁻¹ * u)
  neg u := Q.neg (a⁻¹ * u)
  pos_nonneg u := Q.pos_nonneg (a⁻¹ * u)
  neu_nonneg u := Q.neu_nonneg (a⁻¹ * u)
  neg_nonneg u := Q.neg_nonneg (a⁻¹ * u)
  pos_add_neu_add_neg_le_one u := Q.pos_add_neu_add_neg_le_one (a⁻¹ * u)

/-- Positive membership grade of `leftCoset a Q`. -/
@[simp, grind =] lemma pos_leftCoset (a : G) (Q : PictureFuzzy.PFS G) (u : G) :
    (leftCoset a Q).pos u = Q.pos (a⁻¹ * u) := rfl

/-- Neutral membership grade of `leftCoset a Q`. -/
@[simp, grind =] lemma neu_leftCoset (a : G) (Q : PictureFuzzy.PFS G) (u : G) :
    (leftCoset a Q).neu u = Q.neu (a⁻¹ * u) := rfl

/-- Negative membership grade of `leftCoset a Q`. -/
@[simp, grind =] lemma neg_leftCoset (a : G) (Q : PictureFuzzy.PFS G) (u : G) :
    (leftCoset a Q).neg u = Q.neg (a⁻¹ * u) := rfl

/-- The picture fuzzy right coset `Qa` of `Q : PictureFuzzy.PFS G` by `a : G`, defined by
`(Qa)(u) = Q(u * a⁻¹)` (Definition 2.8 of `PFMG.tex`). -/
def rightCoset (Q : PictureFuzzy.PFS G) (a : G) : PictureFuzzy.PFS G where
  pos u := Q.pos (u * a⁻¹)
  neu u := Q.neu (u * a⁻¹)
  neg u := Q.neg (u * a⁻¹)
  pos_nonneg u := Q.pos_nonneg (u * a⁻¹)
  neu_nonneg u := Q.neu_nonneg (u * a⁻¹)
  neg_nonneg u := Q.neg_nonneg (u * a⁻¹)
  pos_add_neu_add_neg_le_one u := Q.pos_add_neu_add_neg_le_one (u * a⁻¹)

/-- Positive membership grade of `rightCoset Q a`. -/
@[simp, grind =] lemma pos_rightCoset (Q : PictureFuzzy.PFS G) (a u : G) :
    (rightCoset Q a).pos u = Q.pos (u * a⁻¹) := rfl

/-- Neutral membership grade of `rightCoset Q a`. -/
@[simp, grind =] lemma neu_rightCoset (Q : PictureFuzzy.PFS G) (a u : G) :
    (rightCoset Q a).neu u = Q.neu (u * a⁻¹) := rfl

/-- Negative membership grade of `rightCoset Q a`. -/
@[simp, grind =] lemma neg_rightCoset (Q : PictureFuzzy.PFS G) (a u : G) :
    (rightCoset Q a).neg u = Q.neg (u * a⁻¹) := rfl

/-- A picture fuzzy set `Q : PictureFuzzy.PFS G` is a normal picture fuzzy subgroup of `G`
(Definition 2.9 of `PFMG.tex`) if it is a picture fuzzy subgroup whose left and right picture
fuzzy cosets coincide: `rightCoset Q a = leftCoset a Q` for all `a : G`. -/
def IsNormalPictureFuzzySubgroup (Q : PictureFuzzy.PFS G) : Prop :=
  IsPictureFuzzySubgroup Q ∧ ∀ a : G, rightCoset Q a = leftCoset a Q

/-- Simp characterization of `IsNormalPictureFuzzySubgroup`. -/
@[simp, grind =] lemma isNormalPictureFuzzySubgroup_iff {Q : PictureFuzzy.PFS G} :
    IsNormalPictureFuzzySubgroup Q ↔
      IsPictureFuzzySubgroup Q ∧ ∀ a : G, rightCoset Q a = leftCoset a Q :=
  Iff.rfl

/-- Conjugation-invariance characterization of normal picture fuzzy subgroups
(Remark 2.1 of `PFMG.tex`): a picture fuzzy subgroup `Q` satisfies `rightCoset Q a = leftCoset a Q`
for all `a : G` if and only if `Q.pos (u⁻¹ * a * u) = Q.pos a`, `Q.neu (u⁻¹ * a * u) = Q.neu a`,
and `Q.neg (u⁻¹ * a * u) = Q.neg a` for all `a, u : G`. -/
theorem isNormalPictureFuzzySubgroup_iff_conj (Q : PictureFuzzy.PFS G) :
    IsNormalPictureFuzzySubgroup Q ↔
      IsPictureFuzzySubgroup Q ∧
        ∀ a u : G, Q.pos (u⁻¹ * a * u) = Q.pos a ∧
          Q.neu (u⁻¹ * a * u) = Q.neu a ∧
          Q.neg (u⁻¹ * a * u) = Q.neg a := by
  refine ⟨fun ⟨hQ, hcos⟩ ↦ ⟨hQ, fun a u ↦ ?_⟩, fun ⟨hQ, hconj⟩ ↦ ⟨hQ, fun a ↦ ?_⟩⟩
  · have h := hcos u⁻¹
    refine ⟨?_, ?_, ?_⟩
    · have hp := congr_arg (fun R : PictureFuzzy.PFS G ↦ R.pos (u⁻¹ * a)) h
      simpa [mul_assoc] using hp
    · have hn := congr_arg (fun R : PictureFuzzy.PFS G ↦ R.neu (u⁻¹ * a)) h
      simpa [mul_assoc] using hn
    · have hg := congr_arg (fun R : PictureFuzzy.PFS G ↦ R.neg (u⁻¹ * a)) h
      simpa [mul_assoc] using hg
  · ext x
    · simpa [mul_assoc] using (hconj (x * a⁻¹) a).1.symm
    · simpa [mul_assoc] using (hconj (x * a⁻¹) a).2.1.symm
    · simpa [mul_assoc] using (hconj (x * a⁻¹) a).2.2.symm

end CosetsAndNormality

/-- A bundled normal picture fuzzy subgroup of a group `G` (Definition 2.9 of `PFMG.tex`). -/
@[ext]
structure NormalPictureFuzzySubgroup (G : Type*) [Group G] extends PictureFuzzySubgroup G where
  /-- Left and right picture fuzzy cosets coincide for every element `a : G`. -/
  coset_eq' : ∀ a : G, rightCoset toPFS a = leftCoset a toPFS

namespace NormalPictureFuzzySubgroup

variable {G : Type*} [Group G]

/-- Every `NormalPictureFuzzySubgroup G` satisfies `IsNormalPictureFuzzySubgroup`. -/
lemma isNormalPictureFuzzySubgroup (Q : NormalPictureFuzzySubgroup G) :
    IsNormalPictureFuzzySubgroup Q.toPFS :=
  ⟨Q.isPictureFuzzySubgroup, Q.coset_eq'⟩

/-- Conjugation invariance of positive grades of a `NormalPictureFuzzySubgroup`. -/
@[simp] lemma pos_conj (Q : NormalPictureFuzzySubgroup G) (a u : G) :
    Q.pos (u⁻¹ * a * u) = Q.pos a :=
  ((isNormalPictureFuzzySubgroup_iff_conj Q.toPFS).mp Q.isNormalPictureFuzzySubgroup).2 a u |>.1

/-- Conjugation invariance of neutral grades of a `NormalPictureFuzzySubgroup`. -/
@[simp] lemma neu_conj (Q : NormalPictureFuzzySubgroup G) (a u : G) :
    Q.neu (u⁻¹ * a * u) = Q.neu a :=
  ((isNormalPictureFuzzySubgroup_iff_conj Q.toPFS).mp Q.isNormalPictureFuzzySubgroup).2 a u |>.2.1

/-- Conjugation invariance of negative grades of a `NormalPictureFuzzySubgroup`. -/
@[simp] lemma neg_conj (Q : NormalPictureFuzzySubgroup G) (a u : G) :
    Q.neg (u⁻¹ * a * u) = Q.neg a :=
  ((isNormalPictureFuzzySubgroup_iff_conj Q.toPFS).mp Q.isNormalPictureFuzzySubgroup).2 a u |>.2.2

/-- Two-valued normal picture fuzzy subgroup induced by a normal subgroup `N ⊴ G`. -/
noncomputable def ofNormal (N : Subgroup G) [hN : N.Normal] (p₁ n₁ g₁ p₀ n₀ g₀ : ℝ)
    (hp₁ : 0 ≤ p₁) (hn₁ : 0 ≤ n₁) (hg₁ : 0 ≤ g₁) (hsum₁ : p₁ + n₁ + g₁ ≤ 1)
    (hp₀ : 0 ≤ p₀) (hn₀ : 0 ≤ n₀) (hg₀ : 0 ≤ g₀) (hsum₀ : p₀ + n₀ + g₀ ≤ 1)
    (hp : p₀ ≤ p₁) (hn : n₀ ≤ n₁) (hg : g₁ ≤ g₀) : NormalPictureFuzzySubgroup G where
  toPictureFuzzySubgroup := PictureFuzzySubgroup.ofSubgroup N p₁ n₁ g₁ p₀ n₀ g₀
    hp₁ hn₁ hg₁ hsum₁ hp₀ hn₀ hg₀ hsum₀ hp hn hg
  coset_eq' a := by
    classical
    have hmem : ∀ x : G, x * a⁻¹ ∈ N ↔ a⁻¹ * x ∈ N := fun x ↦
      ⟨fun h ↦ by simpa [mul_assoc] using hN.conj_mem (x * a⁻¹) h a⁻¹,
       fun h ↦ by simpa [mul_assoc] using hN.conj_mem (a⁻¹ * x) h a⟩
    ext x <;>
    · by_cases hxa : x * a⁻¹ ∈ N
      · simp [PictureFuzzySubgroup.ofSubgroup, hxa, (hmem x).mp hxa]
      · have hax : a⁻¹ * x ∉ N := fun h ↦ hxa ((hmem x).mpr h)
        simp [PictureFuzzySubgroup.ofSubgroup, hxa, hax]

end NormalPictureFuzzySubgroup

section CutSubgroupsAndTheorem22

variable {G : Type*} [Group G]

/-- The `(r, s, t)`-cut subgroup `Q.toPFS.cutSet r s t` of a picture fuzzy subgroup `Q`
whenever `r ≤ Q.pos 1`, `s ≤ Q.neu 1`, and `Q.neg 1 ≤ t` (Theorem 2.1 of `PFMG.tex`). -/
def PictureFuzzySubgroup.cutSubgroup (Q : PictureFuzzySubgroup G) (r s t : ℝ)
    (hr : r ≤ Q.pos 1) (hs : s ≤ Q.neu 1) (ht : Q.neg 1 ≤ t) : Subgroup G where
  carrier := Q.toPFS.cutSet r s t
  one_mem' := ⟨hr, hs, ht⟩
  mul_mem' {a b} ha hb :=
    ⟨(le_min ha.1 hb.1).trans (Q.min_le_pos_mul a b),
     (le_min ha.2.1 hb.2.1).trans (Q.min_le_neu_mul a b),
     (Q.neg_mul_le_max a b).trans (max_le ha.2.2 hb.2.2)⟩
  inv_mem' {a} ha :=
    ⟨ha.1.trans (Q.isPictureFuzzySubgroup'.2 a).1,
     ha.2.1.trans (Q.isPictureFuzzySubgroup'.2 a).2.1,
     (Q.isPictureFuzzySubgroup'.2 a).2.2.trans ha.2.2⟩

/-- Membership characterization for `PictureFuzzySubgroup.cutSubgroup`. -/
@[simp, grind =] lemma PictureFuzzySubgroup.mem_cutSubgroup (Q : PictureFuzzySubgroup G)
    (r s t : ℝ) (hr : r ≤ Q.pos 1) (hs : s ≤ Q.neu 1) (ht : Q.neg 1 ≤ t) (a : G) :
    a ∈ Q.cutSubgroup r s t hr hs ht ↔ a ∈ Q.toPFS.cutSet r s t :=
  Iff.rfl

/-- Carrier coercion of `PictureFuzzySubgroup.cutSubgroup`. -/
@[simp] lemma PictureFuzzySubgroup.coe_cutSubgroup (Q : PictureFuzzySubgroup G)
    (r s t : ℝ) (hr : r ≤ Q.pos 1) (hs : s ≤ Q.neu 1) (ht : Q.neg 1 ≤ t) :
    ((Q.cutSubgroup r s t hr hs ht : Subgroup G) : Set G) = Q.toPFS.cutSet r s t :=
  rfl

/-- Dogra–Pal `(r, s, t)`-cut subgroup characterization (Theorem 2.1 of `PFMG.tex`): a picture
fuzzy set `Q` is a picture fuzzy subgroup of `G` if and only if every nonempty `(r, s, t)`-cut
set with `0 ≤ r`, `0 ≤ s`, `0 ≤ t`, and `r + s + t ≤ 1` is the underlying set of a subgroup
of `G`. -/
theorem isPictureFuzzySubgroup_iff_cutSet_subgroup (Q : PictureFuzzy.PFS G) :
    IsPictureFuzzySubgroup Q ↔
      ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → r + s + t ≤ 1 →
        (Q.cutSet r s t).Nonempty →
        ∃ H : Subgroup G, (H : Set G) = Q.cutSet r s t := by
  refine ⟨fun hQ r s t _ _ _ _ ⟨x, hx⟩ ↦ ?_, fun hcut ↦ ⟨fun a b ↦ ?_, fun a ↦ ?_⟩⟩
  · refine ⟨({ toPFS := Q, isPictureFuzzySubgroup' := hQ } : PictureFuzzySubgroup G).cutSubgroup
      r s t (hx.1.trans (hQ.pos_le_one x)) (hx.2.1.trans (hQ.neu_le_one x))
      ((hQ.one_le_neg x).trans hx.2.2), rfl⟩
  · set r := min (Q.pos a) (Q.pos b)
    set s := min (Q.neu a) (Q.neu b)
    set t := max (Q.neg a) (Q.neg b)
    have hrst : r + s + t ≤ 1 := by
      dsimp only [r, s, t]
      rcases le_total (Q.neg a) (Q.neg b) with h | h
      · rw [max_eq_right h]
        linarith [min_le_right (a := Q.pos a) (b := Q.pos b),
          min_le_right (a := Q.neu a) (b := Q.neu b), Q.pos_add_neu_add_neg_le_one b]
      · rw [max_eq_left h]
        linarith [min_le_left (a := Q.pos a) (b := Q.pos b),
          min_le_left (a := Q.neu a) (b := Q.neu b), Q.pos_add_neu_add_neg_le_one a]
    have ha : a ∈ Q.cutSet r s t := ⟨min_le_left _ _, min_le_left _ _, le_max_left _ _⟩
    have hb : b ∈ Q.cutSet r s t := ⟨min_le_right _ _, min_le_right _ _, le_max_right _ _⟩
    obtain ⟨H, hH⟩ := hcut r s t (le_min (Q.pos_nonneg a) (Q.pos_nonneg b))
      (le_min (Q.neu_nonneg a) (Q.neu_nonneg b)) (le_max_of_le_left (Q.neg_nonneg a)) hrst ⟨a, ha⟩
    have hab : a * b ∈ Q.cutSet r s t := by
      rw [← hH] at ha hb ⊢
      exact H.mul_mem ha hb
    exact hab
  · obtain ⟨H, hH⟩ := hcut (Q.pos a) (Q.neu a) (Q.neg a)
      (Q.pos_nonneg a) (Q.neu_nonneg a) (Q.neg_nonneg a) (Q.pos_add_neu_add_neg_le_one a)
      ⟨a, le_rfl, le_rfl, le_rfl⟩
    have ha : a ∈ (H : Set G) := by
      rw [hH]
      exact ⟨le_rfl, le_rfl, le_rfl⟩
    have hai : a⁻¹ ∈ Q.cutSet (Q.pos a) (Q.neu a) (Q.neg a) := by
      rw [← hH]
      exact H.inv_mem ha
    exact hai

/-- Summary of the seven `(r, s, t)`-cut set properties of picture fuzzy sets
(Theorem 2.2 of `PFMG.tex`, items (i)–(vii)), deduced from `PictureFuzzy.PFS`. -/
theorem pfs_cutSet_summary {U : Type*} (Q R : PictureFuzzy.PFS U) :
    (∀ {r s t u v w : ℝ}, u ≤ r → v ≤ s → t ≤ w → Q.cutSet r s t ⊆ Q.cutSet u v w) ∧
    (∀ {r s t : ℝ}, r + s + t ≤ 1 →
      Q.cutSet (1 - s - t) s t ⊆ Q.cutSet r s t ∧ Q.cutSet r (1 - r - t) t ⊆ Q.cutSet r s t) ∧
    (∀ r s t : ℝ, Q ≤ R → Q.cutSet r s t ⊆ R.cutSet r s t) ∧
    (∀ r s t : ℝ, (Q.inter R).cutSet r s t = Q.cutSet r s t ∩ R.cutSet r s t) ∧
    (∀ {r s t : ℝ}, s ≤ 0 → Q.cutSet r s t ∪ R.cutSet r s t ⊆ (Q.union R).cutSet r s t) ∧
    (∀ {ι : Sort*} [Nonempty ι] (F : ι → PictureFuzzy.PFS U) (r s t : ℝ),
      (PictureFuzzy.PFS.iInter F).cutSet r s t = ⋂ i, (F i).cutSet r s t) ∧
    (Q.cutSet 0 0 1 = Set.univ) :=
  ⟨fun hr hs ht ↦ Q.cutSet_mono_params hr hs ht,
   fun hrst ↦ Q.cutSet_slice_bounds hrst,
   fun r s t hQR ↦ PictureFuzzy.PFS.cutSet_mono hQR r s t,
   fun r s t ↦ Q.cutSet_inter R r s t,
   fun hs ↦ Q.cutSet_union_of_neu_nonpos R hs,
   fun F r s t ↦ PictureFuzzy.PFS.cutSet_iInter F r s t,
   Q.cutSet_zero_zero_one⟩

end CutSubgroupsAndTheorem22

section NonAbelianWitnesses

/-- Concrete normal picture fuzzy subgroup on the non-abelian group `Equiv.Perm (Fin 3)`
induced by `alternatingGroup (Fin 3)` with grades `(1/2, 1/4, 1/8)` on even permutations and
`(1/4, 1/8, 1/4)` on odd permutations. -/
noncomputable def NormalPictureFuzzySubgroup.permFinThreeAlt :
    NormalPictureFuzzySubgroup (Equiv.Perm (Fin 3)) :=
  NormalPictureFuzzySubgroup.ofNormal (alternatingGroup (Fin 3))
    (1 / 2) (1 / 4) (1 / 8) (1 / 4) (1 / 8) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Every permutation in `Equiv.Perm (Fin 3)` has strictly positive positive, neutral,
negative, and refusal membership grades in `NormalPictureFuzzySubgroup.permFinThreeAlt`. -/
theorem NormalPictureFuzzySubgroup.permFinThreeAlt_strict_grades (x : Equiv.Perm (Fin 3)) :
    0 < NormalPictureFuzzySubgroup.permFinThreeAlt.pos x ∧
      0 < NormalPictureFuzzySubgroup.permFinThreeAlt.neu x ∧
      0 < NormalPictureFuzzySubgroup.permFinThreeAlt.neg x ∧
      0 < NormalPictureFuzzySubgroup.permFinThreeAlt.toPFS.refusal x := by
  classical
  simp only [NormalPictureFuzzySubgroup.permFinThreeAlt, NormalPictureFuzzySubgroup.ofNormal,
    PictureFuzzySubgroup.ofSubgroup, PictureFuzzy.PFS.refusal_apply]
  split_ifs <;> norm_num

/-- Concrete non-normal picture fuzzy subgroup on `Equiv.Perm (Fin 3)` induced by the cyclic
subgroup generated by the transposition `(0 1)`, with grades `(1/2, 1/4, 1/8)` inside the
subgroup and `(1/4, 1/8, 1/4)` outside. -/
noncomputable def PictureFuzzySubgroup.permFinThreeSwap :
    PictureFuzzySubgroup (Equiv.Perm (Fin 3)) :=
  PictureFuzzySubgroup.ofSubgroup (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
    (1 / 2) (1 / 4) (1 / 8) (1 / 4) (1 / 8) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Every permutation in `Equiv.Perm (Fin 3)` has strictly positive positive, neutral,
negative, and refusal membership grades in `PictureFuzzySubgroup.permFinThreeSwap`. -/
theorem PictureFuzzySubgroup.permFinThreeSwap_strict_grades (x : Equiv.Perm (Fin 3)) :
    0 < PictureFuzzySubgroup.permFinThreeSwap.pos x ∧
      0 < PictureFuzzySubgroup.permFinThreeSwap.neu x ∧
      0 < PictureFuzzySubgroup.permFinThreeSwap.neg x ∧
      0 < PictureFuzzySubgroup.permFinThreeSwap.toPFS.refusal x := by
  classical
  simp only [PictureFuzzySubgroup.permFinThreeSwap, PictureFuzzySubgroup.ofSubgroup,
    PictureFuzzy.PFS.refusal_apply]
  split_ifs <;> norm_num

/-- Separating witness: `PictureFuzzySubgroup.permFinThreeSwap` is a picture fuzzy subgroup of
`Equiv.Perm (Fin 3)` that is not normal. -/
theorem PictureFuzzySubgroup.not_isNormalPictureFuzzySubgroup_permFinThreeSwap :
    ¬ IsNormalPictureFuzzySubgroup PictureFuzzySubgroup.permFinThreeSwap.toPFS := by
  intro hnorm
  have hconj := ((isNormalPictureFuzzySubgroup_iff_conj _).mp hnorm).2
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have ha : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    Subgroup.mem_zpowers _
  have hconj_notMem :
      (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ∉
        Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
    intro hmem
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hpow : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
    have hmod : Equiv.swap (0 : Fin 3) 1 ^ k = 1 ∨
        Equiv.swap (0 : Fin 3) 1 ^ k = Equiv.swap 0 1 := by
      have hk_eq : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      rw [hk_eq, zpow_add, zpow_mul, hpow, one_zpow, one_mul]
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hrem with hrem | hrem
      · left; simp [hrem]
      · right; simp [hrem]
    rcases hmod with h | h <;> rw [h] at hk
    · exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠
        (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) hk
    · exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠
        (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) hk
  have hp := hconj.1
  simp only [PictureFuzzySubgroup.permFinThreeSwap,
    PictureFuzzySubgroup.ofSubgroup_pos_of_mem ha,
    PictureFuzzySubgroup.ofSubgroup_pos_of_notMem hconj_notMem] at hp
  norm_num at hp

end NonAbelianWitnesses

end Papers.arxiv_2607_06580
