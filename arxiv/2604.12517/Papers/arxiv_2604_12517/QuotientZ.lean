module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The converse to Borsuk's
   result on fans fails", arXiv:2604.12517, https://arxiv.org/abs/2604.12517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12517.QuotientY

/-!
# The Quotient Continuum $Z$

This module constructs and establishes the topological, arc-structure, and covering-dimension
properties of the quotient continuum $Z$ in Section 3 of Vejnar (`arXiv:2604.12517`):

- `QuotientZ` ($Z$) obtained from `QuotientY cantorToUnitInterval` by identifying `q₀(c, 0)` with
  `q₀(0, f₀(c))` for every `c ∈ cantorSet`.
- Exact point identification criterion `zPt_eq_iff`, the distinguished arc
  `zArcA = p(B) = p(q₀(I₀))` (`isArcBetween_zArcA`), and covering dimension at most `1`
  (`hasCoveringDimLE_quotientZ`).
- Arcs `zRay c 0 1` for `c ∉ {0, 1}` (`isArcBetween_zRay_of_ne`), two-fiber arcs
  `zRayFull a ∪ zRay b 0 r` (`isArcBetween_zRay_union_tail`), and the lower and upper halves of
  `p(q₀(I₁))` (`isArcBetween_zRay_one_low`, `isArcBetween_zRay_one_high`).

## Main declarations

- `Papers.arxiv_2604_12517.setoidZ`, `Papers.arxiv_2604_12517.isClosed_relZ`
- `Papers.arxiv_2604_12517.QuotientZ`, `Papers.arxiv_2604_12517.pMap`,
  `Papers.arxiv_2604_12517.zPt`, `Papers.arxiv_2604_12517.zTop`,
  `Papers.arxiv_2604_12517.zArcA`, `Papers.arxiv_2604_12517.zPt_eq_iff`
- `Papers.arxiv_2604_12517.zRay`, `Papers.arxiv_2604_12517.zRayFull`,
  `Papers.arxiv_2604_12517.zArcA_eq`, `Papers.arxiv_2604_12517.isArcBetween_zArcA`
- `Papers.arxiv_2604_12517.hasCoveringDimLE_quotientZ`
- `Papers.arxiv_2604_12517.isArcBetween_zRay_of_ne`,
  `Papers.arxiv_2604_12517.zRayFull_inter_zRay_eq_singleton`,
  `Papers.arxiv_2604_12517.isArcBetween_zRay_union_tail`,
  `Papers.arxiv_2604_12517.isArcBetween_zRay_one_low`,
  `Papers.arxiv_2604_12517.isArcBetween_zRay_one_high`

## Source correspondence

- `main.tex`, Section 3 (`mainsection`, lines 198–204, 260–265,
  and 322).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section QuotientZSpace

/-- Base-arc embedding `[0, 1] → Y₀` onto `B = q₀(C × {0})`. -/
noncomputable def bMap0 (u : unitInterval) : QuotientY cantorToUnitInterval :=
  tEmbed cantorToUnitInterval surjective_cantorToUnitInterval u

/-- Ray embedding `[0, 1] → Y₀` onto `q₀(I₀)`. -/
noncomputable def rayMap0 (u : unitInterval) : QuotientY cantorToUnitInterval :=
  yPt cantorToUnitInterval cantorZero u

private lemma continuous_bMap0 : Continuous bMap0 :=
  (isClosedEmbedding_tEmbed continuous_cantorToUnitInterval
    surjective_cantorToUnitInterval).continuous

private lemma continuous_rayMap0 : Continuous rayMap0 :=
  continuous_quotient_mk'.comp (Continuous.prodMk_right cantorZero)

private lemma cantorToUnitInterval_cantorZero : cantorToUnitInterval cantorZero = 0 := by
  have hmem : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
    rw [cantorToUnitInterval_preimage_zero]; exact mem_singleton cantorZero
  exact hmem

private lemma cantorToUnitInterval_cantorOne : cantorToUnitInterval cantorOne = 1 := by
  have hmem : cantorOne ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := by
    rw [cantorToUnitInterval_preimage_one]; exact mem_singleton cantorOne
  exact hmem

private lemma injective_rayMap0 : Function.Injective rayMap0 := by
  intro u v heq
  dsimp [rayMap0] at heq
  rw [yPt_eq_iff] at heq
  rcases heq with ⟨_, huv⟩ | ⟨hu1, hv1⟩ | ⟨hu0, hv0, _⟩
  · exact huv
  · exact hu1.trans hv1.symm
  · exact hu0.trans hv0.symm

private lemma injective_bMap0 : Function.Injective bMap0 :=
  (isClosedEmbedding_tEmbed continuous_cantorToUnitInterval
    surjective_cantorToUnitInterval).injective

private lemma bMap0_eq_rayMap0_iff {u v : unitInterval} :
    bMap0 u = rayMap0 v ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro heq
    obtain ⟨c, rfl⟩ := surjective_cantorToUnitInterval u
    dsimp [bMap0, rayMap0] at heq
    rw [tEmbed_apply, yPt_eq_iff] at heq
    rcases heq with ⟨rfl, hv⟩ | ⟨h1, _⟩ | ⟨_, hv, hf⟩
    · exact ⟨cantorToUnitInterval_cantorZero, hv.symm⟩
    · exact absurd (congrArg Subtype.val h1) (by norm_num)
    · exact ⟨hf.trans cantorToUnitInterval_cantorZero, hv⟩
  · rintro ⟨rfl, rfl⟩
    dsimp [bMap0, rayMap0]
    conv_lhs => rw [← cantorToUnitInterval_cantorZero]
    exact tEmbed_apply surjective_cantorToUnitInterval cantorZero

/-- Equivalence relation on `QuotientY cantorToUnitInterval` defining `Z`: identifies `q₀(c, 0)`
with `q₀(0, f₀(c))` for every `c ∈ cantorSet`. -/
def setoidZ : Setoid (QuotientY cantorToUnitInterval) where
  r x y := x = y ∨ ∃ u : unitInterval,
    (x = bMap0 u ∧ y = rayMap0 u) ∨ (x = rayMap0 u ∧ y = bMap0 u)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨u, Or.inr ⟨hy, hx⟩⟩
        · exact Or.inr ⟨u, Or.inl ⟨hy, hx⟩⟩
      trans := by
        rintro x y z (rfl | ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          (rfl | ⟨v, ⟨hyv, rfl⟩ | ⟨hyv, rfl⟩⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v, Or.inl ⟨hyv, rfl⟩⟩
        · exact Or.inr ⟨v, Or.inr ⟨hyv, rfl⟩⟩
        · exact Or.inr ⟨u, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨hv0, hu0⟩ := bMap0_eq_rayMap0_iff.mp hyv.symm
          rw [hu0, hv0]
          exact Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        · rw [injective_rayMap0 hyv]
          exact Or.inl rfl
        · exact Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩⟩
        · rw [injective_bMap0 hyv]
          exact Or.inl rfl
        · obtain ⟨hu0, hv0⟩ := bMap0_eq_rayMap0_iff.mp hyv
          rw [hu0, hv0]
          exact Or.inr ⟨0, Or.inr ⟨rfl, rfl⟩⟩ }

theorem isClosed_relZ : IsClosed {pq : QuotientY cantorToUnitInterval ×
    QuotientY cantorToUnitInterval | setoidZ.r pq.1 pq.2} := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY cantorToUnitInterval) :=
    t2Space_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  have heq : {pq : QuotientY cantorToUnitInterval × QuotientY cantorToUnitInterval |
      setoidZ.r pq.1 pq.2} =
      diagonal (QuotientY cantorToUnitInterval) ∪
      range (fun u : unitInterval ↦ (bMap0 u, rayMap0 u)) ∪
      range (fun u : unitInterval ↦ (rayMap0 u, bMap0 u)) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union, diagonal, mem_range, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨u, hx.symm, hy.symm⟩)
      · exact Or.inr ⟨u, hx.symm, hy.symm⟩
    · rintro ((h | ⟨u, hx, hy⟩) | ⟨u, hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, Or.inl ⟨hx.symm, hy.symm⟩⟩
      · exact Or.inr ⟨u, Or.inr ⟨hx.symm, hy.symm⟩⟩
  rw [heq]
  have hc1 : IsClosed (range (fun u : unitInterval ↦ (bMap0 u, rayMap0 u))) :=
    (isCompact_range (continuous_bMap0.prodMk continuous_rayMap0)).isClosed
  have hc2 : IsClosed (range (fun u : unitInterval ↦ (rayMap0 u, bMap0 u))) :=
    (isCompact_range (continuous_rayMap0.prodMk continuous_bMap0)).isClosed
  exact (isClosed_diagonal.union hc1).union hc2

/-- The quotient continuum `Z` of Vejnar Section 3. -/
abbrev QuotientZ : Type := Quotient setoidZ

instance : CompactSpace QuotientZ := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : CompactSpace (QuotientY cantorToUnitInterval) := Quotient.compactSpace
  exact Quotient.compactSpace

instance : T2Space QuotientZ := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY cantorToUnitInterval) :=
    t2Space_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  exact t2Space_quotient_of_isClosed_rel setoidZ isClosed_relZ

instance : SecondCountableTopology QuotientZ := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY cantorToUnitInterval) :=
    t2Space_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  have : SecondCountableTopology (QuotientY cantorToUnitInterval) :=
    secondCountableTopology_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  exact secondCountableTopology_quotient_of_isClosed_rel setoidZ isClosed_relZ

instance : MetrizableSpace QuotientZ := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY cantorToUnitInterval) :=
    t2Space_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  have : SecondCountableTopology (QuotientY cantorToUnitInterval) :=
    secondCountableTopology_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  exact metrizableSpace_quotient_of_isClosed_rel setoidZ isClosed_relZ

/-- The quotient map `p : Y₀ → Z`. -/
def pMap : QuotientY cantorToUnitInterval → QuotientZ :=
  Quotient.mk setoidZ

theorem continuous_pMap : Continuous pMap := continuous_quotient_mk'

theorem surjective_pMap : Function.Surjective pMap := Quotient.mk_surjective

/-- Canonical point `p(q₀(c, r))` in `QuotientZ`. -/
noncomputable def zPt (c : cantorSet) (r : unitInterval) : QuotientZ :=
  pMap (yPt cantorToUnitInterval c r)

/-- The top vertex `t_Z = p(q₀(0, 1))` of `QuotientZ`. -/
noncomputable def zTop : QuotientZ := zPt cantorZero 1

/-- The distinguished arc `A = p(B) = p(q₀(I₀))` in `QuotientZ`. -/
noncomputable def zArcA : Set QuotientZ :=
  pMap '' range (fun c : cantorSet ↦ yPt cantorToUnitInterval c 0)

theorem zPt_eq_iff {c₁ c₂ : cantorSet} {r₁ r₂ : unitInterval} :
    zPt c₁ r₁ = zPt c₂ r₂ ↔
      (c₁ = c₂ ∧ r₁ = r₂) ∨
      (r₁ = 1 ∧ r₂ = 1) ∨
      (r₁ = 0 ∧ r₂ = 0 ∧ cantorToUnitInterval c₁ = cantorToUnitInterval c₂) ∨
      (r₁ = 0 ∧ c₂ = cantorZero ∧ r₂ = cantorToUnitInterval c₁) ∨
      (r₂ = 0 ∧ c₁ = cantorZero ∧ r₁ = cantorToUnitInterval c₂) ∨
      (r₁ = 0 ∧ cantorToUnitInterval c₁ = 1 ∧ r₂ = 1) ∨
      (r₂ = 0 ∧ cantorToUnitInterval c₂ = 1 ∧ r₁ = 1) := by
  change Quotient.mk setoidZ (yPt cantorToUnitInterval c₁ r₁) =
    Quotient.mk setoidZ (yPt cantorToUnitInterval c₂ r₂) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro (hy | ⟨u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
    · rw [yPt_eq_iff] at hy
      rcases hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨cu, rfl⟩ := surjective_cantorToUnitInterval u
      dsimp [bMap0, rayMap0] at hx hy
      rw [tEmbed_apply, yPt_eq_iff] at hx
      rw [yPt_eq_iff] at hy
      have hr₁ : r₁ = 0 ∧ cantorToUnitInterval c₁ = cantorToUnitInterval cu := by
        rcases hx with ⟨rfl, rfl⟩ | ⟨_, h01⟩ | ⟨hr, _, hf⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
        · exact ⟨hr, hf⟩
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, hu1⟩ | ⟨hr₂, hu0, hf⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr₁.1, rfl, hr₁.2.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr₁.1, hr₁.2.trans hu1, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inl ⟨hr₁.1, hr₂,
          hr₁.2.trans (hu0.trans (cantorToUnitInterval_cantorZero.symm.trans hf.symm))⟩))
    · obtain ⟨cu, rfl⟩ := surjective_cantorToUnitInterval u
      dsimp [bMap0, rayMap0] at hx hy
      rw [yPt_eq_iff] at hx
      rw [tEmbed_apply, yPt_eq_iff] at hy
      have hr₂ : r₂ = 0 ∧ cantorToUnitInterval c₂ = cantorToUnitInterval cu := by
        rcases hy with ⟨rfl, rfl⟩ | ⟨_, h01⟩ | ⟨hr, _, hf⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
        · exact ⟨hr, hf⟩
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, hu1⟩ | ⟨rfl, hu0, hf0⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr₂.1, rfl, hr₂.2.symm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr₂.1, hr₂.2.trans hu1, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hr₂.1,
          hf0.trans (cantorToUnitInterval_cantorZero.trans (hu0.symm.trans hr₂.2.symm))⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, hf1, rfl⟩ | ⟨rfl, hf2, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl (yPt_eq_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inl (yPt_eq_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, hf⟩)))
    · refine Or.inr ⟨cantorToUnitInterval c₁, Or.inl ⟨?_, rfl⟩⟩
      dsimp [bMap0]; exact (tEmbed_apply surjective_cantorToUnitInterval c₁).symm
    · refine Or.inr ⟨cantorToUnitInterval c₂, Or.inr ⟨rfl, ?_⟩⟩
      dsimp [bMap0]; exact (tEmbed_apply surjective_cantorToUnitInterval c₂).symm
    · refine Or.inr ⟨1, Or.inl ⟨?_, ?_⟩⟩
      · dsimp [bMap0]; rw [← hf1]; exact (tEmbed_apply surjective_cantorToUnitInterval c₁).symm
      · dsimp [rayMap0]; exact yPt_one_eq_yTop cantorToUnitInterval c₂
    · refine Or.inr ⟨1, Or.inr ⟨?_, ?_⟩⟩
      · dsimp [rayMap0]; exact yPt_one_eq_yTop cantorToUnitInterval c₁
      · dsimp [bMap0]; rw [← hf2]; exact (tEmbed_apply surjective_cantorToUnitInterval c₂).symm

theorem zPt_one_eq_zTop (c : cantorSet) : zPt c 1 = zTop :=
  zPt_eq_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem zPt_zero_eq_ray (c : cantorSet) :
    zPt c 0 = zPt cantorZero (cantorToUnitInterval c) :=
  zPt_eq_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))

/-- The closed subinterval `p(q₀(I_c[a, b]))` inside `QuotientZ`. -/
noncomputable def zRay (c : cantorSet) (a b : unitInterval) : Set QuotientZ :=
  (fun r ↦ zPt c r) '' Icc a b

/-- The full image `p(q₀(I_c))` inside `QuotientZ`. -/
noncomputable def zRayFull (c : cantorSet) : Set QuotientZ :=
  zRay c 0 1

theorem zArcA_eq : zArcA = zRayFull cantorZero := by
  ext z
  simp only [zArcA, mem_image, mem_range, zRayFull, zRay, mem_Icc,
    unitInterval.nonneg', unitInterval.le_one', true_and]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨cantorToUnitInterval c, (zPt_zero_eq_ray c).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨c, rfl⟩ := surjective_cantorToUnitInterval u
    exact ⟨yPt cantorToUnitInterval c 0, ⟨c, rfl⟩, zPt_zero_eq_ray c⟩

/-- `zArcA` is an arc between `zPt cantorZero 0` and `zTop`. -/
theorem isArcBetween_zArcA : IsArcBetween zArcA (zPt cantorZero 0) zTop := by
  let φ : unitInterval → QuotientZ := fun u ↦ zPt cantorZero u
  have hφ_cont : Continuous φ :=
    continuous_pMap.comp (continuous_quotient_mk'.comp (Continuous.prodMk_right cantorZero))
  have hφ_inj : Function.Injective φ := by
    intro u v heq
    dsimp [φ] at heq
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨_, huv⟩ | ⟨hu1, hv1⟩ | ⟨hu0, hv0, _⟩ | ⟨hu0, _, hv⟩ |
      ⟨hv0, _, hu⟩ | ⟨_, hf1, _⟩ | ⟨_, hf2, _⟩
    · exact huv
    · exact hu1.trans hv1.symm
    · exact hu0.trans hv0.symm
    · exact hu0.trans (hv.trans (hu0 ▸ cantorToUnitInterval_cantorZero)).symm
    · exact (hu.trans (hv0 ▸ cantorToUnitInterval_cantorZero)).trans hv0.symm
    · have h01 : (0 : unitInterval) = 1 := cantorToUnitInterval_cantorZero.symm.trans hf1
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · have h01 : (0 : unitInterval) = 1 := cantorToUnitInterval_cantorZero.symm.trans hf2
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
  have hrng : range φ = zArcA := by
    rw [zArcA_eq]
    ext z
    simp only [mem_range, zRayFull, zRay, mem_image, mem_Icc,
      unitInterval.nonneg', unitInterval.le_one', and_self, true_and, φ]
  simpa [hrng, φ, zTop] using isArcBetween_range_of_injective hφ_cont hφ_inj

/-- `QuotientZ` has covering dimension at most `1`. -/
theorem hasCoveringDimLE_quotientZ : HasCoveringDimLE QuotientZ 1 := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY cantorToUnitInterval) :=
    t2Space_quotient_of_isClosed_rel (setoidY cantorToUnitInterval)
      (isClosed_relY continuous_cantorToUnitInterval)
  let a : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith⟩
  have ha_pos : ∀ n : ℕ, (0 : unitInterval) < a n := by
    intro n; change (0 : ℝ) < a n; dsimp [a]; positivity
  let K : ℕ → Set (cantorSet × unitInterval) := fun n ↦ univ ×ˢ Icc (a n) 1
  let Zset : ℕ → Set QuotientZ := fun n ↦ (fun p : cantorSet × unitInterval ↦ zPt p.1 p.2) '' K n
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ isClosed_univ.prod isClosed_Icc
  have hcont_z : Continuous (fun p : cantorSet × unitInterval ↦ zPt p.1 p.2) :=
    continuous_pMap.comp continuous_quotient_mk'
  have hZ_closed : ∀ n, IsClosed (Zset n) := fun n ↦
    ((hK_closed n).isCompact.image hcont_z).isClosed
  have hA_closed : IsClosed zArcA := isArcBetween_zArcA.isArcSubset.isContinuum.isClosed
  have hcov : zArcA ∪ (⋃ n : ℕ, Zset n) = univ := by
    ext x
    simp only [mem_union, mem_iUnion, mem_univ, iff_true]
    obtain ⟨y, rfl⟩ := surjective_pMap x
    obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep y
    by_cases hr0 : r = 0
    · left
      rw [zArcA_eq, hr0]
      refine ⟨cantorToUnitInterval c, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, ?_⟩
      exact (zPt_zero_eq_ray c).symm
    · right
      have hr_pos : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 (Subtype.coe_ne_coe.mpr hr0).symm
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r : ℝ))
      refine ⟨n, (c, r), ⟨trivial, ?_, r.2.2⟩, rfl⟩
      change 1 / ((n : ℝ) + 2) ≤ (r : ℝ)
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hpos2]
      have h1 : 1 < (n : ℝ) * (r : ℝ) := (div_lt_iff₀ hr_pos).mp hn
      nlinarith
  have hZ_dim : ∀ n : ℕ, HasCoveringDimLE (Zset n) 1 := by
    intro n
    have hinj_r : ∀ p ∈ K n, ∀ q ∈ K n,
        zPt p.1 p.2 = zPt q.1 q.2 ↔ setoidF.r p q := by
      rintro ⟨c₁, r₁⟩ h₁ ⟨c₂, r₂⟩ h₂
      rw [zPt_eq_iff]
      change ((c₁ = c₂ ∧ r₁ = r₂) ∨ _) ↔
        ((c₁, r₁) = (c₂, r₂) ∨ (c₁, r₁).2 = 1 ∧ (c₂, r₂).2 = 1)
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro (h | h | ⟨hr₁, _⟩ | ⟨hr₁, _⟩ | ⟨hr₂, _⟩ | ⟨hr₁, _⟩ | ⟨hr₂, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hr₁ ▸ h₁.2.1) (not_le_of_gt (ha_pos n))
        · exact absurd (hr₁ ▸ h₁.2.1) (not_le_of_gt (ha_pos n))
        · exact absurd (hr₂ ▸ h₂.2.1) (not_le_of_gt (ha_pos n))
        · exact absurd (hr₁ ▸ h₁.2.1) (not_le_of_gt (ha_pos n))
        · exact absurd (hr₂ ▸ h₂.2.1) (not_le_of_gt (ha_pos n))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    let Fsub : Set CantorFan := Quotient.mk setoidF '' K n
    have hcompK : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_closed n).isCompact
    have hcompZ : CompactSpace (Zset n) := isCompact_iff_compactSpace.mp (hZ_closed n).isCompact
    let gZ : K n → Zset n := fun p ↦ ⟨zPt p.1.1 p.1.2, p.1, p.2, rfl⟩
    let gF : K n → Fsub := fun p ↦ ⟨Quotient.mk setoidF p.1, p.1, p.2, rfl⟩
    have hgZ_cont : Continuous gZ := (hcont_z.comp continuous_subtype_val).subtype_mk _
    have hgF_cont : Continuous gF :=
      ((continuous_quotient_mk' (s := setoidF)).comp continuous_subtype_val).subtype_mk _
    have hgZ_surj : Function.Surjective gZ := fun ⟨_, p, hp, hpeq⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hpeq⟩
    have hgF_surj : Function.Surjective gF := fun ⟨_, p, hp, hpeq⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hpeq⟩
    have hqZ : IsQuotientMap gZ := (hgZ_cont.isClosedMap).isQuotientMap hgZ_cont hgZ_surj
    let φ : Zset n → Fsub := fun z ↦ gF (Classical.choose (hgZ_surj z))
    have hφ_apply : ∀ p : K n, φ (gZ p) = gF p := by
      intro p
      apply Subtype.ext
      dsimp [φ, gF]
      apply Quotient.sound
      exact (hinj_r _ (Classical.choose_spec (hgZ_surj (gZ p)) ▸
        (Classical.choose (hgZ_surj (gZ p))).2) _ p.2).mp
        (congrArg Subtype.val (Classical.choose_spec (hgZ_surj (gZ p))))
    have hφ_cont : Continuous φ := by
      rw [hqZ.continuous_iff]
      have : φ ∘ gZ = gF := funext hφ_apply
      rw [this]; exact hgF_cont
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun z₁ z₂ heq ↦ ?_, fun w ↦ ?_⟩
      · obtain ⟨p₁, rfl⟩ := hgZ_surj z₁
        obtain ⟨p₂, rfl⟩ := hgZ_surj z₂
        rw [hφ_apply, hφ_apply] at heq
        apply Subtype.ext
        exact (hinj_r p₁.1 p₁.2 p₂.1 p₂.2).mpr (Quotient.exact (congrArg Subtype.val heq))
      · obtain ⟨p, rfl⟩ := hgF_surj w
        exact ⟨gZ p, hφ_apply p⟩
    let e : Zset n ≃ₜ Fsub :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij) hφ_cont
    have hFsub_closed : IsClosed Fsub :=
      isClosedMap_quotient_mk_of_isClosed_rel setoidF isClosed_relF (K n) (hK_closed n)
    exact (e.hasCoveringDimLE 1).mpr (hFsub_closed.hasCoveringDimLE hasCoveringDimLE_cantorFan)
  let seq : Option ℕ → Set QuotientZ
    | none => zArcA
    | some n => Zset n
  refine hasCoveringDimLE_of_countable_closed_union (ι := Option ℕ) (F := seq) ?_ ?_ ?_
  · rintro (_ | n)
    · exact hA_closed
    · exact hZ_closed n
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx := hcov ▸ mem_univ x
    rcases hx with hx0 | hxn
    · exact ⟨none, hx0⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hxn
      exact ⟨some n, hn⟩
  · rintro (_ | n)
    · obtain ⟨h⟩ := isArcBetween_zArcA.isArcSubset
      let slice : Set (cantorSet × unitInterval) := ({cantorZero} : Set cantorSet) ×ˢ univ
      have hslice_closed : IsClosed slice := isClosed_singleton.prod isClosed_univ
      let eSlice : unitInterval ≃ₜ slice :=
        { toFun := fun t ↦ ⟨(cantorZero, t), mem_singleton cantorZero, trivial⟩
          invFun := fun p ↦ p.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Subtype.ext (Prod.ext (mem_singleton_iff.mp p.2.1).symm rfl)
          continuous_toFun :=
            (Continuous.prodMk_right cantorZero).subtype_mk _
          continuous_invFun := continuous_snd.comp continuous_subtype_val }
      have hI1 : HasCoveringDimLE unitInterval 1 :=
        ((eSlice.hasCoveringDimLE 1).mpr
          (hslice_closed.hasCoveringDimLE hasCoveringDimLE_cantorProdUnitInterval))
      exact (h.hasCoveringDimLE 1).mpr hI1
    · exact hZ_dim n

theorem isArcBetween_zRay_of_ne {c : cantorSet} (hc0 : c ≠ cantorZero) (hc1 : c ≠ cantorOne)
    {a b : unitInterval} (hab : a < b) :
    IsArcBetween (zRay c a b) (zPt c a) (zPt c b) := by
  have hf_ne0 : cantorToUnitInterval c ≠ 0 := by
    intro h0
    have hmem : c ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := h0
    rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hmem
    exact hc0 hmem
  have hf_ne1 : cantorToUnitInterval c ≠ 1 := by
    intro h1
    have hmem : c ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h1
    rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hmem
    exact hc1 hmem
  let h : unitInterval ≃ₜ Icc (a : ℝ) (b : ℝ) := (iccHomeomorphUnitInterval hab).symm
  let φ : unitInterval → QuotientZ := fun t ↦
    zPt c ⟨(h t : ℝ), (h t).2.1.trans' a.2.1, (h t).2.2.trans b.2.2⟩
  have hφ_cont : Continuous φ :=
    continuous_pMap.comp (continuous_quotient_mk'.comp (Continuous.prodMk_right c |>.comp
      ((continuous_subtype_val.comp h.continuous).subtype_mk _)))
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨_, hr⟩ | ⟨h1, h2⟩ | ⟨h0, h0', _⟩ | ⟨_, hcz, _⟩ | ⟨_, hcz, _⟩ |
      ⟨_, hf1, _⟩ | ⟨_, hf2, _⟩
    · exact h.injective (Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) hr))
    · exact h.injective (Subtype.ext
        ((congrArg (Subtype.val : unitInterval → ℝ) h1).trans
          (congrArg (Subtype.val : unitInterval → ℝ) h2).symm))
    · exact h.injective (Subtype.ext
        ((congrArg (Subtype.val : unitInterval → ℝ) h0).trans
          (congrArg (Subtype.val : unitInterval → ℝ) h0').symm))
    · exact (hc0 hcz).elim
    · exact (hc0 hcz).elim
    · exact (hf_ne1 hf1).elim
    · exact (hf_ne1 hf2).elim
  have hrng : range φ = zRay c a b := by
    ext x
    simp only [mem_range, zRay, mem_image, mem_Icc, φ]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨(h t : ℝ), (h t).2.1.trans' a.2.1, (h t).2.2.trans b.2.2⟩,
        ⟨(h t).2.1, (h t).2.2⟩, rfl⟩
    · rintro ⟨r, ⟨hra, hrb⟩, rfl⟩
      refine ⟨h.symm ⟨(r : ℝ), hra, hrb⟩, ?_⟩
      congr 1; ext; simp
  have hφ0 : φ 0 = zPt c a := by
    dsimp [φ]; congr 1; ext
    exact congrArg (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ) (iccHomeomorphUnitInterval_symm_zero hab)
  have hφ1 : φ 1 = zPt c b := by
    dsimp [φ]; congr 1; ext
    exact congrArg (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ) (iccHomeomorphUnitInterval_symm_one hab)
  simpa [hrng, hφ0, hφ1] using isArcBetween_range_of_injective hφ_cont hφ_inj

theorem zRayFull_inter_zRay_eq_singleton {a b : cantorSet} (hab : a ≠ b)
    (hfab : cantorToUnitInterval a = cantorToUnitInterval b) {r : unitInterval} (hr1 : r < 1) :
    zRayFull a ∩ zRay b 0 r = {zPt a 0} := by
  have ha0 : a ≠ cantorZero := by
    rintro rfl
    have hb0 : b ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} :=
      hfab.symm.trans cantorToUnitInterval_cantorZero
    rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hb0
    exact hab hb0.symm
  have hb0 : b ≠ cantorZero := by
    rintro rfl
    have ha0' : a ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} :=
      hfab.trans cantorToUnitInterval_cantorZero
    rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at ha0'
    exact hab ha0'
  have ha1 : cantorToUnitInterval a ≠ 1 := by
    intro h1
    have ha' : a ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h1
    have hb' : b ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hfab.symm.trans h1
    rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at ha' hb'
    exact hab (ha'.trans hb'.symm)
  ext x
  simp only [mem_inter_iff, zRayFull, zRay, mem_image, mem_Icc, unitInterval.nonneg',
    unitInterval.le_one', true_and, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s₁, rfl⟩, ⟨s₂, hs₂r, heq⟩⟩
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨hs₂1, _⟩ | ⟨_, hs₁0, _⟩ | ⟨_, haz, _⟩ | ⟨_, hbz, _⟩ |
      ⟨_, hfb1, _⟩ | ⟨_, hfa1, _⟩
    · exact (hab rfl).elim
    · exact absurd (hs₂1 ▸ hs₂r) (not_le_of_gt hr1)
    · rw [hs₁0]
    · exact (ha0 haz).elim
    · exact (hb0 hbz).elim
    · exact (ha1 (hfab.trans hfb1)).elim
    · exact (ha1 hfa1).elim
  · rintro rfl
    refine ⟨⟨0, rfl⟩, ⟨0, unitInterval.nonneg', ?_⟩⟩
    exact zPt_eq_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hfab.symm⟩)))

/-- For `a ≠ b` with `f₀ a = f₀ b` and `0 < r < 1`, `p(q₀(I_a ∪ I_b[0, r]))` is an arc between
`zTop` and `zPt b r`. -/
theorem isArcBetween_zRay_union_tail {a b : cantorSet} (hab : a ≠ b)
    (hfab : cantorToUnitInterval a = cantorToUnitInterval b) {r : unitInterval}
    (hr0 : 0 < r) (hr1 : r < 1) :
    IsArcBetween (zRayFull a ∪ zRay b 0 r) zTop (zPt b r) := by
  have ha0 : a ≠ cantorZero := by
    rintro rfl
    have hb0 : b ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} :=
      hfab.symm.trans cantorToUnitInterval_cantorZero
    rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hb0
    exact hab hb0.symm
  have hb0 : b ≠ cantorZero := by
    rintro rfl
    have ha0' : a ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} :=
      hfab.trans cantorToUnitInterval_cantorZero
    rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at ha0'
    exact hab ha0'
  have ha1 : a ≠ cantorOne := by
    rintro rfl
    have hb1 : b ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} :=
      hfab.symm.trans cantorToUnitInterval_cantorOne
    rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hb1
    exact hab hb1.symm
  have hb1 : b ≠ cantorOne := by
    rintro rfl
    have ha1' : a ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} :=
      hfab.trans cantorToUnitInterval_cantorOne
    rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at ha1'
    exact hab ha1'
  have h1 : IsArcBetween (zRayFull a) zTop (zPt a 0) := by
    simpa [zRayFull, zPt_one_eq_zTop] using
      (isArcBetween_zRay_of_ne ha0 ha1 zero_lt_one).symm
  have h2 : IsArcBetween (zRay b 0 r) (zPt a 0) (zPt b r) := by
    have h2' := isArcBetween_zRay_of_ne hb0 hb1 hr0
    have h0eq : zPt b 0 = zPt a 0 :=
      zPt_eq_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hfab.symm⟩)))
    rwa [h0eq] at h2'
  exact h1.union h2 (zRayFull_inter_zRay_eq_singleton hab hfab hr1)

/-- The lower half `p(q₀(I_1[0, 1/2]))` in `QuotientZ` is an arc between `zTop` and
`zPt cantorOne (1/2)`. -/
theorem isArcBetween_zRay_one_low :
    IsArcBetween (zRay cantorOne 0 ⟨1 / 2, by norm_num, by norm_num⟩)
      zTop (zPt cantorOne ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlt : (0 : unitInterval) < half := by
    change (0 : ℝ) < 1 / 2; norm_num
  let h : unitInterval ≃ₜ Icc (0 : ℝ) (1 / 2 : ℝ) := (iccHomeomorphUnitInterval hlt).symm
  let φ : unitInterval → QuotientZ := fun t ↦
    zPt cantorOne ⟨(h t : ℝ), (h t).2.1, (h t).2.2.trans (by norm_num)⟩
  have hφ_cont : Continuous φ :=
    continuous_pMap.comp (continuous_quotient_mk'.comp (Continuous.prodMk_right cantorOne |>.comp
      ((continuous_subtype_val.comp h.continuous).subtype_mk _)))
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    rw [zPt_eq_iff] at heq
    have hle_half : ∀ t : unitInterval, (h t : ℝ) ≤ 1 / 2 := fun t ↦ (h t).2.2
    rcases heq with ⟨_, hr⟩ | ⟨h1, _⟩ | ⟨h0, h0', _⟩ | ⟨_, hcz, _⟩ | ⟨_, hcz, _⟩ |
      ⟨_, _, h1⟩ | ⟨_, _, h1⟩
    · exact h.injective (Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) hr))
    · have : (h t₁ : ℝ) = 1 := congrArg (Subtype.val : unitInterval → ℝ) h1
      linarith [hle_half t₁]
    · exact h.injective (Subtype.ext
        ((congrArg (Subtype.val : unitInterval → ℝ) h0).trans
          (congrArg (Subtype.val : unitInterval → ℝ) h0').symm))
    · exact absurd hcz cantorZero_ne_cantorOne.symm
    · exact absurd hcz cantorZero_ne_cantorOne.symm
    · have : (h t₂ : ℝ) = 1 := congrArg (Subtype.val : unitInterval → ℝ) h1
      linarith [hle_half t₂]
    · have : (h t₁ : ℝ) = 1 := congrArg (Subtype.val : unitInterval → ℝ) h1
      linarith [hle_half t₁]
  have hrng : range φ = zRay cantorOne 0 half := by
    ext x
    simp only [mem_range, zRay, mem_image, mem_Icc, φ, half]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨(h t : ℝ), (h t).2.1, (h t).2.2.trans (by norm_num)⟩, ⟨(h t).2.1, (h t).2.2⟩, rfl⟩
    · rintro ⟨r, ⟨hra, hrb⟩, rfl⟩
      refine ⟨h.symm ⟨(r : ℝ), hra, hrb⟩, ?_⟩
      congr 1; ext; simp
  have hφ0 : φ 0 = zTop := by
    have h0eq : φ 0 = zPt cantorOne 0 := by
      dsimp [φ]; congr 1; ext
      exact congrArg (Subtype.val : Icc (0 : ℝ) (1 / 2 : ℝ) → ℝ)
        (iccHomeomorphUnitInterval_symm_zero hlt)
    rw [h0eq]
    exact zPt_eq_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, cantorToUnitInterval_cantorOne, rfl⟩))))))
  have hφ1 : φ 1 = zPt cantorOne half := by
    dsimp [φ]; congr 1; ext
    exact congrArg (Subtype.val : Icc (0 : ℝ) (1 / 2 : ℝ) → ℝ)
      (iccHomeomorphUnitInterval_symm_one hlt)
  have hbase := isArcBetween_range_of_injective hφ_cont hφ_inj
  rw [hrng, hφ0, hφ1] at hbase
  exact hbase

/-- The upper half `p(q₀(I_1[1/2, 1]))` in `QuotientZ` is an arc between `zPt cantorOne (1/2)` and
`zTop`. -/
theorem isArcBetween_zRay_one_high :
    IsArcBetween (zRay cantorOne ⟨1 / 2, by norm_num, by norm_num⟩ 1)
      (zPt cantorOne ⟨1 / 2, by norm_num, by norm_num⟩) zTop := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlt : half < 1 := by
    change (1 / 2 : ℝ) < 1; norm_num
  let h : unitInterval ≃ₜ Icc (1 / 2 : ℝ) (1 : ℝ) := (iccHomeomorphUnitInterval hlt).symm
  let φ : unitInterval → QuotientZ := fun t ↦
    zPt cantorOne ⟨(h t : ℝ), (h t).2.1.trans' (by norm_num), (h t).2.2⟩
  have hφ_cont : Continuous φ :=
    continuous_pMap.comp (continuous_quotient_mk'.comp (Continuous.prodMk_right cantorOne |>.comp
      ((continuous_subtype_val.comp h.continuous).subtype_mk _)))
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    rw [zPt_eq_iff] at heq
    have hge_half : ∀ t : unitInterval, (1 / 2 : ℝ) ≤ (h t : ℝ) := fun t ↦ (h t).2.1
    rcases heq with ⟨_, hr⟩ | ⟨h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
      ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact h.injective (Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) hr))
    · exact h.injective (Subtype.ext
        ((congrArg (Subtype.val : unitInterval → ℝ) h1).trans
          (congrArg (Subtype.val : unitInterval → ℝ) h2).symm))
    · have : (h t₁ : ℝ) = 0 := congrArg (Subtype.val : unitInterval → ℝ) h0
      linarith [hge_half t₁]
    · have : (h t₁ : ℝ) = 0 := congrArg (Subtype.val : unitInterval → ℝ) h0
      linarith [hge_half t₁]
    · have : (h t₂ : ℝ) = 0 := congrArg (Subtype.val : unitInterval → ℝ) h0
      linarith [hge_half t₂]
    · have : (h t₁ : ℝ) = 0 := congrArg (Subtype.val : unitInterval → ℝ) h0
      linarith [hge_half t₁]
    · have : (h t₂ : ℝ) = 0 := congrArg (Subtype.val : unitInterval → ℝ) h0
      linarith [hge_half t₂]
  have hrng : range φ = zRay cantorOne half 1 := by
    ext x
    simp only [mem_range, zRay, mem_image, mem_Icc, φ, half]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨(h t : ℝ), (h t).2.1.trans' (by norm_num), (h t).2.2⟩, ⟨(h t).2.1, (h t).2.2⟩, rfl⟩
    · rintro ⟨r, ⟨hra, hrb⟩, rfl⟩
      refine ⟨h.symm ⟨(r : ℝ), hra, hrb⟩, ?_⟩
      congr 1; ext; simp
  have hφ0 : φ 0 = zPt cantorOne half := by
    dsimp [φ]; congr 1; ext
    exact congrArg (Subtype.val : Icc (1 / 2 : ℝ) (1 : ℝ) → ℝ)
      (iccHomeomorphUnitInterval_symm_zero hlt)
  have hφ1 : φ 1 = zTop := by
    have h1eq : φ 1 = zPt cantorOne 1 := by
      dsimp [φ]; congr 1; ext
      exact congrArg (Subtype.val : Icc (1 / 2 : ℝ) (1 : ℝ) → ℝ)
        (iccHomeomorphUnitInterval_symm_one hlt)
    rw [h1eq, zPt_one_eq_zTop]
  have hbase := isArcBetween_range_of_injective hφ_cont hφ_inj
  rw [hrng, hφ0, hφ1] at hbase
  exact hbase

end QuotientZSpace

end Papers.arxiv_2604_12517
