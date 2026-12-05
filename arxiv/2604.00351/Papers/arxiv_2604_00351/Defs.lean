module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Discs
public import Papers.arxiv_2604_00351.SphereCorrespondence
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Splittability, Initial Reductions, and Strip / Diameter Predicates

Core problem definitions and Section 2–4 foundational predicates for splitting six points on the
Riemann sphere `OnePoint ℂ` into three pairs by disjoint closed discs.

## Main declarations

- `Papers.arxiv_2604_00351.IsSplittable`
- `Papers.arxiv_2604_00351.lemProjectiveInvarianceSplittable`
- `Papers.arxiv_2604_00351.isSplittable_conjOnePoint_iff`
- `Papers.arxiv_2604_00351.omegaSet`
- `Papers.arxiv_2604_00351.sqrt_three_le_norm_of_notMem_omegaSet`
- `Papers.arxiv_2604_00351.IsDistinguished`
- `Papers.arxiv_2604_00351.embedWithPmOneInfty`
- `Papers.arxiv_2604_00351.propReductionToSharp`
- `Papers.arxiv_2604_00351.lemFinishingSplitting`
- `Papers.arxiv_2604_00351.IsSplittableByStrip`
- `Papers.arxiv_2604_00351.halfStrip`
- `Papers.arxiv_2604_00351.ApproxCollinear`
- `Papers.arxiv_2604_00351.diamDisc`
- `Papers.arxiv_2604_00351.IsWellSeparatedFromZero`

## Source correspondence

Formalizes Section 2–4 definitions and reductions from
`Kukumber_4.tex` (`arXiv:2604.00351`):
- Section 2 (lines 130–175): `IsSplittable`,
  `omegaSet`, `IsDistinguished`, and
  `\label{lemFinishingSplitting}`.
- Section 3 (lines 183–221): `IsSplittableByStrip`, `halfStrip`, and `ApproxCollinear`.
- Section 4 (lines 360–367): `diamDisc` and `IsWellSeparatedFromZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set
open scoped ComplexConjugate Function MatrixGroups

private theorem disjoint_image_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s t : Set α} (h : Disjoint s t) : Disjoint (f '' s) (f '' t) :=
  Set.disjoint_left.mpr fun _ ⟨_, ha, hae⟩ ⟨_, hb, hbe⟩ ↦
    Set.disjoint_left.mp h ha (hf (hae.trans hbe.symm) ▸ hb)

private def glOf (a b c d : ℂ) (h : Matrix.det !![a, b; c, d] ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] h

private theorem glOf_smul_infty {a b c d : ℂ} (h : Matrix.det !![a, b; c, d] ≠ 0) :
    glOf a b c d h • (∞ : OnePoint ℂ) = if c = 0 then ∞ else ((a / c : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; rfl

private theorem glOf_smul_coe {a b c d : ℂ} (h : Matrix.det !![a, b; c, d] ≠ 0) (w : ℂ) :
    glOf a b c d h • (w : OnePoint ℂ) =
      if c * w + d = 0 then ∞ else (((a * w + b) / (c * w + d) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; rfl

/-! ### Splittability and Section 2 Reductions -/

/-- A subset `A ⊆ OnePoint ℂ` is splittable if `A.encard = 6` and there exist three pairwise
disjoint closed discs `D 0, D 1, D 2` each intersecting `A` in `2` points. -/
def IsSplittable (A : Set (OnePoint ℂ)) : Prop :=
  A.encard = 6 ∧ ∃ D : Fin 3 → Set (OnePoint ℂ),
    (∀ j, IsClosedDisc (D j)) ∧ Pairwise (Disjoint on D) ∧ ∀ j, (D j ∩ A).encard = 2

theorem isSplittable_def (A : Set (OnePoint ℂ)) :
    IsSplittable A ↔ A.encard = 6 ∧ ∃ D : Fin 3 → Set (OnePoint ℂ),
      (∀ j, IsClosedDisc (D j)) ∧ Pairwise (Disjoint on D) ∧ ∀ j, (D j ∩ A).encard = 2 := Iff.rfl

private theorem isSplittable_image_smul {A : Set (OnePoint ℂ)} (hSplit : IsSplittable A)
    (g : GL (Fin 2) ℂ) : IsSplittable ((fun x ↦ g • x) '' A) := by
  rcases hSplit with ⟨hcard, D, hD, hDisj, hInter⟩
  refine ⟨by rw [(MulAction.injective g).encard_image, hcard],
    fun j ↦ (fun x ↦ g • x) '' D j, fun j ↦ (hD j).smul g,
    fun _ _ hij ↦ disjoint_image_of_injective (MulAction.injective g) (hDisj hij), fun j ↦ ?_⟩
  rw [← Set.image_inter (MulAction.injective g), (MulAction.injective g).encard_image, hInter j]

/-- Splittability is invariant under Möbius transformations. -/
theorem lemProjectiveInvarianceSplittable (A : Set (OnePoint ℂ)) (hA : A.encard = 6)
    (g : GL (Fin 2) ℂ) :
    IsSplittable A ↔ IsSplittable ((fun x ↦ g • x) '' A) := by
  constructor
  · exact fun hSplit ↦ isSplittable_image_smul ⟨hA, hSplit.2⟩ g
  · intro hSplit
    have hPre : ((fun x ↦ g⁻¹ • x) '' ((fun x ↦ g • x) '' A)) = A := by ext x; simp [Set.mem_image]
    exact hPre ▸ isSplittable_image_smul hSplit g⁻¹

private theorem isSplittable_image_conjOnePoint {A : Set (OnePoint ℂ)} (hSplit : IsSplittable A) :
    IsSplittable (conjOnePoint '' A) := by
  rcases hSplit with ⟨hcard, D, hD, hDisj, hInter⟩
  refine ⟨by rw [conjOnePoint.injective.encard_image, hcard],
    fun j ↦ conjOnePoint '' D j, fun j ↦ (hD j).image_conjOnePoint,
    fun _ _ hij ↦ disjoint_image_of_injective conjOnePoint.injective (hDisj hij), fun j ↦ ?_⟩
  rw [← Set.image_inter conjOnePoint.injective, conjOnePoint.injective.encard_image, hInter j]

/-- Splittability is invariant under complex conjugation on `OnePoint ℂ`. -/
theorem isSplittable_conjOnePoint_iff (A : Set (OnePoint ℂ)) :
    IsSplittable A ↔ IsSplittable (conjOnePoint '' A) := by
  constructor
  · exact isSplittable_image_conjOnePoint
  · intro hSplit
    have hPre : conjOnePoint '' (conjOnePoint '' A) = A := by ext x; simp [Set.mem_image]
    exact hPre ▸ isSplittable_image_conjOnePoint hSplit

/-- The open union `Ω = B(1, 2) ∪ B(-1, 2)` in `ℂ`. -/
def omegaSet : Set ℂ := Metric.ball (1 : ℂ) 2 ∪ Metric.ball (-1 : ℂ) 2

theorem omegaSet_def : omegaSet = Metric.ball (1 : ℂ) 2 ∪ Metric.ball (-1 : ℂ) 2 := (rfl)

@[simp] theorem mem_omegaSet {z : ℂ} : z ∈ omegaSet ↔ dist z 1 < 2 ∨ dist z (-1) < 2 := Iff.rfl

/-- Every point outside `omegaSet` has norm at least `√3`. -/
theorem sqrt_three_le_norm_of_notMem_omegaSet {z : ℂ} (hz : z ∉ omegaSet) : √3 ≤ ‖z‖ := by
  rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hz
  have h1 : 4 ≤ ‖z - 1‖ ^ 2 := by nlinarith [hz.1]
  have h2 : 4 ≤ ‖z - (-1)‖ ^ 2 := by nlinarith [hz.2]
  have hpar : ‖z - 1‖ ^ 2 + ‖z - (-1)‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]; ring
  calc √3 ≤ √(‖z‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)

/-- A three-element subset `E ⊆ ℂ` is distinguished if it is disjoint from `omegaSet` and any two
distinct points of `E` have distance at least `2`. -/
def IsDistinguished (E : Set ℂ) : Prop :=
  E.encard = 3 ∧ Disjoint E omegaSet ∧ E.Pairwise (fun z w ↦ 2 ≤ dist z w)

theorem isDistinguished_def (E : Set ℂ) :
    IsDistinguished E ↔
      E.encard = 3 ∧ Disjoint E omegaSet ∧ E.Pairwise (fun z w ↦ 2 ≤ dist z w) := Iff.rfl

/-- Embeds `E ⊆ ℂ` into `OnePoint ℂ` together with `1`, `-1`, and `∞`. -/
def embedWithPmOneInfty (E : Set ℂ) : Set (OnePoint ℂ) :=
  ((↑) '' E) ∪ {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ), ∞}

theorem embedWithPmOneInfty_def (E : Set ℂ) :
    embedWithPmOneInfty E =
      ((↑) '' E) ∪ {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ), ∞} := (rfl)

@[simp] theorem mem_embedWithPmOneInfty_coe (E : Set ℂ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ embedWithPmOneInfty E ↔ z ∈ E ∨ z = 1 ∨ z = -1 := by
  simp [embedWithPmOneInfty_def]; tauto

@[simp] theorem infty_mem_embedWithPmOneInfty (E : Set ℂ) :
    (∞ : OnePoint ℂ) ∈ embedWithPmOneInfty E := by simp [embedWithPmOneInfty_def]

/-- `1` cannot belong to a distinguished set. -/
theorem one_notMem_of_isDistinguished {E : Set ℂ} (hE : IsDistinguished E) : (1 : ℂ) ∉ E :=
  Set.disjoint_right.mp hE.2.1 (mem_omegaSet.mpr (Or.inl (by simp)))

/-- `-1` cannot belong to a distinguished set. -/
theorem neg_one_notMem_of_isDistinguished {E : Set ℂ} (hE : IsDistinguished E) : (-1 : ℂ) ∉ E :=
  Set.disjoint_right.mp hE.2.1 (mem_omegaSet.mpr (Or.inr (by simp)))

/-- For any distinguished set `E`, `embedWithPmOneInfty E` has cardinality `6`. -/
theorem encard_embedWithPmOneInfty_of_isDistinguished {E : Set ℂ} (hE : IsDistinguished E) :
    (embedWithPmOneInfty E).encard = 6 := by
  rw [embedWithPmOneInfty_def]
  have hDisj : Disjoint (((↑) : ℂ → OnePoint ℂ) '' E)
      {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ), ∞} := by
    rw [Set.disjoint_left]; rintro x ⟨z, hz, rfl⟩ hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe,
      OnePoint.coe_ne_infty, or_false] at hx
    rcases hx with rfl | rfl
    · exact one_notMem_of_isDistinguished hE hz
    · exact neg_one_notMem_of_isDistinguished hE hz
  have hcard1 : (((↑) : ℂ → OnePoint ℂ) '' E).encard = 3 := by
    rw [OnePoint.coe_injective.encard_image, hE.1]
  have hcard2 : ({((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ), ∞} :
      Set (OnePoint ℂ)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp; norm_num),
      Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; norm_num
  rw [Set.encard_union_eq hDisj, hcard1, hcard2]; norm_num

/-- Reduction of six-point splittability to normalized sets `embedWithPmOneInfty E` with `E`
distinguished. -/
theorem propReductionToSharp
    (h : ∀ E : Set ℂ, IsDistinguished E → IsSplittable (embedWithPmOneInfty E)) :
    ∀ A : Set (OnePoint ℂ), A.encard = 6 → IsSplittable A := by
  classical
  intro A hA
  have hA_fin : A.Finite := Set.finite_of_encard_eq_coe (by rw [hA]; rfl)
  have hA_card : hA_fin.toFinset.card = 6 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hA_fin.encard_eq_coe_toFinset_card, hA]; rfl)
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp (by omega : 1 < hA_fin.toFinset.card)
  have h2 : ((hA_fin.toFinset.erase x₀).erase y₀).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_erase_of_mem hx₀
    have := Finset.pred_card_le_card_erase (s := hA_fin.toFinset.erase x₀) (a := y₀); omega
  obtain ⟨p, hp⟩ := h2
  have hpA : p ∈ A := hA_fin.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  obtain ⟨g₁, -, -, hg₁inf⟩ := OnePoint.exists_smul_zero_one_infty_eq hxy₀
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)).symm (Finset.ne_of_mem_erase hp).symm
  let A₁ : Set (OnePoint ℂ) := (fun x ↦ g₁⁻¹ • x) '' A
  have hA₁_card : A₁.encard = 6 := by rw [(MulAction.injective g₁⁻¹).encard_image, hA]
  have hinfA₁ : (∞ : OnePoint ℂ) ∈ A₁ := ⟨p, hpA, by dsimp; rw [← hg₁inf, inv_smul_smul]⟩
  let B : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' A₁
  have hA₁_eq : A₁ = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' B) := by
    ext x; induction x using OnePoint.rec with | infty => simp [hinfA₁] | coe z => simp [B]
  have hB_card : B.encard = 5 := by
    have h6 : (B.encard + 1 : ℕ∞) = 6 := by
      rw [← OnePoint.coe_injective.encard_image,
        ← Set.encard_insert_of_notMem (a := (∞ : OnePoint ℂ)) (by simp), ← hA₁_eq, hA₁_card]
    have hB_fin : B.Finite := by by_contra hinf; rw [Set.Infinite.encard_eq hinf] at h6; simp at h6
    have hc := hB_fin.encard_eq_coe_toFinset_card; rw [hc] at h6
    have := Nat.cast_injective (R := ℕ∞)
      (by simpa [Nat.cast_add] using h6 : ((hB_fin.toFinset.card + 1 : ℕ) : ℕ∞) = ((6 : ℕ) : ℕ∞))
    rw [hc, show hB_fin.toFinset.card = 5 by omega]; rfl
  have hB_fin : B.Finite := Set.finite_of_encard_eq_coe (by rw [hB_card]; rfl)
  have hB_fcard : hB_fin.toFinset.card = 5 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hB_fin.encard_eq_coe_toFinset_card, hB_card]; rfl)
  have hOff_ne : hB_fin.toFinset.offDiag.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < hB_fin.toFinset.card)
    exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  obtain ⟨⟨z, w⟩, hzw_mem, hzw_min⟩ :=
    Finset.exists_min_image hB_fin.toFinset.offDiag (fun q : ℂ × ℂ ↦ dist q.1 q.2) hOff_ne
  rw [Finset.mem_offDiag] at hzw_mem
  have hzB : z ∈ B := hB_fin.mem_toFinset.mp hzw_mem.1
  have hwB : w ∈ B := hB_fin.mem_toFinset.mp hzw_mem.2.1
  let c : ℂ := (z + w) / 2; let hscal : ℂ := (w - z) / 2
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hzw_mem.2.2.symm
  have hh_ne : hscal ≠ 0 := div_ne_zero hwz (by norm_num)
  let g₂ := glOf 1 (-c) 0 hscal (by simpa [Matrix.det_fin_two] using hh_ne)
  let T : ℂ → ℂ := fun ζ ↦ (ζ - c) / hscal
  have hT_inj : Function.Injective T := fun ζ₁ ζ₂ hEq ↦ by
    simpa [T, hh_ne] using congrArg (· * hscal + c) hEq
  have hT_z : T z = -1 := by dsimp [T, c, hscal]; field_simp [hwz]; ring
  have hT_w : T w = 1 := by dsimp [T, c, hscal]; field_simp [hwz]; ring
  have hT_sep : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → 2 ≤ dist (T u) (T v) := fun u hu v hv huv ↦ by
    have hdist : dist (T u) (T v) = dist u v / ‖hscal‖ := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_div]; congr 1; dsimp [T]; field_simp [hh_ne]; ring
    have h2 : 2 * ‖hscal‖ = dist z w := by
      rw [dist_eq_norm]; dsimp [hscal]; rw [norm_div, Complex.norm_ofNat, norm_sub_rev]; ring
    rw [hdist, le_div_iff₀ (norm_pos_iff.mpr hh_ne), h2]
    exact hzw_min (u, v) (Finset.mem_offDiag.mpr
      ⟨hB_fin.mem_toFinset.mpr hu, hB_fin.mem_toFinset.mpr hv, huv⟩)
  have hg₂_coe : ∀ ζ : ℂ, g₂ • (ζ : OnePoint ℂ) = (T ζ : OnePoint ℂ) := fun ζ ↦ by
    rw [glOf_smul_coe, zero_mul, zero_add, ite_eq_right hh_ne]; simp [T, sub_eq_add_neg]
  have hg₂_inf : g₂ • (∞ : OnePoint ℂ) = ∞ := by simp [g₂, glOf_smul_infty]
  let E : Set ℂ := (T '' B) \ {1, -1}
  have h1_mem : (1 : ℂ) ∈ T '' B := ⟨w, hwB, hT_w⟩
  have hm1_mem : (-1 : ℂ) ∈ T '' B := ⟨z, hzB, hT_z⟩
  have hE_dist : IsDistinguished E := by
    refine ⟨?_, ?_, ?_⟩
    · have hsub : ({1, -1} : Set ℂ) ⊆ T '' B := fun u hu ↦ by
        rcases hu with rfl | rfl <;> assumption
      have hsum := Set.encard_sdiff_add_encard_of_subset hsub
      rw [hT_inj.encard_image, hB_card,
        Set.encard_insert_of_notMem (by norm_num), Set.encard_singleton] at hsum
      have hE_fin : E.Finite := (hB_fin.image T).subset Set.sdiff_subset
      have hEc := hE_fin.encard_eq_coe_toFinset_card
      rw [hEc] at hsum ⊢; norm_num at hsum
      have := Nat.cast_injective (R := ℕ∞) (by simpa [Nat.cast_add] using hsum :
        ((hE_fin.toFinset.card + 2 : ℕ) : ℕ∞) = ((5 : ℕ) : ℕ∞))
      rw [show hE_fin.toFinset.card = 3 by omega]; rfl
    · rw [Set.disjoint_left]; rintro ξ ⟨⟨u, huB, rfl⟩, hnot⟩ hOm
      have hne1 : T u ≠ 1 := fun h1 ↦ hnot (by simp [h1])
      have hnem1 : T u ≠ -1 := fun h1 ↦ hnot (by simp [h1])
      rcases mem_omegaSet.mp hOm with hlt | hlt
      · have hle := hT_sep u huB w hwB (fun huw ↦ hne1 (by rw [huw, hT_w]))
        rw [hT_w] at hle; linarith
      · have hle := hT_sep u huB z hzB (fun huz ↦ hnem1 (by rw [huz, hT_z]))
        rw [hT_z] at hle; linarith
    · rintro ξ₁ ⟨⟨u, huB, rfl⟩, _⟩ ξ₂ ⟨⟨v, hvB, rfl⟩, _⟩ hne
      exact hT_sep u huB v hvB (fun huv ↦ hne (by rw [huv]))
  have hA_img : (fun x ↦ (g₂ * g₁⁻¹) • x) '' A = embedWithPmOneInfty E := by
    have h1 : (fun x ↦ (g₂ * g₁⁻¹) • x) '' A = (fun x ↦ g₂ • x) '' A₁ := by
      ext x; simp [A₁, Set.mem_image, mul_smul]
    rw [h1, hA₁_eq, Set.image_insert_eq, hg₂_inf, Set.image_image]
    have h2 : (fun x : ℂ ↦ g₂ • (x : OnePoint ℂ)) '' B =
        ((↑) : ℂ → OnePoint ℂ) '' (T '' B) := by ext x; simp [hg₂_coe, Set.mem_image]
    rw [h2, embedWithPmOneInfty_def]; ext x; induction x using OnePoint.rec with
    | infty => simp
    | coe ζ =>
      simp only [Set.mem_insert_iff, OnePoint.coe_ne_infty, Set.mem_image, OnePoint.coe_eq_coe,
        exists_eq_right, false_or, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro hζ
        by_cases h1 : ζ = 1; · exact Or.inr (Or.inl h1)
        by_cases hm1 : ζ = -1; · exact Or.inr (Or.inr (Or.inl hm1))
        exact Or.inl ⟨hζ, by simp [h1, hm1]⟩
      · rintro (⟨hζ, _⟩ | rfl | h_m1)
        · exact hζ
        · exact h1_mem
        · simp only [or_false] at h_m1; subst h_m1; exact hm1_mem
  exact (lemProjectiveInvarianceSplittable A hA (g₂ * g₁⁻¹)).mpr (hA_img ▸ h E hE_dist)

private theorem isClosed_convexHull_union_closedBall (c₁ c₂ : ℂ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    IsClosed (convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) := by
  let F₁ := Metric.closedBall c₁ r₁; let F₂ := Metric.closedBall c₂ r₂
  let K' : Set ℂ := {z : ℂ | ∃ a ∈ F₁, ∃ b ∈ F₂, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    z = (1 - t) • a + t • b}
  have hK'_conv : Convex ℝ K' := by
    rintro z₁ ⟨a₁, ha₁, b₁, hb₁, t₁, ht₁, rfl⟩ z₂ ⟨a₂, ha₂, b₂, hb₂, t₂, ht₂, rfl⟩ p q hp hq hpq
    let s := p * t₁ + q * t₂
    have hs0 : 0 ≤ s := add_nonneg (mul_nonneg hp ht₁.1) (mul_nonneg hq ht₂.1)
    have hs1 : s ≤ 1 := by
      have := add_le_add (mul_le_mul_of_nonneg_left ht₁.2 hp) (mul_le_mul_of_nonneg_left ht₂.2 hq)
      linarith
    have h1ms : 1 - s = p * (1 - t₁) + q * (1 - t₂) := by
      calc 1 - s = (p + q) - (p * t₁ + q * t₂) := by rw [hpq]
        _ = p * (1 - t₁) + q * (1 - t₂) := by ring
    by_cases hs_zero : s = 0
    · refine ⟨p • a₁ + q • a₂, (convex_closedBall c₁ r₁) ha₁ ha₂ hp hq hpq, c₂,
        Metric.mem_closedBall_self hr₂, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hpt1C : (p : ℂ) * t₁ = 0 := by exact_mod_cast (by nlinarith [ht₁.1, ht₂.1] : p * t₁ = 0)
      have hqt2C : (q : ℂ) * t₂ = 0 := by exact_mod_cast (by nlinarith [ht₁.1, ht₂.1] : q * t₂ = 0)
      simp only [sub_zero, zero_smul, add_zero, Complex.real_smul, Complex.ofReal_one, one_mul]
      push_cast; linear_combination (b₁ - a₁) * hpt1C + (b₂ - a₂) * hqt2C
    · by_cases hs_one : s = 1
      · refine ⟨c₁, Metric.mem_closedBall_self hr₁, p • b₁ + q • b₂,
          (convex_closedBall c₂ r₂) hb₁ hb₂ hp hq hpq, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        have hpt1C : (p : ℂ) * (1 - t₁) = 0 := by
          exact_mod_cast (by nlinarith [ht₁.2, ht₂.2] : p * (1 - t₁) = 0)
        have hqt2C : (q : ℂ) * (1 - t₂) = 0 := by
          exact_mod_cast (by nlinarith [ht₁.2, ht₂.2] : q * (1 - t₂) = 0)
        simp only [sub_self, zero_smul, zero_add, Complex.real_smul, Complex.ofReal_one, one_mul]
        push_cast; linear_combination (a₁ - b₁) * hpt1C + (a₂ - b₂) * hqt2C
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        have h1ms_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs_one)
        let a := (p * (1 - t₁) / (1 - s)) • a₁ + (q * (1 - t₂) / (1 - s)) • a₂
        let b := (p * t₁ / s) • b₁ + (q * t₂ / s) • b₂
        refine ⟨a, (convex_closedBall c₁ r₁) ha₁ ha₂
            (div_nonneg (mul_nonneg hp (sub_nonneg.mpr ht₁.2)) h1ms_pos.le)
            (div_nonneg (mul_nonneg hq (sub_nonneg.mpr ht₂.2)) h1ms_pos.le) ?_,
          b, (convex_closedBall c₂ r₂) hb₁ hb₂ (div_nonneg (mul_nonneg hp ht₁.1) hs_pos.le)
            (div_nonneg (mul_nonneg hq ht₂.1) hs_pos.le) ?_, s, ⟨hs0, hs1⟩, ?_⟩
        · field_simp [h1ms_pos.ne']; linear_combination -h1ms
        · field_simp [hs_pos.ne']; rfl
        · have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          have h1msC : (1 - (s : ℂ)) ≠ 0 := by exact_mod_cast h1ms_pos.ne'
          dsimp [a, b]; push_cast; field_simp [hsC, h1msC]; ring
  have hK_eq : convexHull ℝ (F₁ ∪ F₂) = K' := by
    refine Set.Subset.antisymm (convexHull_min ?_ hK'_conv) ?_
    · rintro z (hz | hz)
      · exact ⟨z, hz, c₂, Metric.mem_closedBall_self hr₂, 0, ⟨le_rfl, zero_le_one⟩,
          by rw [sub_zero, one_smul, zero_smul, add_zero]⟩
      · exact ⟨c₁, Metric.mem_closedBall_self hr₁, z, hz, 1, ⟨zero_le_one, le_rfl⟩,
          by rw [sub_self, zero_smul, zero_add, one_smul]⟩
    · rintro z ⟨a, ha, b, hb, t, ht, rfl⟩
      exact (convex_convexHull ℝ (F₁ ∪ F₂)) (subset_convexHull ℝ _ (Or.inl ha))
        (subset_convexHull ℝ _ (Or.inr hb)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [hK_eq]
  let Φ : (ℂ × ℂ) × ℝ → ℂ := fun p ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2
  have himg : K' = Φ '' ((F₁ ×ˢ F₂) ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z; simp only [K', Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc,
      Prod.exists, Φ]
    exact ⟨fun ⟨a, ha, b, hb, t, ht, h⟩ ↦ ⟨a, b, t, ⟨⟨ha, hb⟩, ht⟩, h.symm⟩,
      fun ⟨a, b, t, ⟨⟨ha, hb⟩, ht⟩, h⟩ ↦ ⟨a, ha, b, hb, t, ht, h.symm⟩⟩
  exact himg ▸ ((((isCompact_closedBall c₁ r₁).prod (isCompact_closedBall c₂ r₂)).prod
    isCompact_Icc).image (by fun_prop)).isClosed

private theorem fin_pair_encard {a b : OnePoint ℂ} (hab : a ≠ b) :
    ({a, b} : Set (OnePoint ℂ)).encard = 2 := by
  rw [Set.encard_insert_of_notMem (by simp [hab]), Set.encard_singleton]; norm_num

private theorem pos_radius_of_mem_closedBall {x y c : ℂ} {r : ℝ} (hxy : x ≠ y)
    (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) : 0 < r := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have htri : dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
  linarith [Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]

private theorem ball_inter_six_encard {a b x y z : ℂ} {F : Set ℂ}
    (hab : a ≠ b) (ha : a ∈ F) (hb : b ∈ F) (hx : x ∉ F) (hy : y ∉ F) (hz : z ∉ F) :
    ((((↑) : ℂ → OnePoint ℂ) '' F) ∩ {(a : OnePoint ℂ), (b : OnePoint ℂ),
      (x : OnePoint ℂ), (y : OnePoint ℂ), (z : OnePoint ℂ), ∞}).encard = 2 := by
  have heq : (((↑) : ℂ → OnePoint ℂ) '' F) ∩ {(a : OnePoint ℂ), (b : OnePoint ℂ),
      (x : OnePoint ℂ), (y : OnePoint ℂ), (z : OnePoint ℂ), ∞} =
      {(a : OnePoint ℂ), (b : OnePoint ℂ)} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨u, hu, huw⟩, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · subst huw; rcases hw with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hx (OnePoint.coe_injective h ▸ hu))
      · exact False.elim (hy (OnePoint.coe_injective h ▸ hu))
      · exact False.elim (hz (OnePoint.coe_injective h ▸ hu))
      · exact False.elim (OnePoint.coe_ne_infty _ h)
    · rcases hw with rfl | rfl <;> [exact ⟨⟨a, ha, rfl⟩, Or.inl rfl⟩;
        exact ⟨⟨b, hb, rfl⟩, Or.inr (Or.inl rfl)⟩]
  rw [heq]; exact fin_pair_encard (fun h ↦ hab (OnePoint.coe_injective h))

/-- Finishing lemma for splitting `{e₁, e₂, e₃, e₄, e₅, ∞}` when `e₁, e₂` and `e₃, e₄` lie in
disjoint closed Euclidean balls whose union's convex hull avoids `e₅`. -/
theorem lemFinishingSplitting {e₁ e₂ e₃ e₄ e₅ : ℂ}
    (hInj : Function.Injective ![e₁, e₂, e₃, e₄, e₅])
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hDisj : Disjoint (Metric.closedBall c₁ r₁) (Metric.closedBall c₂ r₂))
    (he₁ : e₁ ∈ Metric.closedBall c₁ r₁) (he₂ : e₂ ∈ Metric.closedBall c₁ r₁)
    (he₃ : e₃ ∈ Metric.closedBall c₂ r₂) (he₄ : e₄ ∈ Metric.closedBall c₂ r₂)
    (he₅ : e₅ ∉ convexHull ℝ (Metric.closedBall c₁ r₁ ∪ Metric.closedBall c₂ r₂)) :
    IsSplittable
      {(e₁ : OnePoint ℂ), (e₂ : OnePoint ℂ), (e₃ : OnePoint ℂ),
        (e₄ : OnePoint ℂ), (e₅ : OnePoint ℂ), ∞} := by
  have hr₁ : 0 ≤ r₁ := le_trans dist_nonneg (Metric.mem_closedBall.mp he₁)
  have hr₂ : 0 ≤ r₂ := le_trans dist_nonneg (Metric.mem_closedBall.mp he₃)
  have he12 : e₁ ≠ e₂ := hInj.ne (by decide : (0 : Fin 5) ≠ 1)
  have he13 : e₁ ≠ e₃ := hInj.ne (by decide : (0 : Fin 5) ≠ 2)
  have he14 : e₁ ≠ e₄ := hInj.ne (by decide : (0 : Fin 5) ≠ 3)
  have he15 : e₁ ≠ e₅ := hInj.ne (by decide : (0 : Fin 5) ≠ 4)
  have he23 : e₂ ≠ e₃ := hInj.ne (by decide : (1 : Fin 5) ≠ 2)
  have he24 : e₂ ≠ e₄ := hInj.ne (by decide : (1 : Fin 5) ≠ 3)
  have he25 : e₂ ≠ e₅ := hInj.ne (by decide : (1 : Fin 5) ≠ 4)
  have he34 : e₃ ≠ e₄ := hInj.ne (by decide : (2 : Fin 5) ≠ 3)
  have he35 : e₃ ≠ e₅ := hInj.ne (by decide : (2 : Fin 5) ≠ 4)
  have he45 : e₄ ≠ e₅ := hInj.ne (by decide : (3 : Fin 5) ≠ 4)
  let F₁ := Metric.closedBall c₁ r₁; let F₂ := Metric.closedBall c₂ r₂
  obtain ⟨f, u, hK_lt, he₅_gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (F₁ ∪ F₂)) (isClosed_convexHull_union_closedBall c₁ c₂ hr₁ hr₂) he₅
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h1 := hK_lt e₁ (subset_convexHull ℝ _ (Or.inl he₁))
    simp only [h0, zero_apply] at h1 he₅_gt; linarith
  let D : Fin 3 → Set (OnePoint ℂ) := ![((↑) : ℂ → OnePoint ℂ) '' F₁,
    ((↑) : ℂ → OnePoint ℂ) '' F₂, {x : OnePoint ℂ | x = ∞ ∨ ∃ z : ℂ, x = z ∧ u ≤ f z}]
  let A : Set (OnePoint ℂ) := {(e₁ : OnePoint ℂ), (e₂ : OnePoint ℂ), (e₃ : OnePoint ℂ),
    (e₄ : OnePoint ℂ), (e₅ : OnePoint ℂ), ∞}
  have hnotD2 : ∀ z ∈ F₁ ∪ F₂, (z : OnePoint ℂ) ∉ D 2 := fun z hz hmem ↦ by
    rcases hmem with h | ⟨w, hw, _⟩
    · exact OnePoint.coe_ne_infty _ h
    · obtain rfl := OnePoint.coe_injective hw; linarith [hK_lt z (subset_convexHull ℝ _ hz)]
  have hA_card : A.encard = 6 := by
    dsimp [A]
    rw [Set.encard_insert_of_notMem (by simp [he12, he13, he14, he15]),
      Set.encard_insert_of_notMem (by simp [he23, he24, he25]),
      Set.encard_insert_of_notMem (by simp [he34, he35]),
      Set.encard_insert_of_notMem (by simp [he45]),
      Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; norm_num
  refine ⟨hA_card, D, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact isClosedDisc_closedBall_coe (pos_radius_of_mem_closedBall he12 he₁ he₂)
    · exact isClosedDisc_closedBall_coe (pos_radius_of_mem_closedBall he34 he₃ he₄)
    · exact isClosedDisc_halfPlane hf_ne u
  · have hD01 : Disjoint (D 0) (D 1) := disjoint_image_of_injective OnePoint.coe_injective hDisj
    have hD02 : Disjoint (D 0) (D 2) :=
      Set.disjoint_left.mpr fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hnotD2 z (Or.inl hz)
    have hD12 : Disjoint (D 1) (D 2) :=
      Set.disjoint_left.mpr fun _ ⟨z, hz, hx⟩ ↦ hx ▸ hnotD2 z (Or.inr hz)
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only
    all_goals first
      | exact absurd rfl hij
      | exact hD01 | exact hD02 | exact hD01.symm | exact hD12 | exact hD02.symm | exact hD12.symm
  · intro j; fin_cases j <;> dsimp
    · exact ball_inter_six_encard he12 he₁ he₂ (Set.disjoint_right.mp hDisj he₃)
        (Set.disjoint_right.mp hDisj he₄) fun h ↦ he₅ (subset_convexHull ℝ _ (Or.inl h))
    · have hA' : A = {(e₃ : OnePoint ℂ), (e₄ : OnePoint ℂ), (e₁ : OnePoint ℂ),
          (e₂ : OnePoint ℂ), (e₅ : OnePoint ℂ), ∞} := by
        ext x; simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [show D 1 ∩ A = (((↑) : ℂ → OnePoint ℂ) '' F₂) ∩ _ from congrArg (D 1 ∩ ·) hA']
      exact ball_inter_six_encard he34 he₃ he₄ (Set.disjoint_left.mp hDisj he₁)
        (Set.disjoint_left.mp hDisj he₂) fun h ↦ he₅ (subset_convexHull ℝ _ (Or.inr h))
    · have heq : D 2 ∩ A = {(e₅ : OnePoint ℂ), ∞} := by
        ext x; simp only [D, A, Matrix.cons_val_two, Set.mem_inter_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx2, hxA⟩ ↦ ?_, ?_⟩
        · rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hnotD2 e₁ (Or.inl he₁) hx2)
          · exact False.elim (hnotD2 e₂ (Or.inl he₂) hx2)
          · exact False.elim (hnotD2 e₃ (Or.inr he₃) hx2)
          · exact False.elim (hnotD2 e₄ (Or.inr he₄) hx2)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;>
            [exact ⟨Or.inr ⟨e₅, rfl, he₅_gt.le⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩;
             exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩]
      rw [heq]; exact fin_pair_encard (OnePoint.coe_ne_infty e₅)

/-! ### Section 3 & 4 Core Predicates -/

/-- A three-element set `E ⊆ ℂ` is splittable by a strip if some rotation places all points of `E`
strictly outside `{z : ℂ | |z.im| ≤ 1}` with at least one point on each side. -/
def IsSplittableByStrip (E : Set ℂ) : Prop :=
  E.encard = 3 ∧ ∃ a : Circle,
    (∀ z ∈ E, 1 < |(z / (a : ℂ)).im|) ∧ (∃ z ∈ E, 1 < (z / (a : ℂ)).im) ∧
    (∃ w ∈ E, (w / (a : ℂ)).im < -1)

theorem isSplittableByStrip_def (E : Set ℂ) :
    IsSplittableByStrip E ↔ E.encard = 3 ∧ ∃ a : Circle,
      (∀ z ∈ E, 1 < |(z / (a : ℂ)).im|) ∧ (∃ z ∈ E, 1 < (z / (a : ℂ)).im) ∧
      (∃ w ∈ E, (w / (a : ℂ)).im < -1) := Iff.rfl

/-- The closed half-strip `Σ = {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ 1}`. -/
def halfStrip : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ 1}

theorem halfStrip_def : halfStrip = {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ 1} := (rfl)

@[simp] theorem mem_halfStrip {z : ℂ} : z ∈ halfStrip ↔ 0 ≤ z.re ∧ |z.im| ≤ 1 := Iff.rfl

/-- Two complex numbers `z, w` are approximately collinear if some rotation maps both into
`halfStrip`. -/
def ApproxCollinear (z w : ℂ) : Prop :=
  ∃ a : Circle, z / (a : ℂ) ∈ halfStrip ∧ w / (a : ℂ) ∈ halfStrip

theorem approxCollinear_def (z w : ℂ) :
    ApproxCollinear z w ↔
      ∃ a : Circle, z / (a : ℂ) ∈ halfStrip ∧ w / (a : ℂ) ∈ halfStrip := Iff.rfl

/-- Approximate collinearity is symmetric. -/
theorem ApproxCollinear.symm {z w : ℂ} (h : ApproxCollinear z w) : ApproxCollinear w z := by
  rcases h with ⟨a, hz, hw⟩; exact ⟨a, hw, hz⟩

/-- Approximate collinearity is invariant under dividing by a unit complex number. -/
theorem ApproxCollinear.div_circle {z w : ℂ} (h : ApproxCollinear z w) (b : Circle) :
    ApproxCollinear (z / (b : ℂ)) (w / (b : ℂ)) := by
  rcases h with ⟨a, hz, hw⟩; refine ⟨a / b, ?_, ?_⟩
  · simpa [Circle.coe_div, div_div_div_cancel_right₀ b.coe_ne_zero] using hz
  · simpa [Circle.coe_div, div_div_div_cancel_right₀ b.coe_ne_zero] using hw

/-- The closed diameter disc `F(z, w)` in `ℂ` having `z` and `w` as antipodal boundary points. -/
def diamDisc (z w : ℂ) : Set ℂ := Metric.closedBall ((z + w) / 2) (‖z - w‖ / 2)

theorem diamDisc_def (z w : ℂ) :
    diamDisc z w = Metric.closedBall ((z + w) / 2) (‖z - w‖ / 2) := (rfl)

@[simp] theorem mem_diamDisc {z w u : ℂ} :
    u ∈ diamDisc z w ↔ ‖u - (z + w) / 2‖ ≤ ‖z - w‖ / 2 := by
  simp [diamDisc_def, Metric.mem_closedBall, dist_eq_norm]

/-- `z` belongs to the diameter disc `diamDisc z w`. -/
theorem left_mem_diamDisc (z w : ℂ) : z ∈ diamDisc z w := by
  rw [mem_diamDisc, show z - (z + w) / 2 = (z - w) / 2 by ring, norm_div, Complex.norm_ofNat]

/-- `w` belongs to the diameter disc `diamDisc z w`. -/
theorem right_mem_diamDisc (z w : ℂ) : w ∈ diamDisc z w := by
  rw [mem_diamDisc, show w - (z + w) / 2 = -(z - w) / 2 by ring, norm_div, norm_neg,
    Complex.norm_ofNat]

/-- The diameter disc `diamDisc z w` is symmetric in `z` and `w`. -/
theorem diamDisc_symm (z w : ℂ) : diamDisc z w = diamDisc w z := by
  simp only [diamDisc_def, add_comm z w, norm_sub_rev z w]

/-- Every diameter disc `diamDisc z w` is compact in `ℂ`. -/
theorem isCompact_diamDisc (z w : ℂ) : IsCompact (diamDisc z w) :=
  isCompact_closedBall ((z + w) / 2) (‖z - w‖ / 2)

/-- Dividing by a unit complex number `a` maps `diamDisc z w` to `diamDisc (z / a) (w / a)`. -/
theorem diamDisc_div_circle (z w : ℂ) (a : Circle) :
    diamDisc (z / (a : ℂ)) (w / (a : ℂ)) = (fun u ↦ u / (a : ℂ)) '' diamDisc z w := by
  ext v; simp only [mem_diamDisc, Set.mem_image]
  have h1 : (z / (a : ℂ) + w / (a : ℂ)) / 2 = ((z + w) / 2) / (a : ℂ) := by ring
  have h2 : ‖z / (a : ℂ) - w / (a : ℂ)‖ = ‖z - w‖ := by
    rw [← sub_div, norm_div, Circle.norm_coe, div_one]
  rw [h1, h2]; constructor
  · intro hv; refine ⟨v * (a : ℂ), ?_, mul_div_cancel_right₀ v a.coe_ne_zero⟩
    rwa [show ‖v * (a : ℂ) - (z + w) / 2‖ = ‖v - (z + w) / 2 / (a : ℂ)‖ by
      calc ‖v * (a : ℂ) - (z + w) / 2‖ = ‖(v - (z + w) / 2 / (a : ℂ)) * (a : ℂ)‖ := by
            congr 1; field_simp [a.coe_ne_zero]
        _ = ‖v - (z + w) / 2 / (a : ℂ)‖ := by rw [norm_mul, Circle.norm_coe, mul_one]]
  · rintro ⟨u, hu, rfl⟩
    rwa [show ‖u / (a : ℂ) - (z + w) / 2 / (a : ℂ)‖ = ‖u - (z + w) / 2‖ by
      rw [← sub_div, norm_div, Circle.norm_coe, div_one]]

/-- For distinct `z, w : ℂ`, the embedding of `diamDisc z w` into `OnePoint ℂ` is a closed disc. -/
theorem isClosedDisc_coe_diamDisc {z w : ℂ} (hzw : z ≠ w) :
    IsClosedDisc (((↑) : ℂ → OnePoint ℂ) '' diamDisc z w) :=
  isClosedDisc_closedBall_coe (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)))

/-- A three-element set `E ⊆ ℂ` is well-separated from zero if for every approximately collinear
pair `z, w ∈ E`, the diameter disc `diamDisc z w` is disjoint from the closed unit disc. -/
def IsWellSeparatedFromZero (E : Set ℂ) : Prop :=
  E.encard = 3 ∧ ∀ z ∈ E, ∀ w ∈ E, ApproxCollinear z w →
    Disjoint (diamDisc z w) (Metric.closedBall (0 : ℂ) 1)

theorem isWellSeparatedFromZero_def (E : Set ℂ) :
    IsWellSeparatedFromZero E ↔ E.encard = 3 ∧ ∀ z ∈ E, ∀ w ∈ E, ApproxCollinear z w →
      Disjoint (diamDisc z w) (Metric.closedBall (0 : ℂ) 1) := Iff.rfl

end

end Papers.arxiv_2604_00351

end
