module

public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import Mathlib.Algebra.Field.ZMod

import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence

/-!
# Planar Affine Lines and Stevens–de Zeeuw Cartesian-Product Incidence Estimate

Develops explicit slope-intercept and vertical affine lines in `F × F` over an arbitrary field `F`,
classifies one-dimensional affine subspaces of `F × F`, proves Cartesian-product incidence lower
bounds for parameterized line families, and establishes the Stevens–de Zeeuw point–line incidence
estimate for Cartesian products `X ×ˢ Y` in `ZMod p × ZMod p` under standard Lean axioms via a
three-dimensional point–plane incidence reduction to
`Projectivization.exists_const_affinePlaneIncidences_le_zmod`.

## Main declarations

- **Slope-intercept and vertical planar affine lines**:
  `Papers.arxiv_2607_00372.slopeInterceptLine`, `Papers.arxiv_2607_00372.slopeInterceptLine_def`,
  `Papers.arxiv_2607_00372.mem_slopeInterceptLine_iff`,
  `Papers.arxiv_2607_00372.direction_slopeInterceptLine`,
  `Papers.arxiv_2607_00372.finrank_direction_slopeInterceptLine`,
  `Papers.arxiv_2607_00372.slopeInterceptLine_injective`, `Papers.arxiv_2607_00372.verticalLine`,
  `Papers.arxiv_2607_00372.verticalLine_def`, `Papers.arxiv_2607_00372.mem_verticalLine_iff`,
  `Papers.arxiv_2607_00372.direction_verticalLine`,
  `Papers.arxiv_2607_00372.finrank_direction_verticalLine`,
  `Papers.arxiv_2607_00372.verticalLine_injective`,
  `Papers.arxiv_2607_00372.verticalLine_ne_slopeInterceptLine`.
- **Classification and Cartesian-product incidence helpers**:
  `Papers.arxiv_2607_00372.eq_verticalLine_or_slopeInterceptLine_of_finrank_eq_one`,
  `Papers.arxiv_2607_00372.card_filter_product_mem_slopeInterceptLine`,
  `Papers.arxiv_2607_00372.card_filter_product_mem_verticalLine`,
  `Papers.arxiv_2607_00372.finrank_direction_of_mem_image_slopeInterceptLine`,
  `Papers.arxiv_2607_00372.card_image_slopeInterceptLine`,
  `Papers.arxiv_2607_00372.pointLineIncidences_product_image_slopeInterceptLine_ge`.
- **Stevens–de Zeeuw Cartesian-product incidence theorem (under standard Lean axioms)**:
  `Papers.arxiv_2607_00372.exists_const_pointLineIncidences_product_le_zmod`.
- **Non-vacuity and characteristic-cutoff sharpness witnesses**:
  `Papers.arxiv_2607_00372.exists_pointLineIncidences_product_zmod_five_witness`,
  `Papers.arxiv_2607_00372.exists_counterexample_pointLineIncidences_product_without_char_cutoff`,
  `Papers.arxiv_2607_00372.not_exists_const_pointLineIncidences_product_without_char_cutoff`.

## Source correspondence

Corresponds to Guo-Dong Hong, Chong-Wei Liang, and Chun-Yen Shen, *Peres–Schlag's
nonempty-interior problem and a shifted-product variant for product sets*, `arXiv:2607.00372v1`
(`main-2.tex`):
- Section 2.3, Proposition 2.2 (`\label{prop:sdz-cartesian-product-incidence}`):
  `Papers.arxiv_2607_00372.exists_const_pointLineIncidences_product_le_zmod`, together with
  intended-domain non-vacuity on `ZMod 5`
  (`Papers.arxiv_2607_00372.exists_pointLineIncidences_product_zmod_five_witness`)
  and sharpness of the `#X * #L ≤ p ^ 2` cutoff
  (`Papers.arxiv_2607_00372.exists_counterexample_pointLineIncidences_product_without_char_cutoff`,
  `Papers.arxiv_2607_00372.not_exists_const_pointLineIncidences_product_without_char_cutoff`).
- Section 3 (`\eqref{eq:dilated-n-fold-incidence-lower}`) and Section 4
  (`\eqref{eq:shifted-product-incidence-lower}`) slope-intercept line families and incidence lower
  bounds: `Papers.arxiv_2607_00372.slopeInterceptLine` and
  `Papers.arxiv_2607_00372.pointLineIncidences_product_image_slopeInterceptLine_ge`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2607_00372

open AffineSubspace

/-! ### 1. Slope-Intercept and Vertical Affine Lines in `F × F` -/

section PlanarLines

variable {F : Type*} [Field F]

/-- The affine line `{(x, y) ∈ F × F | y = m * x + b}` of slope `m` and `y`-intercept `b` in
`F × F`, constructed as `AffineSubspace.mk' (0, b) (Submodule.span F {(1, m)})`. -/
def slopeInterceptLine (m b : F) : AffineSubspace F (F × F) :=
  AffineSubspace.mk' (0, b) (Submodule.span F {(1, m)})

/-- Definitional expansion of `Papers.arxiv_2607_00372.slopeInterceptLine`. -/
theorem slopeInterceptLine_def (m b : F) :
    slopeInterceptLine m b = AffineSubspace.mk' (0, b) (Submodule.span F {(1, m)}) :=
  rfl

@[simp, grind =]
theorem mem_slopeInterceptLine_iff {m b : F} {p : F × F} :
    p ∈ slopeInterceptLine m b ↔ p.2 = m * p.1 + b := by
  rw [slopeInterceptLine_def, mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have ht1 : t = p.1 := by simpa using congrArg Prod.fst ht
    have ht2 : t * m = p.2 - b := by simpa using congrArg Prod.snd ht
    rw [ht1] at ht2
    linear_combination -ht2
  · intro hp
    exact ⟨p.1, Prod.ext (by simp) (by dsimp; linear_combination -hp)⟩

@[simp]
theorem direction_slopeInterceptLine (m b : F) :
    (slopeInterceptLine m b).direction = Submodule.span F {(1, m)} :=
  direction_mk' (0, b) (Submodule.span F {(1, m)})

@[simp]
theorem finrank_direction_slopeInterceptLine (m b : F) :
    Module.finrank F (slopeInterceptLine m b).direction = 1 := by
  rw [direction_slopeInterceptLine]
  exact finrank_span_singleton (by simp)

/-- A slope-intercept line `slopeInterceptLine m b` uniquely determines both its slope `m` and
its `y`-intercept `b`. -/
theorem slopeInterceptLine_injective :
    Function.Injective2 (slopeInterceptLine (F := F)) := by
  intro m₁ m₂ b₁ b₂ h
  have h0 : ((0 : F), b₁) ∈ slopeInterceptLine m₂ b₂ := by
    rw [← h, mem_slopeInterceptLine_iff]; ring
  have hb : b₁ = b₂ := by rw [mem_slopeInterceptLine_iff] at h0; linear_combination h0
  have h1 : ((1 : F), m₁ + b₁) ∈ slopeInterceptLine m₂ b₂ := by
    rw [← h, mem_slopeInterceptLine_iff]; ring
  rw [mem_slopeInterceptLine_iff, hb] at h1
  exact ⟨by linear_combination h1, hb⟩

/-- The vertical affine line `{(x, y) ∈ F × F | x = c}` at abscissa `c` in `F × F`, constructed
as `AffineSubspace.mk' (c, 0) (Submodule.span F {(0, 1)})`. -/
def verticalLine (c : F) : AffineSubspace F (F × F) :=
  AffineSubspace.mk' (c, 0) (Submodule.span F {(0, 1)})

/-- Definitional expansion of `Papers.arxiv_2607_00372.verticalLine`. -/
theorem verticalLine_def (c : F) :
    verticalLine c = AffineSubspace.mk' (c, 0) (Submodule.span F {(0, 1)}) :=
  rfl

@[simp, grind =]
theorem mem_verticalLine_iff {c : F} {p : F × F} :
    p ∈ verticalLine c ↔ p.1 = c := by
  rw [verticalLine_def, mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have h1 : (0 : F) = p.1 - c := by simpa using congrArg Prod.fst ht
    linear_combination -h1
  · intro hp
    exact ⟨p.2, Prod.ext (by dsimp; linear_combination -hp) (by simp)⟩

@[simp]
theorem direction_verticalLine (c : F) :
    (verticalLine c).direction = Submodule.span F {(0, 1)} :=
  direction_mk' (c, 0) (Submodule.span F {(0, 1)})

@[simp]
theorem finrank_direction_verticalLine (c : F) :
    Module.finrank F (verticalLine c).direction = 1 := by
  rw [direction_verticalLine]
  exact finrank_span_singleton (by simp)

/-- A vertical line `verticalLine c` uniquely determines its abscissa `c`. -/
theorem verticalLine_injective :
    Function.Injective (verticalLine (F := F)) := by
  intro c₁ c₂ h
  have hc : ((c₁, (0 : F)) : F × F) ∈ verticalLine c₂ := by
    rw [← h, mem_verticalLine_iff]
  rwa [mem_verticalLine_iff] at hc

/-- No vertical line in `F × F` coincides with any slope-intercept line. -/
theorem verticalLine_ne_slopeInterceptLine (c m b : F) :
    verticalLine c ≠ slopeInterceptLine m b := by
  intro h
  have hmem : ((c + 1, m * (c + 1) + b) : F × F) ∈ verticalLine c := by
    rw [h, mem_slopeInterceptLine_iff]
  rw [mem_verticalLine_iff] at hmem
  exact one_ne_zero (by linear_combination hmem)

/-- Every one-dimensional affine subspace of `F × F` is either a vertical line `verticalLine c`
or a slope-intercept line `slopeInterceptLine m b`. -/
theorem eq_verticalLine_or_slopeInterceptLine_of_finrank_eq_one
    {ℓ : AffineSubspace F (F × F)} (hℓ : Module.finrank F ℓ.direction = 1) :
    (∃ c : F, ℓ = verticalLine c) ∨ (∃ m b : F, ℓ = slopeInterceptLine m b) := by
  have hnonempty : (ℓ : Set (F × F)).Nonempty := by
    rcases ℓ.eq_bot_or_nonempty with rfl | hne
    · rw [direction_bot, finrank_bot] at hℓ; omega
    · exact hne
  obtain ⟨p₀, hp₀⟩ := hnonempty
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := F) (V := ℓ.direction)).mp hℓ
  have hu0 : (v : F × F) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hmem_iff : ∀ x : F × F, x ∈ ℓ ↔ ∃ t : F, t • (v : F × F) = x - p₀ := fun x ↦ by
    rw [← vsub_right_mem_direction_iff_mem hp₀, vsub_eq_sub]
    exact ⟨fun hx ↦ by
      obtain ⟨t, ht⟩ := hspan ⟨x - p₀, hx⟩
      exact ⟨t, congrArg Subtype.val ht⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ ℓ.direction.smul_mem t v.2⟩
  by_cases hv1 : (v : F × F).1 = 0
  · have hv2 : (v : F × F).2 ≠ 0 := fun h2 ↦ hu0 (Prod.ext hv1 h2)
    refine Or.inl ⟨p₀.1, SetLike.ext fun x ↦ ?_⟩
    rw [hmem_iff, mem_verticalLine_iff]
    constructor
    · rintro ⟨t, ht⟩
      have h1 : t * (v : F × F).1 = x.1 - p₀.1 := congrArg Prod.fst ht
      rw [hv1, mul_zero] at h1; linear_combination -h1
    · intro hx1
      exact ⟨(x.2 - p₀.2) / (v : F × F).2,
        Prod.ext (by simp [hv1, hx1]) (div_mul_cancel₀ (x.2 - p₀.2) hv2)⟩
  · let m : F := (v : F × F).2 / (v : F × F).1
    let b : F := p₀.2 - m * p₀.1
    have hvm : (v : F × F).2 = m * (v : F × F).1 := (div_mul_cancel₀ _ hv1).symm
    refine Or.inr ⟨m, b, SetLike.ext fun x ↦ ?_⟩
    rw [hmem_iff, mem_slopeInterceptLine_iff]
    constructor
    · rintro ⟨t, ht⟩
      have h1 : t * (v : F × F).1 = x.1 - p₀.1 := congrArg Prod.fst ht
      have h2 : t * (v : F × F).2 = x.2 - p₀.2 := congrArg Prod.snd ht
      rw [hvm] at h2; dsimp only [b]; linear_combination -h2 + m * h1
    · intro hx2
      refine ⟨(x.1 - p₀.1) / (v : F × F).1, Prod.ext (div_mul_cancel₀ (x.1 - p₀.1) hv1) ?_⟩
      change ((x.1 - p₀.1) / (v : F × F).1) * (v : F × F).2 = x.2 - p₀.2
      rw [hvm, show ((x.1 - p₀.1) / (v : F × F).1) * (m * (v : F × F).1) =
        m * (((x.1 - p₀.1) / (v : F × F).1) * (v : F × F).1) by ring,
        div_mul_cancel₀ (x.1 - p₀.1) hv1]
      dsimp only [b] at hx2; linear_combination -hx2

end PlanarLines

section ProductIncidenceHelpers

variable {F : Type*} [Field F]

/-- Number of points of `X ×ˢ Y` lying on `slopeInterceptLine m b` equals the number of `x ∈ X`
with `m * x + b ∈ Y`. -/
theorem card_filter_product_mem_slopeInterceptLine [DecidableEq F] (X Y : Finset F) (m b : F)
    [DecidablePred fun p : F × F ↦ p ∈ slopeInterceptLine m b] :
    #{p ∈ X ×ˢ Y | p ∈ slopeInterceptLine m b} = #{x ∈ X | m * x + b ∈ Y} := by
  refine (Finset.card_bij (fun x _ ↦ (x, m * x + b)) ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩, mem_slopeInterceptLine_iff.mpr rfl⟩
  · intro x₁ _ x₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, mem_slopeInterceptLine_iff] at hp
    exact ⟨x, Finset.mem_filter.mpr ⟨hp.1.1, hp.2 ▸ hp.1.2⟩, Prod.ext rfl hp.2.symm⟩

/-- Number of points of `X ×ˢ Y` lying on `verticalLine c` equals `#Y` if `c ∈ X` and `0`
otherwise. -/
theorem card_filter_product_mem_verticalLine [DecidableEq F] (X Y : Finset F) (c : F)
    [DecidablePred fun p : F × F ↦ p ∈ verticalLine c] :
    #{p ∈ X ×ˢ Y | p ∈ verticalLine c} = if c ∈ X then #Y else 0 := by
  split_ifs with hc
  · refine (Finset.card_bij (fun y _ ↦ (c, y)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_).symm
    · exact fun y hy ↦
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hy⟩, mem_verticalLine_iff.mpr rfl⟩
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, mem_verticalLine_iff] at hp
      exact ⟨y, hp.1.2, Prod.ext hp.2.symm rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy hmem
    exact hc (mem_verticalLine_iff.mp hmem ▸ (Finset.mem_product.mp hxy).1)

/-- Every affine subspace in `S.image fun s ↦ slopeInterceptLine (m s) (b s)` has one-dimensional
direction. -/
theorem finrank_direction_of_mem_image_slopeInterceptLine
    [DecidableEq (AffineSubspace F (F × F))] {α : Type*} {S : Finset α} {m b : α → F}
    {ℓ : AffineSubspace F (F × F)}
    (hℓ : ℓ ∈ S.image fun s ↦ slopeInterceptLine (m s) (b s)) :
    Module.finrank F ℓ.direction = 1 := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hℓ
  exact finrank_direction_slopeInterceptLine (m s) (b s)

/-- If `s ↦ (m s, b s)` is injective on `S`, then `S.image fun s ↦ slopeInterceptLine (m s) (b s)`
has cardinality `#S`. -/
theorem card_image_slopeInterceptLine
    [DecidableEq (AffineSubspace F (F × F))] {α : Type*} {S : Finset α} {m b : α → F}
    (hinj : Set.InjOn (fun s ↦ (m s, b s)) (S : Set α)) :
    #(S.image fun s ↦ slopeInterceptLine (m s) (b s)) = #S := by
  refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h ↦ hinj hs₁ hs₂ ?_
  obtain ⟨hm, hb⟩ := slopeInterceptLine_injective h
  exact Prod.ext hm hb

/-- Lower bound on Cartesian-product incidences with an injective family of slope-intercept lines:
if each line `y = m s * x + b s` (`s ∈ S`) has at least `k` elements `x ∈ X` with
`m s * x + b s ∈ Y`, then `#S * k ≤ pointLineIncidences (X ×ˢ Y) L`. -/
theorem pointLineIncidences_product_image_slopeInterceptLine_ge
    [DecidableEq F] [DecidableEq (AffineSubspace F (F × F))] {α : Type*}
    {S : Finset α} {m b : α → F}
    (hinj : Set.InjOn (fun s ↦ (m s, b s)) (S : Set α)) {X Y : Finset F} {k : ℕ}
    (hk : ∀ s ∈ S, k ≤ #(X.filter fun x ↦ m s * x + b s ∈ Y)) :
    #S * k ≤
      pointLineIncidences (X ×ˢ Y) (S.image fun s ↦ slopeInterceptLine (m s) (b s)) := by
  classical
  have hinj_line : Set.InjOn (fun s ↦ slopeInterceptLine (m s) (b s)) (S : Set α) := by
    intro s₁ hs₁ s₂ hs₂ h
    obtain ⟨hm, hb⟩ := slopeInterceptLine_injective h
    exact hinj hs₁ hs₂ (Prod.ext hm hb)
  rw [pointLineIncidences_eq_sum_lines, Finset.sum_image hinj_line,
    ← Finset.sum_const_nat (fun _ _ ↦ rfl : ∀ x ∈ S, (fun _ ↦ k) x = k)]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  exact (hk s hs).trans_eq (card_filter_product_mem_slopeInterceptLine X Y (m s) (b s)).symm

end ProductIncidenceHelpers

/-! ### 2. Stevens–de Zeeuw Reduction to Affine 3D Point–Plane Incidences -/

section StevensDeZeeuwHelpers

private lemma sdzTerm_pow_four {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ l) :
    (x ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4)) ^ 4 =
      x ^ 3 * y ^ 2 * l ^ 3 := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ ((3 : ℝ) / 4)),
    ← Real.rpow_natCast (y ^ ((1 : ℝ) / 2)), ← Real.rpow_natCast (l ^ ((3 : ℝ) / 4)),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hl]
  norm_num

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * (#s : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
      calc (∑ j ∈ s, (f i - f j) ^ 2)
          = ∑ j ∈ s, ((f i ^ 2 - 2 * f i * f j) + f j ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j ∈ s, (f i ^ 2 - 2 * f i * f j)) + ∑ j ∈ s, f j ^ 2 := Finset.sum_add_distrib
        _ = (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      calc (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j)
          = (∑ x ∈ s, 2 * f x) * ∑ j ∈ s, f j := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ x ∈ s, f x) * ∑ j ∈ s, f j := by rw [← Finset.mul_sum]
        _ = 2 * (∑ i ∈ s, f i) ^ 2 := by ring
    rw [hmid]
    ring
  linarith

private lemma pointLineIncidences_vertical_le {F : Type*} [Field F] (X Y : Finset F)
    (L : Finset (AffineSubspace F (F × F)))
    [DecidablePred fun ℓ : AffineSubspace F (F × F) ↦ ∃ c : F, ℓ = verticalLine c] :
    pointLineIncidences (X ×ˢ Y) (L.filter fun ℓ ↦ ∃ c : F, ℓ = verticalLine c) ≤ #X * #Y := by
  classical
  set L_vert := L.filter fun ℓ ↦ ∃ c : F, ℓ = verticalLine c
  set V_X := X.image (verticalLine (F := F))
  rw [pointLineIncidences_eq_sum_lines]
  have hsub : ∑ ℓ ∈ L_vert, #{p ∈ X ×ˢ Y | p ∈ ℓ} ≤ ∑ ℓ ∈ V_X, #Y := by
    calc ∑ ℓ ∈ L_vert, #{p ∈ X ×ˢ Y | p ∈ ℓ}
        = ∑ ℓ ∈ L_vert.filter (· ∈ V_X), #{p ∈ X ×ˢ Y | p ∈ ℓ} +
            ∑ ℓ ∈ L_vert.filter (· ∉ V_X), #{p ∈ X ×ˢ Y | p ∈ ℓ} :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ = ∑ ℓ ∈ L_vert.filter (· ∈ V_X), #{p ∈ X ×ˢ Y | p ∈ ℓ} := by
          suffices ∑ ℓ ∈ L_vert.filter (· ∉ V_X), #{p ∈ X ×ˢ Y | p ∈ ℓ} = 0 by omega
          refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
          obtain ⟨hℓV, hnotVX⟩ := Finset.mem_filter.mp hℓ
          obtain ⟨_, ⟨c, rfl⟩⟩ := Finset.mem_filter.mp hℓV
          have hcX : c ∉ X := fun hc ↦ hnotVX (Finset.mem_image_of_mem _ hc)
          rw [card_filter_product_mem_verticalLine]
          simp [hcX]
      _ ≤ ∑ ℓ ∈ L_vert.filter (· ∈ V_X), #Y := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          obtain ⟨hℓV, _⟩ := Finset.mem_filter.mp hℓ
          obtain ⟨_, ⟨c, rfl⟩⟩ := Finset.mem_filter.mp hℓV
          rw [card_filter_product_mem_verticalLine]
          split_ifs <;> omega
      _ ≤ ∑ ℓ ∈ V_X, #Y :=
          Finset.sum_le_sum_of_subset fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
  refine hsub.trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ card_image_le

private def slopePointEmbed (F : Type*) : ((F × F) × F) ↪ F × F × F where
  toFun u := (u.1.1, u.2, u.1.2)
  inj' u₁ u₂ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h21, h22⟩ := Prod.mk.inj h2
    exact Prod.ext (Prod.ext h1 h22) h21

private def slopePlaneEmbed (F : Type*) [AddGroup F] : (F × (F × F)) ↪ F × F × F where
  toFun v := (-v.1, v.2.1, v.2.2)
  inj' v₁ v₂ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h21, h22⟩ := Prod.mk.inj h2
    exact Prod.ext (neg_injective h1) (Prod.ext h21 h22)

private lemma sq_sum_slope_deg_le_card_mul_affinePlaneIncidences {F : Type*} [Field F]
    [DecidableEq F] (X Y : Finset F) (M₁ : Finset (F × F)) :
    ((∑ ab ∈ M₁, #{x ∈ X | ab.1 * x + ab.2 ∈ Y} : ℕ) : ℝ) ^ 2 ≤
      (#Y : ℝ) *
        (Projectivization.affinePlaneIncidences
          ((M₁ ×ˢ X).map (slopePointEmbed F))
          ((X ×ˢ M₁).map (slopePlaneEmbed F)) : ℝ) := by
  classical
  set P := (M₁ ×ˢ X).map (slopePointEmbed F)
  set Q := (X ×ˢ M₁).map (slopePlaneEmbed F)
  set W := (M₁ ×ˢ X).filter fun abx ↦ abx.1.1 * abx.2 + abx.1.2 ∈ Y
  let eval : (F × F) × F → F := fun abx ↦ abx.1.1 * abx.2 + abx.1.2
  have hW_sum_M : #W = ∑ ab ∈ M₁, #{x ∈ X | ab.1 * x + ab.2 ∈ Y} := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun ab _ ↦ (Finset.card_filter _ _).symm
  have hW_sum_Y : #W = ∑ y ∈ Y, #{abx ∈ W | eval abx = y} :=
    Finset.card_eq_sum_card_fiberwise fun abx hw ↦ (Finset.mem_filter.mp hw).2
  have hcs : ((#W : ℕ) : ℝ) ^ 2 ≤
      (#Y : ℝ) * ∑ y ∈ Y, ((#{abx ∈ W | eval abx = y} : ℕ) : ℝ) ^ 2 := by
    rw [hW_sum_Y, Nat.cast_sum]
    exact sq_sum_le_card_mul_sum_sq_real Y fun y ↦ (#{abx ∈ W | eval abx = y} : ℝ)
  suffices hquad : (∑ y ∈ Y, #{abx ∈ W | eval abx = y} ^ 2) ≤
      Projectivization.affinePlaneIncidences P Q by
    rw [← hW_sum_M]
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact_mod_cast hquad
  let fiberSq : F → Finset (((F × F) × F) × ((F × F) × F)) := fun y ↦
    ({abx ∈ W | eval abx = y}) ×ˢ ({abx ∈ W | eval abx = y})
  have hdisj : (Y : Set F).PairwiseDisjoint fiberSq := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    have hy₁ : eval z.1 = y₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hz₁).1).2
    have hy₂ : eval z.1 = y₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hz₂).1).2
    exact hne (hy₁.symm.trans hy₂)
  have hsum_biUnion : (∑ y ∈ Y, #{abx ∈ W | eval abx = y} ^ 2) = #(Y.biUnion fiberSq) := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [sq, Finset.card_product]
  rw [hsum_biUnion, Projectivization.affinePlaneIncidences_eq_card_filter]
  let Φ : (((F × F) × F) × ((F × F) × F)) → (F × F × F) × (F × F × F) := fun z ↦
    (slopePointEmbed F (z.1.1, z.2.2), slopePlaneEmbed F (z.1.2, z.2.1))
  refine Finset.card_le_card_of_injOn Φ (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_)
  · obtain ⟨y, _, hzy⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzy
    obtain ⟨hw1, he1⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hw2, he2⟩ := Finset.mem_filter.mp hz2
    obtain ⟨hm1, hx1⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw1).1
    obtain ⟨hm2, hx2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw2).1
    have heq : z.1.1.1 * z.1.2 + z.1.1.2 = z.2.1.1 * z.2.2 + z.2.1.2 := he1.trans he2.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_map_of_mem _ (Finset.mem_product.mpr ⟨hm1, hx2⟩)
    · exact Finset.mem_map_of_mem _ (Finset.mem_product.mpr ⟨hx1, hm2⟩)
    · change z.1.1.2 = -z.1.2 * z.1.1.1 + z.2.1.1 * z.2.2 + z.2.1.2
      linear_combination heq
  · obtain ⟨hp, hq⟩ := Prod.mk.inj h
    have hp' := (slopePointEmbed F).injective hp
    have hq' := (slopePlaneEmbed F).injective hq
    exact Prod.ext (Prod.ext (Prod.mk.inj hp').1 (Prod.mk.inj hq').1)
      (Prod.ext (Prod.mk.inj hq').2 (Prod.mk.inj hp').2)

private lemma card_le_of_pairwiseDisjoint_product_subsets {α β γ : Type*}
    {S : Finset α} {X : Finset β} {Y : Finset γ} {G : α → Finset (β × γ)}
    {I₀ Lcard : ℝ} (hI₀_pos : 0 < I₀) (hLpos : 0 < Lcard)
    (hdisj : (S : Set α).PairwiseDisjoint G)
    (hsub : ∀ q ∈ S, G q ⊆ X ×ˢ Y)
    (hge : ∀ q ∈ S, I₀ / (4 * Lcard) ≤ (#(G q) : ℝ)) :
    (#S : ℝ) ≤ 4 * (#X : ℝ) * (#Y : ℝ) * Lcard / I₀ := by
  classical
  have hsum_le : ∑ q ∈ S, #(G q) ≤ #X * #Y := by
    rw [← Finset.card_biUnion hdisj, ← Finset.card_product]
    exact Finset.card_le_card fun xy hxy ↦ by
      obtain ⟨q, hqS, hxyq⟩ := Finset.mem_biUnion.mp hxy
      exact hsub q hqS hxyq
  have hsum_ge : (#S : ℝ) * (I₀ / (4 * Lcard)) ≤ (∑ q ∈ S, #(G q) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hge
  have hineq : (#S : ℝ) * (I₀ / (4 * Lcard)) ≤ (#X : ℝ) * (#Y : ℝ) :=
    hsum_ge.trans (by exact_mod_cast hsum_le)
  rw [le_div_iff₀ hI₀_pos]
  have hmul := mul_le_mul_of_nonneg_right hineq (by positivity : 0 ≤ 4 * Lcard)
  have hcancel : (#S : ℝ) * (I₀ / (4 * Lcard)) * (4 * Lcard) = (#S : ℝ) * I₀ := by
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith

private lemma card_collinear_subset_slopePoint_le {F : Type*} [Field F] [DecidableEq F]
    {X Y : Finset F} {M₁ : Finset (F × F)} {I₀ Lcard : ℝ}
    (hXpos : 1 ≤ #X) (hLpos : 0 < Lcard) (hI₀_gt : 8 * Lcard < I₀)
    (hM₁ : ∀ ab ∈ M₁, I₀ / (2 * Lcard) < (#{x ∈ X | ab.1 * x + ab.2 ∈ Y} : ℝ))
    {S : Finset (F × F × F)}
    (hSP : S ⊆ (M₁ ×ˢ X).map (slopePointEmbed F))
    (hScol : Collinear F (S : Set (F × F × F))) :
    (#S : ℝ) ≤ (#X : ℝ) + 4 * (#X : ℝ) * (#Y : ℝ) * Lcard / I₀ := by
  classical
  have hI₀_pos : 0 < I₀ := by linarith
  have hX_nonneg : 0 ≤ (#X : ℝ) := Nat.cast_nonneg _
  have hrhs_extra : 0 ≤ 4 * (#X : ℝ) * (#Y : ℝ) * Lcard / I₀ := by positivity
  by_cases hS1 : #S ≤ 1
  · have hSX : (#S : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hS1.trans hXpos
    linarith
  obtain ⟨p₀, hp₀, p₁, hp₁, hp₀₁⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hS1)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p₀) hp₀).mp hScol
  have hv0 : v ≠ 0 := fun hv_zero ↦ by
    obtain ⟨t₁, ht₁⟩ := hv p₁ hp₁
    rw [hv_zero, smul_zero, zero_vadd] at ht₁
    exact hp₀₁ ht₁.symm
  have hmemP : ∀ q ∈ S, (q.1, q.2.2) ∈ M₁ ∧ q.2.1 ∈ X := fun q hq ↦ by
    obtain ⟨⟨ab, x⟩, habx, hqeq⟩ := Finset.mem_map.mp (hSP hq)
    obtain ⟨hab, hx⟩ := Finset.mem_product.mp habx
    change (ab.1, x, ab.2) = q at hqeq
    subst hqeq
    exact ⟨hab, hx⟩
  by_cases hv21 : v.2.1 ≠ 0
  · have hinj : Set.InjOn (fun q : F × F × F ↦ q.2.1) (S : Set (F × F × F)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨t₁, rfl⟩ := hv q₁ hq₁
      obtain ⟨t₂, rfl⟩ := hv q₂ hq₂
      have ht : (t₁ - t₂) * v.2.1 = 0 := by
        have hmid : t₁ * v.2.1 + p₀.2.1 = t₂ * v.2.1 + p₀.2.1 := heq
        linear_combination hmid
      rw [sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hv21)]
    have hSX : (#S : ℝ) ≤ (#X : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn _ (fun q hq ↦ (hmemP q hq).2) hinj
    linarith
  push Not at hv21
  have hdeg_pred : ∀ ab ∈ M₁,
      I₀ / (4 * Lcard) ≤ ((#{x ∈ X | ab.1 * x + ab.2 ∈ Y} - 1 : ℕ) : ℝ) := fun ab hab ↦ by
    have hd_mul : I₀ < (#{x ∈ X | ab.1 * x + ab.2 ∈ Y} : ℝ) * (2 * Lcard) :=
      (div_lt_iff₀ (by positivity)).mp (hM₁ ab hab)
    have h4nat : 4 < #{x ∈ X | ab.1 * x + ab.2 ∈ Y} := by exact_mod_cast (by nlinarith :
      (4 : ℝ) < (#{x ∈ X | ab.1 * x + ab.2 ∈ Y} : ℝ))
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_le_iff₀ (by positivity)]
    nlinarith
  by_cases hv1 : v.1 = 0
  · let A : (F × F × F) → Finset (F × F) := fun q ↦
      (X ×ˢ Y).filter fun xy ↦ xy ∈ slopeInterceptLine q.1 q.2.2
    have hdisj : (S : Set (F × F × F)).PairwiseDisjoint A := by
      intro q₁ hq₁ q₂ hq₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro xy hxy₁ hxy₂
      obtain ⟨t₁, ht₁⟩ := hv q₁ hq₁
      obtain ⟨t₂, ht₂⟩ := hv q₂ hq₂
      have hq₁1 : q₁.1 = p₀.1 := by simpa [hv1] using congrArg Prod.fst ht₁
      have hq₂1 : q₂.1 = p₀.1 := by simpa [hv1] using congrArg Prod.fst ht₂
      have hq₁21 : q₁.2.1 = p₀.2.1 := by simpa [hv21] using congrArg (fun z ↦ z.2.1) ht₁
      have hq₂21 : q₂.2.1 = p₀.2.1 := by simpa [hv21] using congrArg (fun z ↦ z.2.1) ht₂
      have hy₁ := mem_slopeInterceptLine_iff.mp (Finset.mem_filter.mp hxy₁).2
      have hy₂ := mem_slopeInterceptLine_iff.mp (Finset.mem_filter.mp hxy₂).2
      rw [hq₁1] at hy₁
      rw [hq₂1] at hy₂
      exact hne (Prod.ext (hq₁1.trans hq₂1.symm)
        (Prod.ext (hq₁21.trans hq₂21.symm) (by linear_combination hy₂ - hy₁)))
    have hSbound := card_le_of_pairwiseDisjoint_product_subsets hI₀_pos hLpos hdisj
      (fun _ _ ↦ Finset.filter_subset _ _) fun q hq ↦ by
        rw [card_filter_product_mem_slopeInterceptLine]
        exact (hdeg_pred _ (hmemP q hq).1).trans
          (by exact_mod_cast Nat.sub_le #{x ∈ X | q.1 * x + q.2.2 ∈ Y} 1)
    linarith
  · let x_star : F := -(v.2.2 / v.1)
    let y_star : F := p₀.1 * x_star + p₀.2.2
    have hstar_mem : ∀ q ∈ S, (x_star, y_star) ∈ slopeInterceptLine q.1 q.2.2 := fun q hq ↦ by
      obtain ⟨t, ht⟩ := hv q hq
      have hq1 : q.1 = t * v.1 + p₀.1 := congrArg Prod.fst ht
      have hq22 : q.2.2 = t * v.2.2 + p₀.2.2 := congrArg (fun z ↦ z.2.2) ht
      rw [mem_slopeInterceptLine_iff, hq1, hq22]
      dsimp only [y_star, x_star]
      have hdiv : v.1 * (v.2.2 / v.1) = v.2.2 := mul_div_cancel₀ v.2.2 hv1
      linear_combination t * hdiv
    let B : (F × F × F) → Finset (F × F) := fun q ↦
      ((X ×ˢ Y).filter fun xy ↦ xy ∈ slopeInterceptLine q.1 q.2.2).erase (x_star, y_star)
    have hdisj : (S : Set (F × F × F)).PairwiseDisjoint B := by
      intro q₁ hq₁ q₂ hq₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro xy hxy₁ hxy₂
      obtain ⟨hne_star, hxy₁'⟩ := Finset.mem_erase.mp hxy₁
      obtain ⟨_, hxy₂'⟩ := Finset.mem_erase.mp hxy₂
      have hy₁ := mem_slopeInterceptLine_iff.mp (Finset.mem_filter.mp hxy₁').2
      have hy₂ := mem_slopeInterceptLine_iff.mp (Finset.mem_filter.mp hxy₂').2
      have hs₁ := mem_slopeInterceptLine_iff.mp (hstar_mem q₁ hq₁)
      have hs₂ := mem_slopeInterceptLine_iff.mp (hstar_mem q₂ hq₂)
      have hdiff : (q₁.1 - q₂.1) * (xy.1 - x_star) = 0 := by
        linear_combination (hy₂ - hs₂) - (hy₁ - hs₁)
      have hq1_ne : q₁.1 ≠ q₂.1 := fun hq1_eq ↦ by
        obtain ⟨t₁, rfl⟩ := hv q₁ hq₁
        obtain ⟨t₂, rfl⟩ := hv q₂ hq₂
        have ht_eq : (t₁ - t₂) * v.1 = 0 := by
          have hfst : t₁ * v.1 + p₀.1 = t₂ * v.1 + p₀.1 := hq1_eq
          linear_combination hfst
        exact hne (by rw [sub_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_right hv1)])
      have hx_eq : xy.1 = x_star :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hq1_ne))
      exact hne_star (Prod.ext hx_eq (by rw [hy₁, hx_eq, hs₁]))
    have hSbound := card_le_of_pairwiseDisjoint_product_subsets hI₀_pos hLpos hdisj
      (fun _ _ ↦ (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) fun q hq ↦ by
        have hpred : #{p ∈ X ×ˢ Y | p ∈ slopeInterceptLine q.1 q.2.2} - 1 ≤ #(B q) :=
          Finset.pred_card_le_card_erase
        rw [card_filter_product_mem_slopeInterceptLine] at hpred
        exact (hdeg_pred _ (hmemP q hq).1).trans (by exact_mod_cast hpred)
    linarith

private lemma sdz_bound_of_sq_le {C_rud x y l I₀ : ℝ}
    (hCrud_pos : 0 < C_rud) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ l)
    (hI₀_pos : 0 < I₀) (hy2_le : y ^ 2 ≤ x * l)
    (hI₀_sq : I₀ ^ 2 ≤
      C_rud * (8 * x * y * l * Real.sqrt (x * l) + 16 * x ^ 2 * y ^ 2 * l ^ 2 / I₀)) :
    I₀ ≤ 4 * (C_rud + 1) *
      (x ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4)) := by
  set T : ℝ := x ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4)
  have hT_nonneg : 0 ≤ T := by positivity
  have hT_pow4 : T ^ 4 = x ^ 3 * y ^ 2 * l ^ 3 := sdzTerm_pow_four hx hy hl
  rcases le_or_gt (I₀ ^ 2) (16 * C_rud * (x * y * l * Real.sqrt (x * l))) with hcase1 | hcase2
  · refine (pow_le_pow_iff_left₀ hI₀_pos.le (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
    have hsq := pow_le_pow_left₀ (sq_nonneg I₀) hcase1 2
    have hrew : (16 * C_rud * (x * y * l * Real.sqrt (x * l))) ^ 2 =
        256 * C_rud ^ 2 * (x ^ 3 * y ^ 2 * l ^ 3) := by
      calc (16 * C_rud * (x * y * l * Real.sqrt (x * l))) ^ 2
          = 256 * C_rud ^ 2 * (x ^ 2 * y ^ 2 * l ^ 2) * Real.sqrt (x * l) ^ 2 := by ring
        _ = 256 * C_rud ^ 2 * (x ^ 2 * y ^ 2 * l ^ 2) * (x * l) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = 256 * C_rud ^ 2 * (x ^ 3 * y ^ 2 * l ^ 3) := by ring
    have hconst : 256 * C_rud ^ 2 ≤ (4 * (C_rud + 1)) ^ 4 := by
      nlinarith [sq_nonneg C_rud, sq_nonneg (C_rud ^ 2)]
    calc I₀ ^ 4 = (I₀ ^ 2) ^ 2 := by ring
      _ ≤ 256 * C_rud ^ 2 * (x ^ 3 * y ^ 2 * l ^ 3) := hrew ▸ hsq
      _ ≤ (4 * (C_rud + 1)) ^ 4 * (x ^ 3 * y ^ 2 * l ^ 3) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (4 * (C_rud + 1) * T) ^ 4 := by rw [mul_pow (4 * (C_rud + 1)) T 4, hT_pow4]
  · have hcase2' : I₀ ^ 2 ≤ 32 * C_rud * x ^ 2 * y ^ 2 * l ^ 2 / I₀ := by
      set A := C_rud * (x * y * l * Real.sqrt (x * l))
      set B := C_rud * x ^ 2 * y ^ 2 * l ^ 2 / I₀
      have h1 : I₀ ^ 2 ≤ 8 * A + 16 * B :=
        hI₀_sq.trans_eq (by dsimp only [A, B]; ring)
      have h2 : 16 * A < I₀ ^ 2 :=
        (by dsimp only [A]; ring : 16 * A = 16 * C_rud * (x * y * l * Real.sqrt (x * l))).trans_lt
          hcase2
      have h3 : I₀ ^ 2 ≤ 32 * B := by linarith
      exact h3.trans_eq (by dsimp only [B]; ring)
    have hcube : I₀ ^ 3 ≤ 32 * C_rud * (x ^ 2 * y ^ 2 * l ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hcase2' hI₀_pos.le
      rw [div_mul_cancel₀ _ hI₀_pos.ne'] at hmul
      linarith
    refine (pow_le_pow_iff_left₀ hI₀_pos.le (by positivity) (by norm_num : 12 ≠ 0)).mp ?_
    have hpow12 := pow_le_pow_left₀ (by positivity) hcube 4
    have hdeg12 : x ^ 8 * y ^ 8 * l ^ 8 ≤ (x ^ 3 * y ^ 2 * l ^ 3) ^ 3 := by
      calc x ^ 8 * y ^ 8 * l ^ 8
          = (x ^ 8 * y ^ 6 * l ^ 8) * y ^ 2 := by ring
        _ ≤ (x ^ 8 * y ^ 6 * l ^ 8) * (x * l) :=
            mul_le_mul_of_nonneg_left hy2_le (by positivity)
        _ = (x ^ 3 * y ^ 2 * l ^ 3) ^ 3 := by ring
    have hconst12 : (32 * C_rud) ^ 4 ≤ (4 * (C_rud + 1)) ^ 12 := by
      have h1 : 32 * C_rud ≤ (4 * (C_rud + 1)) ^ 3 := by nlinarith [sq_nonneg C_rud]
      calc (32 * C_rud) ^ 4 ≤ ((4 * (C_rud + 1)) ^ 3) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
        _ = (4 * (C_rud + 1)) ^ 12 := by ring
    calc I₀ ^ 12 = (I₀ ^ 3) ^ 4 := by ring
      _ ≤ (32 * C_rud) ^ 4 * (x ^ 8 * y ^ 8 * l ^ 8) := by
          calc (I₀ ^ 3) ^ 4 ≤ (32 * C_rud * (x ^ 2 * y ^ 2 * l ^ 2)) ^ 4 := hpow12
            _ = (32 * C_rud) ^ 4 * (x ^ 8 * y ^ 8 * l ^ 8) := by ring
      _ ≤ (4 * (C_rud + 1)) ^ 12 * (x ^ 3 * y ^ 2 * l ^ 3) ^ 3 :=
          mul_le_mul hconst12 hdeg12 (by positivity) (by positivity)
      _ = (4 * (C_rud + 1) * T) ^ 12 := by
          rw [mul_pow (4 * (C_rud + 1)) T 12, show T ^ 12 = (T ^ 4) ^ 3 by ring, hT_pow4]

private lemma slope_incidences_le_of_rudnev {p : ℕ} [Fact p.Prime]
    {C_rud : ℝ} (hCrud_pos : 0 < C_rud)
    (hCrud : ∀ (P Q : Finset (ZMod p × ZMod p × ZMod p)), #P ≤ #Q → #P ≤ p ^ 2 →
      (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
        C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) +
          (Projectivization.affineMaxCollinear P : ℝ) * (#Q : ℝ)))
    {X Y : Finset (ZMod p)} {M : Finset (ZMod p × ZMod p)} {Lcard : ℕ}
    (hXpos : 1 ≤ #X) (hLpos : 1 ≤ Lcard)
    (hML : #M ≤ Lcard) (hXL_le : #X ≤ Lcard)
    (hY2_lt : #Y ^ 2 < #X * Lcard) (hXL_p2 : #X * Lcard ≤ p ^ 2) :
    ((∑ ab ∈ M, #{x ∈ X | ab.1 * x + ab.2 ∈ Y} : ℕ) : ℝ) ≤
      4 * (C_rud + 1) *
        ((#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) * (Lcard : ℝ) ^ ((3 : ℝ) / 4)) +
        8 * (Lcard : ℝ) := by
  classical
  set I₀_nat := ∑ ab ∈ M, #{x ∈ X | ab.1 * x + ab.2 ∈ Y}
  set I₀ : ℝ := (I₀_nat : ℝ)
  set x : ℝ := (#X : ℝ)
  set y : ℝ := (#Y : ℝ)
  set l : ℝ := (Lcard : ℝ)
  set T : ℝ := x ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4)
  have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
  have hy_nonneg : 0 ≤ y := Nat.cast_nonneg _
  have hl_pos : 0 < l := by
    dsimp only [l]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hLpos
  have hT_nonneg : 0 ≤ T := by positivity
  by_cases hI₀_small : I₀ ≤ 8 * l
  · linarith [show 0 ≤ 4 * (C_rud + 1) * T by positivity]
  push Not at hI₀_small
  have hI₀_pos : 0 < I₀ := by linarith
  set M₁ := M.filter fun ab ↦ I₀ / (2 * l) < (#{u ∈ X | ab.1 * u + ab.2 ∈ Y} : ℝ)
  set M₂ := M.filter fun ab ↦ ¬ (I₀ / (2 * l) < (#{u ∈ X | ab.1 * u + ab.2 ∈ Y} : ℝ))
  set I₁_nat := ∑ ab ∈ M₁, #{u ∈ X | ab.1 * u + ab.2 ∈ Y}
  have hI₁_ge : I₀ / 2 ≤ (I₁_nat : ℝ) := by
    have hsplit : I₀_nat = I₁_nat + ∑ ab ∈ M₂, #{u ∈ X | ab.1 * u + ab.2 ∈ Y} :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcompl : (∑ ab ∈ M₂, (#{u ∈ X | ab.1 * u + ab.2 ∈ Y} : ℝ)) ≤ I₀ / 2 := by
      calc (∑ ab ∈ M₂, (#{u ∈ X | ab.1 * u + ab.2 ∈ Y} : ℝ))
          ≤ ∑ _ab ∈ M₂, (I₀ / (2 * l)) :=
            Finset.sum_le_sum fun ab hab ↦ not_lt.mp (Finset.mem_filter.mp hab).2
        _ ≤ (#M : ℝ) * (I₀ / (2 * l)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ l * (I₀ / (2 * l)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [l]; exact_mod_cast hML) (by positivity)
        _ = I₀ / 2 := by have hl_ne : l ≠ 0 := hl_pos.ne'; field_simp [hl_ne]
    have hsplit_r : I₀ = (I₁_nat : ℝ) + ∑ ab ∈ M₂, (#{u ∈ X | ab.1 * u + ab.2 ∈ Y} : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_add]; exact congrArg Nat.cast hsplit
    linarith
  set P := (M₁ ×ˢ X).map (slopePointEmbed (ZMod p))
  set Q := (X ×ˢ M₁).map (slopePlaneEmbed (ZMod p))
  have hP_card : #P = #M₁ * #X := by rw [Finset.card_map, Finset.card_product]
  have hQ_card : #Q = #X * #M₁ := by rw [Finset.card_map, Finset.card_product]
  have hPQ_eq : #P = #Q := by rw [hP_card, hQ_card, Nat.mul_comm]
  have hM₁_le : #M₁ ≤ Lcard := (Finset.card_filter_le _ _).trans hML
  have hP_le_XL : #P ≤ #X * Lcard := by
    rw [hP_card, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hM₁_le
  have hcs := sq_sum_slope_deg_le_card_mul_affinePlaneIncidences X Y M₁
  have hrud := hCrud P Q hPQ_eq.le (hP_le_XL.trans hXL_p2)
  obtain ⟨S, hSP, hScol, hScard⟩ := Projectivization.exists_subset_collinear_card_eq P
  have hcoll : (Projectivization.affineMaxCollinear P : ℝ) ≤ x + 4 * x * y * l / I₀ := by
    rw [← hScard]
    exact card_collinear_subset_slopePoint_le hXpos hl_pos hI₀_small
      (fun ab hab ↦ (Finset.mem_filter.mp hab).2) hSP hScol
  have hP_real : (#P : ℝ) ≤ x * l := by dsimp only [x, l]; exact_mod_cast hP_le_XL
  have hQ_real : (#Q : ℝ) ≤ x * l := hPQ_eq ▸ hP_real
  have hxl_le : x ≤ l := by dsimp only [x, l]; exact_mod_cast hXL_le
  have hx_le_sqrt : x ≤ Real.sqrt (x * l) := by
    calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_nonneg).symm
      _ ≤ Real.sqrt (x * l) := Real.sqrt_le_sqrt (by nlinarith)
  have hterm1 : (#Q : ℝ) * Real.sqrt (#P : ℝ) ≤ x * l * Real.sqrt (x * l) :=
    mul_le_mul hQ_real (Real.sqrt_le_sqrt hP_real) (Real.sqrt_nonneg _) (by positivity)
  have hterm2 : (Projectivization.affineMaxCollinear P : ℝ) * (#Q : ℝ) ≤
      x * l * Real.sqrt (x * l) + 4 * x ^ 2 * y * l ^ 2 / I₀ := by
    calc (Projectivization.affineMaxCollinear P : ℝ) * (#Q : ℝ)
        ≤ (x + 4 * x * y * l / I₀) * (x * l) :=
          mul_le_mul hcoll hQ_real (Nat.cast_nonneg _) (by positivity)
      _ = x * l * x + 4 * x ^ 2 * y * l ^ 2 / I₀ := by
          have hI₀_ne : I₀ ≠ 0 := hI₀_pos.ne'
          field_simp [hI₀_ne]
      _ ≤ x * l * Real.sqrt (x * l) + 4 * x ^ 2 * y * l ^ 2 / I₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le_sqrt (mul_nonneg hx_nonneg hl_pos.le)) le_rfl
  have hI₀_sq : I₀ ^ 2 ≤
      C_rud * (8 * x * y * l * Real.sqrt (x * l) + 16 * x ^ 2 * y ^ 2 * l ^ 2 / I₀) := by
    have hquarter : I₀ ^ 2 / 4 ≤ (I₁_nat : ℝ) ^ 2 := by
      calc I₀ ^ 2 / 4 = (I₀ / 2) ^ 2 := by ring
        _ ≤ (I₁_nat : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hI₁_ge 2
    have hprod : (I₁_nat : ℝ) ^ 2 ≤
        y * (C_rud * (2 * x * l * Real.sqrt (x * l) + 4 * x ^ 2 * y * l ^ 2 / I₀)) := by
      refine hcs.trans (mul_le_mul_of_nonneg_left ?_ hy_nonneg)
      refine hrud.trans (mul_le_mul_of_nonneg_left ?_ hCrud_pos.le)
      linarith
    have h4 : 4 * (y * (C_rud * (2 * x * l * Real.sqrt (x * l) + 4 * x ^ 2 * y * l ^ 2 / I₀))) =
        C_rud * (8 * x * y * l * Real.sqrt (x * l) + 16 * x ^ 2 * y ^ 2 * l ^ 2 / I₀) := by
      have hI₀_ne : I₀ ≠ 0 := hI₀_pos.ne'
      field_simp [hI₀_ne]
      ring
    linarith [hquarter.trans hprod]
  have hy2_real : y ^ 2 ≤ x * l := by dsimp only [x, y, l]; exact_mod_cast hY2_lt.le
  have hmain : I₀ ≤ 4 * (C_rud + 1) * T :=
    sdz_bound_of_sq_le hCrud_pos hx_nonneg hy_nonneg hl_pos.le hI₀_pos hy2_real hI₀_sq
  linarith

end StevensDeZeeuwHelpers

/-! ### 3. Stevens–de Zeeuw Cartesian-Product Incidence Theorem -/

/-- Stevens–de Zeeuw Cartesian-product point–line incidence bound over prime fields `ZMod p`:
there exists an absolute constant `C > 0` such that for every prime `p`, finite subsets
`X, Y : Finset (ZMod p)`, and finite family `L` of one-dimensional affine subspaces of
`ZMod p × ZMod p` satisfying `#X ≤ #Y`, `#X * #Y ^ 2 ≤ #L ^ 3`, and `#X * #L ≤ p ^ 2`, the
incidence count `pointLineIncidences (X ×ˢ Y) L` is at most
`C * (#X ^ (3 / 4) * #Y ^ (1 / 2) * #L ^ (3 / 4) + #L)`. -/
theorem exists_const_pointLineIncidences_product_le_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime]
        (X Y : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1) →
        #X ≤ #Y →
        #X * #Y ^ 2 ≤ #L ^ 3 →
        #X * #L ≤ p ^ 2 →
        (AffineSubspace.pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
          C * ((#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) *
            (#L : ℝ) ^ ((3 : ℝ) / 4) + (#L : ℝ)) := by
  obtain ⟨C_rud, hCrud_pos, hCrud⟩ := Projectivization.exists_const_affinePlaneIncidences_le_zmod
  refine ⟨4 * C_rud + 8, by positivity, fun p _ X Y L hL hXY hXYL hXLp ↦ ?_⟩
  classical
  set x : ℝ := (#X : ℝ)
  set y : ℝ := (#Y : ℝ)
  set l : ℝ := (#L : ℝ)
  set T : ℝ := x ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4)
  have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
  have hy_nonneg : 0 ≤ y := Nat.cast_nonneg _
  have hl_nonneg : 0 ≤ l := Nat.cast_nonneg _
  have hT_nonneg : 0 ≤ T := by positivity
  rcases Nat.eq_zero_or_pos #X with hX0 | hXpos
  · rw [Finset.card_eq_zero.mp hX0]; simp only [Finset.empty_product,
      pointLineIncidences_empty_left, Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos #Y with hY0 | hYpos
  · rw [Finset.card_eq_zero.mp hY0]; simp only [Finset.product_empty,
      pointLineIncidences_empty_left, Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos #L with hL0 | hLpos
  · rw [Finset.card_eq_zero.mp hL0]; simp only [pointLineIncidences_empty_right,
      Nat.cast_zero]; positivity
  have hXL : #X ≤ #L := by
    refine (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp ?_
    calc #X ^ 3 = #X * #X ^ 2 := by ring
      _ ≤ #X * #Y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXY 2)
      _ ≤ #L ^ 3 := hXYL
  set L_vert := L.filter fun ℓ ↦ ∃ c : ZMod p, ℓ = verticalLine c
  set L_slope := L.filter fun ℓ ↦ ∃ m b : ZMod p, ℓ = slopeInterceptLine m b
  have hcov : L ⊆ L_vert ∪ L_slope := by
    intro ℓ hℓ
    rcases eq_verticalLine_or_slopeInterceptLine_of_finrank_eq_one (hL ℓ hℓ) with hm | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hℓ, hm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, hm⟩)
  have hsplit : pointLineIncidences (X ×ˢ Y) L ≤
      pointLineIncidences (X ×ˢ Y) L_vert + pointLineIncidences (X ×ˢ Y) L_slope :=
    (pointLineIncidences_mono Subset.rfl hcov).trans (pointLineIncidences_union_right_le _ _ _)
  have hT_pow4 : T ^ 4 = x ^ 3 * y ^ 2 * l ^ 3 := sdzTerm_pow_four hx_nonneg hy_nonneg hl_nonneg
  have hxyl_real : x * y ^ 2 ≤ l ^ 3 := by dsimp only [x, y, l]; exact_mod_cast hXYL
  have hvert : (pointLineIncidences (X ×ˢ Y) L_vert : ℝ) ≤ T := by
    have hv_xy : (pointLineIncidences (X ×ˢ Y) L_vert : ℝ) ≤ x * y := by
      dsimp only [L_vert, x, y]
      exact_mod_cast pointLineIncidences_vertical_le X Y L
    refine hv_xy.trans
      ((pow_le_pow_iff_left₀ (by positivity) hT_nonneg (by norm_num : 4 ≠ 0)).mp ?_)
    rw [hT_pow4]
    calc (x * y) ^ 4 = x ^ 3 * y ^ 2 * (x * y ^ 2) := by ring
      _ ≤ x ^ 3 * y ^ 2 * l ^ 3 := mul_le_mul_of_nonneg_left hxyl_real (by positivity)
  set M : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun ab ↦ slopeInterceptLine ab.1 ab.2 ∈ L_slope
  have hM_le_L : #M ≤ #L :=
    (Finset.card_le_card_of_injOn (fun ab : ZMod p × ZMod p ↦ slopeInterceptLine ab.1 ab.2)
      (fun ab hab ↦ (Finset.mem_filter.mp hab).2) fun _ _ _ _ h ↦
        Prod.ext (slopeInterceptLine_injective h).1 (slopeInterceptLine_injective h).2).trans
      (Finset.card_filter_le _ _)
  have hslope_eq : pointLineIncidences (X ×ˢ Y) L_slope =
      ∑ ab ∈ M, #{u ∈ X | ab.1 * u + ab.2 ∈ Y} := by
    rw [pointLineIncidences_eq_sum_lines]
    refine (Finset.sum_bij (fun ab _ ↦ slopeInterceptLine ab.1 ab.2)
      (fun ab hab ↦ (Finset.mem_filter.mp hab).2)
      (fun ab₁ _ ab₂ _ h ↦ ?_)
      (fun ℓ hℓ ↦ ?_)
      (fun ab _ ↦ (card_filter_product_mem_slopeInterceptLine X Y ab.1 ab.2).symm)).symm
    · obtain ⟨hm, hb⟩ := slopeInterceptLine_injective h
      exact Prod.ext hm hb
    · obtain ⟨_, ⟨m, b, rfl⟩⟩ := Finset.mem_filter.mp hℓ
      exact ⟨(m, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩, rfl⟩
  have hslope : (pointLineIncidences (X ×ˢ Y) L_slope : ℝ) ≤ 4 * (C_rud + 1) * T + 8 * l := by
    rcases le_or_gt (#X * #L) (#Y ^ 2) with hreg1 | hreg2
    · have hI₀_xl : pointLineIncidences (X ×ˢ Y) L_slope ≤ #X * #L := by
        rw [hslope_eq]
        calc ∑ ab ∈ M, #{u ∈ X | ab.1 * u + ab.2 ∈ Y}
            ≤ ∑ _ab ∈ M, #X := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
          _ = #M * #X := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ #X * #L := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hM_le_L
      have hxl_le_T : x * l ≤ T := by
        refine (pow_le_pow_iff_left₀ (by positivity) hT_nonneg (by norm_num : 4 ≠ 0)).mp ?_
        have hxl_y2 : x * l ≤ y ^ 2 := by dsimp only [x, y, l]; exact_mod_cast hreg1
        rw [hT_pow4]
        calc (x * l) ^ 4 = x ^ 3 * l ^ 3 * (x * l) := by ring
          _ ≤ x ^ 3 * l ^ 3 * y ^ 2 := mul_le_mul_of_nonneg_left hxl_y2 (by positivity)
          _ = x ^ 3 * y ^ 2 * l ^ 3 := by ring
      have hI₀_r : (pointLineIncidences (X ×ˢ Y) L_slope : ℝ) ≤ x * l := by
        dsimp only [x, l]
        exact_mod_cast hI₀_xl
      have h1 : x * l ≤ 4 * (C_rud + 1) * T :=
        hxl_le_T.trans (le_mul_of_one_le_left hT_nonneg (by linarith))
      linarith
    · rw [hslope_eq]
      exact slope_incidences_le_of_rudnev hCrud_pos (hCrud p) hXpos hLpos hM_le_L hXL hreg2 hXLp
  have htot : (pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
      (pointLineIncidences (X ×ˢ Y) L_vert : ℝ) + (pointLineIncidences (X ×ˢ Y) L_slope : ℝ) := by
    exact_mod_cast hsplit
  nlinarith

/-! ### 4. Non-Vacuity and Characteristic-Cutoff Sharpness Witnesses -/

/-- Intended-domain non-vacuity witness on `ZMod 5`: non-degenerate subsets `X, Y : Finset (ZMod 5)`
and a three-line family `L` containing both sloped and vertical lines simultaneously satisfy every
hypothesis of `exists_const_pointLineIncidences_product_le_zmod` with positive incidence count. -/
theorem exists_pointLineIncidences_product_zmod_five_witness :
    ∃ (_ : Fact (Nat.Prime 5))
      (X Y : Finset (ZMod 5))
      (L : Finset (AffineSubspace (ZMod 5) (ZMod 5 × ZMod 5))),
      (∀ ℓ ∈ L, Module.finrank (ZMod 5) ℓ.direction = 1) ∧
      #X ≤ #Y ∧
      #X * #Y ^ 2 ≤ #L ^ 3 ∧
      #X * #L ≤ 5 ^ 2 ∧
      0 < pointLineIncidences (X ×ˢ Y) L := by
  have h01_val : (0 : ZMod 5) ≠ 1 := by decide
  have hX_val : #({0, 1} : Finset (ZMod 5)) = 2 := by decide
  have hY_val : #({0, 1, 2} : Finset (ZMod 5)) = 3 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let X : Finset (ZMod 5) := {0, 1}
  let Y : Finset (ZMod 5) := {0, 1, 2}
  classical
  let L : Finset (AffineSubspace (ZMod 5) (ZMod 5 × ZMod 5)) :=
    {slopeInterceptLine 1 0, slopeInterceptLine 1 1, verticalLine 0}
  have h01 : slopeInterceptLine (1 : ZMod 5) 0 ≠ slopeInterceptLine 1 1 := fun h ↦
    h01_val (slopeInterceptLine_injective h).2
  have hL_card : #L = 3 := by
    dsimp only [L]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr (verticalLine_ne_slopeInterceptLine 0 1 1).symm
    · rw [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨h01, (verticalLine_ne_slopeInterceptLine 0 1 0).symm⟩
  refine ⟨hp5, X, Y, L, ?_, by rw [show #X = 2 from hX_val, show #Y = 3 from hY_val]; norm_num,
    by rw [show #X = 2 from hX_val, show #Y = 3 from hY_val, hL_card]; norm_num,
    by rw [show #X = 2 from hX_val, hL_card]; norm_num, ?_⟩
  · intro ℓ hℓ
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl
    · exact finrank_direction_slopeInterceptLine 1 0
    · exact finrank_direction_slopeInterceptLine 1 1
    · exact finrank_direction_verticalLine 0
  · rw [pointLineIncidences_def, Finset.card_pos]
    refine ⟨((0, 0), slopeInterceptLine 1 0), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by simp [X], by simp [Y]⟩, by simp [L]⟩
    · simp

/-- Constructive sharpness witness for the characteristic cutoff `#X * #L ≤ p ^ 2`: for every
`C > 0`, taking a sufficiently large prime `p`, `X = Y = Finset.univ`, and all `p ^ 2`
slope-intercept lines `L` in `ZMod p × ZMod p` satisfies `∀ ℓ ∈ L, finrank = 1`, `#X ≤ #Y`, and
`#X * #Y ^ 2 ≤ #L ^ 3` while violating `#X * #L ≤ p ^ 2` and exceeding
`C * (#X ^ (3 / 4) * #Y ^ (1 / 2) * #L ^ (3 / 4) + #L)`. -/
theorem exists_counterexample_pointLineIncidences_product_without_char_cutoff :
    ∀ {C : ℝ}, 0 < C →
      ∃ (p : ℕ) (_ : Fact p.Prime)
        (X Y : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1) ∧
        #X ≤ #Y ∧
        #X * #Y ^ 2 ≤ #L ^ 3 ∧
        p ^ 2 < #X * #L ∧
        C * ((#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) *
          (#L : ℝ) ^ ((3 : ℝ) / 4) + (#L : ℝ)) <
          (pointLineIncidences (X ×ˢ Y) L : ℝ) := by
  intro C hC
  classical
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil ((2 * C) ^ 4) + 2)
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  let X : Finset (ZMod p) := Finset.univ
  let Y : Finset (ZMod p) := Finset.univ
  let S : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ Finset.univ
  let L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) :=
    S.image fun ab ↦ slopeInterceptLine ab.1 ab.2
  have hX_card : #X = p := by simp [X]
  have hS_inj : Set.InjOn (fun ab : ZMod p × ZMod p ↦ (ab.1, ab.2)) (S : Set _) :=
    fun _ _ _ _ h ↦ h
  have hL_card : #L = p ^ 2 := by
    rw [card_image_slopeInterceptLine hS_inj, Finset.card_product]
    simp [sq]
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hXYL : #X * #Y ^ 2 ≤ #L ^ 3 := by
    rw [hX_card, hL_card]
    calc p * p ^ 2 = p ^ 3 := by ring
      _ ≤ p ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = (p ^ 2) ^ 3 := by ring
  have hXL_gt : p ^ 2 < #X * #L := by
    rw [hX_card, hL_card]
    nlinarith
  have hinc_ge : p ^ 3 ≤ pointLineIncidences (X ×ˢ Y) L := by
    have hge := pointLineIncidences_product_image_slopeInterceptLine_ge (X := X) (Y := Y)
      (k := p) hS_inj fun ab _ ↦ by simp [X, Y]
    have hScard : #S = p ^ 2 := by simp [S, sq]
    rw [hScard] at hge
    exact (by ring : p ^ 3 = p ^ 2 * p).trans_le hge
  refine ⟨p, hp_fact, X, Y, L,
    fun _ hℓ ↦ finrank_direction_of_mem_image_slopeInterceptLine hℓ,
    le_rfl, hXYL, hXL_gt, ?_⟩
  set pr : ℝ := (p : ℝ)
  have hpr_pos : 0 < pr := by dsimp only [pr]; exact_mod_cast hp_prime.pos
  have hpr_one : 1 ≤ pr := by dsimp only [pr]; exact_mod_cast hp_prime.one_lt.le
  have hpr_gt : (2 * C) ^ 4 < pr := by
    have hceil : (2 * C) ^ 4 ≤ (Nat.ceil ((2 * C) ^ 4) : ℝ) := Nat.le_ceil _
    have hp_cast : (Nat.ceil ((2 * C) ^ 4) : ℝ) + 2 ≤ pr := by dsimp only [pr]; exact_mod_cast hp_ge
    linarith
  have hX_pr : (#X : ℝ) = pr := by dsimp only [pr]; exact_mod_cast hX_card
  have hL_pr : (#L : ℝ) = pr ^ 2 := by dsimp only [pr]; exact_mod_cast hL_card
  have hrhs_eq :
      (#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) * (#L : ℝ) ^ ((3 : ℝ) / 4) =
        pr ^ ((11 : ℝ) / 4) := by
    rw [hX_pr, hL_pr, ← Real.rpow_natCast pr 2,
      ← Real.rpow_mul hpr_pos.le, ← Real.rpow_add hpr_pos, ← Real.rpow_add hpr_pos]
    norm_num
  have hsq_le : (#L : ℝ) ≤ pr ^ ((11 : ℝ) / 4) := by
    rw [hL_pr, ← Real.rpow_natCast pr 2]
    exact Real.rpow_le_rpow_of_exponent_le hpr_one (by norm_num)
  have hpow4 : (2 * C * pr ^ ((11 : ℝ) / 4)) ^ 4 < (pr ^ 3) ^ 4 := by
    have hp11 : (pr ^ ((11 : ℝ) / 4)) ^ 4 = pr ^ 11 := by
      rw [← Real.rpow_natCast (pr ^ ((11 : ℝ) / 4)), ← Real.rpow_mul hpr_pos.le]; norm_num
    calc (2 * C * pr ^ ((11 : ℝ) / 4)) ^ 4
        = (2 * C) ^ 4 * pr ^ 11 := by rw [mul_pow, hp11]
      _ < pr * pr ^ 11 := mul_lt_mul_of_pos_right hpr_gt (by positivity)
      _ = (pr ^ 3) ^ 4 := by ring
  have hlt_pr3 : 2 * C * pr ^ ((11 : ℝ) / 4) < pr ^ 3 := by
    by_contra hge
    linarith [pow_le_pow_left₀ (by positivity) (not_lt.mp hge) 4]
  have hinc_real : pr ^ 3 ≤ (pointLineIncidences (X ×ˢ Y) L : ℝ) := by
    dsimp only [pr]; exact_mod_cast hinc_ge
  rw [hrhs_eq]
  nlinarith

/-- Dropping the characteristic cutoff `#X * #L ≤ p ^ 2` refutes the uniform Stevens–de Zeeuw
Cartesian-product incidence bound over prime fields `ZMod p`. -/
theorem not_exists_const_pointLineIncidences_product_without_char_cutoff :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime]
        (X Y : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1) →
        #X ≤ #Y →
        #X * #Y ^ 2 ≤ #L ^ 3 →
        (AffineSubspace.pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
          C * ((#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) *
            (#L : ℝ) ^ ((3 : ℝ) / 4) + (#L : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨p, hp, X, Y, L, hL, hXY, hXYL, -, hgt⟩ :=
    exists_counterexample_pointLineIncidences_product_without_char_cutoff hC
  exact lt_irrefl _ (hgt.trans_le (hbound p X Y L hL hXY hXYL))

end Papers.arxiv_2607_00372
